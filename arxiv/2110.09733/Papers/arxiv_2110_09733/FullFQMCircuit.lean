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

public import Papers.arxiv_2110_09733.FullFQMExp
public import Papers.arxiv_2110_09733.SimpleFQMHybrid

/-!
# Controlled Phase-Oracle Routing and Coherent Full FQM Verifier Circuits

Provides the oracle-query simulation circuits used in `FullFQMDist.lean` to reduce each banknote
hybrid step `h2_step step ↔ h2_step (step + 1)` to the distinguishing game (`lemma_avg_case_adv`):

* `routedFullOracle` (`IsPhaseCircuit 1`): routes Full FQM queries `(id, isV, x, c', σ')` to the
  unknown distinguishing-game oracle `O` iff `vp c' σ' && useO c' = true`, and answers all other
  queries with a fixed fallback oracle `O_fixed` using `0` additional queries to `O`.
* `simFullRun` (`IsPhaseCircuit T`): simulates a `T`-query Full FQM algorithm on `DistQuery`.
* `ctrlFullVerCore` (`IsPhaseCircuit 2`), `verFullMultiCircuit` (`IsPhaseCircuit (2 * u)`), and
  `verFullSabCircuit` (`IsPhaseCircuit 4`): coherent single-slot, multi-slot counterfeiting, and
  two-verifier sabotage circuits on `FullNoteBasis`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto
open scoped BigOperators

/-! ### 1-query routed Full FQM oracle and `T`-query simulation -/

private def routeSwapEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*}
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool) :
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullVerQuery P Enc Sig lam × Bool × R) ≃
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullVerQuery P Enc Sig lam × Bool × R) where
  toFun p :=
    let ⟨q_d, v_d, q_f, v_f, r⟩ := p
    if routePred q_f.2.2.2.1 q_f.2.2.2.2 = true then
      ((q_f.1, q_f.2.1, q_f.2.2.1), v_f, (q_d.1, q_d.2.1, q_d.2.2, q_f.2.2.2), v_d, r)
    else p
  invFun p :=
    let ⟨q_d, v_d, q_f, v_f, r⟩ := p
    if routePred q_f.2.2.2.1 q_f.2.2.2.2 = true then
      ((q_f.1, q_f.2.1, q_f.2.2.1), v_f, (q_d.1, q_d.2.1, q_d.2.2, q_f.2.2.2), v_d, r)
    else p
  left_inv p := by
    rcases p with ⟨⟨id1, b1, x1⟩, v_d, ⟨id2, b2, x2, c, σ⟩, v_f, r⟩
    dsimp only
    by_cases h : routePred c σ = true <;> simp [h]
  right_inv p := by
    rcases p with ⟨⟨id1, b1, x1⟩, v_d, ⟨id2, b2, x2, c, σ⟩, v_f, r⟩
    dsimp only
    by_cases h : routePred c σ = true <;> simp [h]

/-- 1-query circuit simulating `valueOracle phaseStep O_comb` on `(q_f, v_f)` where `O_comb q_f`
equals `O (q_f.1, q_f.2.1, q_f.2.2.1)` when `routePred c' σ' = true` and `O_fixed q_f` else. -/
noncomputable def routedFullOracle {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) :
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × R) ≃ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × R) :=
  (((permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred)).trans
    (valueOracle phaseStep O)).trans
    (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred))).trans
    (diagSignUnitary fun p =>
      !(routePred p.2.2.1.2.2.2.1 p.2.2.1.2.2.2.2) && p.2.2.2.1 && O_fixed p.2.2.1)

theorem isPhaseCircuit_routedFullOracle {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool) :
    IsPhaseCircuit 1 (routedFullOracle (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) (R := R)
      routePred O_fixed) :=
  isPhaseCircuit_trans
    (isPhaseCircuit_trans
      (isPhaseCircuit_trans (isPhaseCircuit_const _) isPhaseCircuit_oracle)
      (isPhaseCircuit_const _))
    (isPhaseCircuit_const _)

theorem routedFullOracle_apply_false {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (ψ : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (FullVerQuery P Enc Sig lam × Bool × R))
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool) (r : R) :
    (routedFullOracle routePred O_fixed O ψ).ofLp (q_d, false, q_f, v_f, r) =
      (phaseStep (if routePred q_f.2.2.2.1 q_f.2.2.2.2 = true then
          O (q_f.1, q_f.2.1, q_f.2.2.1) else O_fixed q_f)
        (WithLp.toLp 2 fun v' => ψ.ofLp (q_d, false, q_f, v', r))).ofLp v_f := by
  rcases q_d with ⟨id1, b1, x1⟩
  rcases q_f with ⟨id2, b2, x2, c, σ⟩
  simp only [routedFullOracle, LinearIsometryEquiv.trans_apply, diagSignUnitary_apply,
    permUnitary_apply]
  by_cases hr : routePred c σ = true
  · have hswap1 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
        ((id1, b1, x1), false, (id2, b2, x2, c, σ), v_f, r) =
        ((id2, b2, x2), v_f, (id1, b1, x1, c, σ), false, r) := by
      simp [routeSwapEquiv, hr]
    rw [hswap1, valueOracle_apply]
    have harg : (WithLp.toLp 2 fun v' : Bool =>
        (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred) ψ).ofLp
          ((id2, b2, x2), v', (id1, b1, x1, c, σ), false, r)) =
        (WithLp.toLp 2 fun v' : Bool =>
          ψ.ofLp ((id1, b1, x1), false, (id2, b2, x2, c, σ), v', r)) := by
      ext v'
      rw [permUnitary_apply]
      have hswap2 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
          ((id2, b2, x2), v', (id1, b1, x1, c, σ), false, r) =
          ((id1, b1, x1), false, (id2, b2, x2, c, σ), v', r) := by
        simp [routeSwapEquiv, hr]
      rw [hswap2]
    rw [harg]
    simp [hr]
  · have hrf : routePred c σ = false := Bool.eq_false_iff.mpr hr
    have hswap1 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
        ((id1, b1, x1), false, (id2, b2, x2, c, σ), v_f, r) =
        ((id1, b1, x1), false, (id2, b2, x2, c, σ), v_f, r) := by
      simp [routeSwapEquiv, hrf]
    rw [hswap1, valueOracle_apply]
    have hphase_false : ∀ b : Bool,
        (phaseStep b (WithLp.toLp 2 fun v' : Bool =>
          (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred)
            ψ).ofLp ((id1, b1, x1), v', (id2, b2, x2, c, σ), v_f, r))).ofLp false =
        ψ.ofLp ((id1, b1, x1), false, (id2, b2, x2, c, σ), v_f, r) := fun b => by
      cases b <;> simp [phaseStep, permUnitary_apply, hswap1]
    rw [hphase_false]
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    cases v_f <;> cases O_fixed (id2, b2, x2, c, σ) <;> simp [phaseStep]

theorem routedFullOracle_apply_of_vanish {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (ψ : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (FullVerQuery P Enc Sig lam × Bool × R))
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (hψ : ∀ q_d v_d q_f v_f r, ¬ (q_d = q₀ ∧ v_d = false) →
      ψ.ofLp (q_d, v_d, q_f, v_f, r) = 0)
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
    (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool) (r : R)
    (hnot : ¬ (q_d = q₀ ∧ v_d = false)) :
    (routedFullOracle routePred O_fixed O ψ).ofLp (q_d, v_d, q_f, v_f, r) = 0 := by
  rcases q_d with ⟨id1, b1, x1⟩
  rcases q_f with ⟨id2, b2, x2, c, σ⟩
  simp only [routedFullOracle, LinearIsometryEquiv.trans_apply, diagSignUnitary_apply,
    permUnitary_apply]
  suffices h0 : (valueOracle phaseStep O
      (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred) ψ)).ofLp
      ((routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
        ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v_f, r)) = 0 by
    rw [h0, mul_zero]
  by_cases hr : routePred c σ = true
  · have hswap1 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
        ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v_f, r) =
        ((id2, b2, x2), v_f, (id1, b1, x1, c, σ), v_d, r) := by
      simp [routeSwapEquiv, hr]
    rw [hswap1, valueOracle_apply]
    have hz : (WithLp.toLp 2 fun v' : Bool =>
        (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred) ψ).ofLp
          ((id2, b2, x2), v', (id1, b1, x1, c, σ), v_d, r)) = 0 := by
      ext v'
      rw [permUnitary_apply]
      have hswap2 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
          ((id2, b2, x2), v', (id1, b1, x1, c, σ), v_d, r) =
          ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v', r) := by
        simp [routeSwapEquiv, hr]
      rw [hswap2]
      exact hψ (id1, b1, x1) v_d (id2, b2, x2, c, σ) v' r hnot
    rw [hz, map_zero]; rfl
  · have hrf : routePred c σ = false := Bool.eq_false_iff.mpr hr
    have hswap1 : (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred).symm
        ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v_f, r) =
        ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v_f, r) := by
      simp [routeSwapEquiv, hrf]
    rw [hswap1, valueOracle_apply]
    have hdiag : ∀ (b : Bool) (φ : EuclideanSpace ℂ Bool) (v : Bool),
        φ.ofLp v = 0 → (phaseStep b φ).ofLp v = 0 := fun b φ v hv => by
      cases b <;> cases v <;> simp [phaseStep, hv]
    refine hdiag _ _ v_d ?_
    change (permUnitary (routeSwapEquiv (P := P) (Enc := Enc) (Sig := Sig) (R := R) routePred)
      ψ).ofLp ((id1, b1, x1), v_d, (id2, b2, x2, c, σ), v_f, r) = 0
    rw [permUnitary_apply, hswap1]
    exact hψ (id1, b1, x1) v_d (id2, b2, x2, c, σ) v_f r hnot

private def liftFullStateEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} (W Aux : Type*) :
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullVerQuery P Enc Sig lam × Bool × W × Aux) ≃
    ((FullVerQuery P Enc Sig lam × Bool × W) ×
      (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × Aux)) where
  toFun p := ((p.2.2.1, p.2.2.2.1, p.2.2.2.2.1), (p.1, p.2.1, p.2.2.2.2.2))
  invFun q := (q.2.1, q.2.2.1, q.1.1, q.1.2.1, q.1.2.2, q.2.2.2)
  left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl

private noncomputable def liftFullUnitary {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W Aux : Type*} [Fintype W] [Fintype Aux]
    (V : ValueState (FullVerQuery P Enc Sig lam) Bool W ≃ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W) :
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × Aux) ≃ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × Aux) :=
  ((equivUnitary (liftFullStateEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) W Aux)).trans
    (liftLeftUnitary V)).trans
    (equivUnitary (liftFullStateEquiv (P := P) (Enc := Enc) (Sig := Sig) (lam := lam) W Aux)).symm

private theorem liftFullUnitary_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W Aux : Type*} [Fintype W] [Fintype Aux]
    (V : ValueState (FullVerQuery P Enc Sig lam) Bool W ≃ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W)
    (ψ : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (FullVerQuery P Enc Sig lam × Bool × W × Aux))
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
    (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool) (w : W) (aux : Aux) :
    (liftFullUnitary V ψ).ofLp (q_d, v_d, q_f, v_f, w, aux) =
      (V (WithLp.toLp 2 fun p : FullVerQuery P Enc Sig lam × Bool × W =>
        ψ.ofLp (q_d, v_d, p.1, p.2.1, p.2.2, aux))).ofLp (q_f, v_f, w) := by
  simp only [liftFullUnitary, LinearIsometryEquiv.trans_apply]
  rw [equivUnitary_symm_apply]
  change (liftLeftUnitary V _).ofLp ((q_f, v_f, w), (q_d, v_d, aux)) = _
  rw [liftLeftUnitary_apply]
  refine congrArg (fun φ => (V φ).ofLp (q_f, v_f, w)) ?_
  ext p
  rw [equivUnitary_apply]
  rfl

/-- `T`-query circuit on `DistQuery` simulating a `T`-query Full FQM algorithm `U`. -/
noncomputable def simFullRun {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W Aux : Type*} [Fintype W] [Fintype Aux]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (U : ℕ → ValueState (FullVerQuery P Enc Sig lam) Bool W →ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W) :
    ℕ → (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × Aux) ≃ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × Aux)
  | 0, _ => liftFullUnitary (linearIsometryToEquiv (U 0))
  | k + 1, O =>
    ((simFullRun routePred O_fixed U k O).trans
      (routedFullOracle (R := W × Aux) routePred O_fixed O)).trans
      (liftFullUnitary (linearIsometryToEquiv (U (k + 1))))

theorem isPhaseCircuit_simFullRun {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W Aux : Type*} [Fintype W] [Fintype Aux]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (U : ℕ → ValueState (FullVerQuery P Enc Sig lam) Bool W →ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W) (T : ℕ) :
    IsPhaseCircuit T (simFullRun (Aux := Aux) routePred O_fixed U T) := by
  induction T with
  | zero => exact isPhaseCircuit_const _
  | succ k ih =>
    have h := isPhaseCircuit_trans
      (isPhaseCircuit_trans ih (isPhaseCircuit_routedFullOracle routePred O_fixed))
      (isPhaseCircuit_const (liftFullUnitary (linearIsometryToEquiv (U (k + 1)))))
    have h' : IsPhaseCircuit (k + 1) (fun O =>
        ((simFullRun routePred O_fixed U k O).trans
          (routedFullOracle (R := W × Aux) routePred O_fixed O)).trans
          (liftFullUnitary (linearIsometryToEquiv (U (k + 1))))) := by
      simpa only [Nat.add_zero] using h
    exact h'

theorem simFullRun_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W Aux : Type*} [Fintype W] [Fintype Aux] [DecidableEq Aux]
    (routePred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (O_fixed : FullVerQuery P Enc Sig lam → Bool)
    (U : ℕ → ValueState (FullVerQuery P Enc Sig lam) Bool W →ₗᵢ[ℂ]
      ValueState (FullVerQuery P Enc Sig lam) Bool W)
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (ψ₀ : ValueState (FullVerQuery P Enc Sig lam) Bool W)
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (aux₀ : Aux) :
    let init : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullVerQuery P Enc Sig lam × Bool × W × Aux) :=
      WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = aux₀ then
          ψ₀.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
        else 0
    let O_comb : FullVerQuery P Enc Sig lam → Bool := fun q_f =>
      if routePred q_f.2.2.2.1 q_f.2.2.2.2 = true then O (q_f.1, q_f.2.1, q_f.2.2.1)
      else O_fixed q_f
    ∀ (k : ℕ) (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
      (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool) (w : W) (aux : Aux),
      (simFullRun (Aux := Aux) routePred O_fixed U k O init).ofLp
          (q_d, v_d, q_f, v_f, w, aux) =
        if q_d = q₀ ∧ v_d = false ∧ aux = aux₀ then
          (runValue phaseStep U ψ₀ O_comb k).ofLp (q_f, v_f, w)
        else 0 := by
  intro init O_comb k
  induction k with
  | zero =>
    intro q_d v_d q_f v_f w aux
    change (liftFullUnitary (linearIsometryToEquiv (U 0)) init).ofLp
      (q_d, v_d, q_f, v_f, w, aux) = _
    rw [liftFullUnitary_apply, linearIsometryToEquiv_apply]
    by_cases hc : q_d = q₀ ∧ v_d = false ∧ aux = aux₀
    · rcases hc with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, init, runValue]
    · simp only [hc, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun p : FullVerQuery P Enc Sig lam × Bool × W =>
          init.ofLp (q_d, v_d, p.1, p.2.1, p.2.2, aux)) = 0 := by
        ext ⟨q', v', w'⟩; simp [init, hc]
      rw [hz, map_zero]; rfl
  | succ k ih =>
    intro q_d v_d q_f v_f w aux
    set ψk := simFullRun (Aux := Aux) routePred O_fixed U k O init
    change (liftFullUnitary (linearIsometryToEquiv (U (k + 1)))
      (routedFullOracle routePred O_fixed O ψk)).ofLp (q_d, v_d, q_f, v_f, w, aux) = _
    rw [liftFullUnitary_apply, linearIsometryToEquiv_apply]
    by_cases hc : q_d = q₀ ∧ v_d = false ∧ aux = aux₀
    · rcases hc with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, runValue]
      apply congrArg (fun φ => (U (k + 1) φ).ofLp (q_f, v_f, w))
      ext ⟨q', v', w'⟩
      change (routedFullOracle routePred O_fixed O ψk).ofLp (q_d, false, q', v', w', aux) = _
      rw [routedFullOracle_apply_false, valueOracle_apply]
      apply congrArg (fun φ => (phaseStep (O_comb q') φ).ofLp v')
      ext v''
      simpa using ih q_d false q' v'' w' aux
    · simp only [hc, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun p : FullVerQuery P Enc Sig lam × Bool × W =>
          (routedFullOracle routePred O_fixed O ψk).ofLp (q_d, v_d, p.1, p.2.1, p.2.2, aux)) =
          0 := by
        ext ⟨q', v', w'⟩
        change (routedFullOracle routePred O_fixed O ψk).ofLp (q_d, v_d, q', v', w', aux) = 0
        by_cases hqv : q_d = q₀ ∧ v_d = false
        · rcases hqv with ⟨rfl, rfl⟩
          have haux : aux ≠ aux₀ := fun h => hc ⟨rfl, rfl, h⟩
          rw [routedFullOracle_apply_false]
          have hinner : (WithLp.toLp 2 fun v'' : Bool =>
              ψk.ofLp (q_d, false, q', v'', w', aux)) = 0 := by
            ext v''; simpa [haux] using ih q_d false q' v'' w' aux
          rw [hinner, map_zero]; rfl
        · refine routedFullOracle_apply_of_vanish routePred O_fixed O ψk q₀
            (fun q_d' v_d' q_f' v_f' r' hn => by
              rw [ih]; split_ifs with h1
              · exact absurd ⟨h1.1, h1.2.1⟩ hn
              · rfl) q_d v_d q' v' (w', aux) hqv
      rw [hz, map_zero]; rfl

/-! ### 2-query controlled coherent Full FQM verifier (`ctrlFullVerCore`) -/

/-- Workspace for a single coherent 2-query Full FQM verification using `DistQuery`. -/
abbrev CtrlFullVerSpace (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (lam : ℕ) (R : Type*) :=
  ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
    (FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R)

private noncomputable def hadamardFullA1 {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R] :
    CtrlFullVerSpace P Enc Sig lam R ≃ₗᵢ[ℂ] CtrlFullVerSpace P Enc Sig lam R :=
  let e : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) ≃
      (Bool × DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
        FullNoteBasis P Enc Sig lam × Bool × Bool × R) :=
    { toFun := fun p => (p.2.2.2.1.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.1.1, p.2.2.2.1.2.2, p.2.2.2.2)
      invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2.1, (q.2.2.2.2.1, q.1, q.2.2.2.2.2.1),
        q.2.2.2.2.2.2)
      left_inv := fun ⟨_, _, _, ⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }
  ((equivUnitary e).trans (liftLeftUnitary hadamardBit)).trans (equivUnitary e).symm

private theorem hadamardFullA1_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (ψ : CtrlFullVerSpace P Enc Sig lam R)
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
    (nb : FullNoteBasis P Enc Sig lam) (a₀ a₁ a₂ : Bool) (r : R) :
    (hadamardFullA1 ψ).ofLp (q_d, v_d, nb, (a₀, a₁, a₂), r) =
      (hadamardBit (WithLp.toLp 2 fun b : Bool =>
        ψ.ofLp (q_d, v_d, nb, (a₀, b, a₂), r))).ofLp a₁ := by
  simp only [hadamardFullA1, LinearIsometryEquiv.trans_apply]
  rw [equivUnitary_symm_apply]
  change (liftLeftUnitary hadamardBit _).ofLp (a₁, q_d, v_d, nb, a₀, a₂, r) = _
  rw [liftLeftUnitary_apply]
  refine congrArg (fun φ => (hadamardBit φ).ofLp a₁) ?_
  ext b
  rw [equivUnitary_apply]
  rfl

private def ctrlSwapQEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*}
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool) :
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) ≃
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) where
  toFun p :=
    let ⟨q_d, v_d, ⟨x, c, σ⟩, ⟨a₀, a₁, a₂⟩, r⟩ := p
    if vp c σ = true ∧ useO c = true then
      ((Equiv.swap q₀.1 id q_d.1, xor q_d.2.1 (xor q₀.2.1 flag), x),
        a₁, (q_d.2.2, c, σ), (a₀, v_d, a₂), r)
    else p
  invFun p :=
    let ⟨q_d, v_d, ⟨x, c, σ⟩, ⟨a₀, a₁, a₂⟩, r⟩ := p
    if vp c σ = true ∧ useO c = true then
      ((Equiv.swap q₀.1 id q_d.1, xor q_d.2.1 (xor q₀.2.1 flag), x),
        a₁, (q_d.2.2, c, σ), (a₀, v_d, a₂), r)
    else p
  left_inv p := by
    rcases p with ⟨⟨qid, qb, qx⟩, v_d, ⟨x, c, σ⟩, ⟨a₀, a₁, a₂⟩, r⟩
    dsimp only
    by_cases h : vp c σ = true ∧ useO c = true
    · simp only [h.1, h.2, and_self, ↓reduceIte, Equiv.swap_apply_self]
      cases qb <;> cases q₀.2.1 <;> cases flag <;> rfl
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨qid, qb, qx⟩, v_d, ⟨x, c, σ⟩, ⟨a₀, a₁, a₂⟩, r⟩
    dsimp only
    by_cases h : vp c σ = true ∧ useO c = true
    · simp only [h.1, h.2, and_self, ↓reduceIte, Equiv.swap_apply_self]
      cases qb <;> cases q₀.2.1 <;> cases flag <;> rfl
    · simp [h]

private noncomputable def ctrlSignPred {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (p : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) : Bool :=
  vp p.2.2.1.2.1 p.2.2.1.2.2 && !(useO p.2.2.1.2.1) && p.2.2.2.1.2.1 &&
  @decide (p.2.2.1.1 ∈ orthComplement
    (if flag = true then V_other p.2.2.1.2.1 else W_other p.2.2.1.2.1))
    (Classical.propDecidable _)

private noncomputable def ctrlXorFull {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) :
    CtrlFullVerSpace P Enc Sig lam R ≃ₗᵢ[ℂ] CtrlFullVerSpace P Enc Sig lam R :=
  ((((hadamardFullA1.trans
    (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO))).trans
    (valueOracle phaseStep O)).trans
    (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO))).trans
    (diagSignUnitary (ctrlSignPred flag vp useO V_other W_other))).trans
    hadamardFullA1

private theorem isPhaseCircuit_ctrlXorFull {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)) :
    IsPhaseCircuit 1 (ctrlXorFull (R := R) q₀ id flag vp useO V_other W_other) :=
  isPhaseCircuit_trans
    (isPhaseCircuit_trans
      (isPhaseCircuit_trans
        (isPhaseCircuit_trans
          (isPhaseCircuit_trans (isPhaseCircuit_const _) (isPhaseCircuit_const _))
          isPhaseCircuit_oracle)
        (isPhaseCircuit_const _))
      (isPhaseCircuit_const _))
    (isPhaseCircuit_const _)

private theorem ctrlXorFull_apply_base {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (ψ : CtrlFullVerSpace P Enc Sig lam R)
    (x : Vec (2 * P.m lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam)
    (a₀ a₁ a₂ : Bool) (r : R) :
    let ans : Bool :=
      if vp c σ = true then
        if useO c = true then O (id, flag, x)
        else @decide (x ∈ orthComplement (if flag = true then V_other c else W_other c))
          (Classical.propDecidable _)
      else false
    (ctrlXorFull q₀ id flag vp useO V_other W_other O ψ).ofLp
        (q₀, false, (x, c, σ), (a₀, a₁, a₂), r) =
      ψ.ofLp (q₀, false, (x, c, σ), (a₀, xor a₁ ans, a₂), r) := by
  classical
  intro ans
  simp only [ctrlXorFull, LinearIsometryEquiv.trans_apply, hadamardFullA1_apply]
  have hmid : (WithLp.toLp 2 fun b : Bool =>
      (diagSignUnitary (ctrlSignPred (R := R) flag vp useO V_other W_other)
        (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO)
        (valueOracle phaseStep O (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO)
          (hadamardFullA1 ψ))))).ofLp (q₀, false, (x, c, σ), (a₀, b, a₂), r)) =
      phaseStep ans (hadamardBit (WithLp.toLp 2 fun b' : Bool =>
        ψ.ofLp (q₀, false, (x, c, σ), (a₀, b', a₂), r))) := by
    ext b
    rw [diagSignUnitary_apply, permUnitary_apply]
    dsimp only [ctrlSignPred]
    by_cases hroute : vp c σ = true ∧ useO c = true
    · have hsw : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
          (q₀, false, (x, c, σ), (a₀, b, a₂), r) =
          ((id, flag, x), b, (q₀.2.2, c, σ), (a₀, false, a₂), r) := by
        simp only [ctrlSwapQEquiv, Equiv.coe_fn_symm_mk, hroute, and_self, ↓reduceIte,
          Equiv.swap_apply_left]
        have hx : xor q₀.2.1 (xor q₀.2.1 flag) = flag := by
          cases q₀.2.1 <;> cases flag <;> rfl
        rw [hx]
      rw [hsw, valueOracle_apply]
      have harg : (WithLp.toLp 2 fun b' : Bool =>
          (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO) (hadamardFullA1 ψ)).ofLp
            ((id, flag, x), b', (q₀.2.2, c, σ), (a₀, false, a₂), r)) =
          hadamardBit (WithLp.toLp 2 fun b'' : Bool =>
            ψ.ofLp (q₀, false, (x, c, σ), (a₀, b'', a₂), r)) := by
        ext b'
        rw [permUnitary_apply]
        have hsw2 : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
            ((id, flag, x), b', (q₀.2.2, c, σ), (a₀, false, a₂), r) =
            (q₀, false, (x, c, σ), (a₀, b', a₂), r) := by
          rcases q₀ with ⟨qid, qb, qx⟩
          simp only [ctrlSwapQEquiv, Equiv.coe_fn_symm_mk, hroute, and_self, ↓reduceIte,
            Equiv.swap_apply_right]
          have hx : xor flag (xor qb flag) = qb := by cases qb <;> cases flag <;> rfl
          rw [hx]
        rw [hsw2, hadamardFullA1_apply]
      rw [harg]
      simp [ans, hroute.1, hroute.2]
    · have hsw : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
          (q₀, false, (x, c, σ), (a₀, b, a₂), r) =
          (q₀, false, (x, c, σ), (a₀, b, a₂), r) := by
        simp [ctrlSwapQEquiv, hroute]
      rw [hsw, valueOracle_apply]
      have hpf : ∀ bb : Bool,
          (phaseStep bb (WithLp.toLp 2 fun v' : Bool =>
            (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO) (hadamardFullA1 ψ)).ofLp
              (q₀, v', (x, c, σ), (a₀, b, a₂), r))).ofLp false =
          (hadamardBit (WithLp.toLp 2 fun b'' : Bool =>
            ψ.ofLp (q₀, false, (x, c, σ), (a₀, b'', a₂), r))).ofLp b := fun bb => by
        cases bb <;> simp [phaseStep, permUnitary_apply, hsw, hadamardFullA1_apply]
      rw [hpf]
      by_cases hvp : vp c σ = true
      · have hu : useO c = false := Bool.eq_false_iff.mpr fun hu => hroute ⟨hvp, hu⟩
        have hans : ans =
            decide (x ∈ orthComplement (if flag = true then V_other c else W_other c)) := by
          simp [ans, hvp, hu]
        rw [hans]
        simp only [hvp, hu, Bool.not_false, Bool.true_and]
        cases b <;>
          cases decide (x ∈ orthComplement (if flag = true then V_other c else W_other c)) <;>
          simp [phaseStep]
      · have hvpf : vp c σ = false := Bool.eq_false_iff.mpr hvp
        have hans : ans = false := by simp [ans, hvpf]
        rw [hans]
        simp [hvpf, phaseStep]
  rw [hmid, hadamardBit_phaseStep_hadamardBit]

private theorem ctrlXorFull_apply_of_vanish {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (flag : Bool)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (ψ : CtrlFullVerSpace P Enc Sig lam R)
    (hψ : ∀ q_d v_d nb a r, ¬ (q_d = q₀ ∧ v_d = false) → ψ.ofLp (q_d, v_d, nb, a, r) = 0)
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
    (nb : FullNoteBasis P Enc Sig lam) (a : Bool × Bool × Bool) (r : R)
    (hnot : ¬ (q_d = q₀ ∧ v_d = false)) :
    (ctrlXorFull q₀ id flag vp useO V_other W_other O ψ).ofLp (q_d, v_d, nb, a, r) = 0 := by
  rcases nb with ⟨x, c, σ⟩
  rcases a with ⟨a₀, a₁, a₂⟩
  simp only [ctrlXorFull, LinearIsometryEquiv.trans_apply, hadamardFullA1_apply]
  suffices hvec : (WithLp.toLp 2 fun b : Bool =>
      (diagSignUnitary (ctrlSignPred (R := R) flag vp useO V_other W_other)
        (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO)
        (valueOracle phaseStep O (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO)
          (hadamardFullA1 ψ))))).ofLp (q_d, v_d, (x, c, σ), (a₀, b, a₂), r)) = 0 by
    rw [hvec, map_zero]; rfl
  ext b
  rw [diagSignUnitary_apply, permUnitary_apply]
  suffices h0 : (valueOracle phaseStep O
      (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO) (hadamardFullA1 ψ))).ofLp
      ((ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
        (q_d, v_d, (x, c, σ), (a₀, b, a₂), r)) = 0 by
    rw [h0, mul_zero]; rfl
  by_cases hroute : vp c σ = true ∧ useO c = true
  · have hsw : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
        (q_d, v_d, (x, c, σ), (a₀, b, a₂), r) =
        ((Equiv.swap q₀.1 id q_d.1, xor q_d.2.1 (xor q₀.2.1 flag), x), b,
          (q_d.2.2, c, σ), (a₀, v_d, a₂), r) := by
      simp [ctrlSwapQEquiv, hroute]
    rw [hsw, valueOracle_apply]
    have hz : (WithLp.toLp 2 fun b' : Bool =>
        (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO) (hadamardFullA1 ψ)).ofLp
          ((Equiv.swap q₀.1 id q_d.1, xor q_d.2.1 (xor q₀.2.1 flag), x), b',
            (q_d.2.2, c, σ), (a₀, v_d, a₂), r)) = 0 := by
      ext b'
      rw [permUnitary_apply]
      have hsw2 : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
          ((Equiv.swap q₀.1 id q_d.1, xor q_d.2.1 (xor q₀.2.1 flag), x), b',
            (q_d.2.2, c, σ), (a₀, v_d, a₂), r) =
          (q_d, v_d, (x, c, σ), (a₀, b', a₂), r) := by
        rcases q_d with ⟨qid, qb, qx⟩
        simp only [ctrlSwapQEquiv, Equiv.coe_fn_symm_mk, hroute, and_self, ↓reduceIte,
          Equiv.swap_apply_self]
        have hx : xor (xor qb (xor q₀.2.1 flag)) (xor q₀.2.1 flag) = qb := by
          cases qb <;> cases q₀.2.1 <;> cases flag <;> rfl
        rw [hx]
      rw [hsw2, hadamardFullA1_apply]
      have hz2 : (WithLp.toLp 2 fun b'' : Bool =>
          ψ.ofLp (q_d, v_d, (x, c, σ), (a₀, b'', a₂), r)) = 0 := by
        ext b''; exact hψ q_d v_d (x, c, σ) (a₀, b'', a₂) r hnot
      rw [hz2, map_zero]
    rw [hz, map_zero]; rfl
  · have hsw : (ctrlSwapQEquiv (R := R) q₀ id flag vp useO).symm
        (q_d, v_d, (x, c, σ), (a₀, b, a₂), r) = (q_d, v_d, (x, c, σ), (a₀, b, a₂), r) := by
      simp [ctrlSwapQEquiv, hroute]
    rw [hsw, valueOracle_apply]
    have hdiag : ∀ (bb : Bool) (φ : EuclideanSpace ℂ Bool) (v : Bool),
        φ.ofLp v = 0 → (phaseStep bb φ).ofLp v = 0 := fun bb φ v hv => by
      cases bb <;> cases v <;> simp [phaseStep, hv]
    refine hdiag _ _ v_d ?_
    change (permUnitary (ctrlSwapQEquiv (R := R) q₀ id flag vp useO) (hadamardFullA1 ψ)).ofLp
      (q_d, v_d, (x, c, σ), (a₀, b, a₂), r) = 0
    rw [permUnitary_apply, hsw, hadamardFullA1_apply]
    have hz2 : (WithLp.toLp 2 fun b'' : Bool =>
        ψ.ofLp (q_d, v_d, (x, c, σ), (a₀, b'', a₂), r)) = 0 := by
      ext b''; exact hψ q_d v_d (x, c, σ) (a₀, b'', a₂) r hnot
    rw [hz2, map_zero]; rfl

private noncomputable def ctrlQftFull {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool) :
    CtrlFullVerSpace P Enc Sig lam R ≃ₗᵢ[ℂ] CtrlFullVerSpace P Enc Sig lam R where
  toFun ψ := WithLp.toLp 2 fun p =>
    if vp p.2.2.1.2.1 p.2.2.1.2.2 = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
        ψ.ofLp (p.1, p.2.1, (x, p.2.2.1.2), p.2.2.2))).ofLp p.2.2.1.1
    else ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p =>
    if vp p.2.2.1.2.1 p.2.2.1.2.2 = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
        ψ.ofLp (p.1, p.2.1, (x, p.2.2.1.2), p.2.2.2))).ofLp p.2.2.1.1
    else ψ.ofLp p
  left_inv ψ := by
    ext ⟨q_d, v_d, ⟨x, c, σ⟩, a, r⟩
    change (if vp c σ = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y =>
        if vp c σ = true then
          (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r))).ofLp y
        else ψ.ofLp (q_d, v_d, (y, c, σ), a, r))).ofLp x
      else if vp c σ = true then _ else ψ.ofLp (q_d, v_d, (x, c, σ), a, r)) = _
    by_cases hvp : vp c σ = true
    · simp only [hvp, ↓reduceIte]
      have h : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
          (qftZ2 (2 * P.m lam)
            (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r))).ofLp y) =
          qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r)) := rfl
      rw [h, qftZ2_involutive]
    · simp [hvp]
  right_inv ψ := by
    ext ⟨q_d, v_d, ⟨x, c, σ⟩, a, r⟩
    change (if vp c σ = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y =>
        if vp c σ = true then
          (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r))).ofLp y
        else ψ.ofLp (q_d, v_d, (y, c, σ), a, r))).ofLp x
      else if vp c σ = true then _ else ψ.ofLp (q_d, v_d, (x, c, σ), a, r)) = _
    by_cases hvp : vp c σ = true
    · simp only [hvp, ↓reduceIte]
      have h : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
          (qftZ2 (2 * P.m lam)
            (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r))).ofLp y) =
          qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun z => ψ.ofLp (q_d, v_d, (z, c, σ), a, r)) := rfl
      rw [h, qftZ2_involutive]
    · simp [hvp]
  map_add' ψ₁ ψ₂ := by
    ext ⟨q_d, v_d, ⟨x, c, σ⟩, a, r⟩
    change (if vp c σ = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y =>
        (ψ₁ + ψ₂).ofLp (q_d, v_d, (y, c, σ), a, r))).ofLp x
      else (ψ₁ + ψ₂).ofLp (q_d, v_d, (x, c, σ), a, r)) = _
    by_cases hvp : vp c σ = true
    · simp only [hvp, ↓reduceIte]
      have h : (WithLp.toLp 2 fun y => (ψ₁ + ψ₂).ofLp (q_d, v_d, (y, c, σ), a, r)) =
          (WithLp.toLp 2 fun y => ψ₁.ofLp (q_d, v_d, (y, c, σ), a, r)) +
          (WithLp.toLp 2 fun y => ψ₂.ofLp (q_d, v_d, (y, c, σ), a, r)) := rfl
      rw [h, map_add]; simp [hvp]
    · simp [hvp]
  map_smul' α ψ := by
    ext ⟨q_d, v_d, ⟨x, c, σ⟩, a, r⟩
    change (if vp c σ = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y =>
        (α • ψ).ofLp (q_d, v_d, (y, c, σ), a, r))).ofLp x
      else (α • ψ).ofLp (q_d, v_d, (x, c, σ), a, r)) = _
    by_cases hvp : vp c σ = true
    · simp only [hvp, ↓reduceIte]
      have h : (WithLp.toLp 2 fun y => (α • ψ).ofLp (q_d, v_d, (y, c, σ), a, r)) =
          α • (WithLp.toLp 2 fun y => ψ.ofLp (q_d, v_d, (y, c, σ), a, r)) := rfl
      rw [h, map_smul]; simp [hvp]
    · simp [hvp]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let e : (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
        FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) ≃
        ((DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
          ((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × (Bool × Bool × Bool) × R) ×
          Vec (2 * P.m lam)) :=
      { toFun := fun p => ((p.1, p.2.1, p.2.2.1.2, p.2.2.2), p.2.2.1.1)
        invFun := fun q => (q.1.1, q.1.2.1, (q.2, q.1.2.2.1), q.1.2.2.2)
        left_inv := fun ⟨_, _, ⟨_, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, ⟨_, _⟩, _, _⟩, _⟩ => rfl }
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL := Fintype.sum_equiv e
      (fun p => ‖(if vp p.2.2.1.2.1 p.2.2.1.2.2 = true then
        (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
          ψ.ofLp (p.1, p.2.1, (x, p.2.2.1.2), p.2.2.2))).ofLp p.2.2.1.1
        else ψ.ofLp p)‖ ^ 2)
      (fun q => ‖(if vp q.1.2.2.1.1 q.1.2.2.1.2 = true then
        (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
          ψ.ofLp (q.1.1, q.1.2.1, (x, q.1.2.2.1), q.1.2.2.2))).ofLp q.2
        else ψ.ofLp (q.1.1, q.1.2.1, (q.2, q.1.2.2.1), q.1.2.2.2))‖ ^ 2)
      (fun ⟨_, _, ⟨_, _, _⟩, _, _⟩ => rfl)
    have hR := Fintype.sum_equiv e
      (fun p => ‖ψ.ofLp p‖ ^ 2)
      (fun q => ‖ψ.ofLp (q.1.1, q.1.2.1, (q.2, q.1.2.2.1), q.1.2.2.2)‖ ^ 2)
      (fun ⟨_, _, ⟨_, _, _⟩, _, _⟩ => rfl)
    change ∑ p, ‖(if vp p.2.2.1.2.1 p.2.2.1.2.2 = true then
      (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun x : Vec (2 * P.m lam) =>
        ψ.ofLp (p.1, p.2.1, (x, p.2.2.1.2), p.2.2.2))).ofLp p.2.2.1.1
      else ψ.ofLp p)‖ ^ 2 = ∑ p, ‖ψ.ofLp p‖ ^ 2
    rw [hL, hR]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr (M := ℝ) rfl fun p _ => ?_
    rcases p with ⟨q_d, v_d, ⟨c, σ⟩, a, r⟩
    by_cases hvp : vp c σ = true
    · have h := congrArg (fun t : ℝ => t ^ 2)
        ((qftZ2 (2 * P.m lam)).norm_map
          (WithLp.toLp 2 fun x => ψ.ofLp (q_d, v_d, (x, c, σ), a, r)))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
      simpa [e, hvp] using h
    · refine Finset.sum_congr (M := ℝ) rfl fun x _ => ?_
      simp [hvp]

private def swapFullA12Equiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} :
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) ≃
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) where
  toFun p := (p.1, p.2.1, p.2.2.1, (p.2.2.2.1.1, p.2.2.2.1.2.2, p.2.2.2.1.2.1), p.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1, (p.2.2.2.1.1, p.2.2.2.1.2.2, p.2.2.2.1.2.1), p.2.2.2.2)
  left_inv := fun ⟨_, _, _, ⟨_, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _, ⟨_, _, _⟩, _⟩ => rfl

private def ctrlFlipA0Equiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*}
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool) :
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) ≃
    (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool ×
      FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) × R) where
  toFun p := (p.1, p.2.1, p.2.2.1,
    (xor p.2.2.2.1.1 (vp p.2.2.1.2.1 p.2.2.1.2.2), p.2.2.2.1.2), p.2.2.2.2)
  invFun p := (p.1, p.2.1, p.2.2.1,
    (xor p.2.2.2.1.1 (vp p.2.2.1.2.1 p.2.2.1.2.2), p.2.2.2.1.2), p.2.2.2.2)
  left_inv := fun ⟨_, _, ⟨_, c, σ⟩, ⟨a₀, _, _⟩, _⟩ => by
    dsimp only; cases a₀ <;> cases vp c σ <;> rfl
  right_inv := fun ⟨_, _, ⟨_, c, σ⟩, ⟨a₀, _, _⟩, _⟩ => by
    dsimp only; cases a₀ <;> cases vp c σ <;> rfl

/-- 2-query coherent Full FQM verifier on a single `FullNoteBasis` register. -/
noncomputable def ctrlFullVerCore {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) :
    CtrlFullVerSpace P Enc Sig lam R ≃ₗᵢ[ℂ] CtrlFullVerSpace P Enc Sig lam R :=
  ((((((ctrlXorFull q₀ id false vp useO V_other W_other O).trans (ctrlQftFull vp)).trans
    (permUnitary swapFullA12Equiv)).trans
    (ctrlXorFull q₀ id true vp useO V_other W_other O)).trans
    (permUnitary swapFullA12Equiv)).trans
    (ctrlQftFull vp)).trans
    (permUnitary (ctrlFlipA0Equiv vp))

theorem isPhaseCircuit_ctrlFullVerCore {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)) :
    IsPhaseCircuit 2 (ctrlFullVerCore (R := R) q₀ id vp useO V_other W_other) :=
  isPhaseCircuit_trans
    (isPhaseCircuit_trans
      (isPhaseCircuit_trans
        (isPhaseCircuit_trans
          (isPhaseCircuit_trans
            (isPhaseCircuit_trans
              (isPhaseCircuit_ctrlXorFull q₀ id false vp useO V_other W_other)
              (isPhaseCircuit_const _))
            (isPhaseCircuit_const _))
          (isPhaseCircuit_ctrlXorFull q₀ id true vp useO V_other W_other))
        (isPhaseCircuit_const _))
      (isPhaseCircuit_const _))
    (isPhaseCircuit_const _)

theorem ctrlFullVerCore_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {R : Type*} [Fintype R]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (V_O W_O : SubspaceZ2 (2 * P.m lam))
    (hO0 : ∀ x, O (id, false, x) = true ↔ x ∈ orthComplement W_O)
    (hO1 : ∀ x, O (id, true, x) = true ↔ x ∈ orthComplement V_O)
    (ψ : CtrlFullVerSpace P Enc Sig lam R)
    (hψ_qv : ∀ q_d v_d nb a r, ¬ (q_d = q₀ ∧ v_d = false) → ψ.ofLp (q_d, v_d, nb, a, r) = 0)
    (hψ_a : ∀ nb a r, a ≠ (false, false, false) → ψ.ofLp (q₀, false, nb, a, r) = 0)
    (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
    (x : Vec (2 * P.m lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam)
    (b : Bool × Bool × Bool) (r : R) :
    let V_comb : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam) := fun c' =>
      if useO c' = true then V_O else V_other c'
    let W_comb : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam) := fun c' =>
      if useO c' = true then W_O else W_other c'
    (ctrlFullVerCore q₀ id vp useO V_other W_other O ψ).ofLp
        (q_d, v_d, (x, c, σ), b, r) =
      if q_d = q₀ ∧ v_d = false then
        (blockVerOp vp V_comb W_comb c σ b
          (WithLp.toLp 2 fun y => ψ.ofLp (q₀, false, (y, c, σ), (false, false, false), r))).ofLp x
      else 0 := by
  classical
  intro V_comb W_comb
  by_cases hqv : q_d = q₀ ∧ v_d = false
  · rcases hqv with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    set φ : EuclideanSpace ℂ (Vec (2 * P.m lam)) :=
      WithLp.toLp 2 fun y => ψ.ofLp (q_d, false, (y, c, σ), (false, false, false), r)
    set Vc : SubspaceZ2 (2 * P.m lam) := V_comb c
    set Wc : SubspaceZ2 (2 * P.m lam) := W_comb c
    by_cases hvp : vp c σ = true
    · have h1 : ∀ y a₀ a₁ a₂,
          (ctrlXorFull q_d id false vp useO V_other W_other O ψ).ofLp
            (q_d, false, (y, c, σ), (a₀, a₁, a₂), r) =
          if a₀ = false ∧ a₂ = false then
            (if a₁ then subspaceProj (orthComplement Wc) φ
             else subspaceProjCompl (orthComplement Wc) φ).ofLp y
          else 0 := by
        intro y a₀ a₁ a₂
        rw [ctrlXorFull_apply_base]
        have hans_iff : (if vp c σ = true then
            if useO c = true then O (id, false, y)
            else decide (y ∈ orthComplement (if false = true then V_other c else W_other c))
            else false) = true ↔ y ∈ orthComplement Wc := by
          simp only [hvp, ↓reduceIte, Bool.false_eq_true]
          by_cases hu : useO c = true
          · simp only [hu, ↓reduceIte, Wc, W_comb]; exact hO0 y
          · simp [hu, Wc, W_comb]
        by_cases ha02 : a₀ = false ∧ a₂ = false
        · rcases ha02 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          by_cases hy : y ∈ orthComplement Wc
          · have ht := hans_iff.mpr hy
            rw [ht]
            cases a₁
            · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
                subspaceProjCompl_apply, hy]
              exact hψ_a (y, c, σ) (false, true, false) r (by simp)
            · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, subspaceProj_apply, hy]; rfl
          · have hf : (if vp c σ = true then
                if useO c = true then O (id, false, y)
                else decide (y ∈ orthComplement (if false = true then V_other c else W_other c))
                else false) = false :=
              Bool.eq_false_iff.mpr fun h => hy (hans_iff.mp h)
            rw [hf]
            cases a₁
            · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
                subspaceProjCompl_apply, hy]; rfl
            · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, subspaceProj_apply, hy]
              exact hψ_a (y, c, σ) (false, true, false) r (by simp)
        · simp only [ha02, ↓reduceIte]
          refine hψ_a (y, c, σ) _ r fun h => ha02 ?_
          simp only [Prod.mk.injEq] at h
          exact ⟨h.1, h.2.2⟩
      have h2 : ∀ y a₀ a₁ a₂,
          (ctrlQftFull vp (ctrlXorFull q_d id false vp useO V_other W_other O ψ)).ofLp
            (q_d, false, (y, c, σ), (a₀, a₁, a₂), r) =
          if a₀ = false ∧ a₂ = false then
            (qftZ2 (2 * P.m lam) (if a₁ then subspaceProj (orthComplement Wc) φ
              else subspaceProjCompl (orthComplement Wc) φ)).ofLp y
          else 0 := by
        intro y a₀ a₁ a₂
        change (if vp c σ = true then (qftZ2 (2 * P.m lam) _).ofLp y else _) = _
        simp only [hvp, ↓reduceIte]
        by_cases ha02 : a₀ = false ∧ a₂ = false
        · rcases ha02 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          have hv : (WithLp.toLp 2 fun z =>
              (ctrlXorFull q_d id false vp useO V_other W_other O ψ).ofLp
                (q_d, false, (z, c, σ), (false, a₁, false), r)) =
              (if a₁ then subspaceProj (orthComplement Wc) φ
                else subspaceProjCompl (orthComplement Wc) φ) := by
            ext z; simpa using h1 z false a₁ false
          rw [hv]
        · simp only [ha02, ↓reduceIte]
          have hv : (WithLp.toLp 2 fun z =>
              (ctrlXorFull q_d id false vp useO V_other W_other O ψ).ofLp
                (q_d, false, (z, c, σ), (a₀, a₁, a₂), r)) = 0 := by
            ext z; simpa [ha02] using h1 z a₀ a₁ a₂
          rw [hv, map_zero]; rfl
      have h3 : ∀ y a₀ b₁ b₂,
          (permUnitary swapFullA12Equiv
            (ctrlXorFull q_d id true vp useO V_other W_other O
              (permUnitary swapFullA12Equiv
                (ctrlQftFull vp (ctrlXorFull q_d id false vp useO V_other W_other O ψ))))).ofLp
            (q_d, false, (y, c, σ), (a₀, b₁, b₂), r) =
          if a₀ = false then
            (if b₂ then subspaceProj (orthComplement Vc)
              (qftZ2 (2 * P.m lam) (if b₁ then subspaceProj (orthComplement Wc) φ
                else subspaceProjCompl (orthComplement Wc) φ))
            else subspaceProjCompl (orthComplement Vc)
              (qftZ2 (2 * P.m lam) (if b₁ then subspaceProj (orthComplement Wc) φ
                else subspaceProjCompl (orthComplement Wc) φ))).ofLp y
          else 0 := by
        intro y a₀ b₁ b₂
        rw [permUnitary_apply]
        change (ctrlXorFull q_d id true vp useO V_other W_other O _).ofLp
          (q_d, false, (y, c, σ), (a₀, b₂, b₁), r) = _
        rw [ctrlXorFull_apply_base, permUnitary_apply]
        change (ctrlQftFull vp _).ofLp (q_d, false, (y, c, σ), (a₀, b₁, xor b₂ _), r) = _
        rw [h2]
        have hans_iff : (if vp c σ = true then
            if useO c = true then O (id, true, y)
            else decide (y ∈ orthComplement (if true = true then V_other c else W_other c))
            else false) = true ↔ y ∈ orthComplement Vc := by
          simp only [hvp, ↓reduceIte]
          by_cases hu : useO c = true
          · simp only [hu, ↓reduceIte, Vc, V_comb]; exact hO1 y
          · simp [hu, Vc, V_comb]
        by_cases ha0 : a₀ = false
        · subst ha0
          by_cases hy : y ∈ orthComplement Vc
          · have ht := hans_iff.mpr hy
            rw [ht]; cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
          · have hf : (if vp c σ = true then
                if useO c = true then O (id, true, y)
                else decide (y ∈ orthComplement (if true = true then V_other c else W_other c))
                else false) = false :=
              Bool.eq_false_iff.mpr fun h => hy (hans_iff.mp h)
            rw [hf]; cases b₂ <;> simp [subspaceProj_apply, subspaceProjCompl_apply, hy]
        · simp [ha0]
      rcases b with ⟨b₀, b₁, b₂⟩
      simp only [ctrlFullVerCore, LinearIsometryEquiv.trans_apply, permUnitary_apply,
        ctrlFlipA0Equiv, Equiv.coe_fn_symm_mk]
      change (if vp c σ = true then (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y =>
        (permUnitary swapFullA12Equiv (ctrlXorFull q_d id true vp useO V_other W_other O
          (permUnitary swapFullA12Equiv (ctrlQftFull vp
            (ctrlXorFull q_d id false vp useO V_other W_other O ψ))))).ofLp
          (q_d, false, (y, c, σ), (xor b₀ (vp c σ), b₁, b₂), r))).ofLp x else _) = _
      rw [blockVerOp_eq]
      simp only [hvp, ↓reduceIte]
      cases b₀
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, LinearMap.zero_apply]
        have hv : (WithLp.toLp 2 fun y =>
            (permUnitary swapFullA12Equiv (ctrlXorFull q_d id true vp useO V_other W_other O
              (permUnitary swapFullA12Equiv (ctrlQftFull vp
                (ctrlXorFull q_d id false vp useO V_other W_other O ψ))))).ofLp
              (q_d, false, (y, c, σ), (true, b₁, b₂), r)) = 0 := by
          ext y; simpa using h3 y true b₁ b₂
        rw [hv, map_zero]
      · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte]
        have hv : (WithLp.toLp 2 fun y =>
            (permUnitary swapFullA12Equiv (ctrlXorFull q_d id true vp useO V_other W_other O
              (permUnitary swapFullA12Equiv (ctrlQftFull vp
                (ctrlXorFull q_d id false vp useO V_other W_other O ψ))))).ofLp
              (q_d, false, (y, c, σ), (false, b₁, b₂), r)) =
            (if b₂ then subspaceProj (orthComplement Vc)
              (qftZ2 (2 * P.m lam) (if b₁ then subspaceProj (orthComplement Wc) φ
                else subspaceProjCompl (orthComplement Wc) φ))
            else subspaceProjCompl (orthComplement Vc)
              (qftZ2 (2 * P.m lam) (if b₁ then subspaceProj (orthComplement Wc) φ
                else subspaceProjCompl (orthComplement Wc) φ))) := by
          ext y; simpa using h3 y false b₁ b₂
        rw [hv, verBranch_apply]
        cases b₁ <;> cases b₂ <;> simp [Vc, Wc]
    · have hvpf : vp c σ = false := Bool.eq_false_iff.mpr hvp
      rcases b with ⟨b₀, b₁, b₂⟩
      simp only [ctrlFullVerCore, LinearIsometryEquiv.trans_apply, permUnitary_apply,
        ctrlFlipA0Equiv, Equiv.coe_fn_symm_mk]
      change (if vp c σ = true then _ else
        (permUnitary swapFullA12Equiv (ctrlXorFull q_d id true vp useO V_other W_other O
          (permUnitary swapFullA12Equiv (ctrlQftFull vp
            (ctrlXorFull q_d id false vp useO V_other W_other O ψ))))).ofLp
          (q_d, false, (x, c, σ), (xor b₀ (vp c σ), b₁, b₂), r)) = _
      simp only [hvpf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, permUnitary_apply]
      change (ctrlXorFull q_d id true vp useO V_other W_other O _).ofLp
        (q_d, false, (x, c, σ), (b₀, b₂, b₁), r) = _
      rw [ctrlXorFull_apply_base]
      simp only [hvpf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, permUnitary_apply]
      change (if vp c σ = true then _ else
        (ctrlXorFull q_d id false vp useO V_other W_other O ψ).ofLp
          (q_d, false, (x, c, σ), (b₀, b₁, b₂), r)) = _
      simp only [hvpf, Bool.false_eq_true, ↓reduceIte]
      rw [ctrlXorFull_apply_base]
      simp only [hvpf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, blockVerOp_eq]
      by_cases hb : (b₀, b₁, b₂) = (false, false, false)
      · rcases Prod.mk.inj hb with ⟨rfl, hb'⟩
        rcases Prod.mk.inj hb' with ⟨rfl, rfl⟩
        simp [φ]
      · simp only [hb, ↓reduceIte, LinearMap.zero_apply]
        exact hψ_a (x, c, σ) (b₀, b₁, b₂) r hb
  · simp only [hqv, ↓reduceIte]
    have hstep1 : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (ctrlXorFull q₀ id false vp useO V_other W_other O ψ).ofLp (q', v', nb', a', r') = 0 :=
      fun q' v' nb' a' r' hn =>
        ctrlXorFull_apply_of_vanish q₀ id false vp useO V_other W_other O ψ hψ_qv q' v' nb' a' r' hn
    have hstep2 : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (ctrlQftFull vp (ctrlXorFull q₀ id false vp useO V_other W_other O ψ)).ofLp
          (q', v', nb', a', r') = 0 := by
      intro q' v' ⟨x', c', σ'⟩ a' r' hn
      change (if vp c' σ' = true then (qftZ2 (2 * P.m lam) _).ofLp x' else _) = 0
      split_ifs
      · have hz : (WithLp.toLp 2 fun y =>
            (ctrlXorFull q₀ id false vp useO V_other W_other O ψ).ofLp
              (q', v', (y, c', σ'), a', r')) = 0 := by
          ext y; exact hstep1 q' v' (y, c', σ') a' r' hn
        rw [hz, map_zero]; rfl
      · exact hstep1 q' v' (x', c', σ') a' r' hn
    have hstep3 : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (permUnitary swapFullA12Equiv
          (ctrlQftFull vp (ctrlXorFull q₀ id false vp useO V_other W_other O ψ))).ofLp
          (q', v', nb', a', r') = 0 := by
      intro q' v' nb' a' r' hn
      rw [permUnitary_apply]; exact hstep2 q' v' nb' _ r' hn
    have hstep4 : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (ctrlXorFull q₀ id true vp useO V_other W_other O
          (permUnitary swapFullA12Equiv
            (ctrlQftFull vp (ctrlXorFull q₀ id false vp useO V_other W_other O ψ)))).ofLp
          (q', v', nb', a', r') = 0 :=
      fun q' v' nb' a' r' hn =>
        ctrlXorFull_apply_of_vanish q₀ id true vp useO V_other W_other O _ hstep3 q' v' nb' a' r' hn
    have hstep5 : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (permUnitary swapFullA12Equiv (ctrlXorFull q₀ id true vp useO V_other W_other O
          (permUnitary swapFullA12Equiv
            (ctrlQftFull vp (ctrlXorFull q₀ id false vp useO V_other W_other O ψ))))).ofLp
          (q', v', nb', a', r') = 0 := by
      intro q' v' nb' a' r' hn
      rw [permUnitary_apply]; exact hstep4 q' v' nb' _ r' hn
    simp only [ctrlFullVerCore, LinearIsometryEquiv.trans_apply, permUnitary_apply,
      ctrlFlipA0Equiv, Equiv.coe_fn_symm_mk]
    change (if vp c σ = true then (qftZ2 (2 * P.m lam) (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
      (permUnitary swapFullA12Equiv (ctrlXorFull q₀ id true vp useO V_other W_other O
        (permUnitary swapFullA12Equiv (ctrlQftFull vp
          (ctrlXorFull q₀ id false vp useO V_other W_other O ψ))))).ofLp
        (q_d, v_d, (y, c, σ), (xor b.1 (vp c σ), b.2.1, b.2.2), r))).ofLp x
      else (permUnitary swapFullA12Equiv (ctrlXorFull q₀ id true vp useO V_other W_other O
        (permUnitary swapFullA12Equiv (ctrlQftFull vp
          (ctrlXorFull q₀ id false vp useO V_other W_other O ψ))))).ofLp
        (q_d, v_d, (x, c, σ), (xor b.1 (vp c σ), b.2.1, b.2.2), r)) = 0
    split_ifs
    · have hz : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
          (permUnitary swapFullA12Equiv (ctrlXorFull q₀ id true vp useO V_other W_other O
            (permUnitary swapFullA12Equiv (ctrlQftFull vp
              (ctrlXorFull q₀ id false vp useO V_other W_other O ψ))))).ofLp
            (q_d, v_d, (y, c, σ), (xor b.1 (vp c σ), b.2.1, b.2.2), r)) = 0 := by
        ext y; exact hstep5 q_d v_d (y, c, σ) (xor b.1 (vp c σ), b.2.1, b.2.2) r hqv
      rw [hz, map_zero]; rfl
    · exact hstep5 q_d v_d (x, c, σ) (xor b.1 (vp c σ), b.2.1, b.2.2) r hqv

/-! ### Multi-slot counterfeiting and two-verifier sabotage circuits on `DistQuery` -/

/-- Workspace for Full FQM multi-slot counterfeiting circuit on `DistQuery`. -/
abbrev FullMultiSimW (P : SimpleParams)
    (Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam)))
    (Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam))
    (u lam : ℕ) (W₀ : Type*) :=
  FullVerQuery P Enc Sig lam × Bool ×
    ((Fin u → FullNoteBasis P Enc Sig lam) × W₀) × (Fin u → Bool × Bool × Bool)

private def focusFullSlotWEquiv {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type*} (k : Fin u) :
    FullMultiSimW P Enc Sig u lam W₀ ≃
      (FullNoteBasis P Enc Sig lam × (Bool × Bool × Bool) ×
        (FullVerQuery P Enc Sig lam × Bool × W₀ ×
          ((j : {j : Fin u // j ≠ k}) → FullNoteBasis P Enc Sig lam) ×
          ((j : {j : Fin u // j ≠ k}) → Bool × Bool × Bool))) where
  toFun p :=
    (p.2.2.1.1 k, p.2.2.2 k,
      (p.1, p.2.1, p.2.2.1.2, (fun j => p.2.2.1.1 j.1), (fun j => p.2.2.2 j.1)))
  invFun q :=
    (q.2.2.1, q.2.2.2.1,
      ((fun i => if h : i = k then q.1 else q.2.2.2.2.2.1 ⟨i, h⟩), q.2.2.2.2.1),
      (fun i => if h : i = k then q.2.1 else q.2.2.2.2.2.2 ⟨i, h⟩))
  left_inv p := by
    rcases p with ⟨q_f, v_f, ⟨f, w⟩, ω⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) ?_))
    · funext i; by_cases h : i = k <;> simp [h]
    · funext i; by_cases h : i = k <;> simp [h]
  right_inv q := by
    rcases q with ⟨nb, b, q_f, v_f, w, frest, ωrest⟩
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (Prod.ext ?_ ?_)))))
    · funext ⟨j, hj⟩; simp [hj]
    · funext ⟨j, hj⟩; simp [hj]

private noncomputable def verFullMultiSlot {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type*} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (k : Fin u)
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) :
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullMultiSimW P Enc Sig u lam W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullMultiSimW P Enc Sig u lam W₀) :=
  let E := equivUnitary (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl Bool)
      (focusFullSlotWEquiv (P := P) (Enc := Enc) (Sig := Sig) (u := u) (lam := lam) (W₀ := W₀) k)))
  (E.trans (ctrlFullVerCore q₀ id vp useO V_other W_other O)).trans E.symm

/-- `2 * k`-query coherent multi-slot verification circuit on `FullMultiSimW`. -/
noncomputable def verFullMultiCircuit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type*} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (ids : Fin u → Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) →
      (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)) :
    ∀ k : ℕ, k ≤ u → (DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool) →
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullMultiSimW P Enc Sig u lam W₀) ≃ₗᵢ[ℂ]
      ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullMultiSimW P Enc Sig u lam W₀)
  | 0, _, _ => LinearIsometryEquiv.refl ℂ _
  | k + 1, hk, O =>
    (verFullMultiCircuit q₀ ids vp useO V_other W_other k (Nat.le_of_succ_le hk) O).trans
      (verFullMultiSlot q₀ (ids ⟨k, hk⟩) ⟨k, hk⟩ vp useO
        (V_other (ids ⟨k, hk⟩)) (W_other (ids ⟨k, hk⟩)) O)

theorem isPhaseCircuit_verFullMultiCircuit {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type*} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (ids : Fin u → Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) →
      (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (k : ℕ) (hk : k ≤ u) :
    IsPhaseCircuit (2 * k)
      (verFullMultiCircuit (W₀ := W₀) q₀ ids vp useO V_other W_other k hk) := by
  induction k with
  | zero => exact isPhaseCircuit_const _
  | succ k ih =>
    have hslot : IsPhaseCircuit 2 (verFullMultiSlot (W₀ := W₀) q₀ (ids ⟨k, hk⟩) ⟨k, hk⟩
        vp useO (V_other (ids ⟨k, hk⟩)) (W_other (ids ⟨k, hk⟩))) :=
      isPhaseCircuit_equivConj (focusFullSlotWEquiv _)
        (isPhaseCircuit_ctrlFullVerCore q₀ (ids ⟨k, hk⟩) vp useO _ _)
    have h := isPhaseCircuit_trans (ih (Nat.le_of_succ_le hk)) hslot
    rwa [show 2 * k + 2 = 2 * (k + 1) by omega] at h

private theorem genFullVerMultiOpAux_congr_ω {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam u : ℕ} {W : Type*}
    (vp : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin u → (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (ω₁ ω₂ : Fin u → Bool × Bool × Bool) (k : ℕ) (hk : k ≤ u)
    (hagree : ∀ r : Fin u, r.1 < k → ω₁ r = ω₂ r) :
    genFullVerMultiOpAux (W := W) vp Vfn Wfn ω₁ k hk =
      genFullVerMultiOpAux (W := W) vp Vfn Wfn ω₂ k hk := by
  induction k with
  | zero => rw [genFullVerMultiOpAux_zero, genFullVerMultiOpAux_zero]
  | succ k ih =>
    rw [genFullVerMultiOpAux_succ, genFullVerMultiOpAux_succ,
      ih (Nat.le_of_succ_le hk) (fun r hr => hagree r (Nat.lt_succ_of_lt hr)),
      hagree ⟨k, hk⟩ (Nat.lt_succ_self k)]

theorem verFullMultiCircuit_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {u lam : ℕ} {W₀ : Type} [Fintype W₀]
    (q₀ : DistQuery (P.N lam) (P.C lam) (2 * P.m lam))
    (ids : Fin u → Fin (P.N lam - P.C lam))
    (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (useO : (Fin (2 * P.m lam) → Enc.CT lam) → Bool)
    (V_other W_other : Fin (P.N lam - P.C lam) →
      (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (O : DistQuery (P.N lam) (P.C lam) (2 * P.m lam) → Bool)
    (V_O W_O : Fin (P.N lam - P.C lam) → SubspaceZ2 (2 * P.m lam))
    (hO0 : ∀ id x, O (id, false, x) = true ↔ x ∈ orthComplement (W_O id))
    (hO1 : ∀ id x, O (id, true, x) = true ↔ x ∈ orthComplement (V_O id))
    (Φ : FullCounterfeitState P Enc Sig u W₀ lam) :
    let init : ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
        (FullMultiSimW P Enc Sig u lam W₀) :=
      WithLp.toLp 2 fun p =>
        if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = (fun _ => (false, false, false)) then
          Φ.ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
        else 0
    let V_comb : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
        SubspaceZ2 (2 * P.m lam) := fun id c' =>
      if useO c' = true then V_O id else V_other id c'
    let W_comb : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
        SubspaceZ2 (2 * P.m lam) := fun id c' =>
      if useO c' = true then W_O id else W_other id c'
    ∀ (k : ℕ) (hk : k ≤ u) (q_d : DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) (v_d : Bool)
      (q_f : FullVerQuery P Enc Sig lam) (v_f : Bool)
      (f : Fin u → FullNoteBasis P Enc Sig lam) (w : W₀) (ω : Fin u → Bool × Bool × Bool),
      (verFullMultiCircuit q₀ ids vp useO V_other W_other k hk O init).ofLp
          (q_d, v_d, q_f, v_f, (f, w), ω) =
        if q_d = q₀ ∧ v_d = false ∧
            ∀ j : Fin u, k ≤ j.1 → ω j = (false, false, false) then
          (genFullVerMultiOpAux (fun _ => vp) (fun j => V_comb (ids j))
            (fun j => W_comb (ids j)) ω k hk (reassocFullCounterfeit Φ)).ofLp (f, q_f, v_f, w)
        else 0 := by
  intro init V_comb W_comb k hk
  induction k with
  | zero =>
    intro q_d v_d q_f v_f f w ω
    change init.ofLp (q_d, v_d, q_f, v_f, (f, w), ω) = _
    dsimp only [init]
    have hiff : (ω = fun _ => (false, false, false)) ↔
        ∀ j : Fin u, 0 ≤ j.1 → ω j = (false, false, false) :=
      ⟨fun h j _ => congrFun h j, fun h => funext fun j => h j (Nat.zero_le _)⟩
    rw [genFullVerMultiOpAux_zero]
    simp only [hiff, reassocFullCounterfeit_apply, LinearMap.id_apply]
  | succ k ih =>
    intro q_d v_d q_f v_f f w ω
    set ψk := verFullMultiCircuit q₀ ids vp useO V_other W_other k (Nat.le_of_succ_le hk) O init
    set kFin : Fin u := ⟨k, hk⟩
    set id_k : Fin (P.N lam - P.C lam) := ids kFin
    set E := equivUnitary (Equiv.prodCongr
      (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
      (Equiv.prodCongr (Equiv.refl Bool)
        (focusFullSlotWEquiv (P := P) (Enc := Enc) (Sig := Sig) (u := u) (lam := lam) (W₀ := W₀)
          kFin)))
    change ((E.trans (ctrlFullVerCore q₀ id_k vp useO (V_other id_k) (W_other id_k) O)).trans
      E.symm ψk).ofLp (q_d, v_d, q_f, v_f, (f, w), ω) = _
    simp only [LinearIsometryEquiv.trans_apply]
    dsimp only [E]
    rw [equivUnitary_symm_apply]
    change (ctrlFullVerCore q₀ id_k vp useO (V_other id_k) (W_other id_k) O (E ψk)).ofLp
      (q_d, v_d, f kFin, ω kFin, (q_f, v_f, w,
        (fun j : {j : Fin u // j ≠ kFin} => f j.1),
        (fun j : {j : Fin u // j ≠ kFin} => ω j.1))) = _
    have hψ_qv : ∀ q' v' nb' a' r', ¬ (q' = q₀ ∧ v' = false) →
        (E ψk).ofLp (q', v', nb', a', r') = 0 := by
      intro q' v' nb' a' r' hn
      dsimp only [E]; rw [equivUnitary_apply]
      change ψk.ofLp (q', v', r'.1, r'.2.1, _, _) = 0
      rw [ih]; split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hn
      · rfl
    have hψ_a : ∀ nb' a' r', a' ≠ (false, false, false) →
        (E ψk).ofLp (q₀, false, nb', a', r') = 0 := by
      intro nb' a' r' ha
      dsimp only [E]; rw [equivUnitary_apply]
      change ψk.ofLp (q₀, false, r'.1, r'.2.1, _, _) = 0
      rw [ih]; split_ifs with hc
      · exfalso; apply ha
        have hkk := hc.2.2 kFin le_rfl
        simpa using hkk
      · rfl
    rw [ctrlFullVerCore_apply q₀ id_k vp useO (V_other id_k) (W_other id_k) O
      (V_O id_k) (W_O id_k) (hO0 id_k) (hO1 id_k) (E ψk) hψ_qv hψ_a]
    by_cases hqv : q_d = q₀ ∧ v_d = false
    · rcases hqv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, true_and]
      by_cases htail : ∀ j : Fin u, k + 1 ≤ j.1 → ω j = (false, false, false)
      · split_ifs
        simp only [genFullVerMultiOpAux_succ, LinearMap.comp_apply, FQMScheme.liftSlotLin_apply]
        have hfk_eq : f ⟨k, hk⟩ = ((f kFin).1, (f kFin).2.1, (f kFin).2.2) := rfl
        conv_rhs => rw [hfk_eq, genFullVerOp_apply]
        have hslice_eq : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
            (E ψk).ofLp (q_d, false, (y, (f kFin).2.1, (f kFin).2.2), (false, false, false),
              (q_f, v_f, w, (fun j : {j : Fin u // j ≠ kFin} => f j.1),
                (fun j : {j : Fin u // j ≠ kFin} => ω j.1)))) =
            (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
              (genFullVerMultiOpAux (fun _ => vp) (fun j => V_comb (ids j))
                (fun j => W_comb (ids j)) ω k (Nat.le_of_succ_le hk)
                (reassocFullCounterfeit Φ)).ofLp
                (Function.update f kFin (y, (f kFin).2.1, (f kFin).2.2), q_f, v_f, w)) := by
          ext y
          dsimp only [E]; rw [equivUnitary_apply]
          change ψk.ofLp (q_d, false, q_f, v_f,
            ((fun i => if h : i = kFin then (y, (f kFin).2.1, (f kFin).2.2) else f i), w),
            (fun i => if h : i = kFin then (false, false, false) else ω i)) = _
          rw [ih]
          have htail' : ∀ j : Fin u, k ≤ j.1 →
              (if h : j = kFin then (false, false, false) else ω j) = (false, false, false) := by
            intro j hj
            by_cases heq : j = kFin
            · simp [heq]
            · simp only [heq, ↓reduceDIte]
              apply htail j
              have hne : j.1 ≠ k := fun h => heq (Fin.ext h)
              omega
          have hupd : (fun i => if h : i = kFin then (y, (f kFin).2.1, (f kFin).2.2) else f i) =
              Function.update f kFin (y, (f kFin).2.1, (f kFin).2.2) := by
            funext i; by_cases h : i = kFin <;> simp [Function.update, h]
          split_ifs with hcond'
          · rw [hupd]
            exact congrArg (fun L => (L (reassocFullCounterfeit Φ)).ofLp
                (Function.update f kFin (y, (f kFin).2.1, (f kFin).2.2), q_f, v_f, w))
              (genFullVerMultiOpAux_congr_ω (fun _ => vp) (fun j => V_comb (ids j))
                (fun j => W_comb (ids j))
                (fun i => if _ : i = kFin then (false, false, false) else ω i) ω k
                (Nat.le_of_succ_le hk)
                (fun r hr => by
                  have hne : r ≠ kFin := fun h => by subst h; simp only [kFin] at hr; omega
                  simp [hne]))
          · exfalso; exact hcond' ⟨rfl, rfl, htail'⟩
        rw [hslice_eq, blockVerOp_eq]
        dsimp only [V_comb, W_comb, id_k, kFin]
        split_ifs <;> rfl
      · split_ifs
        have hz : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
            (E ψk).ofLp (q_d, false, (y, (f kFin).2.1, (f kFin).2.2), (false, false, false),
              (q_f, v_f, w, (fun j : {j : Fin u // j ≠ kFin} => f j.1),
                (fun j : {j : Fin u // j ≠ kFin} => ω j.1)))) = 0 := by
          ext y
          dsimp only [E]; rw [equivUnitary_apply]
          change ψk.ofLp (q_d, false, q_f, v_f, _,
            (fun i => if h : i = kFin then (false, false, false) else ω i)) = 0
          rw [ih]; split_ifs with hc
          · exfalso; apply htail; intro j hj
            have hne : j ≠ kFin := fun h => by subst h; simp only [kFin] at hj; omega
            have hkj := hc.2.2 j (by omega)
            simpa [hne] using hkj
          · rfl
        rw [hz, map_zero]; rfl
    · split_ifs with h1
      · exact absurd ⟨h1.1, h1.2.1⟩ hqv
      · rfl

end Papers.arxiv_2110_09733
