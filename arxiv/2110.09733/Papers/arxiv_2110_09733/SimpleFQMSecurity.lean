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
public import Papers.arxiv_2110_09733.SimpleFQMLifting
public import Papers.arxiv_2110_09733.SimpleFQMSabotage
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterfeiting Security of the Simple FQM Construction (`thm:simple_security`)

Formalizes the complete unconditional security proof of the Simple FQM construction against
counterfeiting (`main.tex:398-489`):

* **1-query gated simulation (`h1_to_h2_fixed_M`)**: exact 1-query gated simulation of
  `oFull (M · liftSubspace hd A₀)` via `acOracle A₀`, combined with
  `twoCopyAcceptProb_map_liftSubspace_le` and `ac12_theorem25_prob_bound`.
* **Assumption-free `h1 → h2` reduction (`lemma_h2_h3`, `main.tex:436-478`)**: flag
  double-counting over `(A, Ṽ, W̃)` and exact fiber uniformity of `simpleSetupPMF` (requiring no
  extra rank assumption on `V_adv, W_adv`).
* **Theorem `thm:simple_security`** (`thm_simple_security`, `main.tex:398-489`): combining
  `lemma_hybrid_indist`, `lemma_h2_h3`, and `lemma_h3`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Filter Cslib.Quantum Cslib.Crypto Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Part A: Fixed-`(keys, M)` gated `h1 → h2` reduction -/

/-- Fixed-`(keys, M)` reduction from `h1` (in dimension `2 * m`) to `h2` (`acOracle A₀` in
dimension `2 * m'`): using an exact 1-query gated simulation, averaging `fullMultiAcceptProb`
over `A₀ ∈ subspacesOfDim (2 * m') m'` is at most `u^2 * (2^24 + 768^2 * T^2) * 2^{-m'}`. -/
private theorem h1_to_h2_fixed_M {N C d m' m u : ℕ} (hd : d + m' = m) (hm' : 8 ≤ m')
    {W₀ : Type*} [Fintype W₀]
    (M : GL (Fin (2 * m)) (ZMod 2))
    (U : ℕ → SimpleCounterfeitState N C m u W₀ →ₗᵢ[ℂ] SimpleCounterfeitState N C m u W₀)
    (E : EuclideanSpace ℂ (Vec (2 * m)) →ₗᵢ[ℂ] SimpleCounterfeitState N C m u W₀)
    (T : ℕ) :
    (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
      ∑ A₀ ∈ subspacesOfDim (2 * m') m',
        fullMultiAcceptProb (mapSubspace M (liftSubspace hd A₀))
          (reassocMultiState (runValue phaseStep U
            (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
            (oFull (mapSubspace M (liftSubspace hd A₀))) T)) ≤
      (u : ℝ) ^ 2 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m') := by
  classical
  let predM : Bool → Vec (2 * m) → Bool := fun s x =>
    match s with
    | false => decide (∀ i : Fin d, ((M⁻¹).val *ᵥ x) ⟨i.1, by omega⟩ = 0)
    | true => decide (∀ i : Fin d, (M.valᵀ *ᵥ x) ⟨d + i.1, by omega⟩ = 0)
  let tailM : Bool → Vec (2 * m) → Vec (2 * m') := fun s x =>
    match s with
    | false => (splitVecEquiv hd ((M⁻¹).val *ᵥ x)).2.2
    | true => (splitVecEquiv hd (M.valᵀ *ᵥ x)).2.2
  have hoFull_eq : ∀ (A₀ : SubspaceZ2 (2 * m')) (q : DistQuery N C (2 * m)),
      oFull (mapSubspace M (liftSubspace hd A₀)) q =
        (predM q.2.1 q.2.2 && acOracle A₀ (q.2.1, tailM q.2.1 q.2.2)) := by
    intro A₀ ⟨id, s, x⟩
    cases s
    · apply Bool.eq_iff_iff.mpr
      rw [oFull_false_eq_true_iff, mem_mapSubspace_iff, mem_liftSubspace_iff, Bool.and_eq_true,
        acOracle_false, subspaceOracle_eq_true]
      simp only [predM, tailM, decide_eq_true_eq, splitVecEquiv_apply]
    · apply Bool.eq_iff_iff.mpr
      rw [oFull_true_eq_true_iff, orthComplement_mapSubspace, mem_mapSubspace_iff,
        glInvTranspose_inv, mem_orthComplement_liftSubspace_iff, Bool.and_eq_true,
        acOracle_true, subspaceOracle_eq_true]
      simp only [predM, tailM, decide_eq_true_eq, splitVecEquiv_apply]
  have hpair : ∀ (i j : Fin u) (hij : i < j),
      (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
        ∑ A₀ ∈ subspacesOfDim (2 * m') m',
          twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀))
            (reassocPair hij.ne (reassocMultiState (runValue phaseStep U
              (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
              (oFull (mapSubspace M (liftSubspace hd A₀))) T))) ≤
        ((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m' := by
    intro i j hij
    let GateIdx := (Bool × Vec (2 * m')) × Bool ×
      (DistQuery N C (2 * m) × Bool × ((Fin u → Vec (2 * m)) × W₀))
    let gateEquiv : GateIdx ≃ GateIdx :=
      { toFun := fun p =>
          let q := p.2.2.1
          let v := p.2.2.2.1
          ((xor p.1.1 q.2.1, p.1.2 + tailM q.2.1 q.2.2),
            if predM q.2.1 q.2.2 = true then v else p.2.1,
            q,
            if predM q.2.1 q.2.2 = true then p.2.1 else v,
            p.2.2.2.2)
        invFun := fun p =>
          let q := p.2.2.1
          let v := p.2.2.2.1
          ((xor p.1.1 q.2.1, p.1.2 + tailM q.2.1 q.2.2),
            if predM q.2.1 q.2.2 = true then v else p.2.1,
            q,
            if predM q.2.1 q.2.2 = true then p.2.1 else v,
            p.2.2.2.2)
        left_inv := fun ⟨⟨s', z'⟩, v', q, v, w⟩ => by
          have hz : z' + tailM q.2.1 q.2.2 + tailM q.2.1 q.2.2 = z' := by
            funext k; change z' k + _ + _ = z' k
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          have hs : xor (xor s' q.2.1) q.2.1 = s' := by cases s' <;> cases q.2.1 <;> rfl
          by_cases hp : predM q.2.1 q.2.2 = true <;> simp [hp, hz, hs]
        right_inv := fun ⟨⟨s', z'⟩, v', q, v, w⟩ => by
          have hz : z' + tailM q.2.1 q.2.2 + tailM q.2.1 q.2.2 = z' := by
            funext k; change z' k + _ + _ = z' k
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          have hs : xor (xor s' q.2.1) q.2.1 = s' := by cases s' <;> cases q.2.1 <;> rfl
          by_cases hp : predM q.2.1 q.2.2 = true <;> simp [hp, hz, hs] }
    let G : EuclideanSpace ℂ GateIdx ≃ₗᵢ[ℂ] EuclideanSpace ℂ GateIdx := permUnitary gateEquiv
    let eFlip : GateIdx ≃
        ((DistQuery N C (2 * m) × Bool × ((Fin u → Vec (2 * m)) × W₀)) ×
          ((Bool × Vec (2 * m')) × Bool)) :=
      { toFun := fun p => (p.2.2, (p.1, p.2.1))
        invFun := fun q => (q.2.1, q.2.2, q.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let liftU : ℕ → EuclideanSpace ℂ GateIdx ≃ₗᵢ[ℂ] EuclideanSpace ℂ GateIdx := fun t =>
      ((equivUnitary eFlip).trans (liftLeftUnitary (linearIsometryToEquiv (U t)))).trans
        (equivUnitary eFlip).symm
    let Ustep : ℕ → EuclideanSpace ℂ GateIdx ≃ₗᵢ[ℂ] EuclideanSpace ℂ GateIdx := fun t =>
      if T = 0 then liftU 0
      else if t = 0 then (liftU 0).trans G
      else if t = T then G.trans (liftU T)
      else (G.trans (liftU t)).trans G
    let embedGate : SimpleCounterfeitState N C m u W₀ →ₗᵢ[ℂ] EuclideanSpace ℂ GateIdx :=
      { toFun := fun ψ => WithLp.toLp 2 fun p =>
          if p.1 = (false, 0) ∧ p.2.1 = false then ψ.ofLp p.2.2 else 0
        map_add' := fun ψ₁ ψ₂ => by
          ext p
          simp only [PiLp.add_apply]
          change (if p.1 = (false, 0) ∧ p.2.1 = false then ψ₁.ofLp p.2.2 + ψ₂.ofLp p.2.2 else 0) =
            (if p.1 = (false, 0) ∧ p.2.1 = false then ψ₁.ofLp p.2.2 else 0) +
            (if p.1 = (false, 0) ∧ p.2.1 = false then ψ₂.ofLp p.2.2 else 0)
          split_ifs <;> simp
        map_smul' := fun c ψ => by
          ext p
          simp only [PiLp.smul_apply, smul_eq_mul]
          change (if p.1 = (false, 0) ∧ p.2.1 = false then c * ψ.ofLp p.2.2 else 0) =
            c * (if p.1 = (false, 0) ∧ p.2.1 = false then ψ.ofLp p.2.2 else 0)
          split_ifs <;> simp
        norm_map' := fun ψ => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Fintype.sum_equiv eFlip.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_eq_single ((false, 0), false)
            (fun a _ ha => by
              have hnot : ¬ (a.1 = (false, 0) ∧ a.2 = false) := fun h => ha (Prod.ext h.1 h.2)
              change ‖if a.1 = (false, 0) ∧ a.2 = false then ψ.ofLp r else 0‖ ^ 2 = 0
              simp [hnot])
            (fun h => absurd (mem_univ _) h)]
          change ‖if (false, 0) = (false, 0) ∧ false = false then ψ.ofLp r else 0‖ ^ 2 = _
          simp }
    have hliftU_embed : ∀ t ψ, liftU t (embedGate ψ) = embedGate (U t ψ) := by
      intro t ψ
      ext ⟨qac, vac, r⟩
      simp only [liftU, LinearIsometryEquiv.trans_apply, equivUnitary_symm_apply]
      change (liftLeftUnitary (linearIsometryToEquiv (U t))
        (equivUnitary eFlip (embedGate ψ))).ofLp (r, qac, vac) = _
      rw [liftLeftUnitary_apply, linearIsometryToEquiv_apply]
      simp_rw [equivUnitary_apply]
      change (U t (WithLp.toLp 2 fun r' =>
          if qac = (false, 0) ∧ vac = false then ψ.ofLp r' else 0)).ofLp r =
        if qac = (false, 0) ∧ vac = false then (U t ψ).ofLp r else 0
      by_cases h0 : qac = (false, 0) ∧ vac = false
      · simp only [h0]; rfl
      · simp only [h0]
        have hz2 : (WithLp.toLp 2 fun r' : DistQuery N C (2 * m) × Bool ×
            ((Fin u → Vec (2 * m)) × W₀) =>
            if False then ψ.ofLp r' else 0) = 0 := by
          ext; simp
        rw [hz2, map_zero]; rfl
    have hgate_oracle : ∀ (A₀ : SubspaceZ2 (2 * m')) (ψ : SimpleCounterfeitState N C m u W₀),
        G (valueOracle phaseStep (acOracle A₀) (G (embedGate ψ))) =
          embedGate (valueOracle phaseStep (oFull (mapSubspace M (liftSubspace hd A₀))) ψ) := by
      intro A₀ ψ
      ext ⟨qac, vac, q, v, w⟩
      simp only [G, permUnitary_apply]
      have hsymm : ∀ p : GateIdx, gateEquiv.symm p = gateEquiv p := fun _ => rfl
      rw [hsymm, valueOracle_apply]
      dsimp only [gateEquiv, Equiv.coe_fn_mk]
      change (phaseStep (acOracle A₀ (xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2))
        (WithLp.toLp 2 fun vb : Bool =>
          (permUnitary gateEquiv (embedGate ψ)).ofLp
            ((xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2), vb, q,
              if predM q.2.1 q.2.2 = true then vac else v, w))).ofLp
          (if predM q.2.1 q.2.2 = true then v else vac) =
        if qac = (false, 0) ∧ vac = false then
          (valueOracle phaseStep (oFull (mapSubspace M (liftSubspace hd A₀))) ψ).ofLp (q, v, w)
        else 0
      have hmid : ∀ vb : Bool,
          (permUnitary gateEquiv (embedGate ψ)).ofLp
            ((xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2), vb, q,
              if predM q.2.1 q.2.2 = true then vac else v, w) =
          if qac = (false, 0) ∧ (if predM q.2.1 q.2.2 = true then vac else vb) = false then
            ψ.ofLp (q, if predM q.2.1 q.2.2 = true then vb else v, w)
          else 0 := by
        intro vb
        rw [permUnitary_apply, hsymm]
        have hz : qac.2 + tailM q.2.1 q.2.2 + tailM q.2.1 q.2.2 = qac.2 := by
          funext k; change qac.2 k + _ + _ = qac.2 k
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        have hs : xor (xor qac.1 q.2.1) q.2.1 = qac.1 := by cases qac.1 <;> cases q.2.1 <;> rfl
        by_cases hp : predM q.2.1 q.2.2 = true
        · simp [gateEquiv, hp, hz, hs, embedGate]
        · simp [gateEquiv, hp, hz, hs, embedGate]
      by_cases h0 : qac = (false, 0) ∧ vac = false
      · rcases h0 with ⟨hqac, hvac⟩
        subst hqac; subst hvac
        simp only [and_self, ↓reduceIte, Bool.false_xor, zero_add, valueOracle_apply,
          hoFull_eq A₀ q]
        by_cases hp : predM q.2.1 q.2.2 = true
        · simp only [hp, ↓reduceIte, Bool.true_and]
          apply congrArg (fun φ => (phaseStep (acOracle A₀ (q.2.1, tailM q.2.1 q.2.2)) φ).ofLp v)
          ext vb
          have hm := hmid vb
          simpa [hp] using hm
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have hvec : (WithLp.toLp 2 fun vb : Bool =>
              (permUnitary gateEquiv (embedGate ψ)).ofLp
                ((q.2.1, tailM q.2.1 q.2.2), vb, q, v, w)) =
              WithLp.toLp 2 fun vb : Bool => if vb = false then ψ.ofLp (q, v, w) else 0 := by
            ext vb
            have hm := hmid vb
            simpa [hp] using hm
          rw [hvec]
          cases acOracle A₀ (q.2.1, tailM q.2.1 q.2.2) <;> simp [phaseStep]
      · simp only [h0, ↓reduceIte]
        by_cases hp : predM q.2.1 q.2.2 = true
        · have hvec : (WithLp.toLp 2 fun vb : Bool =>
              (permUnitary gateEquiv (embedGate ψ)).ofLp
                ((xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2), vb, q,
                  if predM q.2.1 q.2.2 = true then vac else v, w)) = 0 := by
            ext vb
            have hm := hmid vb
            simpa [hp, h0] using hm
          rw [hvec, map_zero]; rfl
        · by_cases hqac : qac = (false, 0)
          · have hvac : vac = true := by
              cases h : vac
              · exact absurd ⟨hqac, h⟩ h0
              · rfl
            simp only [hp, hvac, ↓reduceIte, Bool.false_eq_true]
            have hvec : (WithLp.toLp 2 fun vb : Bool =>
                (permUnitary gateEquiv (embedGate ψ)).ofLp
                  ((xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2), vb, q, v, w)) =
                WithLp.toLp 2 fun vb : Bool => if vb = false then ψ.ofLp (q, v, w) else 0 := by
              ext vb
              have hm := hmid vb
              simpa [hp, hqac] using hm
            rw [hvec]
            cases acOracle A₀ (xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2) <;> simp [phaseStep]
          · have hvec : (WithLp.toLp 2 fun vb : Bool =>
                (permUnitary gateEquiv (embedGate ψ)).ofLp
                  ((xor qac.1 q.2.1, qac.2 + tailM q.2.1 q.2.2), vb, q,
                    if predM q.2.1 q.2.2 = true then vac else v, w)) = 0 := by
              ext vb
              have hm := hmid vb
              simpa [hp, hqac] using hm
            rw [hvec, map_zero]; rfl
    have hrun_T : ∀ A₀ : SubspaceZ2 (2 * m'),
        runValue phaseStep (fun t => (Ustep t).toLinearIsometry)
          (embedGate (E (subspaceState (mapSubspace M (liftSubspace hd A₀)))))
          (acOracle A₀) T =
        embedGate (runValue phaseStep U
          (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
          (oFull (mapSubspace M (liftSubspace hd A₀))) T) := by
      intro A₀
      by_cases hT0 : T = 0
      · subst hT0
        rw [runValue, runValue]
        dsimp only [Ustep, LinearIsometryEquiv.coe_toLinearIsometry]
        simp only [↓reduceIte]
        exact hliftU_embed 0 _
      · have hpre : ∀ k, k < T →
            runValue phaseStep (fun t => (Ustep t).toLinearIsometry)
              (embedGate (E (subspaceState (mapSubspace M (liftSubspace hd A₀)))))
              (acOracle A₀) k =
            G (embedGate (runValue phaseStep U
              (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
              (oFull (mapSubspace M (liftSubspace hd A₀))) k)) := by
          intro k hk
          induction k with
          | zero =>
            rw [runValue, runValue]
            dsimp only [Ustep, LinearIsometryEquiv.coe_toLinearIsometry]
            simp only [hT0, ↓reduceIte, LinearIsometryEquiv.trans_apply]
            rw [hliftU_embed 0]
          | succ k ih =>
            have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
            have hkT : k + 1 ≠ T := ne_of_lt hk
            rw [runValue, runValue, ih (Nat.lt_of_succ_lt hk)]
            dsimp only [Ustep, LinearIsometryEquiv.coe_toLinearIsometry]
            simp only [hT0, hk0, hkT, ↓reduceIte, LinearIsometryEquiv.trans_apply]
            rw [hgate_oracle, hliftU_embed (k + 1)]
        obtain ⟨k, hkT⟩ := Nat.exists_eq_succ_of_ne_zero hT0
        have hklt : k < T := by omega
        have hkT' : T = k + 1 := hkT
        have hstepT : Ustep T = G.trans (liftU T) := by
          dsimp only [Ustep]
          simp only [hT0, ↓reduceIte]
        rw [hkT', runValue, runValue, ← hkT', hpre k hklt]
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, hstepT,
          LinearIsometryEquiv.trans_apply]
        rw [hgate_oracle, hliftU_embed T]
    let eOut : (Vec (2 * m) × Vec (2 * m) ×
        (({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * m)) ×
          (DistQuery N C (2 * m) × Bool × W₀))) ≃
        (Vec (2 * m') × Vec (2 * m') × (Vec d × Vec d) × (Vec d × Vec d) ×
          (({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * m)) ×
            (DistQuery N C (2 * m) × Bool × W₀))) :=
      { toFun := fun p =>
          ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).2.2,
           (splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).2.2,
           ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).1,
            (splitVecEquiv hd ((M⁻¹).val *ᵥ p.1)).2.1),
           ((splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).1,
            (splitVecEquiv hd ((M⁻¹).val *ᵥ p.2.1)).2.1),
           p.2.2)
        invFun := fun q =>
          (M.val *ᵥ (splitVecEquiv hd).symm (q.2.2.1.1, q.2.2.1.2, q.1),
           M.val *ᵥ (splitVecEquiv hd).symm (q.2.2.2.1.1, q.2.2.2.1.2, q.2.1),
           q.2.2.2.2)
        left_inv := fun ⟨x, y, w⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · simp [mulVec_mulVec]
          · simp [mulVec_mulVec]
        right_inv := fun ⟨z₁, z₂, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, w⟩ => by
          simp [mulVec_mulVec] }
    let eGateToCloner : (DistQuery N C (2 * m) × Bool × ((Fin u → Vec (2 * m)) × W₀)) ≃
        (Vec (2 * m') × Vec (2 * m') × (Vec d × Vec d) × (Vec d × Vec d) ×
          (({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * m)) ×
            (DistQuery N C (2 * m) × Bool × W₀))) :=
      let e1 : (DistQuery N C (2 * m) × Bool × ((Fin u → Vec (2 * m)) × W₀)) ≃
          ((Fin u → Vec (2 * m)) × (DistQuery N C (2 * m) × Bool × W₀)) :=
        { toFun := fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)
          invFun := fun q => (q.2.1, q.2.2.1, q.1, q.2.2.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      (e1.trans (reassocPairEquiv hij.ne)).trans eOut
    let Wcloner := (Vec d × Vec d) × (Vec d × Vec d) ×
      (({k : Fin u // k ≠ i ∧ k ≠ j} → Vec (2 * m)) ×
        (DistQuery N C (2 * m) × Bool × W₀))
    let ΦC : EuclideanSpace ℂ GateIdx ≃ₗᵢ[ℂ] OrigClonerState m' Wcloner :=
      equivUnitary (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl Bool) eGateToCloner))
    let Ucloner : ℕ → OrigClonerState m' Wcloner →ₗᵢ[ℂ] OrigClonerState m' Wcloner := fun t =>
      (ΦC.toLinearIsometry.comp (Ustep t).toLinearIsometry).comp ΦC.symm.toLinearIsometry
    let Ecloner : EuclideanSpace ℂ (Vec (2 * m')) →ₗᵢ[ℂ] OrigClonerState m' Wcloner :=
      ΦC.toLinearIsometry.comp
        (embedGate.comp (E.comp ((matrixUnitary M).toLinearIsometry.comp (embedLiftState hd))))
    have hcloner_run : ∀ A₀ k,
        runValue phaseStep Ucloner (Ecloner (subspaceState A₀)) (acOracle A₀) k =
          ΦC (runValue phaseStep (fun t => (Ustep t).toLinearIsometry)
            (embedGate (E (subspaceState (mapSubspace M (liftSubspace hd A₀)))))
            (acOracle A₀) k) := by
      intro A₀ k
      induction k with
      | zero =>
        rw [runValue, runValue]
        change ΦC (Ustep 0 (ΦC.symm (ΦC (embedGate
          (E (matrixUnitary M (embedLiftState hd (subspaceState A₀)))))))) = _
        rw [ΦC.symm_apply_apply, embedLiftState_subspaceState, matrixUnitary_subspaceState]
        rfl
      | succ k ih =>
        simp only [runValue, ih]
        change ΦC (Ustep (k + 1) (ΦC.symm (valueOracle phaseStep (acOracle A₀)
          (ΦC (runValue phaseStep (fun t => (Ustep t).toLinearIsometry)
            (embedGate (E (subspaceState (mapSubspace M (liftSubspace hd A₀)))))
            (acOracle A₀) k))))) =
          ΦC (Ustep (k + 1) (valueOracle phaseStep (acOracle A₀)
            (runValue phaseStep (fun t => (Ustep t).toLinearIsometry)
              (embedGate (E (subspaceState (mapSubspace M (liftSubspace hd A₀)))))
              (acOracle A₀) k)))
        apply congrArg ΦC
        apply congrArg (Ustep (k + 1))
        ext ⟨qac, vac, r⟩
        dsimp only [ΦC]
        rw [equivUnitary_symm_apply, valueOracle_apply, valueOracle_apply]
        apply congrArg (fun φ => (phaseStep (acOracle A₀ qac) φ).ofLp vac)
        ext vb
        rw [equivUnitary_apply]
        dsimp only [Equiv.prodCongr, Equiv.refl, Equiv.symm, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, Prod.map_apply, id_eq]
        exact congrArg _ (Prod.ext rfl (Prod.ext rfl (eGateToCloner.left_inv r)))
    have hprob_le : ∀ A₀ : SubspaceZ2 (2 * m'),
        twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀))
          (reassocPair hij.ne (reassocMultiState (runValue phaseStep U
            (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
            (oFull (mapSubspace M (liftSubspace hd A₀))) T))) ≤
        twoCopyAcceptProb A₀
          (reassocClonerState
            (runValue phaseStep Ucloner (Ecloner (subspaceState A₀)) (acOracle A₀) T)) := by
      intro A₀
      refine (twoCopyAcceptProb_map_liftSubspace_le hd M A₀ _).trans (le_of_eq ?_)
      rw [hcloner_run A₀ T, hrun_T A₀, twoCopyAcceptProb_eq_sum_w, twoCopyAcceptProb_eq_sum_w]
      symm
      rw [Fintype.sum_prod_type]
      rw [sum_eq_single ((false, 0) : Bool × Vec (2 * m'))
        (fun qac _ hqac => by
          rw [Fintype.sum_prod_type]
          refine sum_eq_zero fun vac _ => sum_eq_zero fun wc _ => ?_
          have h0 : ∀ x' y', (reassocClonerState (ΦC (embedGate
              (runValue phaseStep U (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
                (oFull (mapSubspace M (liftSubspace hd A₀))) T)))).ofLp
              (x', y', qac, vac, wc) = 0 := fun x' y' => by
            dsimp only [ΦC]
            rw [reassocClonerState_apply, equivUnitary_apply]
            change (if qac = (false, 0) ∧ vac = false then _ else 0) = 0
            simp [hqac]
          simp [h0])
        (fun h => absurd (mem_univ _) h)]
      rw [Fintype.sum_prod_type]
      rw [sum_eq_single false
        (fun vac _ hvac => by
          refine sum_eq_zero fun wc _ => ?_
          have h0 : ∀ x' y', (reassocClonerState (ΦC (embedGate
              (runValue phaseStep U (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
                (oFull (mapSubspace M (liftSubspace hd A₀))) T)))).ofLp
              (x', y', (false, 0), vac, wc) = 0 := fun x' y' => by
            dsimp only [ΦC]
            rw [reassocClonerState_apply, equivUnitary_apply]
            change (if ((false, 0) : Bool × Vec (2 * m')) = (false, 0) ∧ vac = false then _
              else 0) = 0
            simp [hvac]
          simp [h0])
        (fun h => absurd (mem_univ _) h)]
      refine sum_congr rfl fun wc _ => ?_
      congr 2
      refine sum_congr rfl fun z₁ _ => sum_congr rfl fun z₂ _ => ?_
      congr 1
      dsimp only [ΦC]
      rw [reassocClonerState_apply, equivUnitary_apply, equivUnitary_apply, reassocPair_apply]
      change (if ((false, 0) : Bool × Vec (2 * m')) = (false, 0) ∧ false = false then _ else 0) = _
      simp only [and_self, ↓reduceIte]
      rw [reassocMultiState_apply]
      rfl
    calc (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
          ∑ A₀ ∈ subspacesOfDim (2 * m') m',
            twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀))
              (reassocPair hij.ne (reassocMultiState (runValue phaseStep U
                (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
                (oFull (mapSubspace M (liftSubspace hd A₀))) T)))
        ≤ (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
          ∑ A₀ ∈ subspacesOfDim (2 * m') m',
            twoCopyAcceptProb A₀
              (reassocClonerState
                (runValue phaseStep Ucloner (Ecloner (subspaceState A₀)) (acOracle A₀) T)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun A₀ _ => hprob_le A₀) (by positivity)
      _ ≤ ((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m' :=
          ac12_theorem25_prob_bound hm' Ucloner Ecloner T
  calc (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
        ∑ A₀ ∈ subspacesOfDim (2 * m') m',
          fullMultiAcceptProb (mapSubspace M (liftSubspace hd A₀))
            (reassocMultiState (runValue phaseStep U
              (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
              (oFull (mapSubspace M (liftSubspace hd A₀))) T))
      ≤ (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
        ∑ A₀ ∈ subspacesOfDim (2 * m') m',
          ∑ i : Fin u, ∑ j : Fin u,
            if h : i < j then
              twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀))
                (reassocPair h.ne (reassocMultiState (runValue phaseStep U
                  (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
                  (oFull (mapSubspace M (liftSubspace hd A₀))) T)))
            else 0 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun A₀ _ =>
          fullMultiAcceptProb_le_sum_pairs _ _) (by positivity)
    _ = ∑ i : Fin u, ∑ j : Fin u,
          if h : i < j then
            (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
              ∑ A₀ ∈ subspacesOfDim (2 * m') m',
                twoCopyAcceptProb (mapSubspace M (liftSubspace hd A₀))
                  (reassocPair h.ne (reassocMultiState (runValue phaseStep U
                    (E (subspaceState (mapSubspace M (liftSubspace hd A₀))))
                    (oFull (mapSubspace M (liftSubspace hd A₀))) T)))
          else 0 := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, sum_const_zero, mul_zero]
    _ ≤ ∑ _i : Fin u, ∑ _j : Fin u,
          (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m') := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        split_ifs with h
        · exact hpair i j h
        · positivity
    _ = (u : ℝ) ^ 2 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (T : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m') := by
        simp [sq, mul_assoc]

/-! ### Part B: Flag double-counting, `lemma_h2_h3`, and Theorem `thm:simple_security` -/

/-- Number of `d`-dimensional subspaces between `L` and `C` depends only on `(dim L, dim C)`
and is strictly positive whenever `dim L ≤ d ≤ dim C`. -/
private theorem card_between_eq_const_and_pos {n d a b : ℕ} (ha : a ≤ d) (hd : d ≤ b) (hb : b ≤ n)
    {L C : SubspaceZ2 n} (hL : Module.finrank (ZMod 2) L = a)
    (hC : Module.finrank (ZMod 2) C = b) (hLC : L ≤ C)
    [DecidablePred (fun X => L ≤ X ∧ X ≤ C)]
    [DecidablePred (fun X => stdCoordSubspace n a ≤ X ∧ X ≤ stdCoordSubspace n b)] :
    #(subspacesOfDim n d |>.filter fun X => L ≤ X ∧ X ≤ C) =
      #(subspacesOfDim n d |>.filter fun X =>
        stdCoordSubspace n a ≤ X ∧ X ≤ stdCoordSubspace n b) ∧
    0 < #(subspacesOfDim n d |>.filter fun X =>
      stdCoordSubspace n a ≤ X ∧ X ≤ stdCoordSubspace n b) := by
  classical
  obtain ⟨M, hML, hMC⟩ := exists_gl_mapSubspace_flag (le_trans ha hd) hb hL hC hLC
  constructor
  · refine Finset.card_bij (fun X _ => mapSubspace M⁻¹ X) ?_ ?_ ?_
    · intro X hX
      rw [mem_filter, mem_subspacesOfDim] at hX ⊢
      refine ⟨by rw [finrank_mapSubspace]; exact hX.1, ?_, ?_⟩
      · intro x hx
        have hMx : M.val *ᵥ x ∈ L := by
          rw [← hML, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]; exact hx
        have hMX := hX.2.1 hMx
        rw [mem_mapSubspace_iff]; simpa [mulVec_mulVec, inv_inv] using hMX
      · intro x hx
        rw [mem_mapSubspace_iff, inv_inv] at hx
        have hMCx := hX.2.2 hx
        rw [← hMC, mem_mapSubspace_iff] at hMCx
        simpa [mulVec_mulVec, Units.inv_mul] using hMCx
    · intro X₁ _ X₂ _ h
      have h' := congrArg (mapSubspace M) h
      rw [← mapSubspace_mul, ← mapSubspace_mul, mul_inv_cancel, mapSubspace_one,
        mapSubspace_one] at h'
      exact h'
    · intro Y hY
      rw [mem_filter, mem_subspacesOfDim] at hY
      refine ⟨mapSubspace M Y, ?_, ?_⟩
      · rw [mem_filter, mem_subspacesOfDim]
        refine ⟨by rw [finrank_mapSubspace]; exact hY.1, ?_, ?_⟩
        · rw [← hML]
          intro x hx
          rw [mem_mapSubspace_iff] at hx ⊢
          exact hY.2.1 hx
        · rw [← hMC]
          intro x hx
          rw [mem_mapSubspace_iff] at hx ⊢
          exact hY.2.2 hx
      · rw [← mapSubspace_mul, inv_mul_cancel, mapSubspace_one]
  · refine Finset.card_pos.mpr ⟨stdCoordSubspace n d, ?_⟩
    rw [mem_filter, mem_subspacesOfDim]
    refine ⟨finrank_stdCoordSubspace (le_trans hd hb), ?_, ?_⟩
    · intro x hx
      rw [mem_stdCoordSubspace_iff] at hx ⊢
      intro i hi; exact hx i (by omega)
    · intro x hx
      rw [mem_stdCoordSubspace_iff] at hx ⊢
      intro i hi; exact hx i (by omega)

/-- Flag double-counting lemma: if `f : SubspaceZ2 (2 * m) → ℝ` has average `≤ B` over every
`M`-image of `{liftSubspace hd A₀ | A₀ ∈ Sub_{m'}}`, then for ANY `V, W` with
`dim V ≤ d`, `dim W ≤ d`, and `S(V, W) := {A ∈ Sub_m | V ≤ A ∧ A ≤ W⊥}`, the sum of `f` over
`S(V, W)` is at most `#S(V, W) * B`. -/
private theorem avg_between_le_of_lift_avg_le {d m' m : ℕ} (hd : d + m' = m)
    (V W : SubspaceZ2 (2 * m)) (hV_dim : Module.finrank (ZMod 2) V ≤ d)
    (hW_dim : Module.finrank (ZMod 2) W ≤ d)
    [DecidablePred (fun A => V ≤ A ∧ A ≤ orthComplement W)]
    (f : SubspaceZ2 (2 * m) → ℝ) (B : ℝ)
    (hB : ∀ M : GL (Fin (2 * m)) (ZMod 2),
      (#(subspacesOfDim (2 * m') m') : ℝ)⁻¹ *
        ∑ A₀ ∈ subspacesOfDim (2 * m') m', f (mapSubspace M (liftSubspace hd A₀)) ≤ B) :
    let S : Finset (SubspaceZ2 (2 * m)) :=
      (subspacesOfDim (2 * m) m).filter fun A => V ≤ A ∧ A ≤ orthComplement W
    ∑ A ∈ S, f A ≤ (#S : ℝ) * B := by
  classical
  intro S
  by_cases hS : S.Nonempty
  · set a := Module.finrank (ZMod 2) V
    set b := Module.finrank (ZMod 2) W
    set KV : ℕ := #(subspacesOfDim (2 * m) d |>.filter fun X =>
      stdCoordSubspace (2 * m) a ≤ X ∧ X ≤ stdCoordSubspace (2 * m) m)
    set KW : ℕ := #(subspacesOfDim (2 * m) d |>.filter fun X =>
      stdCoordSubspace (2 * m) b ≤ X ∧ X ≤ stdCoordSubspace (2 * m) m)
    have hdm : d ≤ m := by omega
    have hm2 : m ≤ 2 * m := by omega
    have ha2 : a ≤ 2 * m := by omega
    have hb2 : b ≤ 2 * m := by omega
    have hKV_pos : 0 < KV :=
      (card_between_eq_const_and_pos (n := 2 * m) (d := d) (a := a) (b := m)
        hV_dim hdm hm2 (finrank_stdCoordSubspace ha2) (finrank_stdCoordSubspace hm2)
        (fun x hx => by
          rw [mem_stdCoordSubspace_iff] at hx ⊢; intro i hi; exact hx i (by omega))).2
    have hKW_pos : 0 < KW :=
      (card_between_eq_const_and_pos (n := 2 * m) (d := d) (a := b) (b := m)
        hW_dim hdm hm2 (finrank_stdCoordSubspace hb2) (finrank_stdCoordSubspace hm2)
        (fun x hx => by
          rw [mem_stdCoordSubspace_iff] at hx ⊢; intro i hi; exact hx i (by omega))).2
    let P : Finset (SubspaceZ2 (2 * m) × SubspaceZ2 (2 * m)) :=
      (subspacesOfDim (2 * m) d ×ˢ subspacesOfDim (2 * m) d).filter fun pq =>
        V ≤ pq.1 ∧ W ≤ pq.2 ∧ pq.1 ≤ orthComplement pq.2
    have hfiberA : ∀ A ∈ S,
        #(P.filter fun pq => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) = KV * KW := by
      intro A hA
      simp only [S, mem_filter, mem_subspacesOfDim] at hA
      have hA_dim : Module.finrank (ZMod 2) A = m := hA.1
      have hAp_dim : Module.finrank (ZMod 2) (orthComplement A) = m := by
        have := finrank_orthComplement A; omega
      have hW_le_Ap : W ≤ orthComplement A := by
        calc W = orthComplement (orthComplement W) := (orthComplement_orthComplement W).symm
          _ ≤ orthComplement A := orthComplement_antitone hA.2.2
      have hfilt_eq : P.filter (fun pq => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) =
          ((subspacesOfDim (2 * m) d).filter fun X => V ≤ X ∧ X ≤ A) ×ˢ
          ((subspacesOfDim (2 * m) d).filter fun Y => W ≤ Y ∧ Y ≤ orthComplement A) := by
        ext ⟨X, Y⟩
        simp only [P, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨hX, hY⟩, hVX, hWY, _⟩, hXA, hAY⟩
          have hYAp : Y ≤ orthComplement A := by
            calc Y = orthComplement (orthComplement Y) := (orthComplement_orthComplement Y).symm
              _ ≤ orthComplement A := orthComplement_antitone hAY
          exact ⟨⟨hX, hVX, hXA⟩, ⟨hY, hWY, hYAp⟩⟩
        · rintro ⟨⟨hX, hVX, hXA⟩, ⟨hY, hWY, hYAp⟩⟩
          have hAY : A ≤ orthComplement Y := by
            calc A = orthComplement (orthComplement A) := (orthComplement_orthComplement A).symm
              _ ≤ orthComplement Y := orthComplement_antitone hYAp
          exact ⟨⟨⟨hX, hY⟩, hVX, hWY, le_trans hXA hAY⟩, hXA, hAY⟩
      rw [hfilt_eq, card_product]
      rw [(card_between_eq_const_and_pos hV_dim hdm hm2 rfl hA_dim hA.2.1).1,
        (card_between_eq_const_and_pos hW_dim hdm hm2 rfl hAp_dim hW_le_Ap).1]
    have hfiberP : ∀ pq ∈ P,
        ∃ M : GL (Fin (2 * m)) (ZMod 2),
          (S.filter fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) =
            (subspacesOfDim (2 * m') m').image (fun A₀ => mapSubspace M (liftSubspace hd A₀)) := by
      intro ⟨V', W'⟩ hpq
      simp only [P, mem_filter, mem_product, mem_subspacesOfDim] at hpq
      rcases hpq with ⟨⟨hV'd, hW'd⟩, hVV', hWW', hV'W'⟩
      have hW'p_dim : Module.finrank (ZMod 2) (orthComplement W') = 2 * m - d := by
        have := finrank_orthComplement W'; omega
      have hRefWp_dim : Module.finrank (ZMod 2) (orthComplement (liftRefW hd)) = 2 * m - d := by
        have := finrank_orthComplement (liftRefW hd)
        rw [finrank_liftRefW hd] at this; omega
      have hRef_le : liftRefV hd ≤ orthComplement (liftRefW hd) := by
        intro x hx
        rw [mem_liftRefV_iff] at hx
        rw [orthComplement_liftRefW, mem_liftSubspace_iff]
        exact ⟨hx.1, trivial⟩
      obtain ⟨M₁, hM₁V, hM₁W⟩ := exists_gl_mapSubspace_flag (by omega) (by omega)
        (finrank_liftRefV hd) hRefWp_dim hRef_le
      obtain ⟨M₂, hM₂V, hM₂W⟩ := exists_gl_mapSubspace_flag (by omega) (by omega)
        hV'd hW'p_dim hV'W'
      let M : GL (Fin (2 * m)) (ZMod 2) := M₂ * M₁⁻¹
      have hMV : mapSubspace M (liftRefV hd) = V' := by
        rw [← hM₁V, ← mapSubspace_mul, mul_assoc, inv_mul_cancel, mul_one, hM₂V]
      have hMW : mapSubspace M (orthComplement (liftRefW hd)) = orthComplement W' := by
        rw [← hM₁W, ← mapSubspace_mul, mul_assoc, inv_mul_cancel, mul_one, hM₂W]
      refine ⟨M, ?_⟩
      ext A
      simp only [S, mem_filter, mem_image, mem_subspacesOfDim]
      constructor
      · rintro ⟨⟨hAm, _, _⟩, hV'A, hAW'⟩
        have hB_dim : mapSubspace M⁻¹ A ∈ subspacesOfDim (2 * m) m := by
          rw [mem_subspacesOfDim, finrank_mapSubspace]; exact hAm
        have hB_V : liftRefV hd ≤ mapSubspace M⁻¹ A := by
          intro x hx
          have hMx : M.val *ᵥ x ∈ V' := by
            rw [← hMV, mem_mapSubspace_iff, mulVec_mulVec, Units.inv_mul, one_mulVec]; exact hx
          rw [mem_mapSubspace_iff, inv_inv]; exact hV'A hMx
        have hB_W : mapSubspace M⁻¹ A ≤ orthComplement (liftRefW hd) := by
          intro x hx
          rw [mem_mapSubspace_iff, inv_inv] at hx
          have hMx := hAW' hx
          rw [← hMW, mem_mapSubspace_iff] at hMx
          simpa [mulVec_mulVec] using hMx
        obtain ⟨A₀, hA₀, hlift⟩ := exists_liftSubspace_of_between hd hB_dim hB_V hB_W
        refine ⟨A₀, mem_subspacesOfDim.mp hA₀, ?_⟩
        rw [hlift, ← mapSubspace_mul, mul_inv_cancel, mapSubspace_one]
      · rintro ⟨A₀, hA₀, rfl⟩
        have hlift_dim : Module.finrank (ZMod 2) (mapSubspace M (liftSubspace hd A₀)) = m := by
          rw [finrank_mapSubspace, finrank_liftSubspace, hA₀, hd]
        have hV'A : V' ≤ mapSubspace M (liftSubspace hd A₀) := by
          rw [← hMV]
          intro x hx; rw [mem_mapSubspace_iff] at hx ⊢
          rw [mem_liftRefV_iff] at hx
          rw [mem_liftSubspace_iff]
          exact ⟨hx.1, by rw [hx.2]; exact A₀.zero_mem⟩
        have hAW' : mapSubspace M (liftSubspace hd A₀) ≤ orthComplement W' := by
          rw [← hMW]
          intro x hx; rw [mem_mapSubspace_iff] at hx ⊢
          rw [orthComplement_liftRefW, mem_liftSubspace_iff]
          exact ⟨(mem_liftSubspace_iff hd A₀ _).mp hx |>.1, trivial⟩
        exact ⟨⟨hlift_dim, le_trans hVV' hV'A,
          le_trans hAW' (orthComplement_antitone hWW')⟩, hV'A, hAW'⟩
    have hK_pos : (0 : ℝ) < (KV * KW : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hKV_pos hKW_pos)
    have hcount_one : ((KV * KW : ℕ) : ℝ) * (#S : ℝ) =
        ∑ pq ∈ P, (#(S.filter fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) : ℝ) := by
      have hnat : (KV * KW) * #S =
          ∑ pq ∈ P, #(S.filter fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) := by
        calc (KV * KW) * #S
            = ∑ A ∈ S, #(P.filter fun pq => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) := by
              rw [sum_congr rfl (fun A hA => hfiberA A hA), sum_const, smul_eq_mul, mul_comm]
          _ = ∑ A ∈ S, ∑ pq ∈ P, if pq.1 ≤ A ∧ A ≤ orthComplement pq.2 then 1 else 0 := by
              refine sum_congr rfl fun A _ => ?_
              rw [Finset.card_filter]
          _ = ∑ pq ∈ P, ∑ A ∈ S, if pq.1 ≤ A ∧ A ≤ orthComplement pq.2 then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ pq ∈ P, #(S.filter fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) := by
              refine sum_congr rfl fun pq _ => ?_
              rw [Finset.card_filter]
      exact_mod_cast hnat
    have hcount_f : ((KV * KW : ℕ) : ℝ) * ∑ A ∈ S, f A =
        ∑ pq ∈ P, ∑ A ∈ S.filter (fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2), f A := by
      calc ((KV * KW : ℕ) : ℝ) * ∑ A ∈ S, f A
          = ∑ A ∈ S, (#(P.filter fun pq => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) : ℝ) * f A := by
            rw [mul_sum]
            refine sum_congr rfl fun A hA => by rw [hfiberA A hA]
        _ = ∑ A ∈ S, ∑ pq ∈ P, if pq.1 ≤ A ∧ A ≤ orthComplement pq.2 then f A else 0 := by
            refine sum_congr rfl fun A _ => by
              rw [Finset.card_filter, Nat.cast_sum, sum_mul]
              refine sum_congr rfl fun pq _ => by split_ifs <;> simp
        _ = ∑ pq ∈ P, ∑ A ∈ S, if pq.1 ≤ A ∧ A ≤ orthComplement pq.2 then f A else 0 :=
            Finset.sum_comm
        _ = ∑ pq ∈ P, ∑ A ∈ S.filter (fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2), f A := by
            refine sum_congr rfl fun pq _ => ?_
            conv_rhs => rw [sum_filter]
    have hsum_le : ∑ pq ∈ P, ∑ A ∈ S.filter (fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2), f A ≤
        ∑ pq ∈ P, (#(S.filter fun A => pq.1 ≤ A ∧ A ≤ orthComplement pq.2) : ℝ) * B := by
      refine sum_le_sum fun pq hpq => ?_
      obtain ⟨M, hfib⟩ := hfiberP pq hpq
      have hinj : Function.Injective (fun A₀ : SubspaceZ2 (2 * m') =>
          mapSubspace M (liftSubspace hd A₀)) := by
        intro A₁ A₂ h
        apply liftSubspace_inj hd
        have h' := congrArg (mapSubspace M⁻¹) h
        rw [← mapSubspace_mul, ← mapSubspace_mul, inv_mul_cancel, mapSubspace_one,
          mapSubspace_one] at h'
        exact h'
      rw [hfib, sum_image (fun x _ y _ h => hinj h), card_image_of_injective _ hinj]
      have hsub_pos : (0 : ℝ) < (#(subspacesOfDim (2 * m') m') : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨coordSubspace (2 * m') m',
          mem_subspacesOfDim.mpr (finrank_coordSubspace (by omega))⟩)
      have hbm := hB M
      have hmul := mul_le_mul_of_nonneg_left hbm hsub_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at hmul
    have htot : ((KV * KW : ℕ) : ℝ) * ∑ A ∈ S, f A ≤ ((KV * KW : ℕ) : ℝ) * ((#S : ℝ) * B) := by
      rw [hcount_f, ← mul_assoc, hcount_one, sum_mul]
      exact hsum_le
    exact le_of_mul_le_mul_left htot hK_pos
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-- `simpleSetupPMF N (2 * m) t hn` is uniform on the finite type `SimpleMSK N (2 * m) t`. -/
private theorem simpleSetupPMF_apply_const (N m t : ℕ) (hm : 0 < m)
    (msk₁ msk₂ : SimpleMSK N (2 * m) t) :
    simpleSetupPMF N (2 * m) t (by omega) msk₁ = simpleSetupPMF N (2 * m) t (by omega) msk₂ := by
  classical
  have hval : ∀ msk : SimpleMSK N (2 * m) t,
      simpleSetupPMF N (2 * m) t (by omega) msk =
        ((#(subspacesOfDim (2 * m) m) : ℝ≥0∞)⁻¹) *
        ((Fintype.card (Fin N → Fin t → Fin m) : ℝ≥0∞)⁻¹) *
        ((Fintype.card (Fin N → Fin t → Fin m) : ℝ≥0∞)⁻¹) *
        (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ^ m) * (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ^ m) := by
    intro msk
    have houter := simpleSetupPMF_toOuterMeasure N (2 * m) t (by omega) {msk}
    rw [PMF.toOuterMeasure_apply_singleton] at houter
    rw [houter]
    rw [tsum_eq_single msk.A]
    · have hA_dim : Module.finrank (ZMod 2) msk.A = (2 * m) / 2 := msk.hA
      have hAp_dim : Module.finrank (ZMod 2) (orthComplement msk.A) = m := by
        have := finrank_orthComplement msk.A; have := msk.hA; omega
      have hdiv : (2 * m) / 2 = m := by omega
      have hA_val : uniformSubspacePMF (2 * m) ((2 * m) / 2) (Nat.div_le_self (2 * m) 2) msk.A =
          (#(subspacesOfDim (2 * m) m) : ℝ≥0∞)⁻¹ := by
        have hmem : msk.A ∈ subspacesOfDim (2 * m) ((2 * m) / 2) :=
          mem_subspacesOfDim.mpr msk.hA
        rw [uniformSubspacePMF_apply]
        split_ifs
        simp [hdiv]
      rw [hA_val]
      simp only [hA_dim, ↓reduceDIte]
      have : Nonempty (Fin ((2 * m) / 2)) := ⟨⟨0, by omega⟩⟩
      rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.I]
      · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.J]
        · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.v]
          · rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single msk.w]
            · rw [PMF.toOuterMeasure_apply_singleton]
              split_ifs with hv1 hw1
              · rw [PMF.pure_apply_self, mul_one]
                have hv_val : uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2) msk.v =
                    ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ^ m := by
                  rw [uniformVecTupleInSubspacePMF_apply]
                  have hpt : ∀ i : Fin ((2 * m) / 2),
                      uniformInSubspacePMF msk.A (msk.v i) = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := fun i => by
                    rw [uniformInSubspacePMF_apply]
                    simp only [msk.hv i, ↓reduceIte, msk.hA, hdiv]
                  simp_rw [hpt, prod_const, card_univ, Fintype.card_fin, hdiv]
                have hw_val :
                    uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2) msk.w =
                    ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ^ m := by
                  rw [uniformVecTupleInSubspacePMF_apply]
                  have hpt : ∀ j : Fin ((2 * m) / 2),
                      uniformInSubspacePMF (orthComplement msk.A) (msk.w j) =
                        ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := fun j => by
                    rw [uniformInSubspacePMF_apply]
                    simp only [msk.hw j, ↓reduceIte, hAp_dim]
                  simp_rw [hpt, prod_const, card_univ, Fintype.card_fin, hdiv]
                have hI_val : uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2)) msk.I =
                    (Fintype.card (Fin N → Fin t → Fin m) : ℝ≥0∞)⁻¹ := by
                  rw [uniformOfFintype_apply]
                  simp [hdiv]
                have hJ_val : uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2)) msk.J =
                    (Fintype.card (Fin N → Fin t → Fin m) : ℝ≥0∞)⁻¹ := by
                  rw [uniformOfFintype_apply]
                  simp [hdiv]
                rw [hv_val, hw_val, hI_val, hJ_val]
                ring
              · exact absurd msk.hw hw1
              · exact absurd msk.hv hv1
            · intro w hw_ne
              by_cases hwin : ∀ j, w j ∈ orthComplement msk.A
              · rw [PMF.toOuterMeasure_apply_singleton]
                split_ifs with hv1
                · rw [PMF.pure_apply]
                  split_ifs with h
                  · exact absurd (congrArg SimpleMSK.w h).symm hw_ne
                  · rw [mul_zero]
                · exact absurd msk.hv hv1
              · have hz :
                    uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2) w = 0 := by
                  rw [uniformVecTupleInSubspacePMF_apply]
                  push Not at hwin
                  rcases hwin with ⟨j, hj⟩
                  exact Finset.prod_eq_zero (mem_univ j)
                    (by rw [uniformInSubspacePMF_apply]; simp [hj])
                rw [hz, zero_mul]
          · intro v hv_ne
            by_cases hvin : ∀ i, v i ∈ msk.A
            · rw [PMF.toOuterMeasure_bind_apply]
              have hz : (∑' w : Fin ((2 * m) / 2) → Vec (2 * m),
                  uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2) w *
                  (if hv : ∀ i, v i ∈ msk.A then
                    if hw : ∀ j, w j ∈ orthComplement msk.A then
                      PMF.pure ⟨msk.A, hA_dim, v, hv, w, hw, msk.I, msk.J⟩
                    else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                      fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, msk.I, msk.J⟩
                  else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                    fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, msk.I, msk.J⟩
                  ).toOuterMeasure {msk}) = 0 := by
                rw [tsum_eq_zero_iff]
                intro w
                by_cases hwin : ∀ j, w j ∈ orthComplement msk.A
                · rw [PMF.toOuterMeasure_apply_singleton]
                  split_ifs
                  · rw [PMF.pure_apply]
                    split_ifs with h
                    · exact absurd (congrArg SimpleMSK.v h).symm hv_ne
                    · rw [mul_zero]
                · have hzw :
                      uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2) w = 0 := by
                    rw [uniformVecTupleInSubspacePMF_apply]
                    push Not at hwin
                    rcases hwin with ⟨j, hj⟩
                    exact Finset.prod_eq_zero (mem_univ j)
                      (by rw [uniformInSubspacePMF_apply]; simp [hj])
                  rw [hzw, zero_mul]
              rw [hz, mul_zero]
            · have hz : uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2) v = 0 := by
                rw [uniformVecTupleInSubspacePMF_apply]
                push Not at hvin
                rcases hvin with ⟨i, hi⟩
                exact Finset.prod_eq_zero (mem_univ i)
                  (by rw [uniformInSubspacePMF_apply]; simp [hi])
              rw [hz, zero_mul]
        · intro J hJ_ne
          have hz : ((uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2)).bind fun v =>
              (uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2)).bind fun w =>
                if hv : ∀ i, v i ∈ msk.A then
                  if hw : ∀ j, w j ∈ orthComplement msk.A then
                    PMF.pure ⟨msk.A, hA_dim, v, hv, w, hw, msk.I, J⟩
                  else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                    fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, msk.I, J⟩
                else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                  fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, msk.I, J⟩).toOuterMeasure
                {msk} = 0 := by
            rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
            intro v
            rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]
            right
            rw [tsum_eq_zero_iff]
            intro w
            rw [PMF.toOuterMeasure_apply_singleton]
            split_ifs <;>
            · rw [PMF.pure_apply]
              split_ifs with h
              · exact absurd (congrArg SimpleMSK.J h).symm hJ_ne
              · rw [mul_zero]
          rw [hz, mul_zero]
      · intro I hI_ne
        have hz : ((uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2))).bind fun J =>
            (uniformVecTupleInSubspacePMF msk.A ((2 * m) / 2)).bind fun v =>
              (uniformVecTupleInSubspacePMF (orthComplement msk.A) ((2 * m) / 2)).bind fun w =>
                if hv : ∀ i, v i ∈ msk.A then
                  if hw : ∀ j, w j ∈ orthComplement msk.A then
                    PMF.pure ⟨msk.A, hA_dim, v, hv, w, hw, I, J⟩
                  else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                    fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, I, J⟩
                else PMF.pure ⟨msk.A, hA_dim, fun _ => 0, fun _ => msk.A.zero_mem,
                  fun _ => 0, fun _ => (orthComplement msk.A).zero_mem, I, J⟩).toOuterMeasure
              {msk} = 0 := by
          rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]
          intro J
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro v
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro w
          rw [PMF.toOuterMeasure_apply_singleton]
          split_ifs <;>
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg SimpleMSK.I h).symm hI_ne
            · rw [mul_zero]
        rw [hz, mul_zero]
    · intro A hA_ne
      split_ifs with hA_dim
      · have : Nonempty (Fin ((2 * m) / 2)) := ⟨⟨0, by omega⟩⟩
        have hz : ((uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2))).bind fun I =>
            (uniformOfFintype (Fin N → Fin t → Fin ((2 * m) / 2))).bind fun J =>
              (uniformVecTupleInSubspacePMF A ((2 * m) / 2)).bind fun v =>
                (uniformVecTupleInSubspacePMF (orthComplement A) ((2 * m) / 2)).bind fun w =>
                  if hv : ∀ i, v i ∈ A then
                    if hw : ∀ j, w j ∈ orthComplement A then
                      PMF.pure ⟨A, hA_dim, v, hv, w, hw, I, J⟩
                    else PMF.pure ⟨A, hA_dim, fun _ => 0, fun _ => A.zero_mem,
                      fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩
                  else PMF.pure ⟨A, hA_dim, fun _ => 0, fun _ => A.zero_mem,
                    fun _ => 0, fun _ => (orthComplement A).zero_mem, I, J⟩).toOuterMeasure
                {msk} = 0 := by
          rw [PMF.toOuterMeasure_bind_apply, tsum_eq_zero_iff]; intro I
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro J
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro v
          rw [PMF.toOuterMeasure_bind_apply, mul_eq_zero]; right
          rw [tsum_eq_zero_iff]; intro w
          rw [PMF.toOuterMeasure_apply_singleton]
          split_ifs <;>
          · rw [PMF.pure_apply]
            split_ifs with h
            · exact absurd (congrArg SimpleMSK.A h).symm hA_ne
            · rw [mul_zero]
        rw [hz, mul_zero]
      · rw [mul_zero]
  rw [hval msk₁, hval msk₂]

/-- **Lemma `thm:h2_h3` (Assumption-free `h1 → h2` reduction, `main.tex:436-478`)**:
for any `SimpleParams` `P`, any counterfeiting adversary `A : SimpleCounterfeitAdv P`, and any
`lam` with `8 ≤ P.m lam - P.C lam * P.t lam`, the expected counterfeiting win probability in `h1`
is bounded by `u(λ)^2 * (2^24 + 768^2 * T(λ)^2) * 2^{-(m(λ) - C(λ) * t(λ))}`. -/
theorem lemma_h2_h3 {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ)
    (hm' : 8 ≤ P.m lam - P.C lam * P.t lam) :
    simpleH1ExpectedWin A lam ≤
      (A.u lam : ℝ) ^ 2 *
        (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
          (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam)) := by
  classical
  set N := P.N lam
  set C := P.C lam
  set m := P.m lam
  set t := P.t lam
  set d := C * t
  set m' := m - d
  have hd : d + m' = m := by have := P.hCt lam; omega
  set B : ℝ := (A.u lam : ℝ) ^ 2 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ m')
  have hB_nn : 0 ≤ B := by positivity
  have : Finite (SimpleMSK N (2 * m) t) := finite_simpleMSK N (2 * m) t
  let : Fintype (SimpleMSK N (2 * m) t) := Fintype.ofFinite _
  set p := simpleSetupPMF N (2 * m) t (by have := P.m_pos lam; omega)
  have hp_sum : ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal = 1 := by
    have h1 : ∑ msk : SimpleMSK N (2 * m) t, p msk = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe p
    rw [← ENNReal.toReal_sum (fun msk _ => PMF.apply_ne_top p msk), h1, ENNReal.toReal_one]
  have hne_msk : Nonempty (SimpleMSK N (2 * m) t) :=
    ⟨⟨coordSubspace (2 * m) ((2 * m) / 2), finrank_coordSubspace (Nat.div_le_self _ 2),
      fun _ => 0, fun _ => Submodule.zero_mem _, fun _ => 0, fun _ => Submodule.zero_mem _,
      fun _ _ => ⟨0, by have := P.m_pos lam; omega⟩,
      fun _ _ => ⟨0, by have := P.m_pos lam; omega⟩⟩⟩
  have hp_unif : ∀ msk : SimpleMSK N (2 * m) t,
      (p msk).toReal = (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ := by
    intro msk
    have hconst : ∀ msk' : SimpleMSK N (2 * m) t, (p msk').toReal = (p msk).toReal := fun msk' =>
      congrArg ENNReal.toReal (simpleSetupPMF_apply_const N m t (P.m_pos lam) msk' msk)
    have hmul : (Fintype.card (SimpleMSK N (2 * m) t) : ℝ) * (p msk).toReal = 1 := by
      rw [← hp_sum, sum_congr rfl (fun msk' _ => hconst msk'), sum_const, card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card (SimpleMSK N (2 * m) t) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne_msk)
    calc (p msk).toReal = (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ *
          ((Fintype.card (SimpleMSK N (2 * m) t) : ℝ) * (p msk).toReal) := by
            field_simp [hcard_pos.ne']
      _ = (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ := by rw [hmul, mul_one]
  let ViewTy := (Fin N → Fin t → Fin ((2 * m) / 2)) × (Fin N → Fin t → Fin ((2 * m) / 2)) ×
    (Fin ((2 * m) / 2) → Option (Vec (2 * m))) × (Fin ((2 * m) / 2) → Option (Vec (2 * m)))
  let viewOf : SimpleMSK N (2 * m) t → ViewTy := fun msk =>
    (msk.I, msk.J,
      fun i => if i ∈ advIdxI C msk then some (msk.v i) else none,
      fun j => if j ∈ advIdxJ C msk then some (msk.w j) else none)
  have hfiber_le : ∀ vw ∈ Finset.univ.image viewOf,
      ∑ msk ∈ Finset.univ.filter (fun msk => viewOf msk = vw), simpleH1WinProb A lam msk ≤
        (#(Finset.univ.filter fun msk => viewOf msk = vw) : ℝ) * B := by
    intro vw hvw
    rcases mem_image.mp hvw with ⟨msk₀, _, rfl⟩
    set fib := Finset.univ.filter (fun msk : SimpleMSK N (2 * m) t => viewOf msk = viewOf msk₀)
    set keys₀ := advKeys C (le_of_lt (P.C_lt_N lam)) msk₀
    set V₀ := advSubspaceV C msk₀
    set W₀ := advSubspaceW C msk₀
    set S := (subspacesOfDim (2 * m) m).filter fun Bsub => V₀ ≤ Bsub ∧ Bsub ≤ orthComplement W₀
    have hkeys_eq : ∀ msk ∈ fib, advKeys C (le_of_lt (P.C_lt_N lam)) msk = keys₀ := by
      intro msk hmsk
      have hv := (mem_filter.mp hmsk).2
      have hI : msk.I = msk₀.I := congrArg Prod.fst hv
      have hJ : msk.J = msk₀.J := congrArg (fun p => p.2.1) hv
      have hvMap : (fun i => if i ∈ advIdxI C msk then some (msk.v i) else none) =
          (fun i => if i ∈ advIdxI C msk₀ then some (msk₀.v i) else none) :=
        congrArg (fun p => p.2.2.1) hv
      have hwMap : (fun j => if j ∈ advIdxJ C msk then some (msk.w j) else none) =
          (fun j => if j ∈ advIdxJ C msk₀ then some (msk₀.w j) else none) :=
        congrArg (fun p => p.2.2.2) hv
      funext k
      dsimp only [keys₀]
      apply SimpleSVK.ext
      · simp only [advKeys_apply, extractSVK_I, userIdxI_eq, hI]
      · simp only [advKeys_apply, extractSVK_J, userIdxJ_eq, hJ]
      · funext i
        have hIu : userIdxI msk ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ =
            userIdxI msk₀ ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ := by
          simp [userIdxI_eq, hI]
        simp only [advKeys_apply, extractSVK_vMap]
        change (if i ∈ userIdxI msk ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ then
            some (msk.v i) else none) =
          (if i ∈ userIdxI msk₀ ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ then
            some (msk₀.v i) else none)
        rw [hIu]
        split_ifs with hi
        · have hmem1 : i ∈ advIdxI C msk :=
            (mem_advIdxI_iff C msk i).mpr ⟨⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩,
              by dsimp; omega, by rwa [hIu]⟩
          have hmem0 : i ∈ advIdxI C msk₀ :=
            (mem_advIdxI_iff C msk₀ i).mpr ⟨⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩,
              by dsimp; omega, hi⟩
          have hvi := congrFun hvMap i
          simpa [hmem1, hmem0] using hvi
        · rfl
      · funext j
        have hJu : userIdxJ msk ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ =
            userIdxJ msk₀ ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ := by
          simp [userIdxJ_eq, hJ]
        simp only [advKeys_apply, extractSVK_wMap]
        change (if j ∈ userIdxJ msk ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ then
            some (msk.w j) else none) =
          (if j ∈ userIdxJ msk₀ ⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩ then
            some (msk₀.w j) else none)
        rw [hJu]
        split_ifs with hj
        · have hmem1 : j ∈ advIdxJ C msk :=
            (mem_advIdxJ_iff C msk j).mpr ⟨⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩,
              by dsimp; omega, by rwa [hJu]⟩
          have hmem0 : j ∈ advIdxJ C msk₀ :=
            (mem_advIdxJ_iff C msk₀ j).mpr ⟨⟨N - C + k.1, by have := P.C_lt_N lam; omega⟩,
              by dsimp; omega, hj⟩
          have hwj := congrFun hwMap j
          simpa [hmem1, hmem0] using hwj
        · rfl
    have hA_mem_S : ∀ msk ∈ fib, msk.A ∈ S := by
      intro msk hmsk
      have hv := (mem_filter.mp hmsk).2
      have hI : msk.I = msk₀.I := congrArg Prod.fst hv
      have hJ : msk.J = msk₀.J := congrArg (fun p => p.2.1) hv
      have hvMap : (fun i => if i ∈ advIdxI C msk then some (msk.v i) else none) =
          (fun i => if i ∈ advIdxI C msk₀ then some (msk₀.v i) else none) :=
        congrArg (fun p => p.2.2.1) hv
      have hwMap : (fun j => if j ∈ advIdxJ C msk then some (msk.w j) else none) =
          (fun j => if j ∈ advIdxJ C msk₀ then some (msk₀.w j) else none) :=
        congrArg (fun p => p.2.2.2) hv
      rw [mem_filter, mem_subspacesOfDim]
      have hA_dim : Module.finrank (ZMod 2) msk.A = m := by have := msk.hA; omega
      have hIadv_eq : advIdxI C msk = advIdxI C msk₀ := by
        ext i; simp [mem_advIdxI_iff, userIdxI_eq, hI]
      have hJadv_eq : advIdxJ C msk = advIdxJ C msk₀ := by
        ext j; simp [mem_advIdxJ_iff, userIdxJ_eq, hJ]
      refine ⟨hA_dim, ?_, ?_⟩
      · dsimp only [V₀]; rw [advSubspaceV_eq]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi0 : i ∈ advIdxI C msk₀ := by simpa [mem_advIdxI_iff, userIdxI_eq] using hi
        have hi1 : i ∈ advIdxI C msk := hIadv_eq.symm ▸ hi0
        have hvi := congrFun hvMap i
        simp only [hi1, hi0, ↓reduceIte, Option.some.injEq] at hvi
        rw [← hvi]; exact msk.hv i
      · have hW0_le_Ap : W₀ ≤ orthComplement msk.A := by
          dsimp only [W₀]; rw [advSubspaceW_eq]
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          have hj0 : j ∈ advIdxJ C msk₀ := by simpa [mem_advIdxJ_iff, userIdxJ_eq] using hj
          have hj1 : j ∈ advIdxJ C msk := hJadv_eq.symm ▸ hj0
          have hwj := congrFun hwMap j
          simp only [hj1, hj0, ↓reduceIte, Option.some.injEq] at hwj
          rw [← hwj]; exact msk.hw j
        calc msk.A = orthComplement (orthComplement msk.A) :=
              (orthComplement_orthComplement msk.A).symm
          _ ≤ orthComplement W₀ := orthComplement_antitone hW0_le_Ap
    set M_cnt : ℕ := (2 ^ m) ^ (m - #(advIdxI C msk₀)) * (2 ^ m) ^ (m - #(advIdxJ C msk₀))
    have hcount_B : ∀ Bsub ∈ S, #(fib.filter fun msk => msk.A = Bsub) = M_cnt := by
      intro Bsub hBsub
      rw [mem_filter, mem_subspacesOfDim] at hBsub
      have hB_dim : Module.finrank (ZMod 2) Bsub = (2 * m) / 2 := by omega
      have hBp_dim : Module.finrank (ZMod 2) (orthComplement Bsub) = m := by
        have := finrank_orthComplement Bsub; omega
      have hW0_le_Bp : W₀ ≤ orthComplement Bsub := by
        calc W₀ = orthComplement (orthComplement W₀) := (orthComplement_orthComplement W₀).symm
          _ ≤ orthComplement Bsub := orthComplement_antitone hBsub.2.2
      let OutV := ({i : Fin ((2 * m) / 2) // i ∉ advIdxI C msk₀} → {x : Vec (2 * m) // x ∈ Bsub})
      let OutW := ({j : Fin ((2 * m) / 2) // j ∉ advIdxJ C msk₀} →
        {y : Vec (2 * m) // y ∈ orthComplement Bsub})
      let : Fintype OutV := Fintype.ofFinite _
      let : Fintype OutW := Fintype.ofFinite _
      have hcard_eq : #(fib.filter fun msk => msk.A = Bsub) = Fintype.card (OutV × OutW) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun msk hmsk =>
            (fun i => ⟨msk.v i.1, by rw [← (mem_filter.mp hmsk).2]; exact msk.hv i.1⟩,
             fun j => ⟨msk.w j.1, by rw [← (mem_filter.mp hmsk).2]; exact msk.hw j.1⟩))
          (fun _ _ => mem_univ _) ?_ ?_
        · intro msk₁ h₁ msk₂ h₂ heq
          have hA₁ := (mem_filter.mp h₁).2
          have hA₂ := (mem_filter.mp h₂).2
          have hv₁ := (mem_filter.mp (mem_filter.mp h₁).1).2
          have hv₂ := (mem_filter.mp (mem_filter.mp h₂).1).2
          have hI₁ : msk₁.I = msk₀.I := congrArg Prod.fst hv₁
          have hJ₁ : msk₁.J = msk₀.J := congrArg (fun p => p.2.1) hv₁
          have hvM₁ : (fun i => if i ∈ advIdxI C msk₁ then some (msk₁.v i) else none) =
              (fun i => if i ∈ advIdxI C msk₀ then some (msk₀.v i) else none) :=
            congrArg (fun p => p.2.2.1) hv₁
          have hwM₁ : (fun j => if j ∈ advIdxJ C msk₁ then some (msk₁.w j) else none) =
              (fun j => if j ∈ advIdxJ C msk₀ then some (msk₀.w j) else none) :=
            congrArg (fun p => p.2.2.2) hv₁
          have hI₂ : msk₂.I = msk₀.I := congrArg Prod.fst hv₂
          have hJ₂ : msk₂.J = msk₀.J := congrArg (fun p => p.2.1) hv₂
          have hvM₂ : (fun i => if i ∈ advIdxI C msk₂ then some (msk₂.v i) else none) =
              (fun i => if i ∈ advIdxI C msk₀ then some (msk₀.v i) else none) :=
            congrArg (fun p => p.2.2.1) hv₂
          have hwM₂ : (fun j => if j ∈ advIdxJ C msk₂ then some (msk₂.w j) else none) =
              (fun j => if j ∈ advIdxJ C msk₀ then some (msk₀.w j) else none) :=
            congrArg (fun p => p.2.2.2) hv₂
          have hIa₁ : advIdxI C msk₁ = advIdxI C msk₀ := by
            ext i; simp [mem_advIdxI_iff, userIdxI_eq, hI₁]
          have hIa₂ : advIdxI C msk₂ = advIdxI C msk₀ := by
            ext i; simp [mem_advIdxI_iff, userIdxI_eq, hI₂]
          have hJa₁ : advIdxJ C msk₁ = advIdxJ C msk₀ := by
            ext j; simp [mem_advIdxJ_iff, userIdxJ_eq, hJ₁]
          have hJa₂ : advIdxJ C msk₂ = advIdxJ C msk₀ := by
            ext j; simp [mem_advIdxJ_iff, userIdxJ_eq, hJ₂]
          have heqV := congrArg Prod.fst heq
          have heqW := congrArg Prod.snd heq
          refine SimpleMSK.ext (hA₁.trans hA₂.symm) (funext fun i => ?_) (funext fun j => ?_)
            (hI₁.trans hI₂.symm) (hJ₁.trans hJ₂.symm)
          · by_cases hi : i ∈ advIdxI C msk₀
            · have h1 := congrFun hvM₁ i; have h2 := congrFun hvM₂ i
              simp only [hIa₁, hIa₂, hi, ↓reduceIte, Option.some.injEq] at h1 h2
              exact h1.trans h2.symm
            · exact congrArg Subtype.val (congrFun heqV ⟨i, hi⟩)
          · by_cases hj : j ∈ advIdxJ C msk₀
            · have h1 := congrFun hwM₁ j; have h2 := congrFun hwM₂ j
              simp only [hJa₁, hJa₂, hj, ↓reduceIte, Option.some.injEq] at h1 h2
              exact h1.trans h2.symm
            · exact congrArg Subtype.val (congrFun heqW ⟨j, hj⟩)
        · rintro ⟨fV, fW⟩ _
          let vFn : Fin ((2 * m) / 2) → Vec (2 * m) := fun i =>
            if hi : i ∈ advIdxI C msk₀ then msk₀.v i else (fV ⟨i, hi⟩).1
          let wFn : Fin ((2 * m) / 2) → Vec (2 * m) := fun j =>
            if hj : j ∈ advIdxJ C msk₀ then msk₀.w j else (fW ⟨j, hj⟩).1
          have hv_mem : ∀ i, vFn i ∈ Bsub := fun i => by
            dsimp only [vFn]; split_ifs with hi
            · exact hBsub.2.1 (by
                dsimp only [V₀]; rw [advSubspaceV_eq]
                refine Submodule.subset_span ⟨i, ?_, rfl⟩
                simpa [mem_advIdxI_iff, userIdxI_eq] using hi)
            · exact (fV ⟨i, hi⟩).2
          have hw_mem : ∀ j, wFn j ∈ orthComplement Bsub := fun j => by
            dsimp only [wFn]; split_ifs with hj
            · exact hW0_le_Bp (by
                dsimp only [W₀]; rw [advSubspaceW_eq]
                refine Submodule.subset_span ⟨j, ?_, rfl⟩
                simpa [mem_advIdxJ_iff, userIdxJ_eq] using hj)
            · exact (fW ⟨j, hj⟩).2
          let mskNew : SimpleMSK N (2 * m) t :=
            ⟨Bsub, hB_dim, vFn, hv_mem, wFn, hw_mem, msk₀.I, msk₀.J⟩
          have hIaNew : advIdxI C mskNew = advIdxI C msk₀ := by
            ext i; simp [mem_advIdxI_iff, userIdxI_eq, mskNew]
          have hJaNew : advIdxJ C mskNew = advIdxJ C msk₀ := by
            ext j; simp [mem_advIdxJ_iff, userIdxJ_eq, mskNew]
          refine ⟨mskNew, ?_, ?_⟩
          · rw [mem_filter]
            refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            dsimp only [viewOf]
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_)))
            · simp only [hIaNew]; split_ifs with hi <;> simp [mskNew, vFn, hi]
            · simp only [hJaNew]; split_ifs with hj <;> simp [mskNew, wFn, hj]
          · refine Prod.ext (funext fun ⟨i, hi⟩ => Subtype.ext ?_)
              (funext fun ⟨j, hj⟩ => Subtype.ext ?_)
            · simp [mskNew, vFn, hi]
            · simp [mskNew, wFn, hj]
      rw [hcard_eq, Fintype.card_prod]
      have hcardB : Nat.card {x : Vec (2 * m) // x ∈ Bsub} = 2 ^ m := by
        have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Bsub)
        rw [ZMod.card, hBsub.1] at this
        simpa [Nat.card_eq_fintype_card] using this
      have hcardBp : Nat.card {y : Vec (2 * m) // y ∈ orthComplement Bsub} = 2 ^ m := by
        have := Module.card_eq_pow_finrank (K := ZMod 2) (V := orthComplement Bsub)
        rw [ZMod.card, hBp_dim] at this
        simpa [Nat.card_eq_fintype_card] using this
      have hsubI : Nat.card {i : Fin ((2 * m) / 2) // i ∉ advIdxI C msk₀} =
          m - #(advIdxI C msk₀) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe]
        omega
      have hsubJ : Nat.card {j : Fin ((2 * m) / 2) // j ∉ advIdxJ C msk₀} =
          m - #(advIdxJ C msk₀) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe]
        omega
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      dsimp only [OutV, OutW]
      rw [Nat.card_fun, Nat.card_fun, hcardB, hcardBp, hsubI, hsubJ]
    let fKeys : SubspaceZ2 (2 * m) → ℝ := fun Bsub =>
      fullMultiAcceptProb Bsub (reassocMultiState
        (runValue phaseStep (A.U lam keys₀) (A.E lam keys₀ (subspaceState Bsub)) (oFull Bsub)
          (A.T lam)))
    have hwin_eq : ∀ msk ∈ fib, simpleH1WinProb A lam msk = fKeys msk.A := by
      intro msk hmsk
      rw [simpleH1WinProb_eq]
      dsimp only
      rw [hkeys_eq msk hmsk]
    have hcard_fib : (#fib : ℝ) = (M_cnt : ℝ) * (#S : ℝ) := by
      have hnat : #fib = M_cnt * #S := by
        calc #fib = ∑ Bsub ∈ S, #(fib.filter fun msk => msk.A = Bsub) := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hA_mem_S]
              refine sum_congr rfl fun Bsub _ => by simp
          _ = ∑ _Bsub ∈ S, M_cnt := sum_congr rfl hcount_B
          _ = M_cnt * #S := by rw [sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hsum_fib : ∑ msk ∈ fib, simpleH1WinProb A lam msk =
        (M_cnt : ℝ) * ∑ Bsub ∈ S, fKeys Bsub := by
      rw [sum_congr rfl hwin_eq, ← Finset.sum_fiberwise_of_maps_to hA_mem_S, mul_sum]
      refine sum_congr rfl fun Bsub hBsub => ?_
      rw [sum_congr rfl (fun msk hmsk => by rw [(mem_filter.mp hmsk).2]), sum_const,
        nsmul_eq_mul, hcount_B Bsub hBsub]
    rw [hsum_fib, hcard_fib, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact avg_between_le_of_lift_avg_le hd V₀ W₀ (finrank_advSubspaceV_le C msk₀)
      (finrank_advSubspaceW_le C msk₀) fKeys B
      (fun M => h1_to_h2_fixed_M hd hm' M (A.U lam keys₀) (A.E lam keys₀) (A.T lam))
  rw [simpleH1ExpectedWin_eq, tsum_fintype]
  change ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal * simpleH1WinProb A lam msk ≤ B
  simp_rw [hp_unif, ← mul_sum]
  have hpart : ∑ msk : SimpleMSK N (2 * m) t, simpleH1WinProb A lam msk =
      ∑ vw ∈ Finset.univ.image viewOf,
        ∑ msk ∈ Finset.univ.filter (fun msk => viewOf msk = vw), simpleH1WinProb A lam msk := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun msk _ => mem_image_of_mem viewOf (mem_univ msk))]
  have hpart_card : (Fintype.card (SimpleMSK N (2 * m) t) : ℝ) =
      ∑ vw ∈ Finset.univ.image viewOf,
        (#(Finset.univ.filter fun msk => viewOf msk = vw) : ℝ) := by
    have hnat : Fintype.card (SimpleMSK N (2 * m) t) =
        ∑ vw ∈ Finset.univ.image viewOf, #(Finset.univ.filter fun msk => viewOf msk = vw) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (fun msk _ => mem_image_of_mem viewOf (mem_univ msk))]
      refine sum_congr rfl fun vw _ => by simp
    exact_mod_cast hnat
  have hcard_pos : (0 : ℝ) < (Fintype.card (SimpleMSK N (2 * m) t) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne_msk)
  calc (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ *
        ∑ msk : SimpleMSK N (2 * m) t, simpleH1WinProb A lam msk
      = (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ *
        ∑ vw ∈ Finset.univ.image viewOf,
          ∑ msk ∈ Finset.univ.filter (fun msk => viewOf msk = vw), simpleH1WinProb A lam msk := by
        rw [hpart]
    _ ≤ (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ *
        ∑ vw ∈ Finset.univ.image viewOf,
          (#(Finset.univ.filter fun msk => viewOf msk = vw) : ℝ) * B :=
        mul_le_mul_of_nonneg_left (sum_le_sum hfiber_le) (by positivity)
    _ = (Fintype.card (SimpleMSK N (2 * m) t) : ℝ)⁻¹ *
        ((Fintype.card (SimpleMSK N (2 * m) t) : ℝ) * B) := by
        rw [← sum_mul, ← hpart_card]
    _ = B := by field_simp [hcard_pos.ne']

/-- **Theorem `thm:simple_security`** (`main.tex:398-489`):
the simple construction of franchised quantum money (`simpleFQM P`) is secure against
counterfeiting by any polynomial-query quantum adversary receiving `C(λ)` corrupted verification
keys and `1` valid banknote. -/
theorem thm_simple_security {P : SimpleParams} (A : SimpleCounterfeitAdv P) :
    Negligible (fun lam => Real.toNNReal (simpleH0ExpectedWin A lam)) := by
  have hhyb := lemma_hybrid_indist A
  have hh1 : Negligible (fun lam => Real.toNNReal (simpleH1ExpectedWin A lam)) := by
    have hgeom : Negligible (fun lam : ℕ => ((2 : ℝ≥0)⁻¹) ^ lam) :=
      negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
    have hpoly : Cslib.PolynomiallyBounded
        (fun lam => A.u lam * A.u lam * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam))) :=
      Cslib.PolynomiallyBounded.mul
        (Cslib.PolynomiallyBounded.mul A.u_poly A.u_poly)
        (Cslib.PolynomiallyBounded.add (Cslib.PolynomiallyBounded.const _)
          (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const _)
            (Cslib.PolynomiallyBounded.mul A.T_poly A.T_poly)))
    have hdom : Negligible (fun lam : ℕ =>
        ((A.u lam * A.u lam * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam)) : ℕ) : ℝ≥0) *
          ((2 : ℝ≥0)⁻¹) ^ lam) :=
      hgeom.polynomiallyBounded_mul hpoly
    refine negligible_of_eventually_le hdom ?_
    rw [Filter.EventuallyLE, Filter.eventually_atTop]
    refine ⟨2, fun lam hlam => ?_⟩
    have hm'_ge : 4 * lam ≤ P.m lam - P.C lam * P.t lam := by
      have h1 := P.hCt lam; have h2 := P.ht lam; have h3 := P.ht_ge lam; omega
    have hm'8 : 8 ≤ P.m lam - P.C lam * P.t lam := by omega
    rw [Real.toNNReal_le_iff_le_coe]
    refine (lemma_h2_h3 A lam hm'8).trans ?_
    have hpow : (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam) ≤ (2 : ℝ)⁻¹ ^ lam :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    push_cast
    calc (A.u lam : ℝ) ^ 2 *
          (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
            (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam))
        ≤ (A.u lam : ℝ) ^ 2 *
          (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ lam) := by gcongr
      _ = (A.u lam : ℝ) * (A.u lam : ℝ) *
          (16777216 + 589824 * ((A.T lam : ℝ) * (A.T lam : ℝ))) * (2 : ℝ)⁻¹ ^ lam := by
          ring
  refine negligible_of_le (hhyb.add hh1) fun lam => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  have htri : simpleH0ExpectedWin A lam ≤
      |simpleH0ExpectedWin A lam - simpleH1ExpectedWin A lam| + simpleH1ExpectedWin A lam := by
    have := le_abs_self (simpleH0ExpectedWin A lam - simpleH1ExpectedWin A lam)
    linarith
  exact htri.trans (add_le_add (Real.le_coe_toNNReal _) (Real.le_coe_toNNReal _))

end Papers.arxiv_2110_09733
