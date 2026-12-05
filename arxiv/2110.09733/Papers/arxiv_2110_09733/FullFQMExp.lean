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

public import Papers.arxiv_2110_09733.FullFQMGame
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full FQM Sabotage Verifier, Measurement PMFs, and Hybrids `h0`–`h2` Experiments

Continuation of `FullFQMGame`:
* `genFullSabProb`, `singleNoteSlice`, `genFullSabOp_complete`, `abs_genFullSabProb_sub_le`, and
  `abs_genFullSabProb_pred_diff_le`.
* `genFullVerOracle`, `measureMapPMF`, `bernoulliOfReal`.
* `fullCounterfeitInstWin`, `fullSabInstWin`, exact agreement with `FQMScheme.counterfeitWinProb`
  and `FQMScheme.sabotageWinProb`, and hybrid games `fullH0CounterfeitWin`–`fullH2SabWin`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Parameterized sabotage verifier and block-diagonal perturbation bounds -/

/-- Parameterized sabotage win probability (`id₁` accepts, then `id₂` rejects). -/
noncomputable def genFullSabProb {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) : ℝ :=
  ∑ ω₁ : Bool × Bool × Bool with (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true,
    ∑ ω₂ : Bool × Bool × Bool with (ω₂.1 && ω₂.2.1 && ω₂.2.2) = false,
      ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω₂)
        (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω₁) Φ)‖ ^ 2

theorem genFullSabProb_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    genFullSabProb validPred V₁ W₁ V₂ W₂ Φ =
      ∑ ω₁ : Bool × Bool × Bool with (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true,
        ∑ ω₂ : Bool × Bool × Bool with (ω₂.1 && ω₂.2.1 && ω₂.2.2) = false,
          ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω₂)
            (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω₁) Φ)‖ ^ 2 := by rfl

/-- Classical-block slice of a single-banknote state `Φ : EuclideanSpace ℂ (FullNoteBasis × W)`. -/
noncomputable def singleNoteSlice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*}
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) (w : W) :
    EuclideanSpace ℂ (Vec (2 * P.m lam)) :=
  WithLp.toLp 2 fun x => Φ.ofLp ((x, c, σ), w)

theorem genFullSabOp_slice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V Wf : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (b : Bool × Bool × Bool)
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) (w : W) :
    singleNoteSlice (FQMScheme.liftLeftLin (genFullVerOp validPred V Wf b) Φ) c σ w =
      blockVerOp validPred V Wf c σ b (singleNoteSlice Φ c σ w) := by
  ext x
  simp only [singleNoteSlice, FQMScheme.liftLeftLin_apply, genFullVerOp_apply, blockVerOp_eq]
  split_ifs <;> rfl

theorem norm_sq_eq_sum_singleNoteSlice {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    ‖Φ‖ ^ 2 =
      ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ∑ w : W, ‖singleNoteSlice Φ cs.1 cs.2 w‖ ^ 2 := by
  let e : (FullNoteBasis P Enc Sig lam × W) ≃
      (((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × W × Vec (2 * P.m lam)) :=
    { toFun := fun p => (p.1.2, p.2, p.1.1)
      invFun := fun q => ((q.2.2, q.1), q.2.1)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem genFullSabOp_complete {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    ∑ ω : (Bool × Bool × Bool) × (Bool × Bool × Bool),
      ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω.2)
        (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω.1) Φ)‖ ^ 2 = ‖Φ‖ ^ 2 := by
  simp_rw [norm_sq_eq_sum_singleNoteSlice]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun cs _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ ω₁ : Bool × Bool × Bool,
      ∑ ω₂ : Bool × Bool × Bool,
        ‖singleNoteSlice (FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω₂)
          (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω₁) Φ)) cs.1 cs.2 w‖ ^ 2 =
        ‖blockVerOp validPred V₁ W₁ cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w)‖ ^ 2 := by
    intro ω₁
    simp_rw [genFullSabOp_slice]
    exact blockVerOp_complete validPred V₂ W₂ cs.1 cs.2 _
  simp_rw [hinner]
  exact blockVerOp_complete validPred V₁ W₁ cs.1 cs.2 _

theorem genFullSabProb_nonneg {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    0 ≤ genFullSabProb validPred V₁ W₁ V₂ W₂ Φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem genFullSabProb_le_norm_sq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    genFullSabProb validPred V₁ W₁ V₂ W₂ Φ ≤ ‖Φ‖ ^ 2 := by
  calc genFullSabProb validPred V₁ W₁ V₂ W₂ Φ
      ≤ ∑ ω₁ : Bool × Bool × Bool with (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true,
          ∑ ω₂ : Bool × Bool × Bool,
            ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω₂)
              (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω₁) Φ)‖ ^ 2 :=
        sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ ≤ ∑ ω₁ : Bool × Bool × Bool, ∑ ω₂ : Bool × Bool × Bool,
          ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω₂)
            (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω₁) Φ)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ = ‖Φ‖ ^ 2 := by
        rw [← Fintype.sum_prod_type (f := fun ω : (Bool × Bool × Bool) × (Bool × Bool × Bool) =>
          ‖FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω.2)
            (FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω.1) Φ)‖ ^ 2)]
        exact genFullSabOp_complete validPred V₁ W₁ V₂ W₂ Φ

theorem abs_genFullSabProb_sub_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    {Φ₁ Φ₂ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)}
    (hΦ₁ : ‖Φ₁‖ = 1) (hΦ₂ : ‖Φ₂‖ = 1) :
    |genFullSabProb validPred V₁ W₁ V₂ W₂ Φ₁ - genFullSabProb validPred V₁ W₁ V₂ W₂ Φ₂| ≤
      2 * ‖Φ₁ - Φ₂‖ := by
  let M : (Bool × Bool × Bool) × (Bool × Bool × Bool) →
      EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W) →ₗ[ℂ]
        EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W) := fun ω =>
    FQMScheme.liftLeftLin (genFullVerOp validPred V₂ W₂ ω.2) ∘ₗ
      FQMScheme.liftLeftLin (genFullVerOp validPred V₁ W₁ ω.1)
  set S := (Finset.univ.filter fun ω₁ : Bool × Bool × Bool =>
      (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true) ×ˢ
    (Finset.univ.filter fun ω₂ : Bool × Bool × Bool =>
      (ω₂.1 && ω₂.2.1 && ω₂.2.2) = false)
  have hrew : ∀ Φ, genFullSabProb validPred V₁ W₁ V₂ W₂ Φ = ∑ ω ∈ S, ‖M ω Φ‖ ^ 2 := fun Φ => by
    rw [Finset.sum_product]; rfl
  rw [hrew Φ₁, hrew Φ₂]
  exact abs_povm_prob_sub_le M (genFullSabOp_complete validPred V₁ W₁ V₂ W₂) S hΦ₁ hΦ₂

theorem abs_genFullSabProb_pred_diff_le {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ} {W : Type*} [Fintype W]
    (badCS : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (validPred₁ validPred₂ : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (V₁ W₁ V₂ W₂ V₁' W₁' V₂' W₂' :
      (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam))
    (hagree : ∀ c σ, badCS c σ = false →
      validPred₁ c σ = validPred₂ c σ ∧
      (validPred₁ c σ = true → V₁ c = V₁' c ∧ W₁ c = W₁' c ∧ V₂ c = V₂' c ∧ W₂ c = W₂' c))
    (Φ : EuclideanSpace ℂ (FullNoteBasis P Enc Sig lam × W)) :
    |genFullSabProb validPred₁ V₁ W₁ V₂ W₂ Φ - genFullSabProb validPred₂ V₁' W₁' V₂' W₂' Φ| ≤
      ∑ p : FullNoteBasis P Enc Sig lam × W with badCS p.1.2.1 p.1.2.2 = true,
        ‖Φ.ofLp p‖ ^ 2 := by
  set S₁ := Finset.univ.filter fun ω₁ : Bool × Bool × Bool =>
    (ω₁.1 && ω₁.2.1 && ω₁.2.2) = true
  set S₂ := Finset.univ.filter fun ω₂ : Bool × Bool × Bool =>
    (ω₂.1 && ω₂.2.1 && ω₂.2.2) = false
  have hexpand : ∀ (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
      (Va Wa Vb Wb : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)),
      genFullSabProb vp Va Wa Vb Wb Φ =
        ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
          ∑ w : W, ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
            ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
              (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2 := by
    intro vp Va Wa Vb Wb
    change ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
        ‖FQMScheme.liftLeftLin (genFullVerOp vp Vb Wb ω₂)
          (FQMScheme.liftLeftLin (genFullVerOp vp Va Wa ω₁) Φ)‖ ^ 2 = _
    simp_rw [norm_sq_eq_sum_singleNoteSlice, genFullSabOp_slice]
    have hswap1 : ∀ ω₁, (∑ ω₂ ∈ S₂,
        ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam, ∑ w : W,
          ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
            (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2) =
        ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam, ∑ w : W, ∑ ω₂ ∈ S₂,
          ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
            (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2 := by
      intro ω₁
      rw [Finset.sum_comm]
      exact sum_congr rfl fun cs _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun cs _ => Finset.sum_comm
  rw [hexpand validPred₁ V₁ W₁ V₂ W₂, hexpand validPred₂ V₁' W₁' V₂' W₂', ← sum_sub_distrib]
  have htri : |∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        ((∑ w : W, ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
            ‖blockVerOp validPred₁ V₂ W₂ cs.1 cs.2 ω₂
              (blockVerOp validPred₁ V₁ W₁ cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2) -
         (∑ w : W, ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
            ‖blockVerOp validPred₂ V₂' W₂' cs.1 cs.2 ω₂
              (blockVerOp validPred₂ V₁' W₁' cs.1 cs.2 ω₁
                (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2))| ≤
      ∑ cs : (Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam,
        if badCS cs.1 cs.2 = true then ∑ w : W, ‖singleNoteSlice Φ cs.1 cs.2 w‖ ^ 2 else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun cs _ => ?_)
    by_cases hbad : badCS cs.1 cs.2 = true
    · simp only [hbad, ↓reduceIte]
      have hbound : ∀ (vp : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
          (Va Wa Vb Wb : (Fin (2 * P.m lam) → Enc.CT lam) → SubspaceZ2 (2 * P.m lam)),
          0 ≤ (∑ w : W, ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
            ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
              (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2) ∧
          (∑ w : W, ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
            ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
              (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2) ≤
            ∑ w : W, ‖singleNoteSlice Φ cs.1 cs.2 w‖ ^ 2 := fun vp Va Wa Vb Wb => by
        refine ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
          sum_le_sum fun w _ => ?_⟩
        calc ∑ ω₁ ∈ S₁, ∑ ω₂ ∈ S₂,
              ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
                (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2
            ≤ ∑ ω₁ ∈ S₁, ∑ ω₂ : Bool × Bool × Bool,
              ‖blockVerOp vp Vb Wb cs.1 cs.2 ω₂
                (blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w))‖ ^ 2 :=
              sum_le_sum fun _ _ => Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
          _ = ∑ ω₁ ∈ S₁, ‖blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w)‖ ^ 2 :=
              sum_congr rfl fun ω₁ _ => blockVerOp_complete vp Vb Wb cs.1 cs.2 _
          _ ≤ ∑ ω₁ : Bool × Bool × Bool,
                ‖blockVerOp vp Va Wa cs.1 cs.2 ω₁ (singleNoteSlice Φ cs.1 cs.2 w)‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
          _ = ‖singleNoteSlice Φ cs.1 cs.2 w‖ ^ 2 :=
              blockVerOp_complete vp Va Wa cs.1 cs.2 _
      have hb1 := hbound validPred₁ V₁ W₁ V₂ W₂
      have hb2 := hbound validPred₂ V₁' W₁' V₂' W₂'
      rw [abs_le]; constructor <;> linarith
    · simp only [hbad]
      have hf : badCS cs.1 cs.2 = false := Bool.eq_false_iff.mpr hbad
      have ha := hagree cs.1 cs.2 hf
      have hb1 : ∀ ω₁, blockVerOp validPred₁ V₁ W₁ cs.1 cs.2 ω₁ =
          blockVerOp validPred₂ V₁' W₁' cs.1 cs.2 ω₁ := fun ω₁ => by
        ext φ x; simp only [blockVerOp_eq]; rw [ha.1]
        split_ifs with hp _ _
        · rcases ha.2 (ha.1.trans hp) with ⟨h1, h2, _, _⟩; rw [h1, h2]
        · rfl
        · rfl
        · rfl
      have hb2 : ∀ ω₂, blockVerOp validPred₁ V₂ W₂ cs.1 cs.2 ω₂ =
          blockVerOp validPred₂ V₂' W₂' cs.1 cs.2 ω₂ := fun ω₂ => by
        ext φ x; simp only [blockVerOp_eq]; rw [ha.1]
        split_ifs with hp _ _
        · rcases ha.2 (ha.1.trans hp) with ⟨_, _, h3, h4⟩; rw [h3, h4]
        · rfl
        · rfl
        · rfl
      simp_rw [hb1, hb2]
      simp
  refine htri.trans (le_of_eq ?_)
  let e : (FullNoteBasis P Enc Sig lam × W) ≃
      (((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × (W × Vec (2 * P.m lam))) :=
    { toFun := fun p => (p.1.2, p.2, p.1.1)
      invFun := fun q => ((q.2.2, q.1), q.2.1)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  rw [sum_filter, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type (f := fun q :
      ((Fin (2 * P.m lam) → Enc.CT lam) × Sig.Sig lam) × (W × Vec (2 * P.m lam)) =>
        if badCS (e.symm q).1.2.1 (e.symm q).1.2.2 = true then ‖Φ.ofLp (e.symm q)‖ ^ 2 else 0)]
  refine sum_congr rfl fun cs _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hbad : badCS cs.1 cs.2 = true
  · simp only [hbad, ↓reduceIte]
    refine sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun x _ => ?_
    simp [e, hbad, singleNoteSlice]
  · simp only [hbad]
    symm
    exact sum_eq_zero fun w _ => sum_eq_zero fun x _ => by simp [e, hbad]

/-- Parameterized Full FQM verification oracle answering `FullVerQuery`. -/
noncomputable def genFullVerOracle {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    FullVerQuery P Enc Sig lam → Bool :=
  fun ⟨id, isV, x, c, σ⟩ =>
    if validPred c σ = true then
      if isV then subspaceOracle (orthComplement (Vfn id c)) x
      else subspaceOracle (orthComplement (Wfn id c)) x
    else false

theorem genFullVerOracle_apply {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    {lam : ℕ}
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam))
    (id : Fin (P.N lam - P.C lam)) (isV : Bool) (x : Vec (2 * P.m lam))
    (c : Fin (2 * P.m lam) → Enc.CT lam) (σ : Sig.Sig lam) :
    genFullVerOracle validPred Vfn Wfn (id, isV, x, c, σ) =
      if validPred c σ = true then
        if isV then subspaceOracle (orthComplement (Vfn id c)) x
        else subspaceOracle (orthComplement (Wfn id c)) x
      else false := by rfl

/-! ### Measurement PMF and real Bernoulli game helpers -/

/-- Classical measurement distribution of a deterministic function `f : α → β` applied to the
computational-basis measurement outcome of a unit quantum state `ψ : EuclideanSpace ℂ α`. -/
noncomputable def measureMapPMF {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) : PMF β :=
  ⟨fun b => ENNReal.ofReal (∑ a : α with f a = b, ‖ψ.ofLp a‖ ^ 2), by
    have hsum := hasSum_fintype (fun b : β => ENNReal.ofReal (∑ a : α with f a = b, ‖ψ.ofLp a‖ ^ 2))
    have h1 : (∑ b : β, ENNReal.ofReal (∑ a : α with f a = b, ‖ψ.ofLp a‖ ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
        Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => mem_univ _),
        ← EuclideanSpace.norm_sq_eq, hψ, one_pow, ENNReal.ofReal_one]
    rwa [h1] at hsum⟩

theorem measureMapPMF_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) (b : β) :
    measureMapPMF f ψ hψ b = ENNReal.ofReal (∑ a : α with f a = b, ‖ψ.ofLp a‖ ^ 2) := by rfl

theorem measureMapPMF_map_true_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) (pred : β → Bool) :
    (((measureMapPMF f ψ hψ).map pred) true).toReal =
      ∑ a : α with pred (f a) = true, ‖ψ.ofLp a‖ ^ 2 := by
  rw [PMF.map_apply, tsum_fintype]
  calc _ = (∑ b : β, ENNReal.ofReal
        (if pred b = true then ∑ a : α with f a = b, ‖ψ.ofLp a‖ ^ 2 else 0)).toReal := by
        congr 1
        refine sum_congr rfl fun b _ => ?_
        split_ifs with h1 h2 h2
        · exact measureMapPMF_apply f ψ hψ b
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
    _ = ∑ a : α with pred (f a) = true, ‖ψ.ofLp a‖ ^ 2 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by split_ifs <;> positivity),
          ENNReal.toReal_ofReal (sum_nonneg fun _ _ => by split_ifs <;> positivity)]
        rw [sum_filter (p := fun a => pred (f a) = true),
          ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun b _ => ?_
        by_cases hp : pred b = true
        · simp only [hp, ↓reduceIte]
          refine sum_congr rfl fun a ha => ?_
          rw [(mem_filter.mp ha).2, hp]; simp
        · simp only [hp]
          symm
          refine sum_eq_zero fun a ha => ?_
          rw [(mem_filter.mp ha).2]; simp [hp]

/-- Turn a real probability `p ∈ [0, 1]` into a `Game = PMF Bool` with `succProbability = p`. -/
noncomputable def bernoulliOfReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Game :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have h := hasSum_fintype
      (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    rwa [hsum] at h⟩

theorem bernoulliOfReal_true_toReal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((bernoulliOfReal p h0 h1) true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal h0

/-! ### Full FQM hybrid game distributions (`h0`, `h1`, `h1'`, `h2`) -/

/-- Hybrid plaintext selector at CPA step `s` (`0 ≤ s ≤ 2 * m * m_notes`): positions `(idx, r)`
with `isAdv idx = false` and linear index `idx * m_notes + r < s` encrypt `junk r idx`, and all
other positions encrypt `realVec r idx`. -/
def hybridPlaintext {m m_notes : ℕ} (s : ℕ) (isAdv : Fin (2 * m) → Bool)
    (realVec junk : Fin m_notes → Fin (2 * m) → Vec (2 * m))
    (r : Fin m_notes) (idx : Fin (2 * m)) : Vec (2 * m) :=
  if isAdv idx = true then realVec r idx
  else if idx.1 * m_notes + r.1 < s then junk r idx
  else realVec r idx

theorem hybridPlaintext_eq {m m_notes : ℕ} (s : ℕ) (isAdv : Fin (2 * m) → Bool)
    (realVec junk : Fin m_notes → Fin (2 * m) → Vec (2 * m))
    (r : Fin m_notes) (idx : Fin (2 * m)) :
    hybridPlaintext s isAdv realVec junk r idx =
      if isAdv idx = true then realVec r idx
      else if idx.1 * m_notes + r.1 < s then junk r idx
      else realVec r idx := by rfl

/-- Counterfeiting win probability on a fixed instance for parameterized `(validPred, Vfn, Wfn)`. -/
noncomputable def fullCounterfeitInstWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) : ℝ :=
  let O := genFullVerOracle validPred Vfn Wfn
  let Φ := runValue phaseStep (A.U lam view)
    (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O (A.T lam)
  genFullCounterfeitProb (m_notes := A.m_notes lam)
    (fun _ => validPred)
    (fun k => Vfn (A.ids lam view k))
    (fun k => Wfn (A.ids lam view k))
    (reassocFullCounterfeit Φ)

theorem fullCounterfeitInstWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    fullCounterfeitInstWin A lam view bv validPred Vfn Wfn =
      genFullCounterfeitProb (m_notes := A.m_notes lam)
        (fun _ => validPred)
        (fun k => Vfn (A.ids lam view k))
        (fun k => Wfn (A.ids lam view k))
        (reassocFullCounterfeit (runValue phaseStep (A.U lam view)
          (A.E lam view (multiSubspaceState (fun r => (bv r).A)))
          (genFullVerOracle validPred Vfn Wfn) (A.T lam))) := by rfl

/-- Sabotage win probability on a fixed instance for parameterized `(validPred, Vfn, Wfn)`. -/
noncomputable def fullSabInstWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) : ℝ :=
  let O := genFullVerOracle validPred Vfn Wfn
  let Φ := runValue phaseStep (A.U lam view)
    (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O (A.T lam)
  genFullSabProb validPred
    (Vfn (A.id₁ lam view)) (Wfn (A.id₁ lam view))
    (Vfn (A.id₂ lam view)) (Wfn (A.id₂ lam view))
    (reassocFullSab Φ)

theorem fullSabInstWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    fullSabInstWin A lam view bv validPred Vfn Wfn =
      genFullSabProb validPred
        (Vfn (A.id₁ lam view)) (Wfn (A.id₁ lam view))
        (Vfn (A.id₂ lam view)) (Wfn (A.id₂ lam view))
        (reassocFullSab (runValue phaseStep (A.U lam view)
          (A.E lam view (multiSubspaceState (fun r => (bv r).A)))
          (genFullVerOracle validPred Vfn Wfn) (A.T lam))) := by rfl

theorem fullCounterfeitInstWin_nonneg {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    0 ≤ fullCounterfeitInstWin A lam view bv validPred Vfn Wfn :=
  genFullCounterfeitProb_nonneg _ _ _ _

theorem fullCounterfeitInstWin_le_one {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    fullCounterfeitInstWin A lam view bv validPred Vfn Wfn ≤ 1 := by
  refine (genFullCounterfeitProb_le_norm_sq _ _ _ _).trans (le_of_eq ?_)
  rw [reassocFullCounterfeit.norm_map, norm_runValue, (A.E lam view).norm_map,
    norm_multiSubspaceState, one_pow]

theorem fullSabInstWin_nonneg {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    0 ≤ fullSabInstWin A lam view bv validPred Vfn Wfn :=
  genFullSabProb_nonneg _ _ _ _ _ _

theorem fullSabInstWin_le_one {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (view : FullAdvView P Enc Sig A.m_notes lam)
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (validPred : (Fin (2 * P.m lam) → Enc.CT lam) → Sig.Sig lam → Bool)
    (Vfn Wfn : Fin (P.N lam - P.C lam) → (Fin (2 * P.m lam) → Enc.CT lam) →
      SubspaceZ2 (2 * P.m lam)) :
    fullSabInstWin A lam view bv validPred Vfn Wfn ≤ 1 := by
  refine (genFullSabProb_le_norm_sq _ _ _ _ _ _).trans (le_of_eq ?_)
  rw [reassocFullSab.norm_map, norm_runValue, (A.E lam view).norm_map,
    norm_multiSubspaceState, one_pow]

/-- Exact match between `h0` counterfeiting win probability and
`(fullFQM P Enc Sig).counterfeitWinProb`. -/
theorem fullCounterfeitInstWin_h0_eq_scheme {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (c : Fin (A.m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam)
    (σ : Fin (A.m_notes lam) → Sig.Sig lam) :
    let view : FullAdvView P Enc Sig A.m_notes lam :=
      (mkCorruptedSVKs pk sk encKeys I_all J_all, fun r => (c r, σ r))
    let honestSVKs := mkHonestSVKs pk sk encKeys I_all J_all
    let O := genFullVerOracle (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id))
    let Φ := runValue phaseStep (A.U lam view)
      (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O (A.T lam)
    fullCounterfeitInstWin A lam view bv (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id)) =
    (fullFQM P Enc Sig).counterfeitWinProb lam (P.N lam) (A.m_notes lam) (A.u lam)
      (fun k => honestSVKs (A.ids lam view k)) (reassocFullCounterfeit Φ) := by
  intro view honestSVKs O Φ
  have hcw := FQMScheme.counterfeitWinProb_eq (fullFQM P Enc Sig) lam (P.N lam)
    (A.m_notes lam) (A.u lam) (fun k => honestSVKs (A.ids lam view k)) (reassocFullCounterfeit Φ)
  refine Eq.trans ?_ hcw.symm
  unfold fullCounterfeitInstWin
  rw [genFullCounterfeitProb_eq]
  refine sum_congr rfl fun ω _ => ?_
  have hop : ∀ k (hk : k ≤ A.u lam),
      genFullVerMultiOpAux (W := FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)
        (fun _ => Sig.verify lam pk)
        (fun j => fullVerSubspaceV (honestSVKs (A.ids lam view j)))
        (fun j => fullVerSubspaceW (honestSVKs (A.ids lam view j))) ω k hk =
      (fullFQM P Enc Sig).verMultiOpAux lam (P.N lam) (A.u lam)
        (fun j => honestSVKs (A.ids lam view j)) ω k hk := by
    intro k hk
    induction k with
    | zero =>
      rw [genFullVerMultiOpAux_zero]
      exact (FQMScheme.verMultiOpAux_zero (fullFQM P Enc Sig) lam (P.N lam) (A.u lam)
        (fun j => honestSVKs (A.ids lam view j)) ω).symm
    | succ k ih =>
      have hs := FQMScheme.verMultiOpAux_succ (W := FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)
        (fullFQM P Enc Sig) lam (P.N lam) (A.u lam)
        (fun j => honestSVKs (A.ids lam view j)) ω k hk
      refine Eq.trans ?_ hs.symm
      rw [genFullVerMultiOpAux_succ, ih (Nat.le_of_succ_le hk)]
      congr 2
      have hpk : (honestSVKs (A.ids lam view ⟨k, hk⟩)).pk = pk :=
        mkHonestSVKs_pk pk sk encKeys I_all J_all _
      rw [← hpk]
      exact genFullVerOp_eq_fullVerOp (honestSVKs (A.ids lam view ⟨k, hk⟩)) _
  have hm := FQMScheme.verMultiOp_eq (W := FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)
    (fullFQM P Enc Sig) lam (P.N lam) (A.u lam) (fun j => honestSVKs (A.ids lam view j)) ω
  have hgm := genFullVerMultiOp_eq (W := FullVerQuery P Enc Sig lam × Bool × A.W₀ lam)
    (fun _ => Sig.verify lam pk)
    (fun j => fullVerSubspaceV (honestSVKs (A.ids lam view j)))
    (fun j => fullVerSubspaceW (honestSVKs (A.ids lam view j))) ω
  change ‖genFullVerMultiOp (fun _ => Sig.verify lam pk)
      (fun j => fullVerSubspaceV (honestSVKs (A.ids lam view j)))
      (fun j => fullVerSubspaceW (honestSVKs (A.ids lam view j))) ω
      (reassocFullCounterfeit Φ)‖ ^ 2 = _
  rw [hgm, hop (A.u lam) le_rfl]
  exact congrArg (fun L => ‖L (reassocFullCounterfeit Φ)‖ ^ 2) hm.symm

/-- Exact match between `h0` sabotage win probability and `(fullFQM P Enc Sig).sabotageWinProb`. -/
theorem fullSabInstWin_h0_eq_scheme {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ)
    (pk : Sig.PK lam) (sk : Sig.SK lam)
    (encKeys : Fin (2 * P.m lam) → Enc.Key lam)
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin (A.m_notes lam) → BanknoteVectors (P.m lam))
    (c : Fin (A.m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam)
    (σ : Fin (A.m_notes lam) → Sig.Sig lam) :
    let view : FullAdvView P Enc Sig A.m_notes lam :=
      (mkCorruptedSVKs pk sk encKeys I_all J_all, fun r => (c r, σ r))
    let honestSVKs := mkHonestSVKs pk sk encKeys I_all J_all
    let O := genFullVerOracle (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id))
    let Φ := runValue phaseStep (A.U lam view)
      (A.E lam view (multiSubspaceState (fun r => (bv r).A))) O (A.T lam)
    fullSabInstWin A lam view bv (Sig.verify lam pk)
      (fun id => fullVerSubspaceV (honestSVKs id))
      (fun id => fullVerSubspaceW (honestSVKs id)) =
    (fullFQM P Enc Sig).sabotageWinProb lam (P.N lam)
      (honestSVKs (A.id₁ lam view)) (honestSVKs (A.id₂ lam view)) (reassocFullSab Φ) := by
  intro view honestSVKs O Φ
  have hsw := FQMScheme.sabotageWinProb_eq (fullFQM P Enc Sig) lam (P.N lam)
    (honestSVKs (A.id₁ lam view)) (honestSVKs (A.id₂ lam view)) (reassocFullSab Φ)
  refine Eq.trans ?_ hsw.symm
  unfold fullSabInstWin genFullSabProb
  refine sum_congr rfl fun ω₁ _ => sum_congr rfl fun ω₂ _ => ?_
  have h1 := genFullVerOp_eq_fullVerOp (honestSVKs (A.id₁ lam view)) ω₁
  have h2 := genFullVerOp_eq_fullVerOp (honestSVKs (A.id₂ lam view)) ω₂
  have hpk1 : (honestSVKs (A.id₁ lam view)).pk = pk :=
    mkHonestSVKs_pk pk sk encKeys I_all J_all _
  have hpk2 : (honestSVKs (A.id₂ lam view)).pk = pk :=
    mkHonestSVKs_pk pk sk encKeys I_all J_all _
  rw [hpk1] at h1; rw [hpk2] at h2
  rw [h1, h2]; rfl

/-- Full FQM experiment PMF at CPA hybrid step `s` (`0 ≤ s ≤ 2 * m * m_notes`), yielding a `Game`
by evaluating a real-valued instance winning probability `winFn ∈ [0, 1]` via `bernoulliOfReal`. -/
noncomputable def fullExpGame {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (lam s : ℕ)
    (winFn :
      Sig.PK lam → Sig.SK lam →
      (Fin (2 * P.m lam) → Enc.Key lam) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) →
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) →
      (Fin (m_notes lam) → Sig.Sig lam) → ℝ)
    (hwin_nn : ∀ pk sk ek I J bv c σ, 0 ≤ winFn pk sk ek I J bv c σ)
    (hwin_le : ∀ pk sk ek I J bv c σ, winFn pk sk ek I J bv c σ ≤ 1) : Game :=
  have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
  (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
    (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
      (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
        (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
          (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
            banknoteVectorsPMF (P.m lam)).bind fun bv =>
              (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) → Vec (2 * P.m lam))).bind
                fun junk =>
                  (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                    Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                      Enc.enc lam (encKeys idx)
                        (hybridPlaintext s (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                          (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                    (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                      Sig.sign lam sk (c r)).bind fun σ =>
                        bernoulliOfReal (winFn pk sk encKeys I_all J_all bv c σ)
                          (hwin_nn pk sk encKeys I_all J_all bv c σ)
                          (hwin_le pk sk encKeys I_all J_all bv c σ)

/-- Recorded-subspace `V` for banknote `r` matched by `findNoteIdx validCs c`. -/
def recSubspaceV {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  match findNoteIdx validCs c with
  | some r => userSubspaceV ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
  | none => ⊥

theorem recSubspaceV_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    recSubspaceV (P := P) (Enc := Enc) I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r => userSubspaceV ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
      | none => ⊥ := by rfl

/-- Recorded-subspace `W` for banknote `r` matched by `findNoteIdx validCs c`. -/
def recSubspaceW {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    SubspaceZ2 (2 * P.m lam) :=
  match findNoteIdx validCs c with
  | some r => userSubspaceW ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
  | none => ⊥

theorem recSubspaceW_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {lam m_notes : ℕ}
    (I_all J_all : Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))
    (bv : Fin m_notes → BanknoteVectors (P.m lam))
    (validCs : Fin m_notes → Fin (2 * P.m lam) → Enc.CT lam)
    (id : Fin (P.N lam - P.C lam)) (c : Fin (2 * P.m lam) → Enc.CT lam) :
    recSubspaceW (P := P) (Enc := Enc) I_all J_all bv validCs id c =
      match findNoteIdx validCs c with
      | some r => userSubspaceW ((bv r).toSimpleMSK I_all J_all) ⟨id.1, by omega⟩
      | none => ⊥ := by rfl

theorem fullExpGame_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (m_notes : ℕ → ℕ) (lam s : ℕ)
    (winFn :
      Sig.PK lam → Sig.SK lam →
      (Fin (2 * P.m lam) → Enc.Key lam) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam)) →
      (Fin (m_notes lam) → BanknoteVectors (P.m lam)) →
      (Fin (m_notes lam) → Fin (2 * P.m lam) → Enc.CT lam) →
      (Fin (m_notes lam) → Sig.Sig lam) → ℝ)
    (hwin_nn : ∀ pk sk ek I J bv c σ, 0 ≤ winFn pk sk ek I J bv c σ)
    (hwin_le : ∀ pk sk ek I J bv c σ, winFn pk sk ek I J bv c σ ≤ 1) :
    fullExpGame m_notes lam s winFn hwin_nn hwin_le =
      have : Nonempty (Fin (P.m lam)) := ⟨⟨0, P.m_pos lam⟩⟩
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * P.m lam) => Enc.keygen lam).bind fun encKeys =>
          (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun I_all =>
            (uniformOfFintype (Fin (P.N lam) → Fin (P.t lam) → Fin (P.m lam))).bind fun J_all =>
              (Cslib.Probability.PMF.pi fun _ : Fin (m_notes lam) =>
                banknoteVectorsPMF (P.m lam)).bind fun bv =>
                  (uniformOfFintype (Fin (m_notes lam) → Fin (2 * P.m lam) →
                      Vec (2 * P.m lam))).bind fun junk =>
                      (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                        Cslib.Probability.PMF.pi fun idx : Fin (2 * P.m lam) =>
                          Enc.enc lam (encKeys idx)
                            (hybridPlaintext s (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) I_all J_all)
                              (fun r' => (bv r').realVec) junk r idx)).bind fun c =>
                        (Cslib.Probability.PMF.pi fun r : Fin (m_notes lam) =>
                          Sig.sign lam sk (c r)).bind fun σ =>
                            bernoulliOfReal (winFn pk sk encKeys I_all J_all bv c σ)
                              (hwin_nn pk sk encKeys I_all J_all bv c σ)
                              (hwin_le pk sk encKeys I_all J_all bv c σ) := by rfl

/-- Real Full FQM (`h0`) expected counterfeiting win probability (`main.tex:639`). -/
noncomputable def fullH0CounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam 0
    (fun pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (Sig.verify lam pk)
        (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
        (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH0CounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    fullH0CounterfeitWin A lam =
      (succProbability (fullExpGame A.m_notes lam 0
        (fun pk sk ek I J bv c σ =>
          fullCounterfeitInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (Sig.verify lam pk)
            (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
            (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h1` expected counterfeiting win probability (`main.tex:640`): rejects any `(c, σ)`
whose ciphertext tuple `c` does not match one of the `m_notes` minted banknotes. -/
noncomputable def fullH1CounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam 0
    (fun pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
        (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH1CounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    fullH1CounterfeitWin A lam =
      (succProbability (fullExpGame A.m_notes lam 0
        (fun pk sk ek I J bv c σ =>
          fullCounterfeitInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
            (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h1'` (step `s`) expected counterfeiting win probability: uses recorded subspaces
`recSubspaceV/W` via `findNoteIdx`, with `s` ciphertext positions replaced by junk (`s = 0` is
`h1'`, `s = 2 * m * m_notes` is `h2` (`main.tex:641`)). -/
noncomputable def fullH1'StepCounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam s : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam s
    (fun pk sk ek I J bv c σ =>
      fullCounterfeitInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH1'StepCounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam s : ℕ) :
    fullH1'StepCounterfeitWin A lam s =
      (succProbability (fullExpGame A.m_notes lam s
        (fun pk sk ek I J bv c σ =>
          fullCounterfeitInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (recSubspaceV (P := P) (Enc := Enc) I J bv c)
            (recSubspaceW (P := P) (Enc := Enc) I J bv c))
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullCounterfeitInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h2` expected counterfeiting win probability (`main.tex:641`). -/
noncomputable def fullH2CounterfeitWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) : ℝ :=
  fullH1'StepCounterfeitWin A lam (2 * P.m lam * A.m_notes lam)

theorem fullH2CounterfeitWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ) :
    fullH2CounterfeitWin A lam =
      fullH1'StepCounterfeitWin A lam (2 * P.m lam * A.m_notes lam) := by rfl

/-- Real Full FQM (`h0`) expected sabotage win probability (`main.tex:639`). -/
noncomputable def fullH0SabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam 0
    (fun pk sk ek I J bv c σ =>
      fullSabInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (Sig.verify lam pk)
        (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
        (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH0SabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH0SabWin A lam =
      (succProbability (fullExpGame A.m_notes lam 0
        (fun pk sk ek I J bv c σ =>
          fullSabInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (Sig.verify lam pk)
            (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
            (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h1` expected sabotage win probability (`main.tex:640`). -/
noncomputable def fullH1SabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam 0
    (fun pk sk ek I J bv c σ =>
      fullSabInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
        (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH1SabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH1SabWin A lam =
      (succProbability (fullExpGame A.m_notes lam 0
        (fun pk sk ek I J bv c σ =>
          fullSabInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (fun id => fullVerSubspaceV (mkHonestSVKs pk sk ek I J id))
            (fun id => fullVerSubspaceW (mkHonestSVKs pk sk ek I J id)))
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h1'` (step `s`) expected sabotage win probability. -/
noncomputable def fullH1'StepSabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam s : ℕ) : ℝ :=
  (succProbability (fullExpGame A.m_notes lam s
    (fun pk sk ek I J bv c σ =>
      fullSabInstWin A lam
        (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
        (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
        (recSubspaceV (P := P) (Enc := Enc) I J bv c)
        (recSubspaceW (P := P) (Enc := Enc) I J bv c))
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
    (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ)

theorem fullH1'StepSabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam s : ℕ) :
    fullH1'StepSabWin A lam s =
      (succProbability (fullExpGame A.m_notes lam s
        (fun pk sk ek I J bv c σ =>
          fullSabInstWin A lam
            (mkCorruptedSVKs pk sk ek I J, fun r => (c r, σ r)) bv
            (fun c' σ' => Sig.verify lam pk c' σ' && (findNoteIdx c c').isSome)
            (recSubspaceV (P := P) (Enc := Enc) I J bv c)
            (recSubspaceW (P := P) (Enc := Enc) I J bv c))
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_nonneg A lam _ _ _ _ _)
        (fun _ _ _ _ _ _ _ _ => fullSabInstWin_le_one A lam _ _ _ _ _)) : ℝ) := by rfl

/-- Hybrid `h2` expected sabotage win probability (`main.tex:641`). -/
noncomputable def fullH2SabWin {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) : ℝ :=
  fullH1'StepSabWin A lam (2 * P.m lam * A.m_notes lam)

theorem fullH2SabWin_eq {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH2SabWin A lam =
      fullH1'StepSabWin A lam (2 * P.m lam * A.m_notes lam) := by rfl

end Papers.arxiv_2110_09733
