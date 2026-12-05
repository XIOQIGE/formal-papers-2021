module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import Papers.arxiv_2102_02403.SpectralDiscretization

import Mathlib.Tactic

/-!
# Closed-Loop Stability Set, Lyapunov Gramians, and Smooth Sylvester Inversion

This module formalizes the stability set `\mathbb{K}`, Lyapunov equations, `\mathcal{H}_2` cost
representation, and smooth additive Sylvester inversion from Sections II-C and III-A of Nandini
Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.InStabilitySetOpen`, `Papers.arxiv_2102_02403.InStabilitySet`,
  `Papers.arxiv_2102_02403.isOpen_isHurwitzStable`,
  `Papers.arxiv_2102_02403.isOpen_inStabilitySetOpen`: closed-loop stability sets
  `\mathbb{K}_{open}` and `\mathbb{K}` and openness of Hurwitz stability via
  `Matrix.isOpen_isHurwitzPencil`.
- `Papers.arxiv_2102_02403.closedLoopOutputGram`, `Papers.arxiv_2102_02403.scriptC`,
  `Papers.arxiv_2102_02403.lyapunovP`, `Papers.arxiv_2102_02403.lyapunovL`,
  `Papers.arxiv_2102_02403.lyapunovP_spec`, `Papers.arxiv_2102_02403.lyapunovL_spec`:
  observability and controllability Gramians `P` and `L` via
  `Matrix.infiniteControllabilityGramian`.
- `Papers.arxiv_2102_02403.h2Cost`, `Papers.arxiv_2102_02403.h2Cost_eq_trace_C_L_CT`:
  `\mathcal{H}_2` cost `J = \mathrm{Tr}(\mathcal{B}_w^T P \mathcal{B}_w) =
  \mathrm{Tr}(\mathcal{C} L \mathcal{C}^T)`.
- `Papers.arxiv_2102_02403.lyapunovRightSolve`,
  `Papers.arxiv_2102_02403.contDiffAt_lyapunovRightSolve`,
  `Papers.arxiv_2102_02403.fderiv_lyapunovRightSolve_comp_apply`: smooth (`ContDiffAt ℝ n`)
  and Fréchet-differentiable additive Lyapunov inverse solver.

## Source correspondence

- `` (eq. `(18)`), `` (eq. `(19)`), `` (eq. `(20)`),
  `` (eq. `(21)`)
- Stability set `\mathbb{K}` (``, eq. `(24)`)

## Formalization Notes

In eqs. `(18a)`, `(20)`, and `(21)`, the source uses `\mathcal{B}` as shorthand for
`\mathcal{B}_w = M B_w` in the controllability Gramian and `\mathcal{H}_2` trace. We parameterize
`lyapunovL` and `h2Cost` by `plant.Bw` (`scriptBw`) and prove the `plant.Bw = plant.B`
specialization in `GradientH2.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder ContDiff Topology

/-! ### 1. Closed-Loop Stability Set and Openness -/

section StabilitySet

/-- Interior closed-loop stability predicate requiring `0 < \tau_o` and Hurwitz stability of
`A_{cl}(K, \tau_o, c)`. -/
def InStabilitySetOpen {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ) : Prop :=
  0 < p.2.1 ∧ (closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2).IsHurwitzStable

theorem inStabilitySetOpen_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ) :
    InStabilitySetOpen (N := N) plant T p =
      (0 < p.2.1 ∧ (closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2).IsHurwitzStable) := rfl

theorem inStabilitySetOpen_iff {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    InStabilitySetOpen (N := N) plant T (K, tauO, c) ↔
      0 < tauO ∧ (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable :=
  Iff.rfl

/-- Physical closed-loop stability set adding `0 ≤ c ≤ 1` to `InStabilitySetOpen`. -/
def InStabilitySet {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ) : Prop :=
  InStabilitySetOpen (N := N) plant T p ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1

theorem inStabilitySet_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ) :
    InStabilitySet (N := N) plant T p =
      (InStabilitySetOpen (N := N) plant T p ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1) := rfl

theorem inStabilitySet_iff {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    InStabilitySet (N := N) plant T (K, tauO, c) ↔
      0 < tauO ∧ (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable ∧
        0 ≤ c ∧ c ≤ 1 := by
  simp [InStabilitySet, InStabilitySetOpen, and_assoc]

/-- Bridge between `Matrix.IsHurwitzStable M` and
`Matrix.IsHurwitzPencil 1 (M.map Complex.ofReal)`. -/
theorem isHurwitzStable_iff_isHurwitzPencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔
      Matrix.IsHurwitzPencil (1 : Matrix ι ι ℂ) (M.map Complex.ofReal) := by
  rw [Matrix.isHurwitzPencil_iff, and_iff_right isUnit_one]
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h s hsre
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    have hmul := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rcases hmul with ⟨v, hv0, hv⟩
    have heig : (M.map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
      have hv' : (s • (1 : Matrix ι ι ℂ)) *ᵥ v - (M.map Complex.ofReal) *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec] using hv
      have hs1 : (s • (1 : Matrix ι ι ℂ)) *ᵥ v = s • v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hs1, sub_eq_zero] at hv'
      exact hv'.symm
    have hneg := h s v hv0 heig
    linarith
  · intro h s v hv0 heig
    by_contra hs
    rw [not_lt] at hs
    have hu := h s hs
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
    apply hu
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
    have hs1 : (s • (1 : Matrix ι ι ℂ)) *ᵥ v = s • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, hs1]
    exact sub_eq_zero.mpr heig.symm

/-- Openness of the set of real Hurwitz-stable matrices under any finite index type. -/
theorem isOpen_isHurwitzStable (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {M : Matrix ι ι ℝ | M.IsHurwitzStable} := by
  have hmap : Continuous (fun M : Matrix ι ι ℝ ↦
      ((1 : Matrix ι ι ℂ), M.map Complex.ofReal)) := by
    refine Continuous.prodMk continuous_const ?_
    refine continuous_matrix fun i j ↦ ?_
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_id))
  have hpre : {M : Matrix ι ι ℝ | M.IsHurwitzStable} =
      (fun M : Matrix ι ι ℝ ↦ ((1 : Matrix ι ι ℂ), M.map Complex.ofReal)) ⁻¹'
        {q | Matrix.IsHurwitzPencil q.1 q.2} := by
    ext M
    exact isHurwitzStable_iff_isHurwitzPencil M
  rw [hpre]
  exact Matrix.isOpen_isHurwitzPencil.preimage hmap

/-- Continuity of `closedLoopMat` on `{p | p.2.1 ≠ 0}` in `Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ`. -/
theorem continuousOn_closedLoopMat {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn) :
    ContinuousOn (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
      closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2)
      {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
  have hpi : ∀ idx₁ idx₂ : DiscIdx N n,
      ContinuousOn (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2 idx₁ idx₂)
        {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
    intro idx₁ idx₂
    have heq : Set.EqOn
        (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
          closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2 idx₁ idx₂)
        (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
          (((1 / p.2.1) • lambdaMat N n + barA N plant.A -
            scriptB N plant.B * tildeC (N := N) T p.1 p.2.2) :
            Matrix (DiscIdx N n) (DiscIdx N n) ℝ) idx₁ idx₂)
        {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} := by
      intro p hp
      dsimp only
      rw [closedLoopMat_eq_lemma1 hN plant T p.1 hp p.2.2]
    refine ContinuousOn.congr ?_ heq
    have htau_cont : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ p.2.1) :=
      continuous_fst.comp continuous_snd
    have hc_cont : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ p.2.2) :=
      continuous_snd.comp continuous_snd
    have hK_cont : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ p.1) :=
      continuous_fst
    have hinv_tau : ContinuousOn (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ 1 / p.2.1)
        {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
      continuousOn_const.div htau_cont.continuousOn (fun _ hp ↦ hp)
    have hlam : ContinuousOn (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        (1 / p.2.1) * lambdaMat N n idx₁ idx₂ + barA N plant.A idx₁ idx₂)
        {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
      (hinv_tau.mul continuousOn_const).add continuousOn_const
    have hnd : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        ndMat N n p.2.2) := by
      refine continuous_matrix fun ⟨i, a⟩ b ↦ ?_
      simp only [ndMat_apply, nuVec_def, Matrix.mulVec, dotProduct]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hc_cont.pow _)
      · simp [hab, continuous_const]
    have hKij : ∀ i j, Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ p.1 i j) :=
      fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp hK_cont)
    have htildeC : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        tildeC (N := N) T p.1 p.2.2) := by
      refine continuous_matrix fun i q ↦ ?_
      simp only [tildeC_def, gainInter_def, gainIntra_def, Matrix.add_apply, Matrix.mul_apply,
        Matrix.hadamard_apply, Matrix.transpose_apply]
      refine Continuous.add ?_ ?_
      · exact continuous_finsetSum _ fun j _ ↦
          ((hKij i j).mul continuous_const).mul
            ((continuous_apply j).comp ((continuous_apply q).comp hnd))
      · exact continuous_finsetSum _ fun j _ ↦
          ((hKij i j).mul continuous_const).mul continuous_const
    have hBC : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        (scriptB N plant.B * tildeC (N := N) T p.1 p.2.2) idx₁ idx₂) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((continuous_apply idx₂).comp ((continuous_apply k).comp htildeC))
    exact hlam.sub hBC.continuousOn
  exact continuousOn_pi.2 fun idx₁ ↦ continuousOn_pi.2 fun idx₂ ↦ hpi idx₁ idx₂

/-- Openness of the interior stability set in `Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ`. -/
theorem isOpen_inStabilitySetOpen {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    (plant : CpsPlant n m r) (T : CyberTopology n m ncn) :
    IsOpen
      {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | InStabilitySetOpen (N := N) plant T p} := by
  have h1 : IsOpen {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hsub : {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | 0 < p.2.1} ⊆
      {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | p.2.1 ≠ 0} := fun _ hp ↦ ne_of_gt hp
  have hcont : ContinuousOn
      (fun p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦
        closedLoopMat (N := N) plant T p.1 p.2.1 p.2.2)
      {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ | 0 < p.2.1} :=
    (continuousOn_closedLoopMat hN plant T).mono hsub
  exact hcont.isOpen_inter_preimage h1 (isOpen_isHurwitzStable (DiscIdx N n))

/-- Stability along small perturbations `K + t • dK` in a neighborhood of `t = 0`. -/
theorem eventually_inStabilitySetOpen_add_smul {N n m r ncn : ℕ} (hN : 2 ≤ N)
    [NeZero N] (plant : CpsPlant n m r) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hstar : InStabilitySetOpen (N := N) plant T (K, tauO, c))
    (dK : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      InStabilitySetOpen (N := N) plant T (K + t • dK, tauO, c) := by
  have hcont : Continuous (fun t : ℝ ↦ (K + t • dK, tauO, c)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hmem : {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ |
      InStabilitySetOpen (N := N) plant T p} ∈ 𝓝 (K + (0 : ℝ) • dK, tauO, c) := by
    simpa using (isOpen_inStabilitySetOpen hN plant T).mem_nhds hstar
  exact hcont.continuousAt.preimage_mem_nhds hmem

end StabilitySet

/-! ### 2. Lyapunov Equations and `\mathcal{H}_2` Cost -/

section LyapunovAndCost

/-- The `\tilde{C}(K, c)`-weighted state matrix `Q_{cl} = \tilde{Q} + \tilde{C}^T R \tilde{C}`
appearing on the right-hand side of the observability Lyapunov equation. -/
noncomputable def closedLoopOutputGram {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) : Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  tildeQ N wts.Q + (tildeC T K c)ᵀ * wts.R * tildeC T K c

theorem closedLoopOutputGram_def {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    closedLoopOutputGram (N := N) wts T K c =
      tildeQ N wts.Q + (tildeC T K c)ᵀ * wts.R * tildeC T K c := rfl

/-- Augmented output matrix `\mathcal{C} = [M^T Q^{1/2}; -R^{1/2} \tilde{C}]^T`, satisfying
`\mathcal{C}^T \mathcal{C} = \tilde{Q} + \tilde{C}^T R \tilde{C}`. -/
noncomputable def scriptC {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) : Matrix (Fin n ⊕ Fin m) (DiscIdx N n) ℝ :=
  Matrix.of fun i q ↦ match i with
    | Sum.inl a => (CFC.sqrt wts.Q * (liftM N n)ᵀ) a q
    | Sum.inr a => -(CFC.sqrt wts.R * tildeC T K c) a q

theorem scriptC_def {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    scriptC (N := N) wts T K c =
      Matrix.of fun i q ↦ match i with
        | Sum.inl a => (CFC.sqrt wts.Q * (liftM N n)ᵀ) a q
        | Sum.inr a => -(CFC.sqrt wts.R * tildeC T K c) a q := rfl

theorem scriptC_transpose_mul_self {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    (scriptC (N := N) wts T K c)ᵀ * scriptC (N := N) wts T K c =
      closedLoopOutputGram (N := N) wts T K c := by
  have hQsq : CFC.sqrt wts.Q * (CFC.sqrt wts.Q)ᵀ = wts.Q :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt wts.Q_posSemidef
  have hQsymm : (CFC.sqrt wts.Q)ᵀ = CFC.sqrt wts.Q :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg wts.Q)).isHermitian.isSymm
  have hRsq : CFC.sqrt wts.R * (CFC.sqrt wts.R)ᵀ = wts.R :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt wts.R_posDef.posSemidef
  have hRsymm : (CFC.sqrt wts.R)ᵀ = CFC.sqrt wts.R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg wts.R)).isHermitian.isSymm
  have h1 : (liftM N n * CFC.sqrt wts.Q) * (CFC.sqrt wts.Q * (liftM N n)ᵀ) =
      tildeQ N wts.Q := by
    have hQ2 : CFC.sqrt wts.Q * CFC.sqrt wts.Q = wts.Q := by
      calc CFC.sqrt wts.Q * CFC.sqrt wts.Q
          = CFC.sqrt wts.Q * (CFC.sqrt wts.Q)ᵀ := by rw [hQsymm]
        _ = wts.Q := hQsq
    calc (liftM N n * CFC.sqrt wts.Q) * (CFC.sqrt wts.Q * (liftM N n)ᵀ)
        = liftM N n * (CFC.sqrt wts.Q * CFC.sqrt wts.Q) * (liftM N n)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = liftM N n * wts.Q * (liftM N n)ᵀ := by rw [hQ2]
  have h2 : ((tildeC (N := N) T K c)ᵀ * CFC.sqrt wts.R) *
        (CFC.sqrt wts.R * tildeC (N := N) T K c) =
      (tildeC (N := N) T K c)ᵀ * wts.R * tildeC (N := N) T K c := by
    have hR2 : CFC.sqrt wts.R * CFC.sqrt wts.R = wts.R := by
      calc CFC.sqrt wts.R * CFC.sqrt wts.R
          = CFC.sqrt wts.R * (CFC.sqrt wts.R)ᵀ := by rw [hRsymm]
        _ = wts.R := hRsq
    calc ((tildeC (N := N) T K c)ᵀ * CFC.sqrt wts.R) *
          (CFC.sqrt wts.R * tildeC (N := N) T K c)
        = (tildeC (N := N) T K c)ᵀ * (CFC.sqrt wts.R * CFC.sqrt wts.R) *
            tildeC (N := N) T K c := by simp only [Matrix.mul_assoc]
      _ = (tildeC (N := N) T K c)ᵀ * wts.R * tildeC (N := N) T K c := by rw [hR2]
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, scriptC, Matrix.of_apply]
  have hs1 : (∑ a : Fin n, (CFC.sqrt wts.Q * (liftM N n)ᵀ) a p *
        (CFC.sqrt wts.Q * (liftM N n)ᵀ) a q) =
      (liftM N n * CFC.sqrt wts.Q * (CFC.sqrt wts.Q * (liftM N n)ᵀ)) p q := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    calc (CFC.sqrt wts.Q * (liftM N n)ᵀ) a p
        = ((CFC.sqrt wts.Q * (liftM N n)ᵀ)ᵀ) p a := rfl
      _ = (liftM N n * (CFC.sqrt wts.Q)ᵀ) p a := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (liftM N n * CFC.sqrt wts.Q) p a := by rw [hQsymm]
  have hs2 : (∑ a : Fin m, -(CFC.sqrt wts.R * tildeC (N := N) T K c) a p *
        -(CFC.sqrt wts.R * tildeC (N := N) T K c) a q) =
      ((tildeC (N := N) T K c)ᵀ * CFC.sqrt wts.R *
        (CFC.sqrt wts.R * tildeC (N := N) T K c)) p q := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [neg_mul_neg]
    congr 1
    calc (CFC.sqrt wts.R * tildeC (N := N) T K c) a p
        = ((CFC.sqrt wts.R * tildeC (N := N) T K c)ᵀ) p a := rfl
      _ = ((tildeC (N := N) T K c)ᵀ * (CFC.sqrt wts.R)ᵀ) p a := by
            rw [Matrix.transpose_mul]
      _ = ((tildeC (N := N) T K c)ᵀ * CFC.sqrt wts.R) p a := by rw [hRsymm]
  rw [hs1, hs2, h1, h2]
  rfl

/-- Symmetry of `closedLoopOutputGram`. -/
theorem isSymm_closedLoopOutputGram {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    (closedLoopOutputGram (N := N) wts T K c).IsSymm := by
  rw [← scriptC_transpose_mul_self wts T K c]
  exact ((Matrix.posSemidef_conjTranspose_mul_self
    (scriptC (N := N) wts T K c)).isHermitian).isSymm

/-- Positive semidefiniteness of `closedLoopOutputGram`. -/
theorem posSemidef_closedLoopOutputGram {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) :
    (closedLoopOutputGram (N := N) wts T K c).PosSemidef := by
  rw [← scriptC_transpose_mul_self wts T K c]
  exact Matrix.posSemidef_conjTranspose_mul_self (scriptC (N := N) wts T K c)

/-- Observability Gramian solution `P` of `A_{cl}^T P + P A_{cl} = -(\tilde{Q} + \tilde{C}^T R
\tilde{C})`, constructed via `Matrix.infiniteControllabilityGramian A_{cl}^T (\mathcal{C}^T)`.
-/
noncomputable def lyapunovP {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) : Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  Matrix.infiniteControllabilityGramian
    (closedLoopMat (N := N) plant T K tauO c)ᵀ
    (scriptC (N := N) wts T K c)ᵀ

theorem lyapunovP_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    lyapunovP (N := N) wts T K tauO c =
      Matrix.infiniteControllabilityGramian
        (closedLoopMat (N := N) plant T K tauO c)ᵀ
        (scriptC (N := N) wts T K c)ᵀ := rfl

/-- Controllability Gramian solution `L` of `A_{cl} L + L A_{cl}^T = -\mathcal{B}_w
\mathcal{B}_w^T`, constructed via `Matrix.infiniteControllabilityGramian A_{cl} \mathcal{B}_w`.
-/
noncomputable def lyapunovL {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
  Matrix.infiniteControllabilityGramian
    (closedLoopMat (N := N) plant T K tauO c)
    (scriptBw N plant.Bw)

theorem lyapunovL_def {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    lyapunovL (N := N) plant T K tauO c =
      Matrix.infiniteControllabilityGramian
        (closedLoopMat (N := N) plant T K tauO c)
        (scriptBw N plant.Bw) := rfl

/-- Existence, uniqueness, symmetry, and PSD for `P` when `A_{cl}` is Hurwitz stable. -/
theorem lyapunovP_spec {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    let P := lyapunovP (N := N) wts T K tauO c
    let Acl := closedLoopMat (N := N) plant T K tauO c
    Aclᵀ * P + P * Acl = -closedLoopOutputGram (N := N) wts T K c ∧
    P.IsSymm ∧
    P.PosSemidef ∧
    (∀ P' : Matrix (DiscIdx N n) (DiscIdx N n) ℝ,
      Aclᵀ * P' + P' * Acl = -closedLoopOutputGram (N := N) wts T K c → P' = P) := by
  intro P Acl
  have hAclT : Aclᵀ.IsHurwitzStable := hAcl.transpose
  have hEq : Aclᵀ * P + P * Acl = -closedLoopOutputGram (N := N) wts T K c := by
    have hmul := hAclT.mul_infiniteControllabilityGramian_add_mul_transpose
      (scriptC (N := N) wts T K c)ᵀ
    have hsq := scriptC_transpose_mul_self (N := N) wts T K c
    simpa [P, lyapunovP, Matrix.transpose_transpose, hsq] using hmul
  have hSymm : P.IsSymm := Matrix.isSymm_infiniteControllabilityGramian _ _
  have hPsd : P.PosSemidef := Matrix.posSemidef_infiniteControllabilityGramian _ _
  refine ⟨hEq, hSymm, hPsd, fun P' hP' ↦ ?_⟩
  have hP'_sym : Aclᵀ * P' + P' * Aclᵀᵀ = Aclᵀ * P + P * Aclᵀᵀ := by
    simpa [Matrix.transpose_transpose] using hP'.trans hEq.symm
  exact hAclT.eq_of_mul_add_mul_transpose_eq hP'_sym

/-- Existence, uniqueness, symmetry, and PSD for `L` when `A_{cl}` is Hurwitz stable. -/
theorem lyapunovL_spec {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    let L := lyapunovL (N := N) plant T K tauO c
    let Acl := closedLoopMat (N := N) plant T K tauO c
    Acl * L + L * Aclᵀ = -(scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ) ∧
    L.IsSymm ∧
    L.PosSemidef ∧
    (∀ L' : Matrix (DiscIdx N n) (DiscIdx N n) ℝ,
      Acl * L' + L' * Aclᵀ = -(scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ) → L' = L) := by
  intro L Acl
  have hEq := hAcl.mul_infiniteControllabilityGramian_add_mul_transpose (scriptBw N plant.Bw)
  have hSymm : L.IsSymm := Matrix.isSymm_infiniteControllabilityGramian _ _
  have hPsd : L.PosSemidef := Matrix.posSemidef_infiniteControllabilityGramian _ _
  refine ⟨hEq, hSymm, hPsd, fun L' hL' ↦ ?_⟩
  exact hAcl.eq_of_mul_add_mul_transpose_eq (hL'.trans hEq.symm)

/-- Closed-loop `\mathcal{H}_2` cost
`J(K, \tau_o, c) = \mathrm{Tr}(\mathcal{B}_w^T P \mathcal{B}_w)`. -/
noncomputable def h2Cost {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) : ℝ :=
  ((scriptBw N plant.Bw)ᵀ * lyapunovP (N := N) wts T K tauO c * scriptBw N plant.Bw).trace

theorem h2Cost_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    h2Cost (N := N) wts T K tauO c =
      ((scriptBw N plant.Bw)ᵀ * lyapunovP (N := N) wts T K tauO c *
        scriptBw N plant.Bw).trace := rfl

/-- Dual `\mathcal{H}_2` cost representation `J = \mathrm{Tr}(\mathcal{C} L \mathcal{C}^T)`. -/
theorem h2Cost_eq_trace_C_L_CT {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    h2Cost (N := N) wts T K tauO c =
      (scriptC (N := N) wts T K c * lyapunovL (N := N) plant T K tauO c *
        (scriptC (N := N) wts T K c)ᵀ).trace := by
  have hP := (lyapunovP_spec wts T hAcl).1
  have hL := (lyapunovL_spec plant T hAcl).1
  set Acl := closedLoopMat (N := N) plant T K tauO c
  set P := lyapunovP (N := N) wts T K tauO c
  set L := lyapunovL (N := N) plant T K tauO c
  set Bw := scriptBw N plant.Bw
  set C := scriptC (N := N) wts T K c
  have htrace1 : (Bwᵀ * P * Bw).trace = (P * (Bw * Bwᵀ)).trace := by
    rw [Matrix.mul_assoc Bwᵀ P Bw, Matrix.trace_mul_comm Bwᵀ (P * Bw),
      ← Matrix.mul_assoc P Bw Bwᵀ]
  have htrace2 : (C * L * Cᵀ).trace = ((Cᵀ * C) * L).trace := by
    rw [Matrix.mul_assoc C L Cᵀ, Matrix.trace_mul_comm C (L * Cᵀ),
      Matrix.mul_assoc L Cᵀ C, Matrix.trace_mul_comm L (Cᵀ * C)]
  have hstep1 : (P * (Bw * Bwᵀ)).trace = -(P * (Acl * L + L * Aclᵀ)).trace := by
    have hL' : Bw * Bwᵀ = -(Acl * L + L * Aclᵀ) := by rw [hL, neg_neg]
    rw [hL', Matrix.mul_neg, Matrix.trace_neg]
  have hstep2 : (P * (Acl * L + L * Aclᵀ)).trace = ((Aclᵀ * P + P * Acl) * L).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
    have ht : (P * (L * Aclᵀ)).trace = ((Aclᵀ * P) * L).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [← Matrix.mul_assoc, ht, add_comm]
  rw [h2Cost, htrace1, hstep1, hstep2, hP, htrace2, scriptC_transpose_mul_self wts T K c]
  simp [Matrix.trace_neg]

end LyapunovAndCost

/-! ### 3. Additive Sylvester Solver and Smoothness -/

section SylvesterSmooth

open scoped Matrix.Norms.L2Operator

/-- Bilinear operator `M ↦ (X ↦ M * X + X * Mᵀ)` as a linear map. -/
def lyapunovRightLin (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →ₗ[ℝ] (Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) where
  toFun := fun M ↦ Matrix.sylvesterAddLinearMap M M
  map_add' := fun M₁ M₂ ↦ by
    ext X i j
    simp [Matrix.sylvesterAddLinearMap_apply, Matrix.add_mul, Matrix.mul_add,
      Matrix.transpose_add]
    ring
  map_smul' := fun c M ↦ by
    ext X i j
    simp [Matrix.sylvesterAddLinearMap_apply, Matrix.transpose_smul]
    ring

/-- Continuous linear map `(M, X) ↦ M * X + X * Mᵀ`. -/
noncomputable def lyapunovRightCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) :=
  ((LinearMap.toContinuousLinearMap :
      (Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) ≃ₗ[ℝ]
        (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ)).toLinearMap.comp
    (lyapunovRightLin ι)).toContinuousLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
theorem lyapunovRightCLM_apply (M X : Matrix ι ι ℝ) :
    lyapunovRightCLM ι M X = M * X + X * Mᵀ := by
  simp [lyapunovRightCLM, lyapunovRightLin]

/-- Injectivity/uniqueness of `M * X + X * Mᵀ = C` for Hurwitz-stable `M` implies
`IsUnit (lyapunovRightCLM ι M)`. -/
theorem isUnit_lyapunovRightCLM_of_isHurwitz {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    IsUnit (lyapunovRightCLM ι M) := by
  have hker : ∀ X : Matrix ι ι ℝ, M * X + X * Mᵀ = 0 → X = 0 :=
    fun X hX ↦ hM.eq_zero_of_mul_add_mul_transpose_eq_zero hX
  have htfae :
      Function.Bijective (Matrix.sylvesterAddLinearMap M M) ↔
        (∀ X : Matrix ι ι ℝ, M * X + X * Mᵀ = 0 → X = 0) := by
    have ht := Matrix.sylvesterAddLinearMap_bijective_tfae M M
    exact ⟨fun h ↦ ht.out 1 4 |>.mp h, fun h ↦ ht.out 4 1 |>.mp h⟩
  have hbij : Function.Bijective (Matrix.sylvesterAddLinearMap M M) := htfae.mpr hker
  have heq : lyapunovRightCLM ι M =
      Module.End.toContinuousLinearMap (Matrix ι ι ℝ)
        (Matrix.sylvesterAddLinearMap M M) := by
    rfl
  rw [heq]
  exact ((Module.End.isUnit_iff (Matrix.sylvesterAddLinearMap M M)).mpr hbij).map
    (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Matrix ι ι ℝ)).toRingHom

/-- Algebraic additive-Lyapunov solver `(M, C) ↦ X` solving `M * X + X * Mᵀ = C` when `M` is
Hurwitz stable, defined via `Ring.inverse (lyapunovRightCLM ι M) C`. -/
noncomputable def lyapunovRightSolve (M C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Ring.inverse (lyapunovRightCLM ι M) C

theorem lyapunovRightSolve_def (M C : Matrix ι ι ℝ) :
    lyapunovRightSolve M C = Ring.inverse (lyapunovRightCLM ι M) C := rfl

theorem mul_lyapunovRightSolve_add_of_isHurwitz {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    (C : Matrix ι ι ℝ) :
    M * lyapunovRightSolve M C + lyapunovRightSolve M C * Mᵀ = C := by
  obtain ⟨u, hu⟩ := isUnit_lyapunovRightCLM_of_isHurwitz hM
  have huinv : (u : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ)
      (Ring.inverse (u : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) C) = C := by
    rw [Ring.inverse_unit]
    change ((u : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) * (u⁻¹ : _)) C = C
    rw [Units.mul_inv]
    rfl
  rw [← lyapunovRightCLM_apply]
  change lyapunovRightCLM ι M (Ring.inverse (lyapunovRightCLM ι M) C) = C
  rw [← hu]
  exact huinv

theorem lyapunovRightSolve_eq_of_eq_of_isHurwitz {M C X : Matrix ι ι ℝ} (hM : M.IsHurwitzStable)
    (hX : M * X + X * Mᵀ = C) :
    X = lyapunovRightSolve M C :=
  hM.eq_of_mul_add_mul_transpose_eq
    (hX.trans (mul_lyapunovRightSolve_add_of_isHurwitz hM C).symm)

/-- `lyapunovP` equals `lyapunovRightSolve Aclᵀ (-(closedLoopOutputGram))` whenever `Acl` is
Hurwitz stable. -/
theorem lyapunovP_eq_solve {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    lyapunovP wts T K tauO c =
      lyapunovRightSolve (closedLoopMat (N := N) plant T K tauO c)ᵀ
        (-closedLoopOutputGram wts T K c) := by
  refine lyapunovRightSolve_eq_of_eq_of_isHurwitz hAcl.transpose ?_
  simpa [Matrix.transpose_transpose] using (lyapunovP_spec wts T hAcl).1

/-- `lyapunovL` equals `lyapunovRightSolve Acl (-(scriptBw * scriptBwᵀ))` whenever `Acl` is
Hurwitz stable. -/
theorem lyapunovL_eq_solve {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    lyapunovL plant T K tauO c =
      lyapunovRightSolve (closedLoopMat (N := N) plant T K tauO c)
        (-(scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ)) :=
  lyapunovRightSolve_eq_of_eq_of_isHurwitz hAcl (lyapunovL_spec plant T hAcl).1

/-- Smoothness (`ContDiffAt ℝ n`, including `n = ⊤` and `n = ω`) of
`(M, C) ↦ lyapunovRightSolve M C` at any Hurwitz-stable `M₀`. -/
theorem contDiffAt_lyapunovRightSolve {n : ℕ∞ω} {M₀ C₀ : Matrix ι ι ℝ}
    (hM₀ : M₀.IsHurwitzStable) :
    ContDiffAt ℝ n
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ lyapunovRightSolve p.1 p.2) (M₀, C₀) := by
  obtain ⟨u, hu⟩ := isUnit_lyapunovRightCLM_of_isHurwitz hM₀
  have hinv :
      ContDiffAt ℝ n (fun M : Matrix ι ι ℝ ↦ Ring.inverse (lyapunovRightCLM ι M)) M₀ := by
    have hring : ContDiffAt ℝ n (Ring.inverse :
        (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) → (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ))
        (lyapunovRightCLM ι M₀) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hring.comp M₀ (lyapunovRightCLM ι).contDiff.contDiffAt
  exact (hinv.comp (M₀, C₀) contDiffAt_fst).clm_apply contDiffAt_snd

/-- Fréchet differentiability of `(M, C) ↦ lyapunovRightSolve M C` at any Hurwitz-stable `M₀`. -/
theorem differentiableAt_lyapunovRightSolve {M₀ C₀ : Matrix ι ι ℝ} (hM₀ : M₀.IsHurwitzStable) :
    DifferentiableAt ℝ
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ lyapunovRightSolve p.1 p.2) (M₀, C₀) :=
  (contDiffAt_lyapunovRightSolve (n := 1) hM₀).differentiableAt one_ne_zero

/-- Exact Fréchet derivative of `y ↦ lyapunovRightSolve (M y) (C y)` at a point `x` where
`M x` is Hurwitz stable: the derivative in direction `v` solves
`M x * dX + dX * (M x)ᵀ = dC - (dM * X + X * dMᵀ)`. -/
theorem fderiv_lyapunovRightSolve_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M C : E → Matrix ι ι ℝ} {x : E} (hM : DifferentiableAt ℝ M x) (hC : DifferentiableAt ℝ C x)
    (hMhurw : (M x).IsHurwitzStable) (v : E) :
    fderiv ℝ (fun y ↦ lyapunovRightSolve (M y) (C y)) x v =
      lyapunovRightSolve (M x)
        (fderiv ℝ C x v -
          (fderiv ℝ M x v * lyapunovRightSolve (M x) (C x) +
            lyapunovRightSolve (M x) (C x) * (fderiv ℝ M x v)ᵀ)) := by
  have hopen :
      (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦
        lyapunovRightCLM ι p.1 (lyapunovRightSolve p.1 p.2)) =ᶠ[𝓝 (M x, C x)]
        fun p ↦ p.2 := by
    have hcont : ContinuousAt
        (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ lyapunovRightCLM ι p.1) (M x, C x) :=
      ((lyapunovRightCLM ι).continuous.comp continuous_fst).continuousAt
    have hnhds : ∀ᶠ p in 𝓝 (M x, C x), IsUnit (lyapunovRightCLM ι p.1) :=
      hcont.eventually (Units.isOpen.mem_nhds (isUnit_lyapunovRightCLM_of_isHurwitz hMhurw))
    filter_upwards [hnhds] with p ⟨u, hu⟩
    change lyapunovRightCLM ι p.1 (Ring.inverse (lyapunovRightCLM ι p.1) p.2) = p.2
    rw [← hu, Ring.inverse_unit]
    change ((u : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) * (u⁻¹ : _)) p.2 = p.2
    rw [Units.mul_inv]
    rfl
  let f : Matrix ι ι ℝ × Matrix ι ι ℝ → Matrix ι ι ℝ := fun p ↦ lyapunovRightSolve p.1 p.2
  have hf : DifferentiableAt ℝ f (M x, C x) := differentiableAt_lyapunovRightSolve hMhurw
  have hprod := ((lyapunovRightCLM ι).hasFDerivAt.comp (M x, C x)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Matrix ι ι ℝ) (F := Matrix ι ι ℝ)
      (p := (M x, C x)))).clm_apply hf.hasFDerivAt
  have hEq : fderiv ℝ (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ ↦
      lyapunovRightCLM ι p.1 (f p)) (M x, C x) =
      ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ) := by
    rw [hopen.fderiv_eq]
    exact (hasFDerivAt_snd (𝕜 := ℝ) (E := Matrix ι ι ℝ) (F := Matrix ι ι ℝ)
      (p := (M x, C x))).fderiv
  have heval := DFunLike.congr_fun (hprod.fderiv.symm.trans hEq)
  have hcomp :
      fderiv ℝ (fun y ↦ f (M y, C y)) x =
        (fderiv ℝ f (M x, C x)).comp (fderiv ℝ (fun y ↦ (M y, C y)) x) := by
    exact fderiv_comp x (E := E) hf (hM.prodMk hC)
  have hderiv_pair :
      fderiv ℝ (fun y ↦ (M y, C y)) x v = (fderiv ℝ M x v, fderiv ℝ C x v) := by
    rw [(hM.hasFDerivAt.prodMk hC.hasFDerivAt).fderiv]
    rfl
  change fderiv ℝ (fun y ↦ f (M y, C y)) x v = _
  rw [hcomp, ContinuousLinearMap.comp_apply, hderiv_pair]
  have heval_v := heval (fderiv ℝ M x v, fderiv ℝ C x v)
  have heval' :
      M x * (fderiv ℝ f (M x, C x) (fderiv ℝ M x v, fderiv ℝ C x v)) +
        (fderiv ℝ f (M x, C x) (fderiv ℝ M x v, fderiv ℝ C x v)) * (M x)ᵀ +
        (fderiv ℝ M x v * f (M x, C x) + f (M x, C x) * (fderiv ℝ M x v)ᵀ) =
        fderiv ℝ C x v := by
    simpa [ContinuousLinearMap.flip_apply, f] using heval_v
  refine lyapunovRightSolve_eq_of_eq_of_isHurwitz hMhurw ?_
  exact eq_sub_iff_add_eq.mpr heval'

end SylvesterSmooth

end Papers.arxiv_2102_02403
