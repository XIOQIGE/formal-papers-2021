module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11396.QuantumWalkBipartite

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Szegedy Quantum Walk: Initial State, 4D Invariant Span, and `cpRank ≤ 4`

Formalizes the remainder of Section 7.2 (`qwalk.tex`, L219–236, unnumbered initial state, 4D
invariant span, gate-by-gate Fig. 4 `cpRank ≤ 4` bounds, operator-level sublayers, and an explicit
$n_1 = 2$ witness) of `arXiv:2104.11396v1` inside `namespace Papers.arxiv_2104_11396` under
standard Lean axioms.

## Main declarations
- `bipartiteE1`, `bipartiteE2`, `bipartiteE3`, `bipartiteE4`, `bipartiteInvariantSpan`,
  `cpRank_le_four_of_mem_bipartiteInvariantSpan`: 4D invariant subspace and rank bound.
- `bipartiteInitEdgeState`, `bipartiteInitState`, `bipartiteInitState_eq_sum`,
  `isNormalizedState_bipartiteInitState`, `cpRank_bipartiteInitState_eq_two`: bipartite initial
  state (`qwalk.tex:220-226`) and its exact CP rank $2$.
- `cpRank_bipartiteFig4Search_prefix_le_four`, `bipartiteSearchSublayer`,
  `bipartiteSearchSublayer_five_mul`, `cpRank_bipartiteSearch_iter_le_four`,
  `bipartiteWalk_witness`: gate-by-gate and operator-level `cpRank ≤ 4` bounds and joint witness.

## Source correspondence
- `qwalk.tex`: `\label{subsec:qwalk-bipartite}` L219–236 (unnumbered displays).

## Formalization Notes
- `bipartiteWalk_witness` includes the explicit eq. (7.17) separation at $n_1 = 2$
  (`bipartiteOracleEq717_ne_szegedyOracle`) alongside the sound circuit
  `bipartiteFig4SearchIterGates`.
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

private abbrev BSpace (n₁ : ℕ) := QubitSpace ((n₁ + 1) + (n₁ + 1))
private abbrev BGate (n₁ : ℕ) := BSpace n₁ ≃ₗᵢ[ℂ] BSpace n₁

private lemma circuitUnitaryPrefix_singleton_apply {n : ℕ}
    (g : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    circuitUnitaryPrefix [g] 1 ψ = g ψ := by
  rw [circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_zero]; rfl

/-! ### 4. Bipartite initial state (`qwalk.tex:220-234`), 4D invariant span, and witness -/

/-- First basis state $|0\rangle|h\rangle^{\otimes n_1}|1\rangle|h\rangle^{\otimes n_1}$ of
the bipartite 4D invariant span. -/
noncomputable def bipartiteE1 (n₁ : ℕ) : QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartitePure (qubitBasisVec false) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
    (qubitBasisVec true) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
theorem bipartiteE1_def (n₁ : ℕ) : bipartiteE1 n₁ = bipartitePure (qubitBasisVec false)
    (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) (qubitBasisVec true)
    (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by rw [bipartiteE1]
/-- Second basis state $|1\rangle|h\rangle^{\otimes n_1}|0\rangle|h\rangle^{\otimes n_1}$ of
the bipartite 4D invariant span. -/
noncomputable def bipartiteE2 (n₁ : ℕ) : QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartitePure (qubitBasisVec true) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
    (qubitBasisVec false) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
theorem bipartiteE2_def (n₁ : ℕ) : bipartiteE2 n₁ = bipartitePure (qubitBasisVec true)
    (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) (qubitBasisVec false)
    (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by rw [bipartiteE2]
/-- Third basis state $|0\rangle|x^*\rangle|1\rangle|h\rangle^{\otimes n_1}$ of the bipartite 4D
invariant span. -/
noncomputable def bipartiteE3 (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartitePure (qubitBasisVec false) (fun j ↦ qubitBasisVec (xStar j))
    (qubitBasisVec true) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
theorem bipartiteE3_def (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    bipartiteE3 n₁ xStar = bipartitePure (qubitBasisVec false) (fun j ↦ qubitBasisVec (xStar j))
      (qubitBasisVec true) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by rw [bipartiteE3]
/-- Fourth basis state $|1\rangle|h\rangle^{\otimes n_1}|0\rangle|x^*\rangle$ of the bipartite 4D
invariant span. -/
noncomputable def bipartiteE4 (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartitePure (qubitBasisVec true) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)
    (qubitBasisVec false) (fun j ↦ qubitBasisVec (xStar j))
theorem bipartiteE4_def (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    bipartiteE4 n₁ xStar = bipartitePure (qubitBasisVec true)
      (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) (qubitBasisVec false)
      (fun j ↦ qubitBasisVec (xStar j)) := by rw [bipartiteE4]

/-- 4D invariant subspace $\mathrm{span}\{e_1, e_2, e_3, e_4\}$. -/
noncomputable def bipartiteInvariantSpan (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    Submodule ℂ (QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  Submodule.span ℂ ({bipartiteE1 n₁, bipartiteE2 n₁, bipartiteE3 n₁ xStar, bipartiteE4 n₁ xStar} :
    Set (QubitSpace ((n₁ + 1) + (n₁ + 1))))

theorem mem_bipartiteInvariantSpan_iff (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    ψ ∈ bipartiteInvariantSpan n₁ xStar ↔ ∃ c₁ c₂ c₃ c₄ : ℂ,
      ψ = c₁ • bipartiteE1 n₁ + c₂ • bipartiteE2 n₁ +
        c₃ • bipartiteE3 n₁ xStar + c₄ • bipartiteE4 n₁ xStar := by
  constructor
  · intro hx; rw [bipartiteInvariantSpan, Submodule.mem_span_insert] at hx
    rcases hx with ⟨c₁, y₁, hy₁, rfl⟩
    rw [Submodule.mem_span_insert] at hy₁; rcases hy₁ with ⟨c₂, y₂, hy₂, rfl⟩
    obtain ⟨c₃, c₄, rfl⟩ := Submodule.mem_span_pair.mp hy₂; exact ⟨c₁, c₂, c₃, c₄, by module⟩
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma cpRank_add4_le {n : ℕ} [NeZero n] {a b c d : QubitSpace n}
    (ha : cpRank a ≤ 1) (hb : cpRank b ≤ 1) (hc : cpRank c ≤ 1) (hd : cpRank d ≤ 1) :
    cpRank (a + b + c + d) ≤ 4 :=
  (cpRank_add_le _ _).trans (Nat.add_le_add ((cpRank_add_le _ _).trans (Nat.add_le_add
    ((cpRank_add_le _ _).trans (Nat.add_le_add ha hb)) hc)) hd)

private lemma cpRank_smul_pure {n₁ : ℕ} (c : ℂ) (b₁ : Bool → ℂ) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) :
    cpRank (c • bipartitePure b₁ f₁ b₂ f₂) ≤ 1 := by
  rw [bipartitePure_def]; exact (cpRank_smul_le _ _).trans (cpRank_pureQubitState_le_one _)

theorem cpRank_le_four_of_mem_bipartiteInvariantSpan {n₁ : ℕ} {xStar : Fin n₁ → Bool}
    {ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))} (hψ : ψ ∈ bipartiteInvariantSpan n₁ xStar) :
    cpRank ψ ≤ 4 := by
  obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := (mem_bipartiteInvariantSpan_iff n₁ xStar ψ).mp hψ
  rw [bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def]
  exact cpRank_add4_le (cpRank_smul_pure ..) (cpRank_smul_pure ..)
    (cpRank_smul_pure ..) (cpRank_smul_pure ..)

/-- Unnumbered bipartite initial edge superposition (`qwalk.tex:220-226`) on $K_{N_1, N_2}$. -/
noncomputable def bipartiteInitEdgeState (N₁ N₂ : ℕ) : EdgeSpace (Fin N₁ ⊕ Fin N₂) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (prodKet (bipartitePartKetRight N₁ N₂) (bipartitePartKetLeft N₁ N₂) +
      prodKet (bipartitePartKetLeft N₁ N₂) (bipartitePartKetRight N₁ N₂))
theorem bipartiteInitEdgeState_def (N₁ N₂ : ℕ) : bipartiteInitEdgeState N₁ N₂ =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (prodKet (bipartitePartKetRight N₁ N₂) (bipartitePartKetLeft N₁ N₂) +
        prodKet (bipartitePartKetLeft N₁ N₂) (bipartitePartKetRight N₁ N₂)) := by
  rw [bipartiteInitEdgeState]

theorem bipartiteInitEdgeState_eq_szegedyEdgeState (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (((Real.sqrt (2 * N₁ : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x : Fin N₁,
        szegedyEdgeState (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂)))
          (.inl x) +
      (((Real.sqrt (2 * N₂ : ℝ))⁻¹ : ℝ) : ℂ) • ∑ y : Fin N₂,
        szegedyEdgeState (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂)))
          (.inr y) =
      bipartiteInitEdgeState N₁ N₂ := by
  ext ⟨u, v⟩; rw [bipartiteInitEdgeState_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    szegedyEdgeState_apply, graphTransitionMatrix_completeBipartiteGraph_apply, prodKet_apply]
  cases u <;> cases v <;>
    simp [Finset.sum_ite_eq, Real.sqrt_inv, mul_left_comm, mul_comm, mul_assoc]

/-- Bipartite initial state (`qwalk.tex:220-226`) on `QubitSpace ((n₁ + 1) + (n₁ + 1))`. -/
noncomputable def bipartiteInitState (n₁ : ℕ) : QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  (bipartiteTwoRegEquiv n₁).symm (bipartiteInitEdgeState (2 ^ n₁) (2 ^ n₁))
theorem bipartiteInitState_def (n₁ : ℕ) : bipartiteInitState n₁ =
    (bipartiteTwoRegEquiv n₁).symm (bipartiteInitEdgeState (2 ^ n₁) (2 ^ n₁)) := by
  rw [bipartiteInitState]

/-- Bipartite initial state (`qwalk.tex:220-226`): `bipartiteInitState n₁` equals
$\frac{1}{\sqrt{2}}(e_1 + e_2)$. -/
theorem bipartiteInitState_eq_sum (n₁ : ℕ) :
    bipartiteInitState n₁ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (bipartiteE1 n₁ + bipartiteE2 n₁) := by
  have hl := congr_arg (bipartiteVertexSpaceEquiv n₁) (bipartitePartKetLeft_eq_pure n₁)
  have hr := congr_arg (bipartiteVertexSpaceEquiv n₁) (bipartitePartKetRight_eq_pure n₁)
  rw [LinearIsometryEquiv.apply_symm_apply] at hl hr
  have he : ∀ b : Bool, (bipartiteTwoRegEquiv n₁).symm
      (prodKet (if b then bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)
          else bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁))
        (if b then bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)
          else bipartitePartKetRight (2 ^ n₁) (2 ^ n₁))) =
      if b then bipartiteE1 n₁ else bipartiteE2 n₁ := fun b ↦ by
    cases b <;> simp [hl, hr, bipartiteTwoRegEquiv_symm_prodKet_pureQubitState,
      bipartiteE1_def, bipartiteE2_def, bipartitePure_def]
  have he1 := he true; have he2 := he false; simp only [↓reduceIte, Bool.false_eq_true] at he1 he2
  rw [bipartiteInitState_def, bipartiteInitEdgeState_def, map_smul, map_add, he1, he2]

theorem isNormalizedState_bipartiteInitState (n₁ : ℕ) :
    IsNormalizedState (bipartiteInitState n₁) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), bipartiteInitState_def,
    LinearIsometryEquiv.inner_map_map, bipartiteInitEdgeState_def, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  have hrl : ⟪bipartitePartKetRight (2 ^ n₁) (2 ^ n₁),
      bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fintype.sum_sum_type]
  have hlr : ⟪bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁),
      bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fintype.sum_sum_type]
  have h1 := (isNormalizedState_bipartitePartKetRight (N₂ := 2 ^ n₁)
    (Nat.one_le_pow n₁ 2 (by norm_num))).inner_self_eq_one (𝕜 := ℂ)
  have h2 := (isNormalizedState_bipartitePartKetLeft (N₁ := 2 ^ n₁)
    (Nat.one_le_pow n₁ 2 (by norm_num))).inner_self_eq_one (𝕜 := ℂ)
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  rw [inner_add_left, inner_add_right, inner_add_right, inner_prodKet, inner_prodKet,
    inner_prodKet, inner_prodKet, hrl, hlr, h1, h2, mul_one, mul_zero, add_zero, zero_add,
    show (1 : ℂ) + 1 = 2 by norm_num, ← mul_assoc, hsq]; norm_num

private lemma prod_hadamard_ket_false {n₁ : ℕ} (x : Fin n₁ → Bool) :
    (∏ j : Fin n₁, (hadamardMat *ᵥ qubitBasisVec (x j)) false) =
      (((Real.sqrt (2 ^ n₁ : ℝ))⁻¹ : ℝ) : ℂ) := by
  have h1 : ∀ j, (hadamardMat *ᵥ qubitBasisVec (x j)) false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    fun j ↦ by cases x j <;> simp [Matrix.mulVec, dotProduct]
  have hpow : ∀ m : ℕ, ((Real.sqrt 2)⁻¹ : ℝ) ^ m = (Real.sqrt (2 ^ m : ℝ))⁻¹ := fun m ↦ by
    rw [inv_pow]; congr 1
    induction m with
    | zero => simp | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (by positivity)]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact_mod_cast hpow n₁

theorem cpRank_bipartiteInitState_eq_two (n₁ : ℕ) : cpRank (bipartiteInitState n₁) = 2 := by
  have hle : cpRank (bipartiteInitState n₁) ≤ 2 := by
    rw [bipartiteInitState_eq_sum]
    refine (cpRank_smul_le _ _).trans ((cpRank_add_le _ _).trans ?_)
    rw [bipartiteE1_def, bipartiteE2_def, bipartitePure_def, bipartitePure_def]
    exact Nat.add_le_add (cpRank_pureQubitState_le_one _) (cpRank_pureQubitState_le_one _)
  have hne0 : cpRank (bipartiteInitState n₁) ≠ 0 := fun h0 ↦ by
    have hn := (isNormalizedState_bipartiteInitState n₁).inner_self_eq_one (𝕜 := ℂ)
    rw [cpRank_eq_zero_iff.mp h0, inner_zero_left] at hn; norm_num at hn
  have hnot1 : ¬ cpRank (bipartiteInitState n₁) ≤ 1 := by
    rw [cpRank_le_iff, hasCPRankAtMost_iff]; rintro ⟨A, hA⟩
    have hp : pureQubitState (fun i b ↦ A i b 0) = bipartiteInitState n₁ := by
      simpa [cpEval_def] using hA
    let z : Bool → Bool → Fin ((n₁ + 1) + (n₁ + 1)) → Bool := fun b₁ b₂ ↦
      Fin.append (Fin.cons b₁ fun _ ↦ false) (Fin.cons b₂ fun _ ↦ false)
    have hprod : (bipartiteInitState n₁).ofLp (z false true) *
        (bipartiteInitState n₁).ofLp (z true false) =
        (bipartiteInitState n₁).ofLp (z true true) *
          (bipartiteInitState n₁).ofLp (z false false) := by
      rw [← hp]; simp only [pureQubitState_apply, Fin.prod_univ_add, Fin.prod_univ_succ, z,
        Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]; ring
    have hc : (∏ _j : Fin n₁, (hadamardMat *ᵥ qubitBasisVec false) false) ≠ 0 := by
      rw [prod_hadamard_ket_false (fun _ : Fin n₁ ↦ false)]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
    have heval : ∀ b₁ b₂ : Bool, (bipartiteInitState n₁).ofLp (z b₁ b₂) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((if b₁ ≠ b₂ then 1 else 0) *
          (∏ _j : Fin n₁, (hadamardMat *ᵥ qubitBasisVec false) false) ^ 2) := fun b₁ b₂ ↦ by
      rw [bipartiteInitState_eq_sum]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        bipartiteE1_def, bipartiteE2_def, bipartitePure_apply, z, Fin.append_left,
        Fin.append_right, Fin.cons_zero, qubitBasisVec_apply]
      cases b₁ <;> cases b₂ <;> simp <;> ring
    have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    rw [heval false true, heval true false, heval true true] at hprod
    simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, one_mul,
      Bool.true_eq_false, not_true_eq_false, zero_mul, mul_zero] at hprod
    exact mul_ne_zero (mul_ne_zero hs2 (pow_ne_zero 2 hc)) (mul_ne_zero hs2 (pow_ne_zero 2 hc))
      hprod
  omega

theorem cpRank_bipartiteInitState_le_two (n₁ : ℕ) : cpRank (bipartiteInitState n₁) ≤ 2 :=
  (cpRank_bipartiteInitState_eq_two n₁).le

private noncomputable def preservesSpanAndRank4 (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (L : List (BGate n₁)) : Prop :=
  ∀ {ψ}, ψ ∈ bipartiteInvariantSpan n₁ xStar →
    (∀ k ≤ L.length, cpRank (circuitUnitaryPrefix L k ψ) ≤ 4) ∧
      circuitUnitaryPrefix L L.length ψ ∈ bipartiteInvariantSpan n₁ xStar

private lemma preserves_append {n₁ : ℕ} {xStar : Fin n₁ → Bool} {L₁ L₂ : List (BGate n₁)}
    (h₁ : preservesSpanAndRank4 n₁ xStar L₁) (h₂ : preservesSpanAndRank4 n₁ xStar L₂) :
    preservesSpanAndRank4 n₁ xStar (L₁ ++ L₂) := fun hψ ↦ by
  obtain ⟨h1p, h1e⟩ := h₁ hψ; obtain ⟨h2p, h2e⟩ := h₂ h1e
  refine ⟨fun k hk ↦ circuitUnitaryPrefix_append_forall L₁ L₂ _ (fun φ ↦ cpRank φ ≤ 4)
    h1p h2p hk, ?_⟩
  rw [List.length_append, circuitUnitaryPrefix_append_add]; exact h2e

private lemma preserves_singleton {n₁ : ℕ} {xStar : Fin n₁ → Bool} {g : BGate n₁}
    (hg : ∀ {ψ}, ψ ∈ bipartiteInvariantSpan n₁ xStar → g ψ ∈ bipartiteInvariantSpan n₁ xStar) :
    preservesSpanAndRank4 n₁ xStar [g] := fun hψ ↦ by
  have hge := hg hψ
  refine ⟨fun k hk ↦ ?_,
    by rw [List.length_singleton, circuitUnitaryPrefix_singleton_apply]; exact hge⟩
  rcases show k = 0 ∨ k = 1 by simp at hk; omega with rfl | rfl
  · simpa using cpRank_le_four_of_mem_bipartiteInvariantSpan hψ
  · rw [circuitUnitaryPrefix_singleton_apply]
    exact cpRank_le_four_of_mem_bipartiteInvariantSpan hge

private lemma cpRank_ctrlH_pure4 {n₁ : ℕ} {b₀ : Bool} (c₁ c₂ c₃ c₄ : ℂ)
    {m₁ m₂ m₃ m₄ : Bool} {f₁₁ f₁₂ f₁₃ f₁₄ : Fin n₁ → Bool → ℂ}
    {b₂₁ b₂₂ b₂₃ b₂₄ : Bool → ℂ} {f₂₁ f₂₂ f₂₃ f₂₄ : Fin n₁ → Bool → ℂ}
    {k : ℕ} (hk : k ≤ n₁) :
    cpRank (circuitUnitaryPrefix (bipartiteCtrlHGates n₁ b₀) k
      (c₁ • bipartitePure (qubitBasisVec m₁) f₁₁ b₂₁ f₂₁ +
        c₂ • bipartitePure (qubitBasisVec m₂) f₁₂ b₂₂ f₂₂ +
        c₃ • bipartitePure (qubitBasisVec m₃) f₁₃ b₂₃ f₂₃ +
        c₄ • bipartitePure (qubitBasisVec m₄) f₁₄ b₂₄ f₂₄)) ≤ 4 := by
  simp only [map_add, map_smul, bipartiteCtrlHGates_prefix_qubit n₁ b₀ _ _ _ _ hk]
  exact cpRank_add4_le (cpRank_smul_pure ..) (cpRank_smul_pure ..)
    (cpRank_smul_pure ..) (cpRank_smul_pure ..)

private lemma circuitUnitaryPrefix_append3_forall {n : ℕ}
    (L₁ L₂ L₃ : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (ψ₀ : QubitSpace n)
    (P : QubitSpace n → Prop)
    (h₁ : ∀ k ≤ L₁.length, P (circuitUnitaryPrefix L₁ k ψ₀))
    (h₂ : ∀ k ≤ L₂.length, P (circuitUnitaryPrefix L₂ k (circuitUnitaryPrefix L₁ L₁.length ψ₀)))
    (h₃ : ∀ k ≤ L₃.length, P (circuitUnitaryPrefix L₃ k
      (circuitUnitaryPrefix L₂ L₂.length (circuitUnitaryPrefix L₁ L₁.length ψ₀)))) :
    (∀ k ≤ (L₁ ++ L₂ ++ L₃).length, P (circuitUnitaryPrefix (L₁ ++ L₂ ++ L₃) k ψ₀)) ∧
      circuitUnitaryPrefix (L₁ ++ L₂ ++ L₃) (L₁ ++ L₂ ++ L₃).length ψ₀ =
        circuitUnitaryPrefix L₃ L₃.length
          (circuitUnitaryPrefix L₂ L₂.length (circuitUnitaryPrefix L₁ L₁.length ψ₀)) := by
  refine ⟨fun k hk ↦ circuitUnitaryPrefix_append_forall _ _ _ P (fun j hj ↦
      circuitUnitaryPrefix_append_forall _ _ _ P h₁ h₂ hj) (fun j hj ↦ ?_) hk, ?_⟩
  · rw [List.length_append, circuitUnitaryPrefix_append_add]; exact h₃ j hj
  · rw [List.length_append, circuitUnitaryPrefix_append_add, List.length_append,
      circuitUnitaryPrefix_append_add]

private lemma bipartiteFig4Ud1_preserves (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    preservesSpanAndRank4 n₁ xStar (bipartiteFig4Ud1Gates n₁) := by
  intro ψ hψ; obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := (mem_bipartiteInvariantSpan_iff n₁ xStar ψ).mp hψ
  let ψ₀ := c₁ • bipartiteE1 n₁ + c₂ • bipartiteE2 n₁ +
    c₃ • bipartiteE3 n₁ xStar + c₄ • bipartiteE4 n₁ xStar
  let hL : Fin n₁ → Bool → ℂ := fun _ ↦ hadamardMat *ᵥ qubitBasisVec false
  let xL : Fin n₁ → Bool → ℂ := fun j ↦ qubitBasisVec (xStar j)
  let zL : Fin n₁ → Bool → ℂ := fun _ ↦ qubitBasisVec false
  let w₁ := bipartitePure (qubitBasisVec false) hL (qubitBasisVec true) zL
  let w₃ := bipartitePure (qubitBasisVec false) xL (qubitBasisVec true) zL
  have hinv : (fun _ : Fin n₁ ↦ hadamardMat *ᵥ (hadamardMat *ᵥ qubitBasisVec false)) = zL :=
    funext fun _ ↦ by simp [zL, Matrix.mulVec_mulVec]
  have h1 : circuitUnitaryPrefix (bipartiteCtrlHGates n₁ false) n₁ ψ₀ =
      c₁ • w₁ + c₂ • bipartiteE2 n₁ + c₃ • w₃ + c₄ • bipartiteE4 n₁ xStar := by
    simp only [ψ₀, map_add, map_smul, bipartiteE1_def, bipartiteE2_def, bipartiteE3_def,
      bipartiteE4_def, bipartiteCtrlHGates_qubit, ↓reduceIte, Bool.true_eq_false, hinv]; rfl
  have hZ : bipartiteUd1ZGate n₁
      (c₁ • w₁ + c₂ • bipartiteE2 n₁ + c₃ • w₃ + c₄ • bipartiteE4 n₁ xStar) =
      (-c₁) • w₁ + c₂ • bipartiteE2 n₁ + (-c₃) • w₃ + c₄ • bipartiteE4 n₁ xStar := by
    have hz1 := mcz_reg2_pure false true hL zL; have hz3 := mcz_reg2_pure false true xL zL
    simp only [↓reduceIte, Finset.prod_const_one, mul_one, zL, qubitBasisVec_apply] at hz1 hz3
    simp only [map_add, map_smul, bipartiteE2_def, bipartiteE4_def,
      mcz_reg2_inactive_msb (by decide : true ≠ false)]
    rw [show bipartiteUd1ZGate n₁ w₁ = -w₁ by dsimp [w₁, zL]; rw [hz1]; module,
      show bipartiteUd1ZGate n₁ w₃ = -w₃ by dsimp [w₃, zL]; rw [hz3]; module]; module
  have h2 : circuitUnitaryPrefix (bipartiteCtrlHGates n₁ false) n₁
      ((-c₁) • w₁ + c₂ • bipartiteE2 n₁ + (-c₃) • w₃ + c₄ • bipartiteE4 n₁ xStar) =
      (-c₁) • bipartiteE1 n₁ + c₂ • bipartiteE2 n₁ +
        (-c₃) • bipartiteE3 n₁ xStar + c₄ • bipartiteE4 n₁ xStar := by
    simp only [w₁, w₃, bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def,
      map_add, map_smul, bipartiteCtrlHGates_qubit, ↓reduceIte, Bool.true_eq_false]; rfl
  have hr : ∀ a₁ a₂ a₃ a₄ : ℂ,
      cpRank (a₁ • w₁ + a₂ • bipartiteE2 n₁ + a₃ • w₃ + a₄ • bipartiteE4 n₁ xStar) ≤ 4 :=
    fun _ _ _ _ ↦ cpRank_add4_le (cpRank_smul_pure ..)
      (by rw [bipartiteE2_def]; exact cpRank_smul_pure ..) (cpRank_smul_pure ..)
      (by rw [bipartiteE4_def]; exact cpRank_smul_pure ..)
  rw [bipartiteFig4Ud1Gates_def]
  have res := circuitUnitaryPrefix_append3_forall (bipartiteCtrlHGates n₁ false)
    [bipartiteUd1ZGate n₁] (bipartiteCtrlHGates n₁ false) ψ₀ (fun φ ↦ cpRank φ ≤ 4)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length] at hk
      dsimp only [ψ₀]; rw [bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def]
      exact cpRank_ctrlH_pure4 c₁ c₂ c₃ c₄ hk)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length, h1]
      rcases show k = 0 ∨ k = 1 by simp at hk; omega with rfl | rfl
      · rw [circuitUnitaryPrefix_zero]; exact hr _ _ _ _
      · rw [circuitUnitaryPrefix_singleton_apply, hZ]; exact hr _ _ _ _)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length] at hk
      rw [bipartiteCtrlHGates_length, h1, List.length_singleton,
        circuitUnitaryPrefix_singleton_apply, hZ, bipartiteE2_def, bipartiteE4_def]
      exact cpRank_ctrlH_pure4 (-c₁) c₂ (-c₃) c₄ hk)
  rw [bipartiteCtrlHGates_length, h1, List.length_singleton,
    circuitUnitaryPrefix_singleton_apply, hZ, h2] at res
  exact ⟨res.1, by rw [res.2, mem_bipartiteInvariantSpan_iff]; exact ⟨_, _, _, _, rfl⟩⟩

private lemma bipartiteFig4Ud2_preserves (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    preservesSpanAndRank4 n₁ xStar (bipartiteFig4Ud2Gates n₁) := by
  intro ψ hψ; obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := (mem_bipartiteInvariantSpan_iff n₁ xStar ψ).mp hψ
  let ψ₀ := c₁ • bipartiteE1 n₁ + c₂ • bipartiteE2 n₁ +
    c₃ • bipartiteE3 n₁ xStar + c₄ • bipartiteE4 n₁ xStar
  let hL : Fin n₁ → Bool → ℂ := fun _ ↦ hadamardMat *ᵥ qubitBasisVec false
  let xL : Fin n₁ → Bool → ℂ := fun j ↦ qubitBasisVec (xStar j)
  let hxL : Fin n₁ → Bool → ℂ := fun j ↦ hadamardMat *ᵥ xL j
  let zL : Fin n₁ → Bool → ℂ := fun _ ↦ qubitBasisVec false
  let u₂ := bipartitePure (qubitBasisVec true) hL (qubitBasisVec false) zL
  let u₄ := bipartitePure (qubitBasisVec true) hL (qubitBasisVec false) hxL
  let w₂ := bipartitePure (qubitBasisVec true) hL (qubitBasisVec true) zL
  let w₄ := bipartitePure (qubitBasisVec true) hL (qubitBasisVec true) hxL
  let c : ℂ := (((Real.sqrt (2 ^ n₁ : ℝ))⁻¹ : ℝ) : ℂ)
  have hinv_h : (fun _ : Fin n₁ ↦ hadamardMat *ᵥ (hadamardMat *ᵥ qubitBasisVec false)) = zL :=
    funext fun _ ↦ by simp [zL, Matrix.mulVec_mulVec]
  have hinv_x : (fun j : Fin n₁ ↦ hadamardMat *ᵥ hxL j) = xL :=
    funext fun _ ↦ by simp [hxL, Matrix.mulVec_mulVec]
  have h1 : circuitUnitaryPrefix (bipartiteCtrlHGates n₁ true) n₁ ψ₀ =
      c₁ • bipartiteE1 n₁ + c₂ • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄ := by
    simp only [ψ₀, map_add, map_smul, bipartiteE1_def, bipartiteE2_def, bipartiteE3_def,
      bipartiteE4_def, bipartiteCtrlHGates_qubit, ↓reduceIte, Bool.false_eq_true, hinv_h]; rfl
  let mid := [bipartiteUd2XGate n₁, bipartiteUd2ZGate n₁, bipartiteUd2XGate n₁]
  have hm1 : circuitUnitaryPrefix mid 1
      (c₁ • bipartiteE1 n₁ + c₂ • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄) =
      c₁ • bipartiteE1 n₁ + c₂ • w₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • w₄ := by
    rw [circuitUnitaryPrefix_succ _ (by simp [mid]), circuitUnitaryPrefix_zero]
    simp [mid, bipartiteE1_def, bipartiteE3_def, u₂, w₂, u₄, w₄,
      bipartiteUd2XGate_inactive, bipartiteUd2XGate_active]
  have hm2 : circuitUnitaryPrefix mid 2
      (c₁ • bipartiteE1 n₁ + c₂ • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄) =
      c₁ • bipartiteE1 n₁ + (-c₂ - 2 * c * c₄) • w₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • w₄ := by
    rw [circuitUnitaryPrefix_succ _ (by simp [mid]), hm1]
    simp only [mid, List.getElem_cons_succ, List.getElem_cons_zero, map_add, map_smul,
      bipartiteE1_def, bipartiteE3_def, mcz_reg2_inactive_msb (by decide : false ≠ true)]
    have hz2 := mcz_reg2_pure true true hL zL; have hz4 := mcz_reg2_pure true true hL hxL
    simp only [↓reduceIte, Finset.prod_const_one, mul_one, zL, qubitBasisVec_apply] at hz2 hz4
    rw [prod_hadamard_ket_false xStar] at hz4
    rw [show bipartiteUd2ZGate n₁ w₂ = -w₂ by dsimp [w₂, zL]; rw [hz2]; module,
      show bipartiteUd2ZGate n₁ w₄ = w₄ - (2 * c) • w₂ by dsimp [w₄, w₂]; exact hz4]; module
  have hm3 : circuitUnitaryPrefix mid mid.length
      (c₁ • bipartiteE1 n₁ + c₂ • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄) =
      c₁ • bipartiteE1 n₁ + (-c₂ - 2 * c * c₄) • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄ := by
    rw [show mid.length = 3 from rfl, circuitUnitaryPrefix_succ _ (by simp [mid]), hm2]
    simp [mid, bipartiteE1_def, bipartiteE3_def, u₂, w₂, u₄, w₄,
      bipartiteUd2XGate_inactive, bipartiteUd2XGate_active]
  have h2 : circuitUnitaryPrefix (bipartiteCtrlHGates n₁ true) n₁ (c₁ • bipartiteE1 n₁ +
      (-c₂ - 2 * c * c₄) • u₂ + c₃ • bipartiteE3 n₁ xStar + c₄ • u₄) =
      c₁ • bipartiteE1 n₁ + (-c₂ - 2 * c * c₄) • bipartiteE2 n₁ +
        c₃ • bipartiteE3 n₁ xStar + c₄ • bipartiteE4 n₁ xStar := by
    simp only [u₂, u₄, bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def,
      map_add, map_smul, bipartiteCtrlHGates_qubit, ↓reduceIte, Bool.false_eq_true, hinv_x]; rfl
  have hr : ∀ (a₁ a₂ a₃ a₄ : ℂ) (b₂' : Bool) (f₂' f₄' : Fin n₁ → Bool → ℂ),
      cpRank (a₁ • bipartiteE1 n₁ + a₂ • bipartitePure (qubitBasisVec true) hL (qubitBasisVec b₂')
        f₂' + a₃ • bipartiteE3 n₁ xStar +
        a₄ • bipartitePure (qubitBasisVec true) hL (qubitBasisVec b₂') f₄') ≤ 4 :=
    fun _ _ _ _ _ _ _ ↦ cpRank_add4_le (by rw [bipartiteE1_def]; exact cpRank_smul_pure ..)
      (cpRank_smul_pure ..) (by rw [bipartiteE3_def]; exact cpRank_smul_pure ..)
      (cpRank_smul_pure ..)
  rw [bipartiteFig4Ud2Gates_def]
  have res := circuitUnitaryPrefix_append3_forall (bipartiteCtrlHGates n₁ true) mid
    (bipartiteCtrlHGates n₁ true) ψ₀ (fun φ ↦ cpRank φ ≤ 4)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length] at hk
      dsimp only [ψ₀]; rw [bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def]
      exact cpRank_ctrlH_pure4 c₁ c₂ c₃ c₄ hk)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length, h1]
      rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [mid] at hk; omega with
        rfl | rfl | rfl | rfl
      · rw [circuitUnitaryPrefix_zero]; exact hr _ _ _ _ _ _ _
      · rw [hm1]; exact hr _ _ _ _ _ _ _
      · rw [hm2]; exact hr _ _ _ _ _ _ _
      · rw [show (3 : ℕ) = mid.length from rfl, hm3]; exact hr _ _ _ _ _ _ _)
    (fun k hk ↦ by
      rw [bipartiteCtrlHGates_length] at hk
      rw [bipartiteCtrlHGates_length, h1, hm3, bipartiteE1_def, bipartiteE3_def]
      exact cpRank_ctrlH_pure4 c₁ (-c₂ - 2 * c * c₄) c₃ c₄ hk)
  rw [bipartiteCtrlHGates_length, h1, hm3, h2] at res
  exact ⟨res.1, by rw [res.2, mem_bipartiteInvariantSpan_iff]; exact ⟨_, _, _, _, rfl⟩⟩

private lemma bipartiteFig4Swap_pure (n₁ : ℕ) (b₁ : Bool → ℂ) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) :
    circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (n₁ + 1) (bipartitePure b₁ f₁ b₂ f₂) =
      bipartitePure b₂ f₂ b₁ f₁ := by
  ext z; rw [bipartiteSwap_prefix_apply n₁ le_rfl, bipartitePure_apply, bipartitePure_apply]
  simp only [Fin.addCases_left, Fin.addCases_right, show ∀ i : Fin (n₁ + 1), n₁ - i.1 < n₁ + 1
    from fun i ↦ by omega, ↓reduceIte]; ring

private lemma cpRank_bipartiteFig4Swap_prefix (n₁ : ℕ) :
    ∀ {k : ℕ}, k ≤ n₁ + 1 → ∀ ψ : BSpace n₁,
      cpRank (circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) k ψ) = cpRank ψ
  | 0, _, _ => by simp
  | k + 1, hk, ψ => by
    rw [circuitUnitaryPrefix_succ _ (by simpa using hk),
      show (bipartiteFig4SwapGates n₁)[k]'(by simpa using hk) = swapQubits
        (Fin.castAdd (n₁ + 1) ⟨n₁ - k, by omega⟩) (Fin.natAdd (n₁ + 1) ⟨n₁ - k, by omega⟩) by
        simp [bipartiteFig4SwapGates_def],
      cpRank_swapQubits, cpRank_bipartiteFig4Swap_prefix n₁ (Nat.le_of_succ_le hk)]

private lemma bipartiteFig4Swap_mem_span (n₁ : ℕ) (xStar : Fin n₁ → Bool) {ψ : BSpace n₁}
    (hψ : ψ ∈ bipartiteInvariantSpan n₁ xStar) :
    circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (bipartiteFig4SwapGates n₁).length ψ ∈
      bipartiteInvariantSpan n₁ xStar := by
  obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := (mem_bipartiteInvariantSpan_iff n₁ xStar ψ).mp hψ
  rw [bipartiteFig4SwapGates_length, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, bipartiteE1_def, bipartiteE2_def, bipartiteE3_def, bipartiteE4_def]
  simp only [bipartiteFig4Swap_pure]
  rw [← bipartiteE1_def, ← bipartiteE2_def, ← bipartiteE3_def, ← bipartiteE4_def,
    mem_bipartiteInvariantSpan_iff]
  exact ⟨c₂, c₁, c₄, c₃, by module⟩

private lemma bipartiteOracleGate_mem_span (n₁ : ℕ) (xStar : Fin n₁ → Bool) {ψ : BSpace n₁}
    (hψ : ψ ∈ bipartiteInvariantSpan n₁ xStar) :
    bipartiteOracleGate n₁ xStar ψ ∈ bipartiteInvariantSpan n₁ xStar := by
  let c : ℂ := (((Real.sqrt (2 ^ n₁ : ℝ))⁻¹ : ℝ) : ℂ)
  have hpl : (∏ j : Fin n₁, (hadamardMat *ᵥ qubitBasisVec false) (xStar j)) = c := by
    simpa [c, uniformSuperposition_def, pureQubitState_apply] using
      uniformSuperposition_apply n₁ xStar
  have hmsb1 : ∀ f₁ b₂ f₂, bipartiteOracleGate n₁ xStar
      (bipartitePure (qubitBasisVec true) f₁ b₂ f₂) =
      bipartitePure (qubitBasisVec true) f₁ b₂ f₂ := fun f₁ b₂ f₂ ↦ by
    ext z; rw [bipartiteOracleGate_apply]; split_ifs with h
    · simp [bipartitePure_apply,
        show z (Fin.castAdd (n₁ + 1) 0) = false by simpa using congr_fun h 0]
    · rfl
  have he3_zero : ∀ z, (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) ≠ Fin.cons false xStar →
      (bipartiteE3 n₁ xStar).ofLp z = 0 := fun z hne ↦ by
    rw [bipartiteE3_def, bipartitePure_apply]
    by_cases hz0 : z (Fin.castAdd (n₁ + 1) 0) = false
    · obtain ⟨j, hj⟩ : ∃ j : Fin n₁, z (Fin.castAdd (n₁ + 1) j.succ) ≠ xStar j := by
        by_contra! hall; exact hne (funext (Fin.cases hz0 hall))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero, zero_mul]
    · simp [hz0]
  have he1 : bipartiteOracleGate n₁ xStar (bipartiteE1 n₁) =
      bipartiteE1 n₁ - (2 * c) • bipartiteE3 n₁ xStar := by
    ext z; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, bipartiteOracleGate_apply]
    by_cases h1 : (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar
    · have hz0 : z (Fin.castAdd (n₁ + 1) 0) = false := by simpa using congr_fun h1 0
      have hzj : ∀ j : Fin n₁, z (Fin.castAdd (n₁ + 1) j.succ) = xStar j := fun j ↦ by
        simpa using congr_fun h1 j.succ
      simp only [h1, ↓reduceIte, bipartiteE1_def, bipartiteE3_def, bipartitePure_apply, hz0, hzj,
        hpl, qubitBasisVec_apply, Finset.prod_const_one, one_mul, mul_one]; ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, he3_zero z h1, mul_zero, sub_zero]
  have he3 : bipartiteOracleGate n₁ xStar (bipartiteE3 n₁ xStar) = -bipartiteE3 n₁ xStar := by
    ext z; rw [PiLp.neg_apply, bipartiteOracleGate_apply]; split_ifs with h
    · rfl
    · rw [he3_zero z h, neg_zero]
  obtain ⟨c₁, c₂, c₃, c₄, rfl⟩ := (mem_bipartiteInvariantSpan_iff n₁ xStar ψ).mp hψ
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he1, he3,
    show bipartiteOracleGate n₁ xStar (bipartiteE2 n₁) = bipartiteE2 n₁ by
      rw [bipartiteE2_def]; exact hmsb1 _ _ _,
    show bipartiteOracleGate n₁ xStar (bipartiteE4 n₁ xStar) = bipartiteE4 n₁ xStar by
      rw [bipartiteE4_def]; exact hmsb1 _ _ _, mem_bipartiteInvariantSpan_iff]
  exact ⟨c₁, c₂, -(2 * c * c₁) - c₃, c₄, by module⟩

private lemma bipartiteFig4Walk_preserves (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    preservesSpanAndRank4 n₁ xStar (bipartiteFig4WalkGates n₁) := by
  rw [bipartiteFig4WalkGates_def, bipartiteFig4UdGates_def]
  exact preserves_append
    (preserves_append (bipartiteFig4Ud1_preserves n₁ xStar) (bipartiteFig4Ud2_preserves n₁ xStar))
    (fun hψ ↦ ⟨fun k hk ↦ by
      rw [bipartiteFig4SwapGates_length] at hk
      rw [cpRank_bipartiteFig4Swap_prefix n₁ hk]
      exact cpRank_le_four_of_mem_bipartiteInvariantSpan hψ,
      bipartiteFig4Swap_mem_span n₁ xStar hψ⟩)

private lemma bipartiteFig4SearchIter_preserves (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    ∀ T : ℕ, preservesSpanAndRank4 n₁ xStar (bipartiteFig4SearchIterGates n₁ xStar T)
  | 0 => fun hψ ↦ ⟨fun k hk ↦ by
      have : k = 0 := by simpa [bipartiteFig4SearchIterGates_def] using hk
      subst this; simpa using cpRank_le_four_of_mem_bipartiteInvariantSpan hψ,
      by simpa [bipartiteFig4SearchIterGates_def] using hψ⟩
  | T + 1 => by
    rw [show bipartiteFig4SearchIterGates n₁ xStar (T + 1) =
        bipartiteFig4SearchGates n₁ xStar ++ bipartiteFig4SearchIterGates n₁ xStar T by
      simp [bipartiteFig4SearchIterGates_def, List.replicate_succ]]
    rw [bipartiteFig4SearchGates_def]
    exact preserves_append (preserves_append (preserves_append
      (bipartiteFig4Walk_preserves n₁ xStar) (bipartiteFig4Walk_preserves n₁ xStar))
      (preserves_singleton (bipartiteOracleGate_mem_span n₁ xStar)))
      (bipartiteFig4SearchIter_preserves n₁ xStar T)

private lemma bipartiteInitState_mem_span (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    bipartiteInitState n₁ ∈ bipartiteInvariantSpan n₁ xStar := by
  rw [bipartiteInitState_eq_sum, mem_bipartiteInvariantSpan_iff]
  exact ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), 0, 0, by simp [smul_add]⟩

/-- Gate-by-gate Fig. 4 circuit CP-rank bound: every intermediate prefix state across `T`
iterations of `bipartiteFig4SearchGates` starting from `bipartiteInitState n₁` has `cpRank ≤ 4`.
-/
theorem cpRank_bipartiteFig4Search_prefix_le_four (n₁ : ℕ) (xStar : Fin n₁ → Bool) (T : ℕ)
    (k : ℕ) (hk : k ≤ (bipartiteFig4SearchIterGates n₁ xStar T).length) :
    cpRank (circuitUnitaryPrefix (bipartiteFig4SearchIterGates n₁ xStar T) k
      (bipartiteInitState n₁)) ≤ 4 :=
  (bipartiteFig4SearchIter_preserves n₁ xStar T (bipartiteInitState_mem_span n₁ xStar)).1 k hk

/-- Five-sublayer operator sequence for $U^{(s)} = U^{(o)} S U^{(d)} S U^{(d)}$. -/
noncomputable def bipartiteSearchSublayer (n₁ : ℕ) (xStar : Fin n₁ → Bool) (T : ℕ)
    (k : Fin (5 * T)) : QubitSpace ((n₁ + 1) + (n₁ + 1)) → QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  match k.1 % 5 with
  | 0 => bipartiteUd1Op n₁ + bipartiteUd2Op n₁
  | 1 => circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (n₁ + 1)
  | 2 => bipartiteUd1Op n₁ + bipartiteUd2Op n₁
  | 3 => circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (n₁ + 1)
  | _ => bipartiteOracleGate n₁ xStar

private lemma circuitEvolution_succ_eq {α : Type*} {N : ℕ} (f : Fin N → α → α) (ψ₀ : α)
    {m k : ℕ} (hm : m ≤ N) (hk : k + 1 ≤ N) (heq : m = k + 1) :
    circuitEvolution N f ψ₀ m hm =
      f ⟨k, hk⟩ (circuitEvolution N f ψ₀ k (Nat.le_of_succ_le hk)) := by
  subst heq; exact circuitEvolution_succ N f ψ₀ k hk

/-- Five sublayers of `bipartiteSearchSublayer` equal one `szegedySearch` step. -/
theorem bipartiteSearchSublayer_five_mul (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj]
    (T : ℕ) (ψ₀ : QubitSpace ((n₁ + 1) + (n₁ + 1))) (t : ℕ) (ht : t ≤ T) :
    bipartiteTwoRegEquiv n₁ (circuitEvolution (5 * T) (bipartiteSearchSublayer n₁ xStar T)
        ψ₀ (5 * t) (Nat.mul_le_mul_left 5 ht)) =
      (szegedySearch
        (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (.inl (bitVecEquivFin n₁ xStar)) ^ t) (bipartiteTwoRegEquiv n₁ ψ₀) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs0 : ∀ hr φ, bipartiteSearchSublayer n₁ xStar T ⟨5 * t, hr⟩ φ =
        (bipartiteUd1Op n₁ + bipartiteUd2Op n₁) φ := fun hr φ ↦ by
      rw [bipartiteSearchSublayer]; simp [show (5 * t) % 5 = 0 by omega]
    have hs1 : ∀ hr φ, bipartiteSearchSublayer n₁ xStar T ⟨5 * t + 1, hr⟩ φ =
        circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (bipartiteFig4SwapGates n₁).length φ :=
      fun hr φ ↦ by rw [bipartiteSearchSublayer]; simp [show (5 * t + 1) % 5 = 1 by omega]
    have hs2 : ∀ hr φ, bipartiteSearchSublayer n₁ xStar T ⟨5 * t + 2, hr⟩ φ =
        (bipartiteUd1Op n₁ + bipartiteUd2Op n₁) φ := fun hr φ ↦ by
      rw [bipartiteSearchSublayer]; simp [show (5 * t + 2) % 5 = 2 by omega]
    have hs3 : ∀ hr φ, bipartiteSearchSublayer n₁ xStar T ⟨5 * t + 3, hr⟩ φ =
        circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (bipartiteFig4SwapGates n₁).length φ :=
      fun hr φ ↦ by rw [bipartiteSearchSublayer]; simp [show (5 * t + 3) % 5 = 3 by omega]
    have hs4 : ∀ hr φ, bipartiteSearchSublayer n₁ xStar T ⟨5 * t + 4, hr⟩ φ =
        bipartiteOracleGate n₁ xStar φ := fun hr φ ↦ by
      rw [bipartiteSearchSublayer]; simp [show (5 * t + 4) % 5 = 4 by omega]
    rw [circuitEvolution_succ_eq _ _ _ (by omega : (5 * t + 4) + 1 ≤ 5 * T) (by omega),
      circuitEvolution_succ, circuitEvolution_succ, circuitEvolution_succ, circuitEvolution_succ,
      hs4, hs3, hs2, hs1, hs0, bipartiteOracleGate_eq_szegedyOracle,
      bipartiteFig4Swap_eq_szegedySwap, bipartiteUd1_add_Ud2_eq_szegedyDiffuser,
      bipartiteFig4Swap_eq_szegedySwap, bipartiteUd1_add_Ud2_eq_szegedyDiffuser,
      ih (Nat.le_of_succ_le ht), ← szegedyWalk_apply, ← szegedyWalk_apply, ← szegedySearch_apply,
      pow_succ', mul_apply_eq_comp]

/-- Operator-level 4D invariance and `cpRank ≤ 4` for all substeps of `bipartiteSearchSublayer`
and all `szegedySearch` iterates starting from `bipartiteInitState n₁`. -/
theorem cpRank_bipartiteSearch_iter_le_four (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj] (T : ℕ) :
    (∀ (k : ℕ) (hk : k ≤ 5 * T),
      let ψ := circuitEvolution (5 * T) (bipartiteSearchSublayer n₁ xStar T)
        (bipartiteInitState n₁) k hk
      ψ ∈ bipartiteInvariantSpan n₁ xStar ∧ cpRank ψ ≤ 4) ∧
    ∀ t : ℕ,
      let φ := (bipartiteTwoRegEquiv n₁).symm
        ((szegedySearch (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁))
          (Fin (2 ^ n₁)))) (.inl (bitVecEquivFin n₁ xStar)) ^ t)
          (bipartiteTwoRegEquiv n₁ (bipartiteInitState n₁)))
      φ ∈ bipartiteInvariantSpan n₁ xStar ∧ cpRank φ ≤ 4 := by
  have hUd : ∀ {ψ}, ψ ∈ bipartiteInvariantSpan n₁ xStar →
      (bipartiteUd1Op n₁ + bipartiteUd2Op n₁) ψ ∈ bipartiteInvariantSpan n₁ xStar :=
    fun {ψ} hψ ↦ by
      have heq : (bipartiteUd1Op n₁ + bipartiteUd2Op n₁) ψ =
          -circuitUnitaryPrefix (bipartiteFig4UdGates n₁) (bipartiteFig4UdGates n₁).length ψ := by
        apply (bipartiteTwoRegEquiv n₁).injective
        rw [map_neg, bipartiteFig4Ud_eq_neg_szegedyDiffuser, neg_neg,
          bipartiteUd1_add_Ud2_eq_szegedyDiffuser]
      rw [heq, bipartiteFig4UdGates_def]
      exact Submodule.neg_mem _ ((preserves_append
        (bipartiteFig4Ud1_preserves n₁ xStar) (bipartiteFig4Ud2_preserves n₁ xStar)) hψ).2
  have hsub : ∀ (M k : ℕ) (hk : k ≤ 5 * M),
      circuitEvolution (5 * M) (bipartiteSearchSublayer n₁ xStar M)
        (bipartiteInitState n₁) k hk ∈ bipartiteInvariantSpan n₁ xStar := by
    intro M k hk; induction k with
    | zero => simpa using bipartiteInitState_mem_span n₁ xStar
    | succ k ih =>
      rw [circuitEvolution_succ]; specialize ih (Nat.le_of_succ_le hk)
      rcases show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega with
        h | h | h | h | h <;> simp only [bipartiteSearchSublayer, h]
      · exact hUd ih
      · simpa [bipartiteFig4SwapGates_length] using bipartiteFig4Swap_mem_span n₁ xStar ih
      · exact hUd ih
      · simpa [bipartiteFig4SwapGates_length] using bipartiteFig4Swap_mem_span n₁ xStar ih
      · exact bipartiteOracleGate_mem_span n₁ xStar ih
  refine ⟨fun k hk ↦ ⟨hsub T k hk, cpRank_le_four_of_mem_bipartiteInvariantSpan (hsub T k hk)⟩,
    fun t ↦ ?_⟩
  have heq : (bipartiteTwoRegEquiv n₁).symm ((szegedySearch (graphTransitionMatrix
      (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (.inl (bitVecEquivFin n₁ xStar)) ^ t) (bipartiteTwoRegEquiv n₁ (bipartiteInitState n₁))) =
      circuitEvolution (5 * t) (bipartiteSearchSublayer n₁ xStar t)
        (bipartiteInitState n₁) (5 * t) le_rfl := by
    rw [← bipartiteSearchSublayer_five_mul n₁ xStar t (bipartiteInitState n₁) t le_rfl,
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq]; exact ⟨hsub t (5 * t) le_rfl,
    cpRank_le_four_of_mem_bipartiteInvariantSpan (hsub t (5 * t) le_rfl)⟩

/-- Non-vacuous joint witness at $n_1 = 2$ ($6$ qubits, $K_{4,4}$, $T = 2$ iterations = $62$
elementary Fig. 4 gates): stochasticity, normalization, rank $2$ initial state, Fig. 4
agreement with `szegedySearch ^ 2`, gate-by-gate `cpRank ≤ 4`, and eq. (7.17) separation. -/
theorem bipartiteWalk_witness :
    let _ : DecidableRel (completeBipartiteGraph (Fin (2 ^ 2)) (Fin (2 ^ 2))).Adj :=
      Classical.decRel _
    let xStar : Fin 2 → Bool := fun i ↦ decide (i.1 = 1)
    let P := graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ 2)) (Fin (2 ^ 2)))
    Matrix.IsColStochastic P ∧ IsNormalizedState (bipartiteInitState 2) ∧
      cpRank (bipartiteInitState 2) = 2 ∧
      bipartiteTwoRegEquiv 2 (circuitUnitaryPrefix (bipartiteFig4SearchIterGates 2 xStar 2) 62
        (bipartiteInitState 2)) =
        (szegedySearch P (.inl (bitVecEquivFin 2 xStar)) ^ 2)
          (bipartiteTwoRegEquiv 2 (bipartiteInitState 2)) ∧
      (∀ k ≤ 62, cpRank (circuitUnitaryPrefix (bipartiteFig4SearchIterGates 2 xStar 2) k
        (bipartiteInitState 2)) ≤ 4) ∧
      let ψBad : QubitSpace ((2 + 1) + (2 + 1)) :=
        ket (Fin.append (Fin.cons false xStar) (fun _ ↦ false))
      bipartiteTwoRegEquiv 2 (bipartiteOracleEq717 2 xStar ψBad) ≠
        szegedyOracle (.inl (bitVecEquivFin 2 xStar)) (bipartiteTwoRegEquiv 2 ψBad) := by
  intro _ xStar P
  have hlen : (bipartiteFig4SearchIterGates 2 xStar 2).length = 62 := by
    rw [bipartiteFig4SearchIterGates_length]
  refine ⟨isColumnStochastic_completeBipartiteGraph (by omega) (by omega),
    isNormalizedState_bipartiteInitState 2, cpRank_bipartiteInitState_eq_two 2, ?_, ?_,
    bipartiteOracleEq717_ne_szegedyOracle 2 xStar⟩
  · simpa [P, hlen] using
      bipartiteFig4SearchIter_eq_szegedySearch_pow 2 xStar 2 (bipartiteInitState 2)
  · intro k hk; exact cpRank_bipartiteFig4Search_prefix_le_four 2 xStar 2 k (by omega)

end Papers.arxiv_2104_11396
