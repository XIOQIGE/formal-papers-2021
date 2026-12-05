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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2104_11396.Grover
public import Papers.arxiv_2104_11396.QuantumWalkBase

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szegedy Quantum Walk on Complete Bipartite Graphs and Figure 4 Circuit

Formalizes Section 7.2 (`qwalk.tex`, L142–218, Fig. 4 `fig:qwalk_bipartite`, eqs. 7.14–7.19) of
`arXiv:2104.11396v1` inside `namespace Papers.arxiv_2104_11396` under standard Lean axioms.
(The unnumbered initial state (`qwalk.tex:220-234`), 4D invariant subspace, `cpRank ≤ 4` bounds,
and $n_1 = 2$ witness live in `Papers.arxiv_2104_11396.QuantumWalkBipartiteRank`.)

## Main declarations
- `bipartitePartKetLeft`, `bipartitePartKetRight`, `szegedyDiffuser_completeBipartite`:
  eq. (7.14) two-part decomposition of $U^{(d)}$ on $K_{N_1, N_2}$.
- `bipartiteRegVertexEquiv`, `bipartiteTwoRegEquiv`, `bipartitePure`, `bipartiteUd1Op`,
  `bipartiteUd2Op`, `bipartiteUd1_add_Ud2_eq_szegedyDiffuser`: eqs. (7.15)–(7.19) qubit encoding.
- `bipartiteFig4UdGates`, `bipartiteFig4SwapGates`, `bipartiteFig4WalkGates`, `bipartiteOracleGate`,
  `bipartiteOracleEq717`, `bipartiteFig4SearchGates`, `bipartiteFig4SearchIterGates`: Fig. 4
  elementary gate sequences and exact equivalences with `szegedyWalk` / `szegedySearch`.

## Source correspondence
- `qwalk.tex`: `\label{subsec:qwalk-bipartite}`, eqs. (7.14)–(7.19).

## Formalization Notes
- `qwalk.tex` eq. (7.17) restricts reg 2 of $U^{(o)}$ to $V_2$, differing from eq. (7.7) on
  $(V_1, V_1)$ (`bipartiteOracleEq717_ne_szegedyOracle`) while agreeing on the bipartite span
  (`bipartiteOracleEq717_eq_on_oppositePart`).
- Fig. 4 implements $-U^{(d)}$ and $-U^{(w)}$; the two $-1$ phases cancel in
  `bipartiteFig4SearchGates` to $+U^{(s)}$ (`bipartiteFig4Search_eq_szegedySearch`).
-/

public section
namespace Papers.arxiv_2104_11396
open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. General $K_{N_1, N_2}$ transition matrix, part states, and eq. (7.14) -/

theorem degree_completeBipartiteGraph_inl (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] (x : Fin N₁) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree (.inl x) = N₂ := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]; exact (Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ match v with | .inl _ => False.elim (by simp at hv) | .inr y => y
      invFun := fun y ↦ ⟨.inr y, by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | inl _ => simp at hv | inr _ => rfl
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin N₂)

theorem degree_completeBipartiteGraph_inr (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] (y : Fin N₂) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree (.inr y) = N₁ := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]; exact (Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ match v with | .inl x => x | .inr _ => False.elim (by simp at hv)
      invFun := fun x ↦ ⟨.inl x, by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | inl _ => rfl | inr _ => simp at hv
      right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin N₁)

theorem isColumnStochastic_completeBipartiteGraph {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    Matrix.IsColStochastic
      (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂))) :=
  isColumnStochastic_graphTransitionMatrix _ fun v ↦ by
    cases v <;> simp [degree_completeBipartiteGraph_inl,
      degree_completeBipartiteGraph_inr] <;> omega

theorem graphTransitionMatrix_completeBipartiteGraph_apply (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] (y x : Fin N₁ ⊕ Fin N₂) :
    graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂)) y x = match y, x with
      | .inr _, .inl _ => (N₂ : ℝ)⁻¹ | .inl _, .inr _ => (N₁ : ℝ)⁻¹ | _, _ => 0 := by
  rw [graphTransitionMatrix_apply, SimpleGraph.adjMatrix_apply]
  cases y <;> cases x <;>
    simp [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr, div_eq_inv_mul]

/-- Uniform right superposition $|h^{(V_1)}\rangle = N_2^{-1/2} \sum_{y \in V_2} |y\rangle$. -/
noncomputable def bipartitePartKetLeft (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  WithLp.toLp 2 fun v ↦ match v with | .inl _ => 0 | .inr _ => (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ)
theorem bipartitePartKetLeft_def (N₁ N₂ : ℕ) : bipartitePartKetLeft N₁ N₂ = WithLp.toLp 2
    fun v : Fin N₁ ⊕ Fin N₂ ↦ match v with
      | .inl _ => 0 | .inr _ => (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ) := by rw [bipartitePartKetLeft]; rfl
@[simp, grind =] theorem bipartitePartKetLeft_apply_inl (N₁ N₂ : ℕ) (x : Fin N₁) :
    (bipartitePartKetLeft N₁ N₂).ofLp (.inl x) = 0 := by rw [bipartitePartKetLeft_def]
@[simp, grind =] theorem bipartitePartKetLeft_apply_inr (N₁ N₂ : ℕ) (y : Fin N₂) :
    (bipartitePartKetLeft N₁ N₂).ofLp (.inr y) = (((Real.sqrt N₂)⁻¹ : ℝ) : ℂ) := by
  rw [bipartitePartKetLeft_def]

/-- Uniform left superposition $|h^{(V_2)}\rangle = N_1^{-1/2} \sum_{y \in V_1} |y\rangle$. -/
noncomputable def bipartitePartKetRight (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  WithLp.toLp 2 fun v ↦ match v with | .inl _ => (((Real.sqrt N₁)⁻¹ : ℝ) : ℂ) | .inr _ => 0
theorem bipartitePartKetRight_def (N₁ N₂ : ℕ) : bipartitePartKetRight N₁ N₂ = WithLp.toLp 2
    fun v : Fin N₁ ⊕ Fin N₂ ↦ match v with
      | .inl _ => (((Real.sqrt N₁)⁻¹ : ℝ) : ℂ) | .inr _ => 0 := by
  rw [bipartitePartKetRight]; rfl
@[simp, grind =] theorem bipartitePartKetRight_apply_inl (N₁ N₂ : ℕ) (x : Fin N₁) :
    (bipartitePartKetRight N₁ N₂).ofLp (.inl x) = (((Real.sqrt N₁)⁻¹ : ℝ) : ℂ) := by
  rw [bipartitePartKetRight_def]
@[simp, grind =] theorem bipartitePartKetRight_apply_inr (N₁ N₂ : ℕ) (y : Fin N₂) :
    (bipartitePartKetRight N₁ N₂).ofLp (.inr y) = 0 := by rw [bipartitePartKetRight_def]

private lemma sum_inner_inv_sqrt_eq_one {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℂ)
    (hf : ∀ i, f i = (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) : (∑ i : Fin n, ⟪f i, f i⟫_ℂ) = 1 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [hf, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact_mod_cast mul_inv_cancel₀ hpos.ne'
theorem isNormalizedState_bipartitePartKetLeft {N₁ N₂ : ℕ} (hN₂ : 1 ≤ N₂) :
    IsNormalizedState (bipartitePartKetLeft N₁ N₂) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fintype.sum_sum_type]
  simpa using sum_inner_inv_sqrt_eq_one hN₂ _ (bipartitePartKetLeft_apply_inr N₁ N₂)
theorem isNormalizedState_bipartitePartKetRight {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) :
    IsNormalizedState (bipartitePartKetRight N₁ N₂) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), PiLp.inner_apply, Fintype.sum_sum_type]
  simpa using sum_inner_inv_sqrt_eq_one hN₁ _ (bipartitePartKetRight_apply_inl N₁ N₂)

@[simp] theorem szegedyPhi_completeBipartite_inl (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] (x : Fin N₁) :
    szegedyPhi (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂))) (.inl x) =
      bipartitePartKetLeft N₁ N₂ := by
  ext y; cases y <;> simp [degree_completeBipartiteGraph_inl, Real.sqrt_inv]
@[simp] theorem szegedyPhi_completeBipartite_inr (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] (x : Fin N₂) :
    szegedyPhi (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂))) (.inr x) =
      bipartitePartKetRight N₁ N₂ := by
  ext y; cases y <;> simp [degree_completeBipartiteGraph_inr, Real.sqrt_inv]

/-- Eq. (7.14): two-part decomposition of `szegedyDiffuser` on $K_{N_1, N_2}$. -/
theorem szegedyDiffuser_completeBipartite (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    szegedyDiffuser (graphTransitionMatrix (completeBipartiteGraph (Fin N₁) (Fin N₂))) =
      (∑ x₁ : Fin N₁, edgeProdOp (ketBra (EuclideanSpace.single (.inl x₁) (1 : ℂ))
          (EuclideanSpace.single (.inl x₁) (1 : ℂ)))
        ((2 : ℂ) • ketBra (bipartitePartKetLeft N₁ N₂) (bipartitePartKetLeft N₁ N₂) -
          LinearMap.id)) +
      (∑ x₂ : Fin N₂, edgeProdOp (ketBra (EuclideanSpace.single (.inr x₂) (1 : ℂ))
          (EuclideanSpace.single (.inr x₂) (1 : ℂ)))
        ((2 : ℂ) • ketBra (bipartitePartKetRight N₁ N₂) (bipartitePartKetRight N₁ N₂) -
          LinearMap.id)) := by
  rw [szegedyDiffuser_eq_sum_prodOp, Fintype.sum_sum_type]; simp

/-! ### 2. Equal-size specialization $N_1 = N_2 = 2^{n_1}$ and eqs. (7.15)–(7.19) -/

/-- Bitstring bijection placing $|0\rangle|x\rangle$ in $V_1$ (`inl`) and $|1\rangle|x\rangle$
in $V_2$ (`inr`). -/
noncomputable def bipartiteRegVertexEquiv (n₁ : ℕ) :
    (Fin (n₁ + 1) → Bool) ≃ Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁) where
  toFun x := if x 0 then .inr (bitVecEquivFin n₁ fun i ↦ x i.succ)
    else .inl (bitVecEquivFin n₁ fun i ↦ x i.succ)
  invFun | .inl k => Fin.cons false ((bitVecEquivFin n₁).symm k)
         | .inr k => Fin.cons true ((bitVecEquivFin n₁).symm k)
  left_inv x := by
    cases hx : x 0 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;>
      exact funext (Fin.cases (by simp [hx]) fun _ ↦ by simp)
  right_inv v := by cases v <;> simp
theorem bipartiteRegVertexEquiv_apply (n₁ : ℕ) (x : Fin (n₁ + 1) → Bool) :
    bipartiteRegVertexEquiv n₁ x = if x 0 then .inr (bitVecEquivFin n₁ fun i ↦ x i.succ)
      else .inl (bitVecEquivFin n₁ fun i ↦ x i.succ) := by rw [bipartiteRegVertexEquiv]; rfl
@[simp] theorem bipartiteRegVertexEquiv_cons_false (n₁ : ℕ) (x : Fin n₁ → Bool) :
    bipartiteRegVertexEquiv n₁ (Fin.cons false x) = .inl (bitVecEquivFin n₁ x) := by
  rw [bipartiteRegVertexEquiv_apply]; simp
@[simp] theorem bipartiteRegVertexEquiv_cons_true (n₁ : ℕ) (x : Fin n₁ → Bool) :
    bipartiteRegVertexEquiv n₁ (Fin.cons true x) = .inr (bitVecEquivFin n₁ x) := by
  rw [bipartiteRegVertexEquiv_apply]; simp
@[simp] theorem bipartiteRegVertexEquiv_symm_inl (n₁ : ℕ) (k : Fin (2 ^ n₁)) :
    (bipartiteRegVertexEquiv n₁).symm (.inl k) = Fin.cons false ((bitVecEquivFin n₁).symm k) := by
  rw [bipartiteRegVertexEquiv]; rfl
@[simp] theorem bipartiteRegVertexEquiv_symm_inr (n₁ : ℕ) (k : Fin (2 ^ n₁)) :
    (bipartiteRegVertexEquiv n₁).symm (.inr k) = Fin.cons true ((bitVecEquivFin n₁).symm k) := by
  rw [bipartiteRegVertexEquiv]; rfl

/-- Single-register unitary bridge `QubitSpace (n₁ + 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V₁ ⊕ V₂)`. -/
noncomputable def bipartiteVertexSpaceEquiv (n₁ : ℕ) :
    QubitSpace (n₁ + 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bipartiteRegVertexEquiv n₁)
@[simp] theorem bipartiteVertexSpaceEquiv_apply (n₁ : ℕ) (ψ : QubitSpace (n₁ + 1)) (v) :
    (bipartiteVertexSpaceEquiv n₁ ψ).ofLp v = ψ.ofLp ((bipartiteRegVertexEquiv n₁).symm v) := by
  rw [bipartiteVertexSpaceEquiv]; rfl
@[simp] theorem bipartiteVertexSpaceEquiv_symm_apply (n₁ : ℕ)
    (φ : EuclideanSpace ℂ (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁))) (x) :
    ((bipartiteVertexSpaceEquiv n₁).symm φ).ofLp x = φ.ofLp (bipartiteRegVertexEquiv n₁ x) := by
  rw [bipartiteVertexSpaceEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl
@[simp] theorem bipartiteVertexSpaceEquiv_ket (n₁ : ℕ) (x : Fin (n₁ + 1) → Bool) :
    bipartiteVertexSpaceEquiv n₁ (ket x) =
      EuclideanSpace.single (bipartiteRegVertexEquiv n₁ x) 1 := by
  rw [bipartiteVertexSpaceEquiv, ket_def, EuclideanSpace.piLpCongrLeft_single]

/-- Two-register unitary bridge `QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] EdgeSpace (V₁ ⊕ V₂)`.
-/
noncomputable def bipartiteTwoRegEquiv (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] EdgeSpace (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((twoRegBitEquiv (n₁ + 1)).trans
    ((bipartiteRegVertexEquiv n₁).prodCongr (bipartiteRegVertexEquiv n₁)))
@[simp] theorem bipartiteTwoRegEquiv_apply (n₁ : ℕ) (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) (u v) :
    (bipartiteTwoRegEquiv n₁ ψ).ofLp (u, v) = ψ.ofLp (Fin.append
      ((bipartiteRegVertexEquiv n₁).symm u) ((bipartiteRegVertexEquiv n₁).symm v)) := by
  rw [bipartiteTwoRegEquiv]; simp
@[simp] theorem bipartiteTwoRegEquiv_symm_apply (n₁ : ℕ)
    (φ : EdgeSpace (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁))) (z) :
    ((bipartiteTwoRegEquiv n₁).symm φ).ofLp z =
      φ.ofLp (bipartiteRegVertexEquiv n₁ (fun i ↦ z (Fin.castAdd (n₁ + 1) i)),
        bipartiteRegVertexEquiv n₁ (fun j ↦ z (Fin.natAdd (n₁ + 1) j))) := by
  rw [bipartiteTwoRegEquiv, LinearIsometryEquiv.piLpCongrLeft_symm]; simp
@[simp] theorem bipartiteTwoRegEquiv_ket (n₁ : ℕ) (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    bipartiteTwoRegEquiv n₁ (ket z) =
      edgeKet (bipartiteRegVertexEquiv n₁ (fun i ↦ z (Fin.castAdd (n₁ + 1) i)))
        (bipartiteRegVertexEquiv n₁ (fun j ↦ z (Fin.natAdd (n₁ + 1) j))) := by
  rw [bipartiteTwoRegEquiv, ket_def, EuclideanSpace.piLpCongrLeft_single, edgeKet_def]; simp

private abbrev BSpace (n₁ : ℕ) := QubitSpace ((n₁ + 1) + (n₁ + 1))
private abbrev BGate (n₁ : ℕ) := BSpace n₁ ≃ₗᵢ[ℂ] BSpace n₁

private noncomputable def bipartiteTwoProd {n₁ : ℕ} (u v : QubitSpace (n₁ + 1)) : BSpace n₁ :=
  (bipartiteTwoRegEquiv n₁).symm
    (prodKet (bipartiteVertexSpaceEquiv n₁ u) (bipartiteVertexSpaceEquiv n₁ v))
private lemma bipartiteTwoProd_apply {n₁ : ℕ} (u v : QubitSpace (n₁ + 1)) (z) :
    (bipartiteTwoProd u v).ofLp z = u.ofLp (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) *
      v.ofLp (fun j ↦ z (Fin.natAdd (n₁ + 1) j)) := by simp [bipartiteTwoProd]
private lemma bipartiteTwoProd_pureQubitState {n₁ : ℕ} (a b : Fin (n₁ + 1) → Bool → ℂ) :
    bipartiteTwoProd (pureQubitState a) (pureQubitState b) = pureQubitState (Fin.append a b) := by
  ext z; rw [bipartiteTwoProd_apply, pureQubitState_apply, pureQubitState_apply,
    pureQubitState_apply]
  conv_rhs => rw [Fin.prod_univ_add]
  simp_rw [Fin.append_left, Fin.append_right]
/-- Mapping a product of `bipartiteVertexSpaceEquiv` pure qubit states back through
`bipartiteTwoRegEquiv.symm` yields `pureQubitState (Fin.append a b)`. -/
theorem bipartiteTwoRegEquiv_symm_prodKet_pureQubitState {n₁ : ℕ}
    (a b : Fin (n₁ + 1) → Bool → ℂ) :
    (bipartiteTwoRegEquiv n₁).symm
      (prodKet (bipartiteVertexSpaceEquiv n₁ (pureQubitState a))
        (bipartiteVertexSpaceEquiv n₁ (pureQubitState b))) = pureQubitState (Fin.append a b) :=
  bipartiteTwoProd_pureQubitState a b

/-- Two-register pure product state with MSB factors `b₁, b₂` and low factors `f₁, f₂`. -/
noncomputable def bipartitePure {n₁ : ℕ} (b₁ : Bool → ℂ) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) : QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  pureQubitState (Fin.append (Fin.cons b₁ f₁) (Fin.cons b₂ f₂))
theorem bipartitePure_def {n₁ : ℕ} (b₁ : Bool → ℂ) (f₁ : Fin n₁ → Bool → ℂ) (b₂ : Bool → ℂ)
    (f₂ : Fin n₁ → Bool → ℂ) : bipartitePure b₁ f₁ b₂ f₂ =
      pureQubitState (Fin.append (Fin.cons b₁ f₁) (Fin.cons b₂ f₂)) := by rw [bipartitePure]
@[simp, grind =] theorem bipartitePure_apply {n₁ : ℕ} (b₁ : Bool → ℂ) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    (bipartitePure b₁ f₁ b₂ f₂).ofLp z =
      b₁ (z (Fin.castAdd (n₁ + 1) 0)) * (∏ j : Fin n₁, f₁ j (z (Fin.castAdd (n₁ + 1) j.succ))) *
        (b₂ (z (Fin.natAdd (n₁ + 1) 0)) *
          (∏ j : Fin n₁, f₂ j (z (Fin.natAdd (n₁ + 1) j.succ)))) := by
  rw [bipartitePure_def, pureQubitState_apply, Fin.prod_univ_add, Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  simp_rw [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]

private lemma ket_cons_eq {n₁ : ℕ} (x : Fin (n₁ + 1) → Bool) :
    ket x = pureQubitState (Fin.cons (qubitBasisVec (x 0)) fun j ↦ qubitBasisVec (x j.succ)) := by
  rw [ket_eq_pureQubitState]; exact congr_arg pureQubitState (funext (Fin.cases rfl fun _ ↦ rfl))
private lemma ket_twoReg_eq {n₁ : ℕ} (w : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    ket w = bipartiteTwoProd (ket fun i ↦ w (Fin.castAdd (n₁ + 1) i))
      (ket fun j ↦ w (Fin.natAdd (n₁ + 1) j)) := by
  simp_rw [ket_eq_pureQubitState, bipartiteTwoProd_pureQubitState]
  exact congr_arg pureQubitState
    (funext (Fin.addCases (fun _ ↦ by rw [Fin.append_left]) fun _ ↦ by rw [Fin.append_right]))

private lemma edgeProdOp_prodKet_bip {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) (u : EuclideanSpace ℂ V)
    (v : EuclideanSpace ℂ W) : edgeProdOp A B (prodKet u v) = prodKet (A u) (B v) := by
  have hu : u = ∑ x : V, u.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    ext x; simp [WithLp.ofLp_sum, Pi.single_apply]
  have hv : v = ∑ y : W, v.ofLp y • EuclideanSpace.single y (1 : ℂ) := by
    ext y; simp [WithLp.ofLp_sum, Pi.single_apply]
  ext ⟨_, _⟩; rw [edgeProdOp_apply, prodKet_apply]
  conv_rhs => rw [hu, hv, map_sum, map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, prodKet_apply]; ring

/-- Conjugates a single-register operator to vertex space. -/
noncomputable abbrev bipartiteConjV {n₁ : ℕ} (A : QubitSpace (n₁ + 1) →ₗ[ℂ] QubitSpace (n₁ + 1)) :
    EuclideanSpace ℂ (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ n₁) ⊕ Fin (2 ^ n₁)) :=
  ((bipartiteVertexSpaceEquiv n₁).toLinearMap.comp A).comp
    (bipartiteVertexSpaceEquiv n₁).symm.toLinearMap

/-- Tensor-product operator $A \otimes B$ on `QubitSpace ((n₁ + 1) + (n₁ + 1))`. -/
noncomputable def bipartiteKronOp {n₁ : ℕ} (A B : QubitSpace (n₁ + 1) →ₗ[ℂ] QubitSpace (n₁ + 1)) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) →ₗ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  ((bipartiteTwoRegEquiv n₁).symm.toLinearMap).comp
    ((edgeProdOp (bipartiteConjV A) (bipartiteConjV B)).comp
      (bipartiteTwoRegEquiv n₁).toLinearMap)
theorem bipartiteKronOp_def {n₁ : ℕ} (A B : QubitSpace (n₁ + 1) →ₗ[ℂ] QubitSpace (n₁ + 1)) :
    bipartiteKronOp A B = ((bipartiteTwoRegEquiv n₁).symm.toLinearMap).comp
      ((edgeProdOp (bipartiteConjV A) (bipartiteConjV B)).comp
        (bipartiteTwoRegEquiv n₁).toLinearMap) := by rw [bipartiteKronOp]
private lemma bipartiteKronOp_twoProd {n₁ : ℕ} (A B : QubitSpace (n₁ + 1) →ₗ[ℂ] QubitSpace (n₁ + 1))
    (u v : QubitSpace (n₁ + 1)) :
    bipartiteKronOp A B (bipartiteTwoProd u v) = bipartiteTwoProd (A u) (B v) := by
  rw [bipartiteKronOp_def, LinearMap.comp_apply, LinearMap.comp_apply]
  change (bipartiteTwoRegEquiv n₁).symm (edgeProdOp (bipartiteConjV A) (bipartiteConjV B)
    (bipartiteTwoRegEquiv n₁ (bipartiteTwoProd u v))) = _
  rw [show bipartiteTwoRegEquiv n₁ (bipartiteTwoProd u v) = prodKet (bipartiteVertexSpaceEquiv n₁ u)
    (bipartiteVertexSpaceEquiv n₁ v) by rw [bipartiteTwoProd, LinearIsometryEquiv.apply_symm_apply],
    edgeProdOp_prodKet_bip]; simp [bipartiteConjV, bipartiteTwoProd]

private lemma bipartitePartKet_eq_pure_aux (n₁ : ℕ) (b : Bool) :
    pureQubitState (Fin.cons (qubitBasisVec b) (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false)) =
      (bipartiteVertexSpaceEquiv n₁).symm (if b then bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)
        else bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)) := by
  ext x; rw [bipartiteVertexSpaceEquiv_symm_apply, pureQubitState_apply, Fin.prod_univ_succ]
  have hlow : (∏ i : Fin n₁, (hadamardMat *ᵥ qubitBasisVec false) (x i.succ)) =
      (((Real.sqrt (2 ^ n₁ : ℝ))⁻¹ : ℝ) : ℂ) := by
    simpa [uniformSuperposition_def, pureQubitState_apply] using
      uniformSuperposition_apply n₁ (fun i ↦ x i.succ)
  rw [Fin.cons_zero]; simp only [Fin.cons_succ, hlow, bipartiteRegVertexEquiv_apply]
  cases b <;> cases hx : x 0 <;> simp

/-- Eq. (7.15a): $|h^{(V_1)}\rangle = |1\rangle|h\rangle^{\otimes n_1}$. -/
theorem bipartitePartKetLeft_eq_pure (n₁ : ℕ) :
    (bipartiteVertexSpaceEquiv n₁).symm (bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)) =
      pureQubitState (Fin.cons (qubitBasisVec true) fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) :=
  (bipartitePartKet_eq_pure_aux n₁ true).symm
/-- Eq. (7.15b): $|h^{(V_2)}\rangle = |0\rangle|h\rangle^{\otimes n_1}$. -/
theorem bipartitePartKetRight_eq_pure (n₁ : ℕ) :
    (bipartiteVertexSpaceEquiv n₁).symm (bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)) =
      pureQubitState
        (Fin.cons (qubitBasisVec false) fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) :=
  (bipartitePartKet_eq_pure_aux n₁ false).symm

private lemma bipartitePartProj_eq (n₁ : ℕ) (b : Bool) (φ : QubitSpace (n₁ + 1)) :
    (bipartiteVertexSpaceEquiv n₁).symm ((∑ x : Fin (2 ^ n₁),
      ketBra (EuclideanSpace.single (if b then Sum.inr x else Sum.inl x) (1 : ℂ))
        (EuclideanSpace.single (if b then Sum.inr x else Sum.inl x) (1 : ℂ)))
          (bipartiteVertexSpaceEquiv n₁ φ)) = singleQubitGate 0 (projBitMat b) φ := by
  ext z; simp only [bipartiteVertexSpaceEquiv_symm_apply, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, singleQubitGate_apply, Fintype.sum_bool, ketBra_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_single_left, map_one, one_mul,
    bipartiteVertexSpaceEquiv_apply, PiLp.ofLp_single, Pi.single_apply, projBitMat_apply,
    bipartiteRegVertexEquiv_apply]
  by_cases hzb : z 0 = b
  · have hup : Function.update z 0 b = z := funext (Fin.cases (by simp [hzb]) fun _ ↦ by simp)
    have hz_eq : Fin.cons b (fun i ↦ z i.succ) = z := funext (Fin.cases (by simp [hzb]) fun _ ↦ rfl)
    rw [Finset.sum_eq_single (bitVecEquivFin n₁ fun i ↦ z i.succ)]
    · cases b <;> simp [hzb, hup, hz_eq]
    · intro x _ hx; cases b <;> simp [hzb, hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero fun _ _ ↦ by cases b <;> cases h0 : z 0 <;> simp_all]
    cases b <;> cases h0 : z 0 <;> simp_all

/-- Eq. (7.16a): $\sum_{x \in V_1} |x\rangle\langle x| = |0\rangle\langle 0| \otimes I^{\otimes
n_1}$. -/
theorem bipartiteLeftProj_eq (n₁ : ℕ) (φ : QubitSpace (n₁ + 1)) :
    (bipartiteVertexSpaceEquiv n₁).symm ((∑ x : Fin (2 ^ n₁),
      ketBra (EuclideanSpace.single (.inl x) (1 : ℂ)) (EuclideanSpace.single (.inl x) (1 : ℂ)))
        (bipartiteVertexSpaceEquiv n₁ φ)) = singleQubitGate 0 projZeroMat φ := by
  simpa using bipartitePartProj_eq n₁ false φ
/-- Eq. (7.16b): $\sum_{x \in V_2} |x\rangle\langle x| = |1\rangle\langle 1| \otimes I^{\otimes
n_1}$. -/
theorem bipartiteRightProj_eq (n₁ : ℕ) (φ : QubitSpace (n₁ + 1)) :
    (bipartiteVertexSpaceEquiv n₁).symm ((∑ x : Fin (2 ^ n₁),
      ketBra (EuclideanSpace.single (.inr x) (1 : ℂ)) (EuclideanSpace.single (.inr x) (1 : ℂ)))
        (bipartiteVertexSpaceEquiv n₁ φ)) = singleQubitGate 0 projOneMat φ := by
  simpa using bipartitePartProj_eq n₁ true φ

/-- Single-register $I \otimes H^{\otimes n_1}$ unitary on `QubitSpace (n₁ + 1)`. -/
noncomputable def bipartiteRegLowHadamard (n₁ : ℕ) :
    QubitSpace (n₁ + 1) ≃ₗᵢ[ℂ] QubitSpace (n₁ + 1) :=
  circuitUnitaryPrefix ((List.finRange n₁).map fun j ↦
    singleQubitUnitary j.succ hadamardMat conjTranspose_hadamardMat_mul_self) n₁
private lemma bipartiteRegLowHadamard_prefix_pure (n₁ : ℕ) (b : Bool → ℂ)
    (f : Fin n₁ → Bool → ℂ) : ∀ {k : ℕ}, k ≤ n₁ →
      circuitUnitaryPrefix ((List.finRange n₁).map fun j ↦
        singleQubitUnitary j.succ hadamardMat conjTranspose_hadamardMat_mul_self)
          k (pureQubitState (Fin.cons b f)) =
        pureQubitState (Fin.cons b fun j ↦ if j.1 < k then hadamardMat *ᵥ f j else f j)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [circuitUnitaryPrefix_succ _ (by simpa using hk),
      bipartiteRegLowHadamard_prefix_pure n₁ b f (Nat.le_of_succ_le hk)]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, singleQubitUnitary_apply,
      singleQubitGate_pureQubitState, Fin.cons_succ]
    refine congr_arg pureQubitState (funext (Fin.cases (by
      rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero])
      fun j ↦ ?_))
    rw [Fin.cons_succ]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj; rw [show (⟨k, hk⟩ : Fin n₁).succ = ⟨k + 1, _⟩ from rfl, Function.update_self]
      rw [ite_eq_right_iff.mpr (by simp), ite_eq_left_iff.mpr (by simp)]
    · have hjk : j.1 ≠ k := fun e ↦ hj (Fin.ext e)
      rw [Function.update_of_ne (fun e ↦ hj (Fin.succ_injective _ e)), Fin.cons_succ]
      simp only [show j.1 < k + 1 ↔ j.1 < k by omega]
@[simp] theorem bipartiteRegLowHadamard_pure (n₁ : ℕ) (b : Bool → ℂ) (f : Fin n₁ → Bool → ℂ) :
    bipartiteRegLowHadamard n₁ (pureQubitState (Fin.cons b f)) =
      pureQubitState (Fin.cons b fun j ↦ hadamardMat *ᵥ f j) := by
  simpa [bipartiteRegLowHadamard] using bipartiteRegLowHadamard_prefix_pure n₁ b f le_rfl
@[simp] theorem bipartiteRegLowHadamard_involutive (n₁ : ℕ) (ψ : QubitSpace (n₁ + 1)) :
    bipartiteRegLowHadamard n₁ (bipartiteRegLowHadamard n₁ ψ) = ψ := by
  have hexp : ψ = ∑ x : Fin (n₁ + 1) → Bool, ψ.ofLp x • ket x := by ext y; simp [ket_apply]
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ket_cons_eq, bipartiteRegLowHadamard_pure, bipartiteRegLowHadamard_pure]
  congr 2; exact funext (Fin.cases rfl fun j ↦ by simp [Fin.cons_succ, Matrix.mulVec_mulVec])
@[simp] theorem bipartiteRegLowHadamard_symm (n₁ : ℕ) :
    (bipartiteRegLowHadamard n₁).symm = bipartiteRegLowHadamard n₁ :=
  LinearIsometryEquiv.ext fun ψ ↦
    (bipartiteRegLowHadamard n₁).symm_apply_eq.mpr (bipartiteRegLowHadamard_involutive n₁ ψ).symm

/-- Eq. (7.18) diffusion block $U^{(d_1)}$. -/
noncomputable def bipartiteUd1Op (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) →ₗ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  let ket10 := ket (Fin.cons true (fun _ : Fin n₁ ↦ false))
  bipartiteKronOp (singleQubitGate 0 projZeroMat) (((bipartiteRegLowHadamard n₁).toLinearMap).comp
    ((((2 : ℂ) • ketBra ket10 ket10 - LinearMap.id).comp
      (bipartiteRegLowHadamard n₁).toLinearMap)))
/-- Eq. (7.19) diffusion block $U^{(d_2)}$. -/
noncomputable def bipartiteUd2Op (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) →ₗ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  let ket00 := ket (Fin.cons false (fun _ : Fin n₁ ↦ false))
  bipartiteKronOp (singleQubitGate 0 projOneMat) (((bipartiteRegLowHadamard n₁).toLinearMap).comp
    ((((2 : ℂ) • ketBra ket00 ket00 - LinearMap.id).comp
      (bipartiteRegLowHadamard n₁).toLinearMap)))
theorem bipartiteUd1Op_def (n₁ : ℕ) : bipartiteUd1Op n₁ =
    let ket10 := ket (Fin.cons true (fun _ : Fin n₁ ↦ false))
    bipartiteKronOp (singleQubitGate 0 projZeroMat) (((bipartiteRegLowHadamard n₁).toLinearMap).comp
      ((((2 : ℂ) • ketBra ket10 ket10 - LinearMap.id).comp
        (bipartiteRegLowHadamard n₁).toLinearMap))) := by rw [bipartiteUd1Op]
theorem bipartiteUd2Op_def (n₁ : ℕ) : bipartiteUd2Op n₁ =
    let ket00 := ket (Fin.cons false (fun _ : Fin n₁ ↦ false))
    bipartiteKronOp (singleQubitGate 0 projOneMat) (((bipartiteRegLowHadamard n₁).toLinearMap).comp
      ((((2 : ℂ) • ketBra ket00 ket00 - LinearMap.id).comp
        (bipartiteRegLowHadamard n₁).toLinearMap))) := by rw [bipartiteUd2Op]

private lemma conj_bipartiteLowRefl (n₁ : ℕ) (b : Bool) :
    bipartiteConjV (((bipartiteRegLowHadamard n₁).toLinearMap).comp
      ((((2 : ℂ) • ketBra (ket (Fin.cons b (fun _ : Fin n₁ ↦ false)))
        (ket (Fin.cons b (fun _ : Fin n₁ ↦ false))) - LinearMap.id).comp
        (bipartiteRegLowHadamard n₁).toLinearMap))) =
      (2 : ℂ) • ketBra (if b then bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)
        else bipartitePartKetRight (2 ^ n₁) (2 ^ n₁))
          (if b then bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)
           else bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)) - LinearMap.id := by
  have hHket : bipartiteRegLowHadamard n₁ (ket (Fin.cons b (fun _ : Fin n₁ ↦ false))) =
      (bipartiteVertexSpaceEquiv n₁).symm (if b then bipartitePartKetLeft (2 ^ n₁) (2 ^ n₁)
        else bipartitePartKetRight (2 ^ n₁) (2 ^ n₁)) := by
    rw [ket_cons_eq, Fin.cons_zero]; simp_rw [Fin.cons_succ]
    rw [bipartiteRegLowHadamard_pure, bipartitePartKet_eq_pure_aux]
  refine LinearMap.ext fun φ ↦ (bipartiteVertexSpaceEquiv n₁).symm.injective ?_
  simp only [bipartiteConjV, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, ketBra_apply, map_sub, map_smul,
    bipartiteRegLowHadamard_involutive, hHket]
  rw [← (by rw [bipartiteRegLowHadamard_symm] :
      (bipartiteRegLowHadamard n₁).symm ((bipartiteVertexSpaceEquiv n₁).symm φ) =
        bipartiteRegLowHadamard n₁ ((bipartiteVertexSpaceEquiv n₁).symm φ)),
    ← LinearIsometryEquiv.inner_map_eq_flip, hHket, LinearIsometryEquiv.inner_map_map]

/-- Eqs. (7.14) and (7.18)–(7.19): under `bipartiteTwoRegEquiv n₁`, `bipartiteUd1Op n₁ +
bipartiteUd2Op n₁` equals `szegedyDiffuser` on $K_{2^{n_1}, 2^{n_1}}$. -/
theorem bipartiteUd1_add_Ud2_eq_szegedyDiffuser (n₁ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj]
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁ ((bipartiteUd1Op n₁ + bipartiteUd2Op n₁) ψ) =
      szegedyDiffuser
        (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (bipartiteTwoRegEquiv n₁ ψ) := by
  have hP : ∀ b : Bool, bipartiteConjV (singleQubitGate (0 : Fin (n₁ + 1)) (projBitMat b)) =
      ∑ x : Fin (2 ^ n₁),
        ketBra (EuclideanSpace.single (if b then .inr x else .inl x) (1 : ℂ))
          (EuclideanSpace.single (if b then .inr x else .inl x) (1 : ℂ)) := fun b ↦
    LinearMap.ext fun φ ↦ (bipartiteVertexSpaceEquiv n₁).symm.injective (by
      have h := bipartitePartProj_eq n₁ b ((bipartiteVertexSpaceEquiv n₁).symm φ)
      rw [LinearIsometryEquiv.apply_symm_apply] at h; simpa [bipartiteConjV] using h.symm)
  rw [LinearMap.add_apply, map_add, bipartiteUd1Op_def, bipartiteUd2Op_def, bipartiteKronOp_def,
    bipartiteKronOp_def]
  change bipartiteTwoRegEquiv n₁ ((bipartiteTwoRegEquiv n₁).symm _) +
      bipartiteTwoRegEquiv n₁ ((bipartiteTwoRegEquiv n₁).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, hP false,
    hP true, conj_bipartiteLowRefl n₁ true, conj_bipartiteLowRefl n₁ false]
  simp only [↓reduceIte, Bool.false_eq_true, szegedyDiffuser_completeBipartite,
    edgeProdOp_sum_left]; rfl

/-! ### 3. Figure 4 (`fig:qwalk_bipartite`) elementary circuit and eq. (7.17) oracle -/

/-- Bundled unitary `LinearIsometryEquiv` for `multiControlledGate` with `@[simp]` evaluators. -/
noncomputable def bipartiteMultiCtrlUnitary {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (multiControlledGate ctrls t U) (multiControlledGate ctrls t Uᴴ)
      (LinearMap.ext fun ψ ↦ by
        change multiControlledGate ctrls t U (multiControlledGate ctrls t Uᴴ ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, mul_eq_one_comm.mpr hU,
          multiControlledGate_one]; rfl)
      (LinearMap.ext fun ψ ↦ by
        change multiControlledGate ctrls t Uᴴ (multiControlledGate ctrls t U ψ) = ψ
        rw [multiControlledGate_comp_same ctrls t ht, hU, multiControlledGate_one]; rfl))
    (inner_multiControlledGate_of_unitary ctrls t ht hU)
@[simp] theorem bipartiteMultiCtrlUnitary_apply {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    bipartiteMultiCtrlUnitary ctrls t ht U hU ψ = multiControlledGate ctrls t U ψ := by
  rw [bipartiteMultiCtrlUnitary]; rfl
@[simp] theorem bipartiteMultiCtrlUnitary_symm_apply {n : ℕ} (ctrls : List (Fin n × Bool))
    (t : Fin n) (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (ψ) :
    (bipartiteMultiCtrlUnitary ctrls t ht U hU).symm ψ = multiControlledGate ctrls t Uᴴ ψ := by
  rw [bipartiteMultiCtrlUnitary]; rfl

/-- Wire index for the most significant qubit (part selector) of register 1. -/
abbrev bipartiteReg1MSB (n₁ : ℕ) : Fin ((n₁ + 1) + (n₁ + 1)) := Fin.castAdd (n₁ + 1) 0
/-- Wire index for the `j`-th vertex-index qubit of register 1. -/
abbrev bipartiteReg1Low (n₁ : ℕ) (j : Fin n₁) : Fin ((n₁ + 1) + (n₁ + 1)) :=
  Fin.castAdd (n₁ + 1) j.succ
/-- Wire index for the most significant qubit (part selector) of register 2. -/
abbrev bipartiteReg2MSB (n₁ : ℕ) : Fin ((n₁ + 1) + (n₁ + 1)) := Fin.natAdd (n₁ + 1) 0
/-- Wire index for the `j`-th vertex-index qubit of register 2. -/
abbrev bipartiteReg2Low (n₁ : ℕ) (j : Fin n₁) : Fin ((n₁ + 1) + (n₁ + 1)) :=
  Fin.natAdd (n₁ + 1) j.succ

private lemma pauliX_unitary : pauliXComplexMatᴴ * pauliXComplexMat = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
private lemma pauliZ_unitary : pauliZComplexMatᴴ * pauliZComplexMat = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]
private lemma xzx_unitary : (pauliXComplexMat * pauliZComplexMat * pauliXComplexMat)ᴴ *
    (pauliXComplexMat * pauliZComplexMat * pauliXComplexMat) = 1 := by
  ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply]

/-- Columns 2/4 (`b = false`) or 6/10 (`b = true`) of Fig. 4: `b`-controlled $H$ gates. -/
noncomputable def bipartiteCtrlHGates (n₁ : ℕ) (b : Bool) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  (List.finRange n₁).map fun j ↦ bipartiteMultiCtrlUnitary [(bipartiteReg1MSB n₁, b)]
    (bipartiteReg2Low n₁ j) (by simp [Fin.ext_iff]) hadamardMat conjTranspose_hadamardMat_mul_self
@[simp] theorem bipartiteCtrlHGates_length (n₁ : ℕ) (b : Bool) :
    (bipartiteCtrlHGates n₁ b).length = n₁ := by simp [bipartiteCtrlHGates]
/-- $(n_1 + 1)$-controlled $Z$ on `reg2MSB` (`reg1MSB = b`, `reg2Low = 0`). -/
noncomputable def bipartiteCtrlZGate (n₁ : ℕ) (b : Bool) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartiteMultiCtrlUnitary ((bipartiteReg1MSB n₁, b) ::
      (List.finRange n₁).map fun j ↦ (bipartiteReg2Low n₁ j, false))
    (bipartiteReg2MSB n₁) (fun cb hcb ↦ by
      rcases List.mem_cons.mp hcb with rfl | hmem
      · simp [Fin.ext_iff]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem; simp [Fin.ext_iff])
    pauliZComplexMat pauliZ_unitary
/-- Column 3 of Fig. 4: multi-controlled $Z$ gate for $U_{d_1}$ (`reg1MSB = 0`). -/
noncomputable abbrev bipartiteUd1ZGate (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartiteCtrlZGate n₁ false
/-- $U_{d_1}$ elementary gate sequence (Fig. 4, Cols 2–4). -/
noncomputable def bipartiteFig4Ud1Gates (n₁ : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  bipartiteCtrlHGates n₁ false ++ [bipartiteUd1ZGate n₁] ++ bipartiteCtrlHGates n₁ false
theorem bipartiteFig4Ud1Gates_def (n₁ : ℕ) : bipartiteFig4Ud1Gates n₁ =
    bipartiteCtrlHGates n₁ false ++ [bipartiteUd1ZGate n₁] ++ bipartiteCtrlHGates n₁ false := by
  rw [bipartiteFig4Ud1Gates]
@[simp] theorem bipartiteFig4Ud1Gates_length (n₁ : ℕ) :
    (bipartiteFig4Ud1Gates n₁).length = 2 * n₁ + 1 := by simp [bipartiteFig4Ud1Gates]; omega
/-- Columns 7 and 9 of Fig. 4: $1$-controlled $X$ from `reg1MSB` to `reg2MSB`. -/
noncomputable def bipartiteUd2XGate (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartiteMultiCtrlUnitary [(bipartiteReg1MSB n₁, true)] (bipartiteReg2MSB n₁)
    (by simp [Fin.ext_iff]) pauliXComplexMat pauliX_unitary
/-- Column 8 of Fig. 4: multi-controlled $Z$ gate for $U_{d_2}$ (`reg1MSB = 1`). -/
noncomputable abbrev bipartiteUd2ZGate (n₁ : ℕ) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartiteCtrlZGate n₁ true
/-- $U_{d_2}$ elementary gate sequence (Fig. 4, Cols 6–10). -/
noncomputable def bipartiteFig4Ud2Gates (n₁ : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  bipartiteCtrlHGates n₁ true ++ [bipartiteUd2XGate n₁, bipartiteUd2ZGate n₁,
    bipartiteUd2XGate n₁] ++ bipartiteCtrlHGates n₁ true
theorem bipartiteFig4Ud2Gates_def (n₁ : ℕ) : bipartiteFig4Ud2Gates n₁ =
    bipartiteCtrlHGates n₁ true ++ [bipartiteUd2XGate n₁, bipartiteUd2ZGate n₁,
      bipartiteUd2XGate n₁] ++ bipartiteCtrlHGates n₁ true := by
  rw [bipartiteFig4Ud2Gates]
@[simp] theorem bipartiteFig4Ud2Gates_length (n₁ : ℕ) :
    (bipartiteFig4Ud2Gates n₁).length = 2 * n₁ + 3 := by simp [bipartiteFig4Ud2Gates]; omega
/-- Full Fig. 4 diffusion gate sequence $U_{d_1} \cdot U_{d_2}$. -/
noncomputable def bipartiteFig4UdGates (n₁ : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  bipartiteFig4Ud1Gates n₁ ++ bipartiteFig4Ud2Gates n₁
theorem bipartiteFig4UdGates_def (n₁ : ℕ) :
    bipartiteFig4UdGates n₁ = bipartiteFig4Ud1Gates n₁ ++ bipartiteFig4Ud2Gates n₁ := by
  rw [bipartiteFig4UdGates]
@[simp] theorem bipartiteFig4UdGates_length (n₁ : ℕ) :
    (bipartiteFig4UdGates n₁).length = 4 * n₁ + 4 := by simp [bipartiteFig4UdGates]; omega
/-- Register-SWAP gate list (Fig. 4, Cols 11–14). -/
noncomputable def bipartiteFig4SwapGates (n₁ : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  (List.finRange (n₁ + 1)).reverse.map fun j ↦
    swapQubits (Fin.castAdd (n₁ + 1) j) (Fin.natAdd (n₁ + 1) j)
theorem bipartiteFig4SwapGates_def (n₁ : ℕ) : bipartiteFig4SwapGates n₁ =
    (List.finRange (n₁ + 1)).reverse.map fun j ↦
      swapQubits (Fin.castAdd (n₁ + 1) j) (Fin.natAdd (n₁ + 1) j) := by
  rw [bipartiteFig4SwapGates]
@[simp] theorem bipartiteFig4SwapGates_length (n₁ : ℕ) :
    (bipartiteFig4SwapGates n₁).length = n₁ + 1 := by simp [bipartiteFig4SwapGates]
/-- Complete Fig. 4 single-step quantum walk gate sequence. -/
noncomputable def bipartiteFig4WalkGates (n₁ : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  bipartiteFig4UdGates n₁ ++ bipartiteFig4SwapGates n₁
theorem bipartiteFig4WalkGates_def (n₁ : ℕ) :
    bipartiteFig4WalkGates n₁ = bipartiteFig4UdGates n₁ ++ bipartiteFig4SwapGates n₁ := by
  rw [bipartiteFig4WalkGates]
@[simp] theorem bipartiteFig4WalkGates_length (n₁ : ℕ) :
    (bipartiteFig4WalkGates n₁).length = 5 * n₁ + 5 := by simp [bipartiteFig4WalkGates]; omega
/-- Elementary multi-controlled oracle gate $U^{(o)}$ marking `Sum.inl (bitVecEquivFin n₁ xStar)`.
-/
noncomputable def bipartiteOracleGate (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  bipartiteMultiCtrlUnitary ((List.finRange n₁).map fun j ↦ (bipartiteReg1Low n₁ j, xStar j))
    (bipartiteReg1MSB n₁)
    (fun cb hcb ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcb; simp [Fin.ext_iff])
    (pauliXComplexMat * pauliZComplexMat * pauliXComplexMat) xzx_unitary
/-- Eq. (7.17) operator $I - 2|0\rangle\langle 0| \otimes |x^*\rangle\langle x^*| \otimes
|1\rangle\langle 1| \otimes I^{\otimes n_1}$. -/
noncomputable def bipartiteOracleEq717 (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    QubitSpace ((n₁ + 1) + (n₁ + 1)) →ₗ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
  let x0 := ket (Fin.cons false xStar)
  LinearMap.id - (2 : ℂ) • bipartiteKronOp (ketBra x0 x0) (singleQubitGate 0 projOneMat)
theorem bipartiteOracleEq717_def (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    bipartiteOracleEq717 n₁ xStar = let x0 := ket (Fin.cons false xStar)
      LinearMap.id - (2 : ℂ) • bipartiteKronOp (ketBra x0 x0) (singleQubitGate 0 projOneMat) := by
  rw [bipartiteOracleEq717]
/-- Complete Fig. 4 single-iteration search circuit $U^{(o)} U^{(w)} U^{(w)}$. -/
noncomputable def bipartiteFig4SearchGates (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  bipartiteFig4WalkGates n₁ ++ bipartiteFig4WalkGates n₁ ++ [bipartiteOracleGate n₁ xStar]
theorem bipartiteFig4SearchGates_def (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    bipartiteFig4SearchGates n₁ xStar =
      bipartiteFig4WalkGates n₁ ++ bipartiteFig4WalkGates n₁ ++ [bipartiteOracleGate n₁ xStar] := by
  rw [bipartiteFig4SearchGates]
@[simp] theorem bipartiteFig4SearchGates_length (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    (bipartiteFig4SearchGates n₁ xStar).length = 10 * n₁ + 11 := by
  simp [bipartiteFig4SearchGates]; omega
/-- Concatenation of `T` iterations of `bipartiteFig4SearchGates`. -/
noncomputable def bipartiteFig4SearchIterGates (n₁ : ℕ) (xStar : Fin n₁ → Bool) (T : ℕ) :
    List (QubitSpace ((n₁ + 1) + (n₁ + 1)) ≃ₗᵢ[ℂ] QubitSpace ((n₁ + 1) + (n₁ + 1))) :=
  (List.replicate T (bipartiteFig4SearchGates n₁ xStar)).flatten
theorem bipartiteFig4SearchIterGates_def (n₁ : ℕ) (xStar : Fin n₁ → Bool) (T : ℕ) :
    bipartiteFig4SearchIterGates n₁ xStar T =
      (List.replicate T (bipartiteFig4SearchGates n₁ xStar)).flatten := by
  rw [bipartiteFig4SearchIterGates]
@[simp] theorem bipartiteFig4SearchIterGates_length (n₁ : ℕ) (xStar : Fin n₁ → Bool) (T : ℕ) :
    (bipartiteFig4SearchIterGates n₁ xStar T).length = T * (10 * n₁ + 11) := by
  simp [bipartiteFig4SearchIterGates]

private lemma circuitUnitaryPrefix_singleton_apply {n : ℕ}
    (g : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    circuitUnitaryPrefix [g] 1 ψ = g ψ := by
  rw [circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_zero]; rfl

private lemma multiControlled_pure_inactive {n : ℕ} {ctrls : List (Fin n × Bool)} {t : Fin n}
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) {a : Fin n → Bool → ℂ}
    {c₀ : Fin n} {b₀ : Bool} (hmem : (c₀, b₀) ∈ ctrls) (ha : a c₀ b₀ = 0) :
    multiControlledGate ctrls t U (pureQubitState a) = pureQubitState a := by
  ext x; rw [multiControlledGate_apply]; split_ifs with hc
  · have hxc : x c₀ = b₀ := by simpa using List.all_eq_true.mp hc (c₀, b₀) hmem
    have hz1 : ∀ b, ∏ i, a i (Function.update x t b i) = 0 := fun b ↦ Finset.prod_eq_zero
      (Finset.mem_univ c₀) (by rw [Function.update_of_ne (ht _ hmem), hxc, ha])
    have hz0 : ∏ i, a i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [hxc, ha])
    simp [pureQubitState_apply, hz1, hz0]
  · rfl

private lemma multiControlled_pure_active {n : ℕ} {ctrls : List (Fin n × Bool)} {t : Fin n}
    (ht : ∀ cb ∈ ctrls, cb.1 ≠ t) (U : Matrix Bool Bool ℂ) {a : Fin n → Bool → ℂ}
    (ha : ∀ cb ∈ ctrls, a cb.1 (!cb.2) = 0) :
    multiControlledGate ctrls t U (pureQubitState a) =
      pureQubitState (Function.update a t (U *ᵥ a t)) := by
  ext x; rw [multiControlledGate_apply]; split_ifs with hc
  · rw [← singleQubitGate_apply, singleQubitGate_pureQubitState]
  · obtain ⟨cb, hmem, hne⟩ : ∃ cb ∈ ctrls, x cb.1 ≠ cb.2 := by
      by_contra! hall; exact hc (List.all_eq_true.mpr fun cb hc ↦ by simp [hall cb hc])
    have hx : x cb.1 = !cb.2 := Bool.eq_not_iff.mpr hne
    rw [pureQubitState_apply, pureQubitState_apply,
      Finset.prod_eq_zero (Finset.mem_univ cb.1) (by rw [hx, ha cb hmem]),
      Finset.prod_eq_zero (Finset.mem_univ cb.1)
        (by rw [Function.update_of_ne (ht cb hmem), hx, ha cb hmem])]

private lemma multiControlled_diag_apply {n : ℕ} (ctrls : List (Fin n × Bool)) (t : Fin n)
    {U : Matrix Bool Bool ℂ} {d : Bool → ℂ} (hU : ∀ a b, U a b = if a = b then d a else 0)
    (ψ : QubitSpace n) (z : Fin n → Bool) :
    (multiControlledGate ctrls t U ψ).ofLp z =
      if ctrls.all (fun cb ↦ z cb.1 == cb.2) then d (z t) * ψ.ofLp z else ψ.ofLp z := by
  rw [multiControlledGate_apply]; split_ifs
  · have hup : Function.update z t (z t) = z := Function.update_eq_self t z
    rw [Fintype.sum_bool]; cases hzt : z t <;> rw [hzt] at hup <;> simp [hU, hup]
  · rfl

private lemma bipartiteReg2Low_inj {n₁ : ℕ} : Function.Injective (bipartiteReg2Low n₁) :=
  fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; simp [bipartiteReg2Low] at this; omega)

/-- Prefix action of `bipartiteCtrlHGates n₁ b₀` on pure bipartite qubit states. -/
theorem bipartiteCtrlHGates_prefix_qubit (n₁ : ℕ) (b₀ b₁ : Bool) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) : ∀ {k : ℕ}, k ≤ n₁ →
      circuitUnitaryPrefix (bipartiteCtrlHGates n₁ b₀) k
        (bipartitePure (qubitBasisVec b₁) f₁ b₂ f₂) = bipartitePure (qubitBasisVec b₁) f₁ b₂
          (fun j ↦ if b₁ = b₀ ∧ j.1 < k then hadamardMat *ᵥ f₂ j else f₂ j)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [circuitUnitaryPrefix_succ _ (by simpa using hk),
      bipartiteCtrlHGates_prefix_qubit n₁ b₀ b₁ f₁ b₂ f₂ (Nat.le_of_succ_le hk)]
    simp only [bipartiteCtrlHGates, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      bipartiteMultiCtrlUnitary_apply, bipartitePure_def]
    by_cases h : b₁ = b₀
    · subst h; simp only [true_and]
      rw [multiControlled_pure_active (by simp [Fin.ext_iff]) _ fun cb hcb ↦ by
        rcases List.mem_singleton.mp hcb with rfl; rw [Fin.append_left, Fin.cons_zero]
        cases b₁ <;> simp]
      have hval : Fin.append (Fin.cons (qubitBasisVec b₁) f₁) (Fin.cons b₂ fun j ↦
          if j.1 < k then hadamardMat *ᵥ f₂ j else f₂ j)
          (bipartiteReg2Low n₁ ⟨k, Nat.lt_of_succ_le hk⟩) = f₂ ⟨k, hk⟩ := by
        rw [bipartiteReg2Low, Fin.append_right, Fin.cons_succ]
        exact ite_eq_right_iff.mpr (by simp)
      rw [hval]; refine congr_arg pureQubitState (funext (Fin.addCases (fun i ↦ by
        rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left])
        (Fin.cases (by rw [Function.update_of_ne (by simp [Fin.ext_iff]), Fin.append_right,
          Fin.append_right, Fin.cons_zero, Fin.cons_zero]) fun j ↦ by
          by_cases hj : j = ⟨k, hk⟩
          · subst hj
            rw [show Fin.natAdd (n₁ + 1) (⟨k, hk⟩ : Fin n₁).succ =
                bipartiteReg2Low n₁ ⟨k, Nat.lt_of_succ_le hk⟩ from rfl,
              Function.update_self, Fin.append_right, Fin.cons_succ, ite_eq_left_iff.mpr (by simp)]
          · have hjk : j.1 ≠ k := fun e ↦ hj (Fin.ext e)
            rw [show Fin.natAdd (n₁ + 1) j.succ = bipartiteReg2Low n₁ j from rfl,
              Function.update_of_ne (fun e ↦ hj (bipartiteReg2Low_inj e)), Fin.append_right,
              Fin.cons_succ, Fin.append_right, Fin.cons_succ]
            simp only [show j.1 < k + 1 ↔ j.1 < k by omega])))
    · rw [multiControlled_pure_inactive (by simp [Fin.ext_iff]) _ List.mem_cons_self
        (by rw [Fin.append_left, Fin.cons_zero]; simp [Ne.symm h]), ← bipartitePure_def]
      congr 1; funext j; simp [h]

/-- Full `n₁`-gate action of `bipartiteCtrlHGates n₁ b₀` on pure bipartite qubit states. -/
theorem bipartiteCtrlHGates_qubit (n₁ : ℕ) (b₀ b₁ : Bool) (f₁ : Fin n₁ → Bool → ℂ)
    (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) :
    circuitUnitaryPrefix (bipartiteCtrlHGates n₁ b₀) n₁
        (bipartitePure (qubitBasisVec b₁) f₁ b₂ f₂) =
      bipartitePure (qubitBasisVec b₁) f₁ b₂
        (fun j ↦ if b₁ = b₀ then hadamardMat *ᵥ f₂ j else f₂ j) := by
  simpa using bipartiteCtrlHGates_prefix_qubit n₁ b₀ b₁ f₁ b₂ f₂ le_rfl

/-- Active-MSB action of `bipartiteCtrlZGate n₁ b₀` on pure bipartite qubit states. -/
theorem mcz_reg2_pure {n₁ : ℕ} (b₀ b₂ : Bool) (f₁ f₂ : Fin n₁ → Bool → ℂ) :
    bipartiteCtrlZGate n₁ b₀ (bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec b₂) f₂) =
      bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec b₂) f₂ -
        (if b₂ then 2 * ∏ j : Fin n₁, f₂ j false else 0) •
          bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec true)
            (fun _ ↦ qubitBasisVec false) := by
  ext z; simp only [bipartiteCtrlZGate, bipartiteMultiCtrlUnitary_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [multiControlled_diag_apply _ _ (d := fun b ↦ if b then -1 else 1)
    (fun a b ↦ by cases a <;> cases b <;> simp)]
  have hall : ((bipartiteReg1MSB n₁, b₀) :: (List.finRange n₁).map fun j ↦
      (bipartiteReg2Low n₁ j, false)).all (fun cb ↦ z cb.1 == cb.2) = true ↔
      z (bipartiteReg1MSB n₁) = b₀ ∧ ∀ j : Fin n₁, z (bipartiteReg2Low n₁ j) = false := by
    simp [List.all_eq_true]
  by_cases hc : z (bipartiteReg1MSB n₁) = b₀ ∧ ∀ j : Fin n₁, z (bipartiteReg2Low n₁ j) = false
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hall.mpr hc) h]
    simp only [bipartitePure_apply, hc.1, hc.2, qubitBasisVec_apply, ↓reduceIte, one_mul]
    cases z (bipartiteReg2MSB n₁) <;> cases b₂ <;> simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hall.mp h) hc]
    have hz0 : (bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec true)
        (fun _ ↦ qubitBasisVec false)).ofLp z = 0 := by
      rw [bipartitePure_apply]; simp only [not_and] at hc
      by_cases h1 : z (bipartiteReg1MSB n₁) = b₀
      · obtain ⟨j, hj⟩ := not_forall.mp (hc h1)
        have hjb : z (Fin.natAdd (n₁ + 1) j.succ) = true := Bool.eq_true_of_not_eq_false hj
        have hzprod : (∏ j : Fin n₁, qubitBasisVec false (z (Fin.natAdd (n₁ + 1) j.succ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hjb]; simp [qubitBasisVec_apply])
        rw [hzprod]; ring
      · simp [h1]
    rw [hz0, mul_zero, sub_zero]

/-- Inactive-MSB action of `bipartiteCtrlZGate n₁ b₀` on pure bipartite qubit states. -/
theorem mcz_reg2_inactive_msb {n₁ : ℕ} {b₀ b₁ : Bool} (hne : b₁ ≠ b₀)
    (f₁ : Fin n₁ → Bool → ℂ) (b₂ : Bool → ℂ) (f₂ : Fin n₁ → Bool → ℂ) :
    bipartiteCtrlZGate n₁ b₀ (bipartitePure (qubitBasisVec b₁) f₁ b₂ f₂) =
      bipartitePure (qubitBasisVec b₁) f₁ b₂ f₂ := by
  simp only [bipartiteCtrlZGate, bipartiteMultiCtrlUnitary_apply, bipartitePure_def]
  exact multiControlled_pure_inactive (fun cb hcb ↦ by
      rcases List.mem_cons.mp hcb with rfl | hmem
      · simp [Fin.ext_iff]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem; simp [Fin.ext_iff])
    _ List.mem_cons_self (by rw [Fin.append_left, Fin.cons_zero]; simp [Ne.symm hne])

/-- Active-MSB (`reg1MSB = true`) action of `bipartiteUd2XGate` flips `reg2MSB`. -/
theorem bipartiteUd2XGate_active {n₁ : ℕ} (f₁ : Fin n₁ → Bool → ℂ) (b₂ : Bool)
    (f₂ : Fin n₁ → Bool → ℂ) :
    bipartiteUd2XGate n₁ (bipartitePure (qubitBasisVec true) f₁ (qubitBasisVec b₂) f₂) =
      bipartitePure (qubitBasisVec true) f₁ (qubitBasisVec (!b₂)) f₂ := by
  simp only [bipartiteUd2XGate, bipartiteMultiCtrlUnitary_apply, bipartitePure_def]
  rw [multiControlled_pure_active (by simp [Fin.ext_iff]) _ fun cb hcb ↦ by
    rcases List.mem_singleton.mp hcb with rfl; rw [Fin.append_left, Fin.cons_zero]; simp]
  rw [Fin.append_right, Fin.cons_zero]
  refine congr_arg pureQubitState (funext (Fin.addCases (fun i ↦ by
      rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left])
    (Fin.cases (by
        rw [Function.update_self, Fin.append_right, Fin.cons_zero]
        ext s; cases b₂ <;> cases s <;> simp [Matrix.mulVec, dotProduct])
      fun j ↦ by rw [Function.update_of_ne (by simp [Fin.ext_iff]), Fin.append_right,
                    Fin.append_right, Fin.cons_succ, Fin.cons_succ])))

/-- Inactive-MSB (`reg1MSB = false`) action of `bipartiteUd2XGate` leaves states unchanged. -/
theorem bipartiteUd2XGate_inactive {n₁ : ℕ} (f₁ : Fin n₁ → Bool → ℂ) (b₂ : Bool → ℂ)
    (f₂ : Fin n₁ → Bool → ℂ) :
    bipartiteUd2XGate n₁ (bipartitePure (qubitBasisVec false) f₁ b₂ f₂) =
      bipartitePure (qubitBasisVec false) f₁ b₂ f₂ := by
  simp only [bipartiteUd2XGate, bipartiteMultiCtrlUnitary_apply, bipartitePure_def]
  exact multiControlled_pure_inactive (by simp [Fin.ext_iff]) _ List.mem_cons_self
    (by rw [Fin.append_left, Fin.cons_zero]; simp)

private noncomputable def bipartiteUdMidGates (n₁ : ℕ) : Bool → List (BGate n₁)
  | false => [bipartiteUd1ZGate n₁]
  | true => [bipartiteUd2XGate n₁, bipartiteUd2ZGate n₁, bipartiteUd2XGate n₁]

private lemma bipartiteUdMidGates_pure {n₁ : ℕ} (b₀ b₁ b₂ : Bool) (f₁ f₂ : Fin n₁ → Bool → ℂ) :
    circuitUnitaryPrefix (bipartiteUdMidGates n₁ b₀) (bipartiteUdMidGates n₁ b₀).length
        (bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂) =
      bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂ -
        (if b₁ = b₀ ∧ b₂ = !b₀ then 2 * ∏ j : Fin n₁, f₂ j false else 0) •
          bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec (!b₀))
            (fun _ ↦ qubitBasisVec false) := by
  cases b₀
  · rw [bipartiteUdMidGates, List.length_singleton, circuitUnitaryPrefix_singleton_apply]
    by_cases h : b₁ = false
    · subst h; simpa using mcz_reg2_pure false b₂ f₁ f₂
    · have hb1 : b₁ = true := Bool.eq_true_of_not_eq_false h
      subst hb1; simp [mcz_reg2_inactive_msb]
  · rw [bipartiteUdMidGates,
      show [bipartiteUd2XGate n₁, bipartiteUd2ZGate n₁, bipartiteUd2XGate n₁].length = 3 from rfl,
      circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_succ _ (by simp),
      circuitUnitaryPrefix_succ _ (by simp), circuitUnitaryPrefix_zero]
    simp only [LinearIsometryEquiv.coe_refl, id_eq, List.getElem_cons_zero, List.getElem_cons_succ]
    by_cases h : b₁ = true
    · subst h; rw [bipartiteUd2XGate_active, mcz_reg2_pure, map_sub, map_smul,
        bipartiteUd2XGate_active, bipartiteUd2XGate_active, Bool.not_not]
      cases b₂ <;> simp
    · have hb1 : b₁ = false := Bool.eq_false_iff.mpr h
      subst hb1; simp [bipartiteUd2XGate_inactive, mcz_reg2_inactive_msb]

private lemma bipartiteFig4UdBlock_pure {n₁ : ℕ} (b₀ b₁ b₂ : Bool) (f₁ f₂ : Fin n₁ → Bool → ℂ) :
    let G := bipartiteCtrlHGates n₁ b₀ ++ bipartiteUdMidGates n₁ b₀ ++ bipartiteCtrlHGates n₁ b₀
    circuitUnitaryPrefix G G.length (bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂) =
      bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂ -
        (if b₁ = b₀ ∧ b₂ = !b₀ then 2 * ∏ j : Fin n₁, (hadamardMat *ᵥ f₂ j) false else 0) •
          bipartitePure (qubitBasisVec b₀) f₁ (qubitBasisVec (!b₀))
            (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by
  intro G; rw [show G = bipartiteCtrlHGates n₁ b₀ ++ bipartiteUdMidGates n₁ b₀ ++
      bipartiteCtrlHGates n₁ b₀ from rfl, List.length_append, circuitUnitaryPrefix_append_add,
    List.length_append, circuitUnitaryPrefix_append_add, bipartiteCtrlHGates_length,
    bipartiteCtrlHGates_qubit]
  by_cases h : b₁ = b₀
  · subst h; simp only [↓reduceIte, bipartiteUdMidGates_pure, true_and, map_sub, map_smul,
      bipartiteCtrlHGates_qubit]
    rw [show (fun j : Fin n₁ ↦ hadamardMat *ᵥ (hadamardMat *ᵥ f₂ j)) = f₂ from
      funext fun j ↦ by simp [Matrix.mulVec_mulVec]]
  · simp [h, bipartiteUdMidGates_pure, bipartiteCtrlHGates_qubit]

private lemma singleQubitGate_projBit_ket {n₁ : ℕ} (b : Bool) (x : Fin (n₁ + 1) → Bool) :
    singleQubitGate 0 (projBitMat b) (ket x) = if x 0 = b then ket x else 0 := by
  rw [ket_cons_eq, singleQubitGate_pureQubitState, Fin.cons_zero]
  have hm : projBitMat b *ᵥ qubitBasisVec (x 0) = if x 0 = b then qubitBasisVec (x 0) else 0 := by
    ext s; cases b <;> cases x 0 <;> cases s <;> simp [Matrix.mulVec, dotProduct]
  rw [hm]; split_ifs
  · exact congr_arg pureQubitState (funext (Fin.cases (by simp) fun _ ↦ by simp))
  · ext w; simp [pureQubitState_apply, Fin.prod_univ_succ]

private lemma bipartiteUdOp_ket_eval (n₁ : ℕ) (b₁ b₂ : Bool)
    (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    let x₁ := fun i ↦ z (Fin.castAdd (n₁ + 1) i)
    let x₂ := fun j ↦ z (Fin.natAdd (n₁ + 1) j)
    let f₁ := fun j ↦ qubitBasisVec (x₁ j.succ)
    let f₂ := fun j ↦ qubitBasisVec (x₂ j.succ)
    bipartiteKronOp (singleQubitGate 0 (projBitMat b₁))
        (((bipartiteRegLowHadamard n₁).toLinearMap).comp
          ((((2 : ℂ) • ketBra (ket (Fin.cons b₂ fun _ : Fin n₁ ↦ false))
            (ket (Fin.cons b₂ fun _ : Fin n₁ ↦ false)) - LinearMap.id).comp
            (bipartiteRegLowHadamard n₁).toLinearMap))) (ket z) =
      if x₁ 0 = b₁ then
        (if x₂ 0 = b₂ then 2 * ∏ j : Fin n₁, (hadamardMat *ᵥ f₂ j) false else 0) •
          bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂)
            (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) - ket z else 0 := by
  intro x₁ x₂ f₁ f₂
  have hsub : ∀ u v₁ v₂ : QubitSpace (n₁ + 1),
      bipartiteTwoProd u (v₁ - v₂) = bipartiteTwoProd u v₁ - bipartiteTwoProd u v₂ :=
    fun _ _ _ ↦ by ext w; simp [bipartiteTwoProd_apply, mul_sub]
  have hsm : ∀ (u : QubitSpace (n₁ + 1)) (c : ℂ) v,
      bipartiteTwoProd u (c • v) = c • bipartiteTwoProd u v :=
    fun _ _ _ ↦ by ext w; simp [bipartiteTwoProd_apply, mul_left_comm]
  have hzl : ∀ v : QubitSpace (n₁ + 1), bipartiteTwoProd 0 v = 0 := fun _ ↦ by
    ext w; simp [bipartiteTwoProd_apply]
  conv_lhs => rw [ket_twoReg_eq z]
  rw [bipartiteKronOp_twoProd, singleQubitGate_projBit_ket]
  by_cases h1 : x₁ 0 = b₁
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]
    let v := bipartiteRegLowHadamard n₁ (ket x₂)
    have hv : v = pureQubitState (Fin.cons (qubitBasisVec (x₂ 0)) fun j ↦ hadamardMat *ᵥ f₂ j) := by
      dsimp [v]; rw [ket_cons_eq x₂, bipartiteRegLowHadamard_pure]
    have hinn : ⟪ket (Fin.cons b₂ fun _ : Fin n₁ ↦ false), v⟫_ℂ =
        if x₂ 0 = b₂ then ∏ j : Fin n₁, (hadamardMat *ᵥ f₂ j) false else 0 := by
      rw [inner_ket_left, hv, pureQubitState_apply, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_zero, Fin.cons_succ, qubitBasisVec_apply]
      by_cases h2 : x₂ 0 = b₂
      · simp [h2]
      · rw [ite_eq_right (Ne.symm h2), zero_mul, ite_eq_right h2]
    have hH2 : bipartiteRegLowHadamard n₁ (ket (Fin.cons b₂ fun _ : Fin n₁ ↦ false)) =
        pureQubitState
          (Fin.cons (qubitBasisVec b₂) fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by
      rw [ket_cons_eq, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [bipartiteRegLowHadamard_pure]
    have hx1 : ket x₁ = pureQubitState (Fin.cons (qubitBasisVec b₁) f₁) := by rw [ket_cons_eq, h1]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ketBra_apply]
    change bipartiteTwoProd (ket x₁) (bipartiteRegLowHadamard n₁
      ((2 : ℂ) • ⟪ket (Fin.cons b₂ fun _ ↦ false), v⟫_ℂ •
        ket (Fin.cons b₂ fun _ ↦ false) - v)) = _
    rw [hinn, map_sub, map_smul, map_smul, hH2, bipartiteRegLowHadamard_involutive, hsub, hsm, hsm,
      ← ket_twoReg_eq z, hx1, bipartiteTwoProd_pureQubitState, ← bipartitePure_def]
    by_cases h2 : x₂ 0 = b₂
    · simp only [h2, ↓reduceIte]; rw [smul_smul]
    · simp [h2]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, hzl]

private lemma bipartiteFig4UdGates_pure (n₁ : ℕ) (b₁ b₂ : Bool) (f₁ f₂ : Fin n₁ → Bool → ℂ) :
    circuitUnitaryPrefix (bipartiteFig4UdGates n₁) (bipartiteFig4UdGates n₁).length
        (bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂) =
      bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂) f₂ -
        (if b₁ = !b₂ then 2 * ∏ j : Fin n₁, (hadamardMat *ᵥ f₂ j) false else 0) •
          bipartitePure (qubitBasisVec b₁) f₁ (qubitBasisVec b₂)
            (fun _ ↦ hadamardMat *ᵥ qubitBasisVec false) := by
  rw [bipartiteFig4UdGates, List.length_append, circuitUnitaryPrefix_append_add,
    show bipartiteFig4Ud1Gates n₁ =
      bipartiteCtrlHGates n₁ false ++ bipartiteUdMidGates n₁ false ++
        bipartiteCtrlHGates n₁ false from rfl,
    show bipartiteFig4Ud2Gates n₁ =
      bipartiteCtrlHGates n₁ true ++ bipartiteUdMidGates n₁ true ++
        bipartiteCtrlHGates n₁ true from rfl]
  cases b₁ <;> cases b₂
  · rw [bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      ite_eq_right (by decide), zero_smul, sub_zero]
  · rw [bipartiteFig4UdBlock_pure, ite_eq_left (by decide), map_sub, map_smul,
      bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      ite_eq_left (by decide), Bool.not_false]
  · rw [bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      bipartiteFig4UdBlock_pure, ite_eq_left (by decide), ite_eq_left (by decide), Bool.not_true]
  · rw [bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      bipartiteFig4UdBlock_pure, ite_eq_right (by decide), zero_smul, sub_zero,
      ite_eq_right (by decide), zero_smul, sub_zero]

/-- Fig. 4 diffusion block `bipartiteFig4UdGates` implements `-szegedyDiffuser`. -/
theorem bipartiteFig4Ud_eq_neg_szegedyDiffuser (n₁ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj]
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁
        (circuitUnitaryPrefix (bipartiteFig4UdGates n₁) (bipartiteFig4UdGates n₁).length ψ) =
      -szegedyDiffuser
        (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (bipartiteTwoRegEquiv n₁ ψ) := by
  have hop : (circuitUnitaryPrefix (bipartiteFig4UdGates n₁)
      (bipartiteFig4UdGates n₁).length).toLinearMap = -(bipartiteUd1Op n₁ + bipartiteUd2Op n₁) := by
    refine LinearMap.ext fun φ ↦ ?_
    have hexp : φ = ∑ z, φ.ofLp z • ket z := by ext y; simp [ket_apply]
    rw [hexp, map_sum, map_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    let x₁ : Fin (n₁ + 1) → Bool := fun i ↦ z (Fin.castAdd (n₁ + 1) i)
    let x₂ : Fin (n₁ + 1) → Bool := fun j ↦ z (Fin.natAdd (n₁ + 1) j)
    let f₁ : Fin n₁ → Bool → ℂ := fun j ↦ qubitBasisVec (x₁ j.succ)
    let f₂ : Fin n₁ → Bool → ℂ := fun j ↦ qubitBasisVec (x₂ j.succ)
    have hz : ket z = bipartitePure (qubitBasisVec (x₁ 0)) f₁ (qubitBasisVec (x₂ 0)) f₂ := by
      rw [ket_twoReg_eq z, ket_cons_eq x₁, ket_cons_eq x₂, bipartiteTwoProd_pureQubitState,
        bipartitePure_def]
    have h1 := bipartiteUdOp_ket_eval n₁ false true z
    have h2 := bipartiteUdOp_ket_eval n₁ true false z
    rw [LinearMap.neg_apply, LinearMap.add_apply, bipartiteUd1Op_def, bipartiteUd2Op_def,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    change circuitUnitaryPrefix (bipartiteFig4UdGates n₁) (bipartiteFig4UdGates n₁).length
        (ket z) =
      -(bipartiteKronOp (singleQubitGate 0 projZeroMat) _ (ket z) +
        bipartiteKronOp (singleQubitGate 0 projOneMat) _ (ket z))
    dsimp only at h1 h2
    dsimp only [x₁, x₂, f₁, f₂] at hz
    rw [show projZeroMat = projBitMat false from rfl, show projOneMat = projBitMat true from rfl,
      h1, h2, hz, bipartiteFig4UdGates_pure]
    change _ = -((if z (Fin.castAdd (n₁ + 1) 0) = false then _ else 0) +
      (if z (Fin.castAdd (n₁ + 1) 0) = true then _ else 0))
    by_cases hx1 : z (Fin.castAdd (n₁ + 1) 0) = false <;>
      by_cases hx2 : z (Fin.natAdd (n₁ + 1) 0) = false
    · simp only [hx1, hx2, Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_smul, sub_zero,
        zero_sub, add_zero, neg_neg]
    · have hx2t := Bool.eq_true_of_not_eq_false hx2
      simp only [hx1, hx2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero, neg_sub]
    · have hx1t := Bool.eq_true_of_not_eq_false hx1
      simp only [hx1t, hx2, Bool.not_false, Bool.true_eq_false, ↓reduceIte, zero_add, neg_sub]
    · have hx1t := Bool.eq_true_of_not_eq_false hx1
      have hx2t := Bool.eq_true_of_not_eq_false hx2
      simp only [hx1t, hx2t, Bool.not_true, Bool.true_eq_false, ↓reduceIte, zero_smul, sub_zero,
        zero_sub, zero_add, neg_neg]
  have h1 := LinearMap.congr_fun hop ψ
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.neg_apply] at h1
  rw [h1, map_neg, bipartiteUd1_add_Ud2_eq_szegedyDiffuser]

/-- Prefix evaluation of Fig. 4 SWAP layers `bipartiteFig4SwapGates`. -/
theorem bipartiteSwap_prefix_apply (n₁ : ℕ) : ∀ {k : ℕ}, k ≤ n₁ + 1 →
    ∀ (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool),
      (circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) k ψ).ofLp z = ψ.ofLp (Fin.addCases
        (fun i ↦ if n₁ - i.1 < k then z (Fin.natAdd (n₁ + 1) i) else z (Fin.castAdd (n₁ + 1) i))
        (fun i ↦ if n₁ - i.1 < k then z (Fin.castAdd (n₁ + 1) i)
          else z (Fin.natAdd (n₁ + 1) i)))
  | 0, _, ψ, z => by
    simp only [circuitUnitaryPrefix_zero, LinearIsometryEquiv.coe_refl, id_eq, Nat.not_lt_zero,
      ↓reduceIte]
    exact congr_arg ψ.ofLp (funext (Fin.addCases (fun _ ↦ by rw [Fin.addCases_left])
      (fun _ ↦ by rw [Fin.addCases_right])))
  | k + 1, hk, ψ, z => by
    rw [circuitUnitaryPrefix_succ _ (by simpa using hk)]
    have hgate : (bipartiteFig4SwapGates n₁)[k]'(by simpa using hk) = swapQubits
        (Fin.castAdd (n₁ + 1) ⟨n₁ - k, by omega⟩) (Fin.natAdd (n₁ + 1) ⟨n₁ - k, by omega⟩) := by
      simp [bipartiteFig4SwapGates]
    rw [hgate, swapQubits_apply, bipartiteSwap_prefix_apply n₁ (Nat.le_of_succ_le hk)]
    refine congr_arg ψ.ofLp (funext (Fin.addCases ?_ ?_)) <;> intro i <;>
      rcases Nat.lt_trichotomy (n₁ - i.1) k with hlt | heq | hgt <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    all_goals first
      | (have hi : i = ⟨n₁ - k, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
         rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hi]
         first | rw [Equiv.swap_apply_left] | rw [Equiv.swap_apply_right])
      | rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; have := i.2; omega)
            (by simp [Fin.ext_iff]; have := i.2; omega)]
      | rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; have := i.2; omega)
            (by simp [Fin.ext_iff]; have := i.2; omega)]

/-- Fig. 4 SWAP block `bipartiteFig4SwapGates` implements `szegedySwap`. -/
theorem bipartiteFig4Swap_eq_szegedySwap (n₁ : ℕ) (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁
        (circuitUnitaryPrefix (bipartiteFig4SwapGates n₁) (bipartiteFig4SwapGates n₁).length ψ) =
      szegedySwap (bipartiteTwoRegEquiv n₁ ψ) := by
  ext ⟨u, v⟩; rw [szegedySwap_apply, bipartiteTwoRegEquiv_apply, bipartiteTwoRegEquiv_apply,
    bipartiteFig4SwapGates_length, bipartiteSwap_prefix_apply n₁ le_rfl]
  refine congr_arg ψ.ofLp (funext (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)))
  · simp only [Fin.addCases_left, show n₁ - i.1 < n₁ + 1 by omega, ↓reduceIte]
    rw [Fin.append_left, Fin.append_right]
  · simp only [Fin.addCases_right, show n₁ - i.1 < n₁ + 1 by omega, ↓reduceIte]
    rw [Fin.append_right, Fin.append_left]

/-- Fig. 4 walk circuit `bipartiteFig4WalkGates` implements `-szegedyWalk`. -/
theorem bipartiteFig4Walk_eq_neg_szegedyWalk (n₁ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj]
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁
        (circuitUnitaryPrefix (bipartiteFig4WalkGates n₁) (bipartiteFig4WalkGates n₁).length ψ) =
      -szegedyWalk (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (bipartiteTwoRegEquiv n₁ ψ) := by
  rw [bipartiteFig4WalkGates, List.length_append, circuitUnitaryPrefix_append_add,
    bipartiteFig4Swap_eq_szegedySwap, bipartiteFig4Ud_eq_neg_szegedyDiffuser, map_neg,
    szegedyWalk_apply]

@[simp, grind =] theorem bipartiteOracleGate_apply (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    (bipartiteOracleGate n₁ xStar ψ).ofLp z =
      if (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar then -ψ.ofLp z
      else ψ.ofLp z := by
  rw [bipartiteOracleGate, bipartiteMultiCtrlUnitary_apply,
    multiControlled_diag_apply _ _ (d := fun b ↦ if b then 1 else -1)
      (fun a b ↦ by cases a <;> cases b <;> simp [Matrix.mul_apply])]
  have hall : ((List.finRange n₁).map fun j ↦ (bipartiteReg1Low n₁ j, xStar j)).all
      (fun cb ↦ z cb.1 == cb.2) = true ↔ ∀ j : Fin n₁, z (bipartiteReg1Low n₁ j) = xStar j := by
    simp [List.all_eq_true]
  have hiff : ((List.finRange n₁).map fun j ↦ (bipartiteReg1Low n₁ j, xStar j)).all
      (fun cb ↦ z cb.1 == cb.2) = true ∧ z (bipartiteReg1MSB n₁) = false ↔
      (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar := by
    rw [hall]; exact ⟨fun ⟨hm, h0⟩ ↦ funext (Fin.cases h0 hm),
      fun hx ↦ ⟨fun j ↦ by simpa using congr_fun hx j.succ, by simpa using congr_fun hx 0⟩⟩
  by_cases hx : (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar
  · obtain ⟨hm, hz0⟩ := hiff.mpr hx; simp [hx, hm, hz0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    by_cases hc : ((List.finRange n₁).map fun j ↦ (bipartiteReg1Low n₁ j, xStar j)).all
        (fun cb ↦ z cb.1 == cb.2) = true
    · have hz0 : z (bipartiteReg1MSB n₁) = true :=
        Bool.eq_true_of_not_eq_false fun h0 ↦ hx (hiff.mp ⟨hc, h0⟩)
      simp [hc, hz0]
    · simp [hc]

theorem bipartiteOracleGate_eq_szegedyOracle (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁ (bipartiteOracleGate n₁ xStar ψ) =
      szegedyOracle (.inl (bitVecEquivFin n₁ xStar)) (bipartiteTwoRegEquiv n₁ ψ) := by
  ext ⟨u, v⟩; rw [szegedyOracle_apply, bipartiteTwoRegEquiv_apply, bipartiteTwoRegEquiv_apply,
    bipartiteOracleGate_apply]
  have hiff : (bipartiteRegVertexEquiv n₁).symm u = Fin.cons false xStar ↔
      u = .inl (bitVecEquivFin n₁ xStar) := by
    rw [show Fin.cons false xStar =
        (bipartiteRegVertexEquiv n₁).symm (.inl (bitVecEquivFin n₁ xStar)) by simp,
      (bipartiteRegVertexEquiv n₁).symm.apply_eq_iff_eq]
  simp only [Fin.append_left]
  change (if (bipartiteRegVertexEquiv n₁).symm u = Fin.cons false xStar then _ else _) = _
  simp only [hiff]

private lemma bipartiteOracleEq717_apply (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (ψ : BSpace n₁) (z : Fin ((n₁ + 1) + (n₁ + 1)) → Bool) :
    (bipartiteOracleEq717 n₁ xStar ψ).ofLp z =
      if (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar ∧
          z (bipartiteReg2MSB n₁) = true then -ψ.ofLp z else ψ.ofLp z := by
  have hexp : ψ = ∑ w, ψ.ofLp w • ket w := by ext y; simp [ket_apply]
  have hzl : ∀ v : QubitSpace (n₁ + 1), bipartiteTwoProd 0 v = 0 := fun _ ↦ by
    ext y; simp [bipartiteTwoProd_apply]
  have hzr : ∀ u : QubitSpace (n₁ + 1), bipartiteTwoProd u 0 = 0 := fun _ ↦ by
    ext y; simp [bipartiteTwoProd_apply]
  have hbasis : ∀ w : Fin ((n₁ + 1) + (n₁ + 1)) → Bool, bipartiteOracleEq717 n₁ xStar (ket w) =
      if (fun i ↦ w (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar ∧
          w (bipartiteReg2MSB n₁) = true then -ket w else ket w := fun w ↦ by
    have hkb : ∀ w₁ : Fin (n₁ + 1) → Bool,
        ketBra (ket (Fin.cons false xStar)) (ket (Fin.cons false xStar)) (ket w₁) =
          if w₁ = Fin.cons false xStar then ket w₁ else 0 := fun w₁ ↦ by
      rw [ketBra_apply, inner_ket_left, ket_apply]
      by_cases h : w₁ = Fin.cons false xStar <;> simp [h, Ne.symm]
    rw [bipartiteOracleEq717_def, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ket_twoReg_eq w, bipartiteKronOp_twoProd, hkb, singleQubitGate_projBit_ket]
    by_cases h1 : (fun i ↦ w (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar
    · by_cases h2 : w (bipartiteReg2MSB n₁) = true
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h1, h2⟩ hc, ← ket_twoReg_eq]; module
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 h2, hzr, smul_zero, sub_zero, ← ket_twoReg_eq]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, hzl, smul_zero,
        sub_zero, ← ket_twoReg_eq, ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 h1]
  conv_lhs => rw [hexp, map_sum]; simp only [map_smul, hbasis]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single z]
  · split_ifs <;> simp
  · intro w _ hw; split_ifs <;> simp [ket_apply, hw.symm]
  · intro h; exact (h (Finset.mem_univ z)).elim

/-- Eq. (7.17) agrees with `szegedyOracle` on all states supported away from `(V₁, V₁)`. -/
theorem bipartiteOracleEq717_eq_on_oppositePart (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1)))
    (hsupp : ∀ z, z (bipartiteReg1MSB n₁) = false → z (bipartiteReg2MSB n₁) = false →
      ψ.ofLp z = 0) :
    bipartiteTwoRegEquiv n₁ (bipartiteOracleEq717 n₁ xStar ψ) =
      szegedyOracle (.inl (bitVecEquivFin n₁ xStar)) (bipartiteTwoRegEquiv n₁ ψ) := by
  rw [← bipartiteOracleGate_eq_szegedyOracle]; congr 1; ext z
  rw [bipartiteOracleEq717_apply, bipartiteOracleGate_apply]
  by_cases h1 : (fun i ↦ z (Fin.castAdd (n₁ + 1) i)) = Fin.cons false xStar
  · by_cases h2 : z (bipartiteReg2MSB n₁) = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h1, h2⟩ hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]
    · have hz1 : z (bipartiteReg1MSB n₁) = false := by simpa using congr_fun h1 0
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.2 h2,
        ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
        hsupp z hz1 (Bool.eq_false_iff.mpr h2), neg_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 h1, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]

/-- Erratum witness for eq. (7.17): on `(V₁, V₁)` states `|0, x*⟩|0, 0⟩`, `bipartiteOracleEq717`
differs from `szegedyOracle`. -/
theorem bipartiteOracleEq717_ne_szegedyOracle (n₁ : ℕ) (xStar : Fin n₁ → Bool) :
    let ψ : QubitSpace ((n₁ + 1) + (n₁ + 1)) :=
      ket (Fin.append (Fin.cons false xStar) (fun _ ↦ false))
    bipartiteTwoRegEquiv n₁ (bipartiteOracleEq717 n₁ xStar ψ) ≠
      szegedyOracle (.inl (bitVecEquivFin n₁ xStar)) (bipartiteTwoRegEquiv n₁ ψ) := by
  intro ψ h; rw [← bipartiteOracleGate_eq_szegedyOracle] at h
  have hval := congr_arg (fun φ : BSpace n₁ ↦ φ.ofLp (Fin.append (Fin.cons false xStar)
    (fun _ ↦ false))) ((bipartiteTwoRegEquiv n₁).injective h)
  rw [bipartiteOracleEq717_apply, bipartiteOracleGate_apply] at hval
  simp only [Fin.append_left, bipartiteReg2MSB, Fin.append_right, Bool.false_eq_true, and_false,
    ↓reduceIte, ψ, ket_apply] at hval; norm_num at hval

/-- Fig. 4 single-iteration search circuit `bipartiteFig4SearchGates` implements `+szegedySearch`.
-/
theorem bipartiteFig4Search_eq_szegedySearch (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj]
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁
        (circuitUnitaryPrefix (bipartiteFig4SearchGates n₁ xStar)
          (bipartiteFig4SearchGates n₁ xStar).length ψ) =
      szegedySearch (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (.inl (bitVecEquivFin n₁ xStar)) (bipartiteTwoRegEquiv n₁ ψ) := by
  rw [bipartiteFig4SearchGates, List.length_append, circuitUnitaryPrefix_append_add,
    List.length_append, circuitUnitaryPrefix_append_add, List.length_singleton,
    circuitUnitaryPrefix_singleton_apply, bipartiteOracleGate_eq_szegedyOracle,
    bipartiteFig4Walk_eq_neg_szegedyWalk, bipartiteFig4Walk_eq_neg_szegedyWalk,
    map_neg (szegedyWalk _), neg_neg, szegedySearch_apply]

/-- `T` concatenated iterations of `bipartiteFig4SearchGates` implement `(szegedySearch ...)^T`.
-/
theorem bipartiteFig4SearchIter_eq_szegedySearch_pow (n₁ : ℕ) (xStar : Fin n₁ → Bool)
    [DecidableRel (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))).Adj] (T : ℕ)
    (ψ : QubitSpace ((n₁ + 1) + (n₁ + 1))) :
    bipartiteTwoRegEquiv n₁
        (circuitUnitaryPrefix (bipartiteFig4SearchIterGates n₁ xStar T)
          (bipartiteFig4SearchIterGates n₁ xStar T).length ψ) =
      (szegedySearch
        (graphTransitionMatrix (completeBipartiteGraph (Fin (2 ^ n₁)) (Fin (2 ^ n₁))))
        (.inl (bitVecEquivFin n₁ xStar)) ^ T) (bipartiteTwoRegEquiv n₁ ψ) := by
  induction T generalizing ψ with
  | zero => simp [bipartiteFig4SearchIterGates]
  | succ T ih =>
    rw [bipartiteFig4SearchIterGates, List.replicate_succ, List.flatten_cons, List.length_append,
      circuitUnitaryPrefix_append_add]
    change bipartiteTwoRegEquiv n₁ (circuitUnitaryPrefix (bipartiteFig4SearchIterGates n₁ xStar T)
        (bipartiteFig4SearchIterGates n₁ xStar T).length
        (circuitUnitaryPrefix (bipartiteFig4SearchGates n₁ xStar)
          (bipartiteFig4SearchGates n₁ xStar).length ψ)) = _
    rw [ih, bipartiteFig4Search_eq_szegedySearch, pow_succ, mul_apply_eq_comp]

end Papers.arxiv_2104_11396
