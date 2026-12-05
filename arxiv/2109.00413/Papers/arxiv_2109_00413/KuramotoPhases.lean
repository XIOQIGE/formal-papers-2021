module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gemma Rosell-Tarragó, Albert Díaz-Guilera,
   "Quasi-symmetries in complex networks: a dynamical model approach", arXiv:2109.00413 (v1),
   https://arxiv.org/abs/2109.00413, DOI: https://doi.org/10.1093/comnet/cnab025. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00413.Symmetries

import Mathlib.Algebra.Order.Star.Real

/-!
# Linearized Kuramoto–Sakaguchi Steady State and Orbit-Phase Invariance

Formalizes Subsection 2.2 and Appendix A of Rosell-Tarragó & Díaz-Guilera (arXiv:2109.00413v1),
plus the grounded-Laplacian positivity result cited in Appendix C:
- Linearization of the Kuramoto–Sakaguchi oscillator model (`linKSField`), steady-state
  frequency synchronization `Ω = ω - K α ⟨d⟩`, and the Laplacian system
  `L θ = α (⟨d⟩ 1 - d)` (Appendix A, Eqs. 6–7 & 14–18).
- Positive definiteness, invertibility, entrywise nonnegativity, and strict row-sum positivity
  `∑ k, (L_tilde⁻¹) i k > 0` of the reduced (grounded) Laplacian `L_tilde` on connected graphs
  (Section 2.2, Appendix C).
- Canonical reduced steady-state phase vector `reducedPhase G α r`, uniqueness modulo additive
  constants, reference-node invariance of phase differences, and the main forward theorem:
  nodes in the same `Aut(G)`-orbit share identical steady-state phases (Section 2.2, Eqs. 8–14).
- Exact scope of the intermediate reduced-permutation step `L_tilde P_tilde φ = L_tilde φ` when the
  automorphism fixes the reference vertex `r`.

## Main declarations

- `Papers.arxiv_2109_00413.avgDegree`, `linKSField`, `linKSField_eq_lapMatrix`,
  `steadyState_freq_eq`, `steadyState_lapMatrix_iff`
- `Papers.arxiv_2109_00413.reducedLaplacian`, `posDef_reducedLaplacian`,
  `inv_reducedLaplacian_nonneg`, `sum_inv_reducedLaplacian_pos`
- `Papers.arxiv_2109_00413.reducedPhase`, `lapMatrix_mulVec_reducedPhase`,
  `steadyState_sub_ref_eq_reducedPhase`, `reducedPhase_sub_invariant`
- `Papers.arxiv_2109_00413.steadyState_aut_invariant`, `steadyState_eq_of_sameOrbit`,
  `reducedPhase_eq_of_sameOrbit`, `linKS_steadyState_eq_of_sameOrbit`,
  `reducedLaplacian_mulVec_reducedPerm_of_fix`

## Source correspondence

- `ap:KMLinear` (Eqs. 14–18) & `subsec:SymmetriesDetection` (Eqs. 6–10): `avgDegree`,
  `linKSField`, `linKSField_eq_lapMatrix`, `steadyState_freq_eq`, `steadyState_lapMatrix_iff`,
  `reducedLaplacian`, `reducedPhase`, `lapMatrix_mulVec_reducedPhase`,
  `reducedPhase_sub_invariant`.
- `subsec:SymmetriesDetection` (Eqs. 11–14): `steadyState_aut_invariant`,
  `steadyState_eq_of_sameOrbit`, `reducedPhase_eq_of_sameOrbit`,
  `reducedLaplacian_mulVec_reducedPerm_of_fix`.
- `ap:biconditional` (Eq. 22): `inv_reducedLaplacian_nonneg`, `sum_inv_reducedLaplacian_pos`.

## Formalization Notes

- In Subsection 2.2 (Eq. 13), passing from `L P θ = L θ` to `L_tilde P_tilde φ = L_tilde φ` by
  deleting row and column `r` from `P` requires `σ r = r`; `steadyState_aut_invariant` proves the
  orbit-equality theorem directly on `L`, while `reducedLaplacian_mulVec_reducedPerm_of_fix`
  records the conditional reduced identity under `σ r = r` (see `Counterexamples.lean` when
  `σ r ≠ r`).
-/

public section

namespace Papers.arxiv_2109_00413

open Finset Matrix

section LinearizedKS

variable {V : Type*} [Fintype V]

/-- Average vertex degree `⟨d⟩ = (∑ i, d_i) / |V|` of a finite simple graph `G`. -/
noncomputable def avgDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ i : V, (G.degree i : ℝ)) / Fintype.card V

theorem avgDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ i : V, (G.degree i : ℝ)) / Fintype.card V := by rfl

/-- On any nonempty finite graph, the degree deviations `⟨d⟩ - d_i` sum to zero. -/
theorem sum_sub_avgDegree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∑ i : V, (avgDegree G - (G.degree i : ℝ)) = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avgDegree_def,
    mul_div_cancel₀ _ hcard, sub_self]

/-- The linearized Kuramoto–Sakaguchi vector field at node `i`:
`ω + K ∑ j, A_{ij} (θ_j - θ_i - α)`. -/
def linKSField (G : SimpleGraph V) [DecidableRel G.Adj] (ω K α : ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ω + K * ∑ j : V, G.adjMatrix ℝ i j * (θ j - θ i - α)

theorem linKSField_def (G : SimpleGraph V) [DecidableRel G.Adj] (ω K α : ℝ) (θ : V → ℝ) (i : V) :
    linKSField G ω K α θ i = ω + K * ∑ j : V, G.adjMatrix ℝ i j * (θ j - θ i - α) := by rfl

/-- **Appendix A (`ap:KMLinear`)**: the linearized Kuramoto–Sakaguchi vector field expressed via
the graph Laplacian `L = D - A` (Eq. 15). -/
theorem linKSField_eq_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω K α : ℝ) (θ : V → ℝ) (i : V) :
    linKSField G ω K α θ i =
      ω - K * (G.lapMatrix ℝ *ᵥ θ) i - K * α * (G.degree i : ℝ) := by
  rw [linKSField_def, SimpleGraph.lapMatrix_mulVec_apply]
  have hadj_sum :
      ∑ j : V, G.adjMatrix ℝ i j * (θ j - θ i - α) =
        (∑ u ∈ G.neighborFinset i, θ u) - (G.degree i : ℝ) * θ i - α * (G.degree i : ℝ) := by
    have hsplit :
        (∑ j : V, G.adjMatrix ℝ i j * (θ j - θ i - α)) =
          (∑ j : V, G.adjMatrix ℝ i j * θ j) -
            (∑ j : V, G.adjMatrix ℝ i j * θ i) -
            (∑ j : V, G.adjMatrix ℝ i j * α) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ j : V, G.adjMatrix ℝ i j * θ j) = ∑ u ∈ G.neighborFinset i, θ u := by
      rw [← G.adjMatrix_dotProduct (α := ℝ) i θ, dotProduct]
    have hdeg_sum : (∑ j : V, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
      simp_rw [SimpleGraph.adjMatrix_apply]
      rw [G.degree_eq_sum_if_adj]
    have h2 : (∑ j : V, G.adjMatrix ℝ i j * θ i) = (G.degree i : ℝ) * θ i := by
      rw [← Finset.sum_mul, hdeg_sum]
    have h3 : (∑ j : V, G.adjMatrix ℝ i j * α) = α * (G.degree i : ℝ) := by
      rw [← Finset.sum_mul, hdeg_sum, mul_comm]
    rw [hsplit, h1, h2, h3]
  rw [hadj_sum]
  ring

/-- The entries of `G.lapMatrix ℝ *ᵥ θ` sum to zero (row/column-sum property of `L`). -/
theorem sum_lapMatrix_mulVec_eq_zero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → ℝ) :
    ∑ i : V, (G.lapMatrix ℝ *ᵥ θ) i = 0 := by
  have hrow : (1 : V → ℝ) ᵥ* G.lapMatrix ℝ = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply]
    have hj : (∑ i : V, G.lapMatrix ℝ i j) = (G.lapMatrix ℝ *ᵥ 1) j := by
      simp [Matrix.mulVec, dotProduct, (G.isSymm_lapMatrix ℝ).apply]
    rw [hj, G.lapMatrix_mulVec_one_eq_zero ℝ, Pi.zero_apply]
  have h1 : (∑ i : V, (G.lapMatrix ℝ *ᵥ θ) i) = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ θ) := by
    simp [dotProduct]
  rw [h1, Matrix.dotProduct_mulVec, hrow, zero_dotProduct]

/-- **Appendix A (`ap:KMLinear`, Eq. 17)**: in any frequency-synchronized steady state
`linKSField G ω K α θ i = Ω` for all `i`, the synchronized frequency is `Ω = ω - K α ⟨d⟩`. -/
theorem steadyState_freq_eq (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {ω K α Ω : ℝ} {θ : V → ℝ} (hss : ∀ i : V, linKSField G ω K α θ i = Ω) :
    Ω = ω - K * α * avgDegree G := by
  classical
  have hsum : ∑ i : V, linKSField G ω K α θ i = ∑ _i : V, Ω :=
    Finset.sum_congr rfl fun i _ ↦ hss i
  simp_rw [linKSField_eq_lapMatrix, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, sum_lapMatrix_mulVec_eq_zero, mul_zero, sub_zero] at hsum
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv := congrArg (· / (Fintype.card V : ℝ)) hsum.symm
  rw [mul_comm (Fintype.card V : ℝ) Ω, mul_div_cancel_right₀ Ω hcard,
    mul_comm (Fintype.card V : ℝ) ω, sub_div, mul_div_cancel_right₀ ω hcard, mul_div_assoc,
    ← avgDegree_def] at hdiv
  exact hdiv

/-- **Appendix A (`ap:KMLinear`, Eqs. 7 & 18)**: for `K ≠ 0`, frequency synchronization at
`Ω = ω - K α ⟨d⟩` is equivalent to the Laplacian linear system `L θ = α (⟨d⟩ 1 - d)`. -/
theorem steadyState_lapMatrix_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ω K α : ℝ} (hK : K ≠ 0) (θ : V → ℝ) :
    (∀ i : V, linKSField G ω K α θ i = ω - K * α * avgDegree G) ↔
      G.lapMatrix ℝ *ᵥ θ = fun i : V ↦ α * (avgDegree G - (G.degree i : ℝ)) := by
  constructor
  · intro hss
    ext i
    have hi := hss i
    rw [linKSField_eq_lapMatrix] at hi
    have hKmul : K * (G.lapMatrix ℝ *ᵥ θ) i = K * (α * (avgDegree G - (G.degree i : ℝ))) := by
      linarith
    exact mul_left_cancel₀ hK hKmul
  · intro hL i
    rw [linKSField_eq_lapMatrix, congrFun hL i]
    ring

end LinearizedKS

private def extendZeroAt {V : Type*} [DecidableEq V] (r : V)
    (x : {v : V // v ≠ r} → ℝ) (v : V) : ℝ :=
  if h : v = r then 0 else x ⟨v, h⟩

private lemma extendZeroAt_self {V : Type*} [DecidableEq V] (r : V)
    (x : {v : V // v ≠ r} → ℝ) :
    extendZeroAt r x r = 0 := by
  simp [extendZeroAt]

private lemma extendZeroAt_ne {V : Type*} [DecidableEq V] {r v : V} (hv : v ≠ r)
    (x : {w : V // w ≠ r} → ℝ) :
    extendZeroAt r x v = x ⟨v, hv⟩ := by
  simp [extendZeroAt, hv]

section ReducedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reduced (grounded) graph Laplacian `L_tilde` obtained by deleting the row and column of
reference vertex `r`. -/
def reducedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
  (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val

theorem reducedLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    reducedLaplacian G r = (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem reducedLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (i j : {v : V // v ≠ r}) :
    reducedLaplacian G r i j = G.lapMatrix ℝ i.1 j.1 := by
  rfl

private lemma sum_sub_eq_sum_subtype_ne (r : V) (f : V → ℝ) (hr : f r = 0) :
    ∑ v : V, f v = ∑ v : {w : V // w ≠ r}, f v.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r), hr, zero_add]
  refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma mulVec_reducedLaplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (x : {v : V // v ≠ r} → ℝ) (i : {v : V // v ≠ r}) :
    (reducedLaplacian G r *ᵥ x) i = (G.lapMatrix ℝ *ᵥ extendZeroAt r x) i.1 := by
  simp only [Matrix.mulVec, dotProduct]
  have hhr : G.lapMatrix ℝ i.1 r * extendZeroAt r x r = 0 := by
    rw [extendZeroAt_self, mul_zero]
  rw [sum_sub_eq_sum_subtype_ne r (fun v ↦ G.lapMatrix ℝ i.1 v * extendZeroAt r x v) hhr]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [reducedLaplacian_apply, extendZeroAt_ne v.2]

private lemma dotProduct_mulVec_reducedLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (x : {v : V // v ≠ r} → ℝ) :
    star x ⬝ᵥ (reducedLaplacian G r *ᵥ x) =
      star (extendZeroAt r x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ extendZeroAt r x) := by
  have h1 :
      star (extendZeroAt r x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ extendZeroAt r x) =
        ∑ v : {w : V // w ≠ r},
          star (extendZeroAt r x v.1) * (G.lapMatrix ℝ *ᵥ extendZeroAt r x) v.1 := by
    refine sum_sub_eq_sum_subtype_ne r _ ?_
    simp [extendZeroAt_self]
  rw [h1]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendZeroAt_ne i.2, mulVec_reducedLaplacian_eq]
  rfl

/-- For any connected finite graph `G` and any reference node `r`, the reduced (grounded)
Laplacian `reducedLaplacian G r` is positive definite (`Matrix.PosDef`). -/
theorem posDef_reducedLaplacian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) :
    (reducedLaplacian G r).PosDef := by
  have hHerm : (reducedLaplacian G r).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact (G.isSymm_lapMatrix ℝ).apply i.1 j.1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [dotProduct_mulVec_reducedLaplacian]
  have hpsd := G.posSemidef_lapMatrix ℝ
  have hnonneg : 0 ≤ star (extendZeroAt r x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ extendZeroAt r x) :=
    hpsd.dotProduct_mulVec_nonneg (extendZeroAt r x)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hker : G.lapMatrix ℝ *ᵥ extendZeroAt r x = 0 :=
    hpsd.dotProduct_mulVec_zero_iff.mp hzero.symm
  have hconst := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker
  apply hx
  ext i
  have hreach := hG.preconnected i.1 r
  have heq := hconst i.1 r hreach
  rw [extendZeroAt_ne i.2, extendZeroAt_self] at heq
  exact heq

/-- For a connected graph, `reducedLaplacian G r` is invertible (`IsUnit`). -/
theorem isUnit_reducedLaplacian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) :
    IsUnit (reducedLaplacian G r) :=
  (posDef_reducedLaplacian hG r).isUnit

/-- For a connected graph, the inverse `(reducedLaplacian G r)⁻¹` is positive definite. -/
theorem posDef_inv_reducedLaplacian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) :
    (reducedLaplacian G r)⁻¹.PosDef :=
  (posDef_reducedLaplacian hG r).inv

/-- Solving the grounded Laplacian system: if `reducedLaplacian G r *ᵥ x = b` on a connected
graph, then `(reducedLaplacian G r)⁻¹ *ᵥ b = x`. -/
theorem inv_reducedLaplacian_mulVec_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) {x b : {v : V // v ≠ r} → ℝ}
    (hx : reducedLaplacian G r *ᵥ x = b) :
    (reducedLaplacian G r)⁻¹ *ᵥ b = x := by
  rw [← hx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedLaplacian hG r)),
    Matrix.one_mulVec]

/-- For a connected graph, every diagonal entry of `(reducedLaplacian G r)⁻¹` is strictly
positive. -/
theorem inv_reducedLaplacian_diag_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) (i : {v : V // v ≠ r}) :
    0 < (reducedLaplacian G r)⁻¹ i i := by
  have hpos := (posDef_inv_reducedLaplacian hG r).dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
    (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h i))
  simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using hpos

/-- For a connected graph, every entry of `(reducedLaplacian G r)⁻¹` is nonnegative
(minimum principle for the discrete Dirichlet problem grounded at `r`). -/
theorem inv_reducedLaplacian_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) (i j : {v : V // v ≠ r}) :
    0 ≤ (reducedLaplacian G r)⁻¹ i j := by
  let col : {v : V // v ≠ r} → ℝ := fun k ↦ (reducedLaplacian G r)⁻¹ k j
  let u : V → ℝ := extendZeroAt r col
  have hu_r : u r = 0 := extendZeroAt_self r col
  have hu_lap : ∀ k : {v : V // v ≠ r},
      (G.lapMatrix ℝ *ᵥ u) k.1 = if k = j then 1 else 0 := fun k ↦ by
    rw [← mulVec_reducedLaplacian_eq]
    have hmul : reducedLaplacian G r * (reducedLaplacian G r)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedLaplacian hG r))
    have hvec : reducedLaplacian G r *ᵥ col =
        ((reducedLaplacian G r * (reducedLaplacian G r)⁻¹) · j) := by
      ext a
      simp [col, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [congrFun hvec k, hmul, Matrix.one_apply]
  by_contra hneg
  have hlt : u i.1 < 0 := by
    have hval : u i.1 = (reducedLaplacian G r)⁻¹ i j := extendZeroAt_ne i.2 col
    linarith
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image (Finset.univ : Finset V) u ⟨r, Finset.mem_univ r⟩
  have hm_neg : u m < 0 := lt_of_le_of_lt (hm_min i.1 (Finset.mem_univ i.1)) hlt
  have hwalk_min : ∀ v w : V, u v = u m → G.Reachable v w → u w = u m := by
    intro v w hvm ⟨p⟩
    induction p with
    | nil => exact hvm
    | @cons a b c hab _ ih =>
      apply ih
      have ha_ne : a ≠ r := fun har ↦ by
        rw [har, hu_r] at hvm
        exact hm_neg.ne hvm.symm
      have hlap_nonneg : 0 ≤ (G.lapMatrix ℝ *ᵥ u) a := by
        rw [hu_lap ⟨a, ha_ne⟩]
        split_ifs <;> norm_num
      rw [SimpleGraph.lapMatrix_mulVec_apply'] at hlap_nonneg
      have hterm_nonpos : ∀ z ∈ G.neighborFinset a, u a - u z ≤ 0 := fun z _ ↦ by
        have hmin := hm_min z (Finset.mem_univ z)
        linarith
      have hsum_nonpos : ∑ z ∈ G.neighborFinset a, (u a - u z) ≤ 0 :=
        Finset.sum_nonpos hterm_nonpos
      have hsum_zero : ∑ z ∈ G.neighborFinset a, (u a - u z) = 0 :=
        le_antisymm hsum_nonpos hlap_nonneg
      have hzero_b := (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp hsum_zero b
        ((G.mem_neighborFinset a b).mpr hab)
      linarith
  have hmr := hwalk_min m r rfl (hG.preconnected m r)
  rw [hu_r] at hmr
  exact hm_neg.ne hmr.symm

/-- **Appendix C (`ap:biconditional`)**: on any connected graph, every row sum of
`(reducedLaplacian G r)⁻¹` is strictly positive: `0 < ∑ k, (L_tilde⁻¹) i k`. -/
theorem sum_inv_reducedLaplacian_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (r : V) (i : {v : V // v ≠ r}) :
    0 < ∑ k : {v : V // v ≠ r}, (reducedLaplacian G r)⁻¹ i k := by
  refine lt_of_lt_of_le (inv_reducedLaplacian_diag_pos hG r i) ?_
  exact Finset.single_le_sum (fun k _ ↦ inv_reducedLaplacian_nonneg hG r i k) (Finset.mem_univ i)

end ReducedLaplacian

section SteadyStatePhases

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Equation (10)**: the canonical reduced steady-state phases `φ_i` relative to reference
vertex `r`: `φ r = 0` and `φ_tilde = α L_tilde⁻¹ (⟨d⟩ 1 - d_tilde)`. -/
noncomputable def reducedPhase (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (r : V) :
    V → ℝ :=
  extendZeroAt r (α • ((reducedLaplacian G r)⁻¹ *ᵥ
    fun k : {w : V // w ≠ r} ↦ avgDegree G - (G.degree k.1 : ℝ)))

@[simp]
theorem reducedPhase_ref (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (r : V) :
    reducedPhase G α r r = 0 :=
  extendZeroAt_self r _

theorem reducedPhase_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {r v : V}
    (hv : v ≠ r) :
    reducedPhase G α r v =
      α * ((reducedLaplacian G r)⁻¹ *ᵥ
        fun k : {w : V // w ≠ r} ↦ avgDegree G - (G.degree k.1 : ℝ)) ⟨v, hv⟩ :=
  extendZeroAt_ne hv _

theorem reducedPhase_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c α : ℝ) (r v : V) :
    reducedPhase G (c * α) r v = c * reducedPhase G α r v := by
  by_cases hv : v = r
  · subst hv; simp
  · rw [reducedPhase_apply_ne G (c * α) hv, reducedPhase_apply_ne G α hv]
    ring

/-- The reduced steady-state vector `reducedPhase G α r` solves the full Laplacian system
`L φ = α (⟨d⟩ 1 - d)` on every connected graph `G`. -/
theorem lapMatrix_mulVec_reducedPhase {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (α : ℝ) (r : V) :
    G.lapMatrix ℝ *ᵥ reducedPhase G α r = fun i : V ↦ α * (avgDegree G - (G.degree i : ℝ)) := by
  have : Nonempty V := hG.nonempty
  set rhs : {w : V // w ≠ r} → ℝ := fun k ↦ avgDegree G - (G.degree k.1 : ℝ)
  have hne : ∀ i : V, (hi : i ≠ r) →
      (G.lapMatrix ℝ *ᵥ reducedPhase G α r) i = α * (avgDegree G - (G.degree i : ℝ)) := by
    intro i hi
    have hsub := mulVec_reducedLaplacian_eq G r
      (α • ((reducedLaplacian G r)⁻¹ *ᵥ rhs)) ⟨i, hi⟩
    change (reducedLaplacian G r *ᵥ (α • ((reducedLaplacian G r)⁻¹ *ᵥ rhs))) ⟨i, hi⟩ =
      (G.lapMatrix ℝ *ᵥ reducedPhase G α r) i at hsub
    rw [← hsub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedLaplacian hG r)),
      Matrix.one_mulVec]
  ext i
  by_cases hi : i = r
  · subst hi
    have hsum_L := sum_lapMatrix_mulVec_eq_zero G (reducedPhase G α i)
    have hsum_rhs : ∑ v : V, α * (avgDegree G - (G.degree v : ℝ)) = 0 := by
      rw [← Finset.mul_sum, sum_sub_avgDegree_eq_zero, mul_zero]
    have herase_eq :
        ∑ v ∈ Finset.univ.erase i, (G.lapMatrix ℝ *ᵥ reducedPhase G α i) v =
          ∑ v ∈ Finset.univ.erase i, α * (avgDegree G - (G.degree v : ℝ)) :=
      Finset.sum_congr rfl fun v hv ↦ hne v (Finset.mem_erase.mp hv).1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_L hsum_rhs
    linarith
  · exact hne i hi

/-- Uniqueness modulo additive shifts: any solution `θ` to `L θ = α (⟨d⟩ 1 - d)` on a
connected graph satisfies `θ v - θ r = reducedPhase G α r v` for every vertex `v`. -/
theorem steadyState_sub_ref_eq_reducedPhase {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} {θ : V → ℝ}
    (hL : G.lapMatrix ℝ *ᵥ θ = fun i : V ↦ α * (avgDegree G - (G.degree i : ℝ)))
    (r v : V) :
    θ v - θ r = reducedPhase G α r v := by
  let diff : V → ℝ := fun w ↦ θ w - θ r - reducedPhase G α r w
  have hker : G.lapMatrix ℝ *ᵥ diff = 0 := by
    have hdiff_eq : diff = θ - (fun _ ↦ θ r) - reducedPhase G α r := by
      ext w; rfl
    rw [hdiff_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, hL,
      lapMatrix_mulVec_reducedPhase hG α r]
    have hconst : G.lapMatrix ℝ *ᵥ (fun _ : V ↦ θ r) = 0 := by
      have hc : (fun _ : V ↦ θ r) = θ r • (1 : V → ℝ) := by ext; simp
      rw [hc, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
    rw [hconst, sub_zero, sub_self]
  have hconst := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker v r
    (hG.preconnected v r)
  have hdr : diff r = 0 := by simp [diff]
  rw [hdr] at hconst
  exact sub_eq_zero.mp hconst

/-- Reference-node invariance: phase differences `φ_u - φ_v` of `reducedPhase` are independent of
the choice of reference node `r₁` vs `r₂`. -/
theorem reducedPhase_sub_invariant {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (α : ℝ) (r₁ r₂ u v : V) :
    reducedPhase G α r₁ u - reducedPhase G α r₁ v =
      reducedPhase G α r₂ u - reducedPhase G α r₂ v := by
  have hu := steadyState_sub_ref_eq_reducedPhase hG (lapMatrix_mulVec_reducedPhase hG α r₁) r₂ u
  have hv := steadyState_sub_ref_eq_reducedPhase hG (lapMatrix_mulVec_reducedPhase hG α r₁) r₂ v
  linarith

/-- **Main Forward Theorem (Section 2.2)**: on a connected graph, any solution `θ` to the
steady-state Laplacian system `L θ = α (⟨d⟩ 1 - d)` is invariant under every graph automorphism
`σ : G ≃g G`. -/
theorem steadyState_aut_invariant {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} {θ : V → ℝ}
    (hL : G.lapMatrix ℝ *ᵥ θ = fun i : V ↦ α * (avgDegree G - (G.degree i : ℝ)))
    (σ : G ≃g G) (i : V) :
    θ (σ i) = θ i := by
  have : Nonempty V := hG.nonempty
  let P : Matrix V V ℝ := Equiv.Perm.permMatrix ℝ σ.toEquiv
  have hLP_vec : G.lapMatrix ℝ *ᵥ (P *ᵥ θ) = G.lapMatrix ℝ *ᵥ θ := by
    rw [Matrix.mulVec_mulVec, lapMatrix_mul_permMatrix G σ, ← Matrix.mulVec_mulVec, hL]
    ext j
    rw [Matrix.permMatrix_mulVec]
    simp only [Function.comp_apply, RelIso.coe_fn_toEquiv, σ.degree_eq j]
  have hker : G.lapMatrix ℝ *ᵥ (P *ᵥ θ - θ) = 0 := by
    rw [Matrix.mulVec_sub, hLP_vec, sub_self]
  have hreach := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker
  obtain ⟨r⟩ := hG.nonempty
  let c : ℝ := (P *ᵥ θ - θ) r
  have hconst : ∀ j : V, θ (σ j) - θ j = c := fun j ↦ by
    have hj := hreach j r (hG.preconnected j r)
    simpa [c, P, Matrix.permMatrix_mulVec] using hj
  have hsum : ∑ j : V, (θ (σ j) - θ j) = 0 := by
    rw [Finset.sum_sub_distrib]
    change ∑ j : V, θ (σ.toEquiv j) - ∑ j : V, θ j = 0
    rw [Equiv.sum_comp σ.toEquiv θ, sub_self]
  have hsum_c : ∑ j : V, (θ (σ j) - θ j) = (Fintype.card V : ℝ) * c := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hconst j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc0 : c = 0 := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp (hsum_c.symm.trans hsum)).resolve_left hcard
  have hi := hconst i
  rw [hc0] at hi
  exact sub_eq_zero.mp hi

/-- Nodes in the same `Aut(G)`-orbit have equal steady-state phases `θ u = θ v`. -/
theorem steadyState_eq_of_sameOrbit {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} {θ : V → ℝ}
    (hL : G.lapMatrix ℝ *ᵥ θ = fun i : V ↦ α * (avgDegree G - (G.degree i : ℝ)))
    {u v : V} (horb : SameOrbit G u v) :
    θ u = θ v := by
  rw [sameOrbit_iff] at horb
  obtain ⟨σ, rfl⟩ := horb
  exact (steadyState_aut_invariant hG hL σ u).symm

/-- Canonical reduced steady-state phases `reducedPhase G α r` are constant on `Aut(G)`-orbits. -/
theorem reducedPhase_eq_of_sameOrbit {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (α : ℝ) (r : V) {u v : V} (horb : SameOrbit G u v) :
    reducedPhase G α r u = reducedPhase G α r v :=
  steadyState_eq_of_sameOrbit hG (lapMatrix_mulVec_reducedPhase hG α r) horb

omit [DecidableEq V] in
/-- End-to-end dynamical statement: in any frequency-synchronized steady state of the linearized
Kuramoto–Sakaguchi model with nonzero coupling `K ≠ 0` on a connected graph `G`, nodes in the
same `Aut(G)`-orbit have identical phases. -/
theorem linKS_steadyState_eq_of_sameOrbit {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {ω K α Ω : ℝ} (hK : K ≠ 0) {θ : V → ℝ}
    (hss : ∀ i : V, linKSField G ω K α θ i = Ω) {u v : V} (horb : SameOrbit G u v) :
    θ u = θ v := by
  classical
  have : Nonempty V := hG.nonempty
  have hΩ := steadyState_freq_eq G hss
  subst hΩ
  exact steadyState_eq_of_sameOrbit hG ((steadyState_lapMatrix_iff G hK θ).mp hss) horb

/-- The reduced permutation matrix `P_tilde` obtained by deleting row and column `r` from
`Equiv.Perm.permMatrix ℝ σ`. -/
def reducedPermMatrix (σ : Equiv.Perm V) (r : V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
  (Equiv.Perm.permMatrix ℝ σ).submatrix Subtype.val Subtype.val

omit [Fintype V] in
theorem reducedPermMatrix_def (σ : Equiv.Perm V) (r : V) :
    reducedPermMatrix σ r = (Equiv.Perm.permMatrix ℝ σ).submatrix Subtype.val Subtype.val := by rfl

/-- Conditional validity of Eq. (13): if `σ` fixes the reference node (`σ r = r`) and `v r = 0`,
then `L P v = L v` reduces cleanly to `L_tilde P_tilde v_tilde = L_tilde v_tilde`. -/
theorem reducedLaplacian_mulVec_reducedPerm_of_fix (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G ≃g G) {r : V} (hfix : σ r = r) {v : V → ℝ} (hvr : v r = 0)
    (hL : G.lapMatrix ℝ *ᵥ (Equiv.Perm.permMatrix ℝ σ.toEquiv *ᵥ v) = G.lapMatrix ℝ *ᵥ v)
    (i : {w : V // w ≠ r}) :
    (reducedLaplacian G r *ᵥ
        (reducedPermMatrix σ.toEquiv r *ᵥ fun w : {w : V // w ≠ r} ↦ v w.1)) i =
      (reducedLaplacian G r *ᵥ fun w : {w : V // w ≠ r} ↦ v w.1) i := by
  have hv_ext : extendZeroAt r (fun w : {w : V // w ≠ r} ↦ v w.1) = v := by
    ext x
    by_cases hx : x = r
    · subst hx; simpa [extendZeroAt_self] using hvr.symm
    · exact extendZeroAt_ne hx _
  have hP_ext : extendZeroAt r
      (reducedPermMatrix σ.toEquiv r *ᵥ fun w : {w : V // w ≠ r} ↦ v w.1) =
      Equiv.Perm.permMatrix ℝ σ.toEquiv *ᵥ v := by
    ext x
    rw [Matrix.permMatrix_mulVec]
    by_cases hx : x = r
    · subst hx
      rw [extendZeroAt_self, Function.comp_apply, RelIso.coe_fn_toEquiv, hfix, hvr]
    · rw [extendZeroAt_ne hx]
      simp only [Matrix.mulVec, dotProduct, reducedPermMatrix_def, Matrix.submatrix_apply]
      have hhr : Equiv.Perm.permMatrix ℝ σ.toEquiv x r * v r = 0 := by rw [hvr, mul_zero]
      rw [← sum_sub_eq_sum_subtype_ne r (fun y ↦ Equiv.Perm.permMatrix ℝ σ.toEquiv x y * v y) hhr]
      have hmul : (Equiv.Perm.permMatrix ℝ σ.toEquiv *ᵥ v) x = v (σ x) := by
        rw [Matrix.permMatrix_mulVec]; rfl
      exact hmul
  rw [mulVec_reducedLaplacian_eq, hP_ext, mulVec_reducedLaplacian_eq, hv_ext]
  exact congrFun hL i.1

/-- **Appendix C (`ap:biconditional`, Eqs. 21–24)**: if two nodes with distinct degrees `d_i ≠ d_j`
satisfy the balanced row-sum equation `(⟨d⟩ - d_i) s_i = (⟨d⟩ - d_j) s_j` with strictly positive
row sums `0 < s_i` and `0 < s_j` (as established for `(reducedLaplacian G r)⁻¹` by
`sum_inv_reducedLaplacian_pos`), then `d_i` and `d_j` must lie strictly on the same side of the
average degree `⟨d⟩`: either both exceed `⟨d⟩` or both fall strictly below `⟨d⟩`. -/
theorem degree_same_side_avgDegree_of_rowSum_balance {avg dᵢ dⱼ sᵢ sⱼ : ℝ}
    (hsᵢ : 0 < sᵢ) (hsⱼ : 0 < sⱼ) (hd : dᵢ ≠ dⱼ)
    (hbal : (avg - dᵢ) * sᵢ = (avg - dⱼ) * sⱼ) :
    (avg < dᵢ ∧ avg < dⱼ) ∨ (dᵢ < avg ∧ dⱼ < avg) := by
  rcases lt_trichotomy dᵢ avg with hlt | heq | hgt
  · refine Or.inr ⟨hlt, ?_⟩
    have hpos : 0 < (avg - dⱼ) * sⱼ := hbal ▸ mul_pos (sub_pos.mpr hlt) hsᵢ
    have hsub : 0 < avg - dⱼ := pos_of_mul_pos_left hpos hsⱼ.le
    linarith
  · exfalso
    have h0 : (avg - dⱼ) * sⱼ = 0 := by rw [← hbal, heq, sub_self, zero_mul]
    have hdj : avg - dⱼ = 0 := (mul_eq_zero.mp h0).resolve_right hsⱼ.ne'
    exact hd (heq.trans (sub_eq_zero.mp hdj))
  · refine Or.inl ⟨hgt, ?_⟩
    have hneg : (avg - dⱼ) * sⱼ < 0 := hbal ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hgt) hsᵢ
    have hsub : avg - dⱼ < 0 := neg_of_mul_neg_left hneg hsⱼ.le
    linarith

end SteadyStatePhases

end Papers.arxiv_2109_00413
