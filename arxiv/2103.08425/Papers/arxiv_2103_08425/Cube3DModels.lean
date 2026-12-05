module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.NumericalBounds

/-!
# 3D Cube Disorder Solutions, Even-Spin Reduction, and Example 2 (Sections 4.3--4.4)

This module formalizes Sections 4.3 (``) and 4.4 (``, excluding
Tables 1--2) of `arXiv:2103.08425v1`:
1. 3D unit-cube support $\Pi_3 \subset \mathcal{L}_3$ (`cube3DSupport`) with $r = 7$,
   $i_{\max} = L_1 L_2 + L_1 + 1$, and shift-interior set $\Phi(\Pi_3) = \{0, 2, 4, 6\}$.
2. 16-parameter eigenvector profile `cube3DProfile`, nested bilinear product
   (`cube3DProfile_eq_nested_expr`), 3D reduced system, eigenvector, Perron root, and
   fixed-cross-section and growing-lattice free-energy limits.
3. Centrally symmetric 8-parameter extension `cube3DEvenProfile`, odd-coupling vanishing, and
   halved $2^6$-spin formula (`cube3D_even_half_sum`).
4. Example 2 (``):
   - Standard-axiom disproof (`example_3D_even_2_refuted_for_W1_W14_eq_2`) for $W_1 = W_{14} = 2$
     (remaining $W_i = 1$) proving $K_{\omega^0,\omega^2} = -\ln(2)/8 \ne 0$ and
     $K_{\omega^3,\omega^5} \ne K_{\omega^3,\omega^6}$.
   - Exact closed-form formulas and verified numerical enclosures
     (``) for $W_i = 1$ ($i = 0, \dots, 15$).

## Main declarations

- `Papers.arxiv_2103_08425.cube3DPos`, `Papers.arxiv_2103_08425.cube3DSupport`,
  `Papers.arxiv_2103_08425.cube3DSupport_phiSet`.
- `Papers.arxiv_2103_08425.cube3DBitIdx`, `Papers.arxiv_2103_08425.cube3DProfile`,
  `Papers.arxiv_2103_08425.cube3DProfile_eq_nested_expr`,
  `Papers.arxiv_2103_08425.cube3D_reduced_system`,
  `Papers.arxiv_2103_08425.cube3D_disorder_eigenvector`,
  `Papers.arxiv_2103_08425.cube3D_tendsto_freeEnergy`,
  `Papers.arxiv_2103_08425.cube3D_tendsto_freeEnergy_growingLattice`.
- `Papers.arxiv_2103_08425.cube3DEvenWeights`, `Papers.arxiv_2103_08425.cube3DEvenProfile`,
  `Papers.arxiv_2103_08425.cube3DEvenProfile_eq_nested_expr`,
  `Papers.arxiv_2103_08425.cube3DEvenProfile_isCentSymm`,
  `Papers.arxiv_2103_08425.cube3D_even_odd_eq_zero`,
  `Papers.arxiv_2103_08425.cube3D_even_half_sum`.
- `Papers.arxiv_2103_08425.example3DEven2FreeCoupling`,
  `Papers.arxiv_2103_08425.example3DEven2WeightsPaper`,
  `Papers.arxiv_2103_08425.example_3D_even_2_refuted_for_W1_W14_eq_2`,
  `Papers.arxiv_2103_08425.example3DEven2WeightsOnes`,
  `Papers.arxiv_2103_08425.example_3D_even_2_ones_derivedCoupling`,
  `Papers.arxiv_2103_08425.example_3D_even_2_ones_lambdaMax`,
  `Papers.arxiv_2103_08425.example_3D_even_2_ones_numerical`.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``, ``, ``, ``,
  ``: Section 4.3 (``).
- ``, ``: Section 4.4 (``).
- ``, ``: Section 4.4 Example 2.

## Formalization Notes

- Example 2 (``) states $W_1 = W_{14} = 2$ (other $W_i = 1$) while
  reporting the numerical solution for $W_i = 1$; see `example_3D_even_2_refuted_for_W1_W14_eq_2`.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. 3D unit-cube support $\Pi_3$ and $\Phi(\Pi_3)$ (``, ``) -/

section Cube3DSupport

/-- Helical positions $\{0, 1, L_1, L_1 + 1, L_1 L_2, L_1 L_2 + 1, L_1 L_2 + L_1,
L_1 L_2 + L_1 + 1\}$ of $\Pi_3$ (``). -/
def cube3DPos (L : Fin 3 → ℕ) (j : Fin 8) : ℕ :=
  if j.1 = 0 then 0 else if j.1 = 1 then 1 else if j.1 = 2 then L 0
  else if j.1 = 3 then L 0 + 1 else if j.1 = 4 then L 0 * L 1
  else if j.1 = 5 then L 0 * L 1 + 1 else if j.1 = 6 then L 0 * L 1 + L 0
  else L 0 * L 1 + L 0 + 1

lemma cube3DPos_def (L : Fin 3 → ℕ) (j : Fin 8) :
    cube3DPos L j = if j.1 = 0 then 0 else if j.1 = 1 then 1 else if j.1 = 2 then L 0
      else if j.1 = 3 then L 0 + 1 else if j.1 = 4 then L 0 * L 1
      else if j.1 = 5 then L 0 * L 1 + 1 else if j.1 = 6 then L 0 * L 1 + L 0
      else L 0 * L 1 + L 0 + 1 := by rw [cube3DPos]

private lemma cube3DPos_strictMono (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    StrictMono (cube3DPos L) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  have hmid : L 0 + 1 < L 0 * L 1 := by nlinarith
  fin_cases k <;> simp only [Fin.castSucc_mk, Fin.succ_mk, cube3DPos_def] <;> simp <;> omega

private def cube3DVertex (L : Fin 3 → ℕ) (hL0 : 2 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (j : Fin 8) : ∀ i : Fin 3, Fin (L i)
  | 0 => ⟨j.1 % 2, by omega⟩
  | 1 => ⟨(j.1 / 2) % 2, by omega⟩
  | 2 => ⟨(j.1 / 4) % 2, by omega⟩

private lemma cube3DVertex_latticeIdx (L : Fin 3 → ℕ) (hL0 : 2 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (hLpos : ∀ i : Fin 3, 0 < L i) (j : Fin 8) :
    (latticeIdx L hLpos (cube3DVertex L hL0 hL1 hL2 j)).1 = cube3DPos L j := by
  rw [latticeIdx_apply, Fin.sum_univ_three]
  have hs0 : latticeStride L 0 = 1 := latticeStride_zero L
  have hs1 : latticeStride L 1 = L 0 := by
    simpa [Fin.succ_zero_eq_one, Fin.castSucc_zero, latticeStride_zero] using
      latticeStride_succ L 0
  have hs2 : latticeStride L 2 = L 0 * L 1 := by
    simpa [Fin.succ_one_eq_two, Fin.castSucc_one, hs1] using latticeStride_succ L 1
  rw [hs0, hs1, hs2]; fin_cases j <;> simp [cube3DVertex, cube3DPos_def] <;> ring

/-- 3D unit-cube support $\Pi_3 \subset \mathcal{L}_3$ (``) with $r = 7$. -/
def cube3DSupport (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    Support 7 where
  iMax := L 0 * L 1 + L 0 + 1
  pos j := (latticeIdx L (fun i ↦ by fin_cases i <;> dsimp <;> omega)
    (cube3DVertex L (by omega) hL1 hL2 j)).1
  strictMono_pos := by
    have hp : (fun j : Fin 8 ↦ (latticeIdx L (fun i ↦ by fin_cases i <;> dsimp <;> omega)
        (cube3DVertex L (by omega) hL1 hL2 j)).1) = cube3DPos L :=
      funext (cube3DVertex_latticeIdx L (by omega) hL1 hL2 _)
    rw [hp]; exact cube3DPos_strictMono L hL0 hL1
  pos_zero := by rw [cube3DVertex_latticeIdx]; simp [cube3DPos_def]
  pos_last := by rw [cube3DVertex_latticeIdx]; simp [cube3DPos_def]

@[simp]
lemma cube3DSupport_pos (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (j : Fin 8) : (cube3DSupport L hL0 hL1 hL2).pos j = cube3DPos L j := by
  rw [cube3DSupport]; exact cube3DVertex_latticeIdx L (by omega) hL1 hL2 _ j

@[simp]
lemma cube3DSupport_iMax (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    (cube3DSupport L hL0 hL1 hL2).iMax = L 0 * L 1 + L 0 + 1 := by rw [cube3DSupport]

/-- Embeddability of $\Pi_3$ inside the finite helical lattice $\mathrm{ZMod}\,L$. -/
theorem cube3DSupport_iMax_lt_latticeSize (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) : (cube3DSupport L hL0 hL1 hL2).iMax < latticeSize L := by
  rw [cube3DSupport_iMax, latticeSize_def, Fin.prod_univ_three]
  have h1 : L 0 * L 1 * 2 ≤ L 0 * L 1 * L 2 := Nat.mul_le_mul_left (L 0 * L 1) hL2
  have h2 : L 0 + 1 < L 0 * L 1 := by nlinarith
  omega

/-- Shift-interior index set $\Phi(\Pi_3) = \{\omega^0, \omega^2, \omega^4, \omega^6\}$
(``). -/
theorem cube3DSupport_phiSet (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    (cube3DSupport L hL0 hL1 hL2).phiSet = {0, 2, 4, 6} := by
  ext k; rw [Support.mem_phiSet_iff, cube3DSupport_pos, cube3DSupport_pos]
  have hmid : L 0 + 2 < L 0 * L 1 := by nlinarith
  fin_cases k <;> simp [cube3DPos_def] <;> omega

lemma cube3DSupport_zero_mem_phiSet (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) : (0 : Fin 7) ∈ (cube3DSupport L hL0 hL1 hL2).phiSet := by
  rw [cube3DSupport_phiSet]; decide

lemma cube3DSupport_two_mem_phiSet (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) : (2 : Fin 7) ∈ (cube3DSupport L hL0 hL1 hL2).phiSet := by
  rw [cube3DSupport_phiSet]; decide

lemma cube3DSupport_four_mem_phiSet (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) : (4 : Fin 7) ∈ (cube3DSupport L hL0 hL1 hL2).phiSet := by
  rw [cube3DSupport_phiSet]; decide

lemma cube3DSupport_six_mem_phiSet (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) : (6 : Fin 7) ∈ (cube3DSupport L hL0 hL1 hL2).phiSet := by
  rw [cube3DSupport_phiSet]; decide

end Cube3DSupport

/-! ### 2. General 3D cube eigenvector, reduced system, and free energy (``) -/

section Cube3DGeneral

/-- Binary index $\frac{1-\sigma_0}{2} + 2\frac{1-\sigma_2}{2} + 4\frac{1-\sigma_4}{2} +
8\frac{1-\sigma_6}{2} \in \mathrm{Fin}\,16$. -/
def cube3DBitIdx (b0 b2 b4 b6 : Bool) : Fin 16 :=
  ⟨(if b0 then 0 else 1) + 2 * (if b2 then 0 else 1) +
    4 * (if b4 then 0 else 1) + 8 * (if b6 then 0 else 1), by
    cases b0 <;> cases b2 <;> cases b4 <;> cases b6 <;> decide⟩

lemma cube3DBitIdx_def (b0 b2 b4 b6 : Bool) :
    (cube3DBitIdx b0 b2 b4 b6).1 =
      (if b0 then 0 else 1) + 2 * (if b2 then 0 else 1) +
        4 * (if b4 then 0 else 1) + 8 * (if b6 then 0 else 1) := by rw [cube3DBitIdx]

lemma cube3DBitIdx_val_eq_spin (b0 b2 b4 b6 : Bool) :
    ((cube3DBitIdx b0 b2 b4 b6).1 : ℝ) =
      (1 - isingSpin b0) / 2 + 2 * ((1 - isingSpin b2) / 2) +
        4 * ((1 - isingSpin b4) / 2) + 8 * ((1 - isingSpin b6) / 2) := by
  cases b0 <;> cases b2 <;> cases b4 <;> cases b6 <;> norm_num [cube3DBitIdx_def]

/-- 16-parameter eigenvector profile $W : \mathrm{Fin}\,16 \to \mathbb{R}$ lifted to
$\Phi(\Pi_3) \to \mathrm{Bool}$ (``). -/
def cube3DProfile (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 16 → ℝ) (τ : (cube3DSupport L hL0 hL1 hL2).phiSubtype → Bool) : ℝ :=
  W (cube3DBitIdx
    (τ ⟨0, cube3DSupport_zero_mem_phiSet L hL0 hL1 hL2⟩)
    (τ ⟨2, cube3DSupport_two_mem_phiSet L hL0 hL1 hL2⟩)
    (τ ⟨4, cube3DSupport_four_mem_phiSet L hL0 hL1 hL2⟩)
    (τ ⟨6, cube3DSupport_six_mem_phiSet L hL0 hL1 hL2⟩))

lemma cube3DProfile_def (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 16 → ℝ) :
    cube3DProfile L hL0 hL1 hL2 W = fun τ ↦
      W (cube3DBitIdx
        (τ ⟨0, cube3DSupport_zero_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨2, cube3DSupport_two_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨4, cube3DSupport_four_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨6, cube3DSupport_six_mem_phiSet L hL0 hL1 hL2⟩)) := by
  ext τ; rw [cube3DProfile]

@[simp]
lemma cube3DProfile_apply (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 16 → ℝ) (τ : (cube3DSupport L hL0 hL1 hL2).phiSubtype → Bool) :
    cube3DProfile L hL0 hL1 hL2 W τ =
      W (cube3DBitIdx
        (τ ⟨0, cube3DSupport_zero_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨2, cube3DSupport_two_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨4, cube3DSupport_four_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨6, cube3DSupport_six_mem_phiSet L hL0 hL1 hL2⟩)) := by rw [cube3DProfile_def]

@[simp]
lemma cube3D_reducedProfileVec_eval (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (σ : Fin 7 → Bool) :
    reducedProfileVec (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W) σ =
      W (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6)) := by
  rw [reducedProfileVec_def, cube3DProfile_apply]

@[simp]
lemma cube3D_shiftedProfileVec_eval (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (σ : Fin 7 → Bool) (σ7 : Bool) :
    shiftedProfileVec (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W)
        (fun k : Fin 7 ↦ if hk : k.1 + 1 < 7 then σ ⟨k.1 + 1, hk⟩ else σ7) =
      W (cube3DBitIdx (σ 1) (σ 3) (σ 5) σ7) := by
  rw [shiftedProfileVec_def, cube3DProfile_apply]; rfl

private lemma cube3D_shiftedProfileVec_eval_allTrue (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0)
    (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (σ7 : Bool) :
    shiftedProfileVec (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W)
        (fun k : Fin 7 ↦ if _ : k.1 + 1 < 7 then true else σ7) =
      W (cube3DBitIdx true true true σ7) :=
  cube3D_shiftedProfileVec_eval L hL0 hL1 hL2 W (fun _ ↦ true) σ7

/-- Nested bilinear product matching `` for all $\sigma \in
\mathrm{Bool}^7$. -/
theorem cube3DProfile_eq_nested_expr (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (σ : Fin 7 → Bool) :
    let s0 := isingSpin (σ 0); let s2 := isingSpin (σ 2)
    let s4 := isingSpin (σ 4); let s6 := isingSpin (σ 6)
    reducedProfileVec (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W) σ =
      (((W 0 * (1 + s0) / 2 + W 1 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 2 * (1 + s0) / 2 + W 3 * (1 - s0) / 2) * (1 - s2) / 2) * (1 + s4) / 2 +
       ((W 4 * (1 + s0) / 2 + W 5 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 6 * (1 + s0) / 2 + W 7 * (1 - s0) / 2) * (1 - s2) / 2) * (1 - s4) / 2) *
        (1 + s6) / 2 +
      (((W 8 * (1 + s0) / 2 + W 9 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 10 * (1 + s0) / 2 + W 11 * (1 - s0) / 2) * (1 - s2) / 2) * (1 + s4) / 2 +
       ((W 12 * (1 + s0) / 2 + W 13 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 14 * (1 + s0) / 2 + W 15 * (1 - s0) / 2) * (1 - s2) / 2) * (1 - s4) / 2) *
        (1 - s6) / 2 := by
  rw [cube3D_reducedProfileVec_eval]; dsimp only
  cases h0 : σ 0 <;> cases h2 : σ 2 <;> cases h4 : σ 4 <;> cases h6 : σ 6 <;>
    (simp only [isingSpin_true, isingSpin_false]; ring_nf; exact congrArg W (by decide))

/-- Lattice-independent right-hand side vector $A_\sigma$ for the 3D cube (``). -/
noncomputable def cube3DRhsVec (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ)
    (σ : Fin 7 → Bool) : ℝ :=
  Real.log (∑ σ7 : Bool,
    Real.exp (freeBoundaryEnergy K_free σ σ7) * W (cube3DBitIdx (σ 1) (σ 3) (σ 5) σ7)) -
  Real.log (∑ σ7 : Bool,
    Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σ7) * W (cube3DBitIdx true true true σ7)) +
  Real.log (W 0) - Real.log (W (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6)))

lemma cube3DRhsVec_def (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ) (σ : Fin 7 → Bool) :
    cube3DRhsVec W K_free σ =
      Real.log (∑ σ7 : Bool,
        Real.exp (freeBoundaryEnergy K_free σ σ7) * W (cube3DBitIdx (σ 1) (σ 3) (σ 5) σ7)) -
      Real.log (∑ σ7 : Bool,
        Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σ7) *
          W (cube3DBitIdx true true true σ7)) +
      Real.log (W 0) - Real.log (W (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6))) := by rw [cube3DRhsVec]

/-- Exact evaluation of `rhsVec` on the 3D cube (``), independent of $L$. -/
theorem cube3D_rhsVec_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ) (σ : Fin 7 → Bool) :
    rhsVec (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W) K_free σ =
      cube3DRhsVec W K_free σ := by
  rw [rhsVec_def, cube3DRhsVec_def, cube3D_reducedProfileVec_eval, cube3D_reducedProfileVec_eval]
  simp_rw [cube3D_shiftedProfileVec_eval, cube3D_shiftedProfileVec_eval_allTrue]
  rw [show cube3DBitIdx true true true true = 0 by decide]

/-- Explicit 3D cube formula (``), independent of $L$. -/
theorem cube3D_disorderDerivedCoupling_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ) (S : NonemptySubset 7) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W)
        K_free S =
      -(∑ σ : NonAllTrueBool 7, isingSpinProd S.1 σ.1 * cube3DRhsVec W K_free σ.1) /
        (2 : ℝ) ^ 7 := by
  rw [disorderDerivedCoupling_def]; congr 2
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [cube3D_rhsVec_eq]

/-- Exact evaluation of `disorderLambdaMax` on the 3D cube, independent of $L$. -/
theorem cube3D_disorderLambdaMax_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ) :
    disorderLambdaMax (cube3DSupport L hL0 hL1 hL2) (cube3DProfile L hL0 hL1 hL2 W) K_free =
      Real.exp (∑ S : NonemptySubset 7,
        -(∑ σ : NonAllTrueBool 7, isingSpinProd S.1 σ.1 * cube3DRhsVec W K_free σ.1) /
          (2 : ℝ) ^ 7) *
        (∑ σ7 : Bool,
          Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σ7) *
            W (cube3DBitIdx true true true σ7)) / W 0 := by
  rw [disorderLambdaMax_def]
  have hsum : (∑ S : NonemptySubset 7,
      disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 W) K_free S) =
      ∑ S : NonemptySubset 7,
        -(∑ σ : NonAllTrueBool 7, isingSpinProd S.1 σ.1 * cube3DRhsVec W K_free σ.1) /
          (2 : ℝ) ^ 7 :=
    Finset.sum_congr rfl fun S _ ↦ cube3D_disorderDerivedCoupling_eq L hL0 hL1 hL2 W K_free S
  rw [hsum, cube3D_reducedProfileVec_eval, show cube3DBitIdx true true true true = 0 by decide]
  simp_rw [cube3D_shiftedProfileVec_eval_allTrue]

private lemma sum_combinedCoupling_snoc (K_free : Finset (Fin 7) → ℝ)
    (K_sub : NonemptySubset 7 → ℝ) (σ : Fin 7 → Bool) (σ7 : Bool) :
    (∑ S : Finset (Fin 8) with S.Nonempty,
      combinedCoupling K_free K_sub S *
        isingSpinProd S (Fin.snoc (α := fun _ ↦ Bool) σ σ7)) =
    (∑ S : NonemptySubset 7, K_sub S * isingSpinProd S.1 σ) +
      freeBoundaryEnergy K_free σ σ7 := by
  classical
  let A_filt := Finset.univ.filter (fun S : Finset (Fin 8) ↦ S.Nonempty)
  let A_no := A_filt.filter (fun S : Finset (Fin 8) ↦ Fin.last 7 ∉ S)
  let A_yes := A_filt.filter (fun S : Finset (Fin 8) ↦ Fin.last 7 ∈ S)
  have hpart : A_filt = A_no ∪ A_yes := by
    ext S; simp only [A_filt, A_no, A_yes, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint A_no A_yes := Finset.disjoint_left.mpr fun S h1 h2 ↦
    (mem_filter.mp h1).2 (mem_filter.mp h2).2
  change ∑ S ∈ A_filt, combinedCoupling K_free K_sub S *
      isingSpinProd S (Fin.snoc (α := fun _ ↦ Bool) σ σ7) = _
  rw [hpart, Finset.sum_union hdisj]
  have hnot_mem : ∀ T : Finset (Fin 7), Fin.last 7 ∉ T.map Fin.castSuccEmb := by
    intro T h; obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
    exact x.isLt.ne (congrArg Fin.val hx)
  congr 1
  · refine (Finset.sum_bij (fun S _ ↦ S.1.map Fin.castSuccEmb)
      (fun S _ ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, S.2.map⟩, hnot_mem S.1⟩)
      (fun S₁ _ S₂ _ h ↦ Subtype.ext (Finset.map_injective Fin.castSuccEmb h))
      (fun S hS ↦ by
        obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
        let T := S.preimage Fin.castSucc fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h
        have hTne : T.Nonempty := by
          obtain ⟨x, hx⟩ := (mem_filter.mp hS1).2
          have hlt : x.1 < 7 := lt_of_le_of_ne (Fin.is_le x)
            (Fin.val_ne_of_ne (fun h : x = Fin.last 7 ↦ hS2 (h ▸ hx)))
          exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (by simpa using hx)⟩
        refine ⟨⟨T, hTne⟩, mem_univ _, ?_⟩
        ext x; simp only [T, Finset.mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ Finset.mem_preimage.mp hy, fun hx ↦ ?_⟩
        have hlt : x.1 < 7 := lt_of_le_of_ne (Fin.is_le x)
          (Fin.val_ne_of_ne (fun h : x = Fin.last 7 ↦ hS2 (h ▸ hx)))
        exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (by simpa using hx), rfl⟩)
      (fun S _ ↦ by
        rw [combinedCoupling_map_castSucc]; congr 1
        simp [isingSpinProd_def, Finset.prod_map])).symm
  · rw [freeBoundaryEnergy_def]
    refine (Finset.sum_bij (fun T _ ↦ insert (Fin.last 7) (T.map Fin.castSuccEmb))
      (fun T _ ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, insert_nonempty _ _⟩,
        mem_insert_self _ _⟩)
      (fun T₁ _ T₂ _ h ↦ by
        ext x
        have hne : Fin.castSucc x ≠ Fin.last 7 := (Fin.castSucc_lt_last x).ne
        have hm : Fin.castSucc x ∈ insert (Fin.last 7) (T₁.map Fin.castSuccEmb) ↔
            Fin.castSucc x ∈ insert (Fin.last 7) (T₂.map Fin.castSuccEmb) := by rw [h]
        simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
          Fin.castSucc_inj, exists_eq_right, hne, false_or] at hm
        exact hm)
      (fun S hS ↦ by
        obtain ⟨_, hS2⟩ := mem_filter.mp hS
        let T := (S.erase (Fin.last 7)).preimage Fin.castSucc
          fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h
        refine ⟨T, mem_univ _, ?_⟩
        ext x; simp only [T, mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        refine ⟨by rintro (rfl | ⟨y, hy, rfl⟩); exacts [hS2,
          (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2], fun hx ↦ ?_⟩
        by_cases hlast : x = Fin.last 7
        · exact Or.inl hlast
        · have hlt : x.1 < 7 := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hlast)
          exact Or.inr ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr
            ⟨hlast, by simpa using hx⟩), rfl⟩)
      (fun T _ ↦ by
        rw [combinedCoupling_insert_last, isingSpinProd_def, isingSpinProd_def,
          Finset.prod_insert (hnot_mem T), Finset.prod_map, Fin.snoc_last]
        have hp : (∏ x ∈ T, isingSpin (Fin.snoc (α := fun _ ↦ Bool) σ σ7 (Fin.castSuccEmb x))) =
            ∏ i ∈ T, isingSpin (σ i) := Finset.prod_congr rfl fun j _ ↦ by simp
        rw [hp]; ring)).symm

/-- Reduced eigenvalue system (``) for the 3D cube. -/
theorem cube3D_reduced_system (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    {W : Fin 16 → ℝ} (hW : ∀ i, 0 < W i) (K_free : Finset (Fin 7) → ℝ) (σ : Fin 7 → Bool) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 W
    let K := combinedCoupling K_free (disorderDerivedCoupling ω prof K_free)
    disorderLambdaMax ω prof K_free * W (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6)) =
      ∑ σ7 : Bool,
        Real.exp (∑ S : Finset (Fin 8) with S.Nonempty,
          K S * isingSpinProd S (Fin.snoc (α := fun _ ↦ Bool) σ σ7)) *
          W (cube3DBitIdx (σ 1) (σ 3) (σ 5) σ7) := by
  intro ω prof K
  let K_sub := disorderDerivedCoupling ω prof K_free
  have hK_eq : K_sub =
      hadamardDiffInv 7 *ᵥ fun τ : NonAllTrueBool 7 ↦ rhsVec ω prof K_free τ.1 := by
    ext S; rw [Matrix.mulVec, dotProduct]
    change disorderDerivedCoupling ω prof K_free S = _
    rw [disorderDerivedCoupling_def]
    simp_rw [hadamardDiffInv_apply,
      show ∀ a b c : ℝ, (-a / c) * b = -(a * b) / c from fun _ _ _ ↦ by ring,
      ← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hG : hadamardDiffMatrix 7 *ᵥ K_sub = fun τ : NonAllTrueBool 7 ↦ rhsVec ω prof K_free τ.1 :=
    (hadamardDiffMatrix_mulVec_eq_iff 7 K_sub _).mpr hK_eq
  have hdiff : (∑ S : NonemptySubset 7, K_sub S) -
      (∑ S : NonemptySubset 7, K_sub S * isingSpinProd S.1 σ) = rhsVec ω prof K_free σ := by
    by_cases hall : σ = fun _ ↦ true
    · subst hall; simp [isingSpinProd_all_true, rhsVec_all_true]
    · have hrow := congrFun hG ⟨σ, hall⟩
      rw [Matrix.mulVec, dotProduct] at hrow
      have hsub_eq : (∑ x : NonemptySubset 7, hadamardDiffMatrix 7 ⟨σ, hall⟩ x * K_sub x) =
          (∑ S : NonemptySubset 7, K_sub S) -
            (∑ S : NonemptySubset 7, K_sub S * isingSpinProd S.1 σ) := by
        simp only [hadamardDiffMatrix_apply, one_sub_mul, Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun S _ ↦ by ring)
      exact hsub_eq.symm.trans hrow
  have hS1 : 0 < ∑ σ7 : Bool,
      Real.exp (freeBoundaryEnergy K_free σ σ7) *
        shiftedProfileVec ω prof
          (fun k : Fin 7 ↦ if hk : k.1 + 1 < 7 then σ ⟨k.1 + 1, hk⟩ else σ7) :=
    Finset.sum_pos (fun σ7 _ ↦ mul_pos (Real.exp_pos _) (by
      rw [cube3D_shiftedProfileVec_eval]; exact hW _)) Finset.univ_nonempty
  have hS2 : 0 < ∑ σ7 : Bool,
      Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σ7) *
        shiftedProfileVec ω prof (fun k : Fin 7 ↦ if _ : k.1 + 1 < 7 then true else σ7) :=
    Finset.sum_pos (fun σ7 _ ↦ mul_pos (Real.exp_pos _) (by
      rw [cube3D_shiftedProfileVec_eval_allTrue]; exact hW _)) Finset.univ_nonempty
  have hW0 : 0 < reducedProfileVec ω prof (fun _ ↦ true) := by
    rw [cube3D_reducedProfileVec_eval]; exact hW _
  have hWσ : 0 < reducedProfileVec ω prof σ := by
    rw [cube3D_reducedProfileVec_eval]; exact hW _
  have hexp := congrArg Real.exp hdiff
  rw [Real.exp_sub, rhsVec_def, Real.exp_sub, Real.exp_add, Real.exp_sub,
    Real.exp_log hS1, Real.exp_log hS2, Real.exp_log hW0, Real.exp_log hWσ] at hexp
  dsimp only [K]
  simp_rw [sum_combinedCoupling_snoc, Real.exp_add, mul_assoc]
  rw [← Finset.mul_sum, ← cube3D_reducedProfileVec_eval L hL0 hL1 hL2 W σ]
  simp_rw [← cube3D_shiftedProfileVec_eval L hL0 hL1 hL2 W σ]
  rw [disorderLambdaMax_def]
  have h1 := (Real.exp_pos (∑ S : NonemptySubset 7, K_sub S * isingSpinProd S.1 σ)).ne'
  field_simp [h1, hS2.ne', hW0.ne', hWσ.ne'] at hexp ⊢; linarith

/-- Right eigenvector theorem (``) for $\Theta$. -/
theorem cube3D_disorder_eigenvector (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) {W : Fin 16 → ℝ} (hW : ∀ i, 0 < W i) (K_free : Finset (Fin 7) → ℝ) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 W
    let V := liftedEigenvector ω prof
    let K := combinedCoupling K_free (disorderDerivedCoupling ω prof K_free)
    transferMatrix ω K *ᵥ V = disorderLambdaMax ω prof K_free • V :=
  transferMatrix_mulVec_liftedEigenvector (by decide) (cube3DSupport L hL0 hL1 hL2)
    (fun _ ↦ hW _) K_free

/-- Exact Perron root of the 3D cube transfer matrix under the disorder parameters. -/
theorem cube3D_perronRoot (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    {W : Fin 16 → ℝ} (hW : ∀ i, 0 < W i) (K_free : Finset (Fin 7) → ℝ) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 W
    let K := combinedCoupling K_free (disorderDerivedCoupling ω prof K_free)
    (transferMatrix ω K).perronRoot = disorderLambdaMax ω prof K_free :=
  perronRoot_transferMatrix_disorder (by decide) (cube3DSupport L hL0 hL1 hL2)
    (fun _ ↦ hW _) K_free

/-- Exact thermodynamic-limit free energy for the 3D cube at fixed $(L_1, L_2, L_3)$
(``). -/
theorem cube3D_tendsto_freeEnergy (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    {W : Fin 16 → ℝ} (hW : ∀ i, 0 < W i) (K_free : Finset (Fin 7) → ℝ) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 W
    let K := combinedCoupling K_free (disorderDerivedCoupling ω prof K_free)
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else @helicalPartition L_tot ⟨h0⟩ 7 ω K))
      atTop (𝓝 (Real.log (disorderLambdaMax ω prof K_free))) :=
  tendsto_freeEnergy_disorder (by decide) (cube3DSupport L hL0 hL1 hL2) (fun _ ↦ hW _) K_free

/-- True 3D growing-lattice thermodynamic limit along $L^{(n)}$ with $L_3^{(n)} \to \infty$. -/
theorem cube3D_tendsto_freeEnergy_growingLattice (L : ℕ → Fin 3 → ℕ)
    (hL0 : ∀ n, 3 ≤ L n 0) (hL1 : ∀ n, 2 ≤ L n 1) (hL2 : ∀ n, 2 ≤ L n 2)
    (hL2_inf : Tendsto (fun n ↦ (L n 2 : ℝ)) atTop atTop)
    {W : Fin 16 → ℝ} (hW : ∀ i, 0 < W i) (K_free : Finset (Fin 7) → ℝ) :
    let L_std : Fin 3 → ℕ := ![3, 2, 2]
    let ω_std := cube3DSupport L_std (by decide) (by decide) (by decide)
    let prof_std := cube3DProfile L_std (by decide) (by decide) (by decide) W
    Tendsto (fun n ↦
        let ω_n := cube3DSupport (L n) (hL0 n) (hL1 n) (hL2 n)
        let prof_n := cube3DProfile (L n) (hL0 n) (hL1 n) (hL2 n) W
        let K_n := combinedCoupling K_free (disorderDerivedCoupling ω_n prof_n K_free)
        let _ : NeZero (latticeSize (L n)) := ⟨(latticeSize_pos fun i ↦ by
          fin_cases i <;> dsimp <;> (have := hL0 n; have := hL1 n; have := hL2 n; omega)).ne'⟩
        (latticeSize (L n) : ℝ)⁻¹ * Real.log (helicalPartition (latticeSize (L n)) ω_n K_n))
      atTop (𝓝 (Real.log (disorderLambdaMax ω_std prof_std K_free))) := by
  intro L_std ω_std prof_std
  let ω_n : ℕ → Support 7 := fun n ↦ cube3DSupport (L n) (hL0 n) (hL1 n) (hL2 n)
  let W_n : ∀ n, ((ω_n n).phiSubtype → Bool) → ℝ :=
    fun n ↦ cube3DProfile (L n) (hL0 n) (hL1 n) (hL2 n) W
  have hL_ne : ∀ n, NeZero (latticeSize (L n)) := fun n ↦ ⟨(latticeSize_pos fun i ↦ by
    fin_cases i <;> dsimp <;> (have := hL0 n; have := hL1 n; have := hL2 n; omega)).ne'⟩
  let Wmin := Finset.univ.inf' Finset.univ_nonempty W
  let Wmax := Finset.univ.sup' Finset.univ_nonempty W
  have hWmin : 0 < Wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hW i
  let K_std := combinedCoupling K_free (disorderDerivedCoupling ω_std prof_std K_free)
  have hKn_eq : ∀ n, combinedCoupling K_free (disorderDerivedCoupling (ω_n n) (W_n n) K_free) =
      K_std := fun n ↦ by
    congr 1; ext S
    rw [cube3D_disorderDerivedCoupling_eq (L n) (hL0 n) (hL1 n) (hL2 n) W K_free S,
      cube3D_disorderDerivedCoupling_eq L_std (by decide) (by decide) (by decide) W K_free S]
  have hC : ∀ n (w : Fin (ω_n n).iMax.succ → Bool),
      |localEnergy (ω_n n) (combinedCoupling K_free
        (disorderDerivedCoupling (ω_n n) (W_n n) K_free)) w| ≤
        ∑ S : Finset (Fin 8) with S.Nonempty, |K_std S| := fun n w ↦ by
    rw [hKn_eq n, localEnergy_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
    rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun j _ ↦ abs_isingSpin _), mul_one]
  have hratio : Tendsto (fun n ↦ ((ω_n n).iMax : ℝ) / (latticeSize (L n) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hL2_inf)
      (fun n ↦ by positivity) fun n ↦ ?_
    have hi : ((ω_n n).iMax : ℝ) ≤ 2 * ((L n 0 : ℝ) * (L n 1 : ℝ)) := by
      change ((cube3DSupport (L n) (hL0 n) (hL1 n) (hL2 n)).iMax : ℝ) ≤ _
      rw [cube3DSupport_iMax]; have := hL0 n; have := hL1 n
      exact_mod_cast (by nlinarith : L n 0 * L n 1 + L n 0 + 1 ≤ 2 * (L n 0 * L n 1))
    have hlat : (latticeSize (L n) : ℝ) = ((L n 0 : ℝ) * (L n 1 : ℝ)) * (L n 2 : ℝ) := by
      exact_mod_cast (by rw [latticeSize_def, Fin.prod_univ_three])
    have h01 : (0 : ℝ) < (L n 0 : ℝ) * (L n 1 : ℝ) := by have := hL0 n; have := hL1 n; positivity
    have h2 : (0 : ℝ) < (L n 2 : ℝ) := by have := hL2 n; positivity
    rw [hlat, div_le_div_iff₀ (mul_pos h01 h2) h2]; nlinarith [h01, h2]
  have hL_inf : Tendsto (fun n ↦ (latticeSize (L n) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      have hlat : (latticeSize (L n) : ℝ) = ((L n 0 : ℝ) * (L n 1 : ℝ)) * (L n 2 : ℝ) := by
        exact_mod_cast (by rw [latticeSize_def, Fin.prod_univ_three])
      have h1 : (1 : ℝ) ≤ (L n 0 : ℝ) * (L n 1 : ℝ) := by
        have := hL0 n; have := hL1 n; exact_mod_cast (by nlinarith : 1 ≤ L n 0 * L n 1)
      rw [hlat]; nlinarith [(show (0 : ℝ) ≤ L n 2 by positivity)]) hL2_inf
  have hlam : Tendsto (fun n ↦ Real.log (disorderLambdaMax (ω_n n) (W_n n) K_free))
      atTop (𝓝 (Real.log (disorderLambdaMax ω_std prof_std K_free))) := by
    have hconst : (fun n ↦ Real.log (disorderLambdaMax (ω_n n) (W_n n) K_free)) =
        fun _ ↦ Real.log (disorderLambdaMax ω_std prof_std K_free) := by
      ext n
      rw [cube3D_disorderLambdaMax_eq (L n) (hL0 n) (hL1 n) (hL2 n) W K_free,
        cube3D_disorderLambdaMax_eq L_std (by decide) (by decide) (by decide) W K_free]
    rw [hconst]; exact tendsto_const_nhds
  have hW_lo : ∀ n τ, Wmin ≤ W_n n τ := fun n τ ↦ by
    change Wmin ≤ cube3DProfile (L n) (hL0 n) (hL1 n) (hL2 n) W τ
    rw [cube3DProfile_apply]
    exact Finset.inf'_le W (mem_univ _)
  have hW_hi : ∀ n τ, W_n n τ ≤ Wmax := fun n τ ↦ by
    change cube3DProfile (L n) (hL0 n) (hL1 n) (hL2 n) W τ ≤ Wmax
    rw [cube3DProfile_apply]
    exact Finset.le_sup' W (mem_univ _)
  exact tendsto_freeEnergy_growingLattice (by decide) (fun n ↦ latticeSize (L n)) hL_ne ω_n W_n
    (fun _ ↦ K_free) hWmin hW_lo hW_hi hC
    (Eventually.of_forall fun n ↦ cube3DSupport_iMax_lt_latticeSize (L n) (hL0 n) (hL1 n) (hL2 n))
    hratio hL_inf hlam

end Cube3DGeneral

/-! ### 3. Even-spin 3D cube specialization (``) -/

section Cube3DEven

/-- Centrally symmetric extension of 8 weights $(W_0,\dots,W_7)$ to $16$ weights
$(W_0,\dots,W_7, W_7,\dots,W_0)$ (``). -/
def cube3DEvenWeights (W : Fin 8 → ℝ) : Fin 16 → ℝ :=
  fun i ↦ if h : i.1 < 8 then W ⟨i.1, h⟩ else W ⟨15 - i.1, by omega⟩

lemma cube3DEvenWeights_def (W : Fin 8 → ℝ) (i : Fin 16) :
    cube3DEvenWeights W i = if h : i.1 < 8 then W ⟨i.1, h⟩ else W ⟨15 - i.1, by omega⟩ := by
  rw [cube3DEvenWeights]

lemma cube3DEvenWeights_rev (W : Fin 8 → ℝ) (i : Fin 16) :
    cube3DEvenWeights W ⟨15 - i.1, by omega⟩ = cube3DEvenWeights W i := by
  rw [cube3DEvenWeights_def, cube3DEvenWeights_def]
  by_cases hi : i.1 < 8
  · split_ifs with h1 <;> first | (exfalso; dsimp at *; omega) | (congr 1; ext; dsimp; omega)
  · split_ifs with h1 <;> first | (exfalso; dsimp at *; omega) | rfl

lemma cube3DEvenWeights_pos {W : Fin 8 → ℝ} (hW : ∀ j, 0 < W j) (i : Fin 16) :
    0 < cube3DEvenWeights W i := by rw [cube3DEvenWeights_def]; split_ifs <;> exact hW _

/-- Centrally symmetric 8-parameter 3D cube eigenvector profile
(``). -/
def cube3DEvenProfile (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 8 → ℝ) : ((cube3DSupport L hL0 hL1 hL2).phiSubtype → Bool) → ℝ :=
  cube3DProfile L hL0 hL1 hL2 (cube3DEvenWeights W)

lemma cube3DEvenProfile_def (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 8 → ℝ) :
    cube3DEvenProfile L hL0 hL1 hL2 W = cube3DProfile L hL0 hL1 hL2 (cube3DEvenWeights W) := by
  rw [cube3DEvenProfile]

@[simp]
lemma cube3DEvenProfile_apply (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 8 → ℝ) (τ : (cube3DSupport L hL0 hL1 hL2).phiSubtype → Bool) :
    cube3DEvenProfile L hL0 hL1 hL2 W τ =
      cube3DProfile L hL0 hL1 hL2 (cube3DEvenWeights W) τ := by rw [cube3DEvenProfile_def]

/-- Nested bilinear product matching `` for all $\sigma \in
\mathrm{Bool}^7$. -/
theorem cube3DEvenProfile_eq_nested_expr (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 8 → ℝ) (σ : Fin 7 → Bool) :
    let s0 := isingSpin (σ 0); let s2 := isingSpin (σ 2)
    let s4 := isingSpin (σ 4); let s6 := isingSpin (σ 6)
    reducedProfileVec (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile L hL0 hL1 hL2 W) σ =
      (((W 0 * (1 + s0) / 2 + W 1 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 2 * (1 + s0) / 2 + W 3 * (1 - s0) / 2) * (1 - s2) / 2) * (1 + s4) / 2 +
       ((W 4 * (1 + s0) / 2 + W 5 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 6 * (1 + s0) / 2 + W 7 * (1 - s0) / 2) * (1 - s2) / 2) * (1 - s4) / 2) *
        (1 + s6) / 2 +
      (((W 7 * (1 + s0) / 2 + W 6 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 5 * (1 + s0) / 2 + W 4 * (1 - s0) / 2) * (1 - s2) / 2) * (1 + s4) / 2 +
       ((W 3 * (1 + s0) / 2 + W 2 * (1 - s0) / 2) * (1 + s2) / 2 +
        (W 1 * (1 + s0) / 2 + W 0 * (1 - s0) / 2) * (1 - s2) / 2) * (1 - s4) / 2) *
        (1 - s6) / 2 := by
  rw [cube3DEvenProfile_def, cube3DProfile_eq_nested_expr]; simp only [cube3DEvenWeights_def]
  norm_num

/-- `cube3DEvenProfile` is centrally symmetric under spin reversal (``). -/
theorem cube3DEvenProfile_isCentSymm (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 8 → ℝ) :
    IsCentSymmProfile (cube3DEvenProfile L hL0 hL1 hL2 W) := by
  rw [IsCentSymmProfile_def]; intro τ
  rw [cube3DEvenProfile_apply, cube3DEvenProfile_apply, cube3DProfile_apply, cube3DProfile_apply]
  simp only [flipSpinTuple_apply]
  have hrev : cube3DBitIdx
      (!(τ ⟨0, cube3DSupport_zero_mem_phiSet L hL0 hL1 hL2⟩))
      (!(τ ⟨2, cube3DSupport_two_mem_phiSet L hL0 hL1 hL2⟩))
      (!(τ ⟨4, cube3DSupport_four_mem_phiSet L hL0 hL1 hL2⟩))
      (!(τ ⟨6, cube3DSupport_six_mem_phiSet L hL0 hL1 hL2⟩)) =
      ⟨15 - (cube3DBitIdx
        (τ ⟨0, cube3DSupport_zero_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨2, cube3DSupport_two_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨4, cube3DSupport_four_mem_phiSet L hL0 hL1 hL2⟩)
        (τ ⟨6, cube3DSupport_six_mem_phiSet L hL0 hL1 hL2⟩)).1, by omega⟩ := by
    ext; simp only [cube3DBitIdx_def]
    cases τ ⟨0, _⟩ <;> cases τ ⟨2, _⟩ <;> cases τ ⟨4, _⟩ <;> cases τ ⟨6, _⟩ <;> norm_num
  rw [hrev, cube3DEvenWeights_rev]

/-- Vanishing of odd-size derived couplings for the even-spin 3D cube
(``). -/
theorem cube3D_even_odd_eq_zero (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 8 → ℝ) {K_free : Finset (Fin 7) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) {S : NonemptySubset 7} (hodd : Odd S.1.card) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile L hL0 hL1 hL2 W)
      K_free S = 0 :=
  disorderDerivedCoupling_odd_eq_zero (cube3DSupport L hL0 hL1 hL2)
    (cube3DEvenProfile_isCentSymm L hL0 hL1 hL2 W) hK_free hodd

/-- Combined couplings for the even-spin 3D cube satisfy `IsEvenSpinCoupling`
(``). -/
theorem cube3D_even_combinedCoupling_isEven (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (W : Fin 8 → ℝ) {K_free : Finset (Fin 7) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) :
    IsEvenSpinCoupling (combinedCoupling K_free (disorderDerivedCoupling
      (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile L hL0 hL1 hL2 W) K_free)) :=
  combinedCoupling_isEven (cube3DSupport L hL0 hL1 hL2)
    (cube3DEvenProfile_isCentSymm L hL0 hL1 hL2 W) hK_free

/-- Halved even-spin 3D cube formula (``): summation over $2^6$ spin
tuples with $\sigma_{\omega^6} = +1$. -/
theorem cube3D_even_half_sum (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2)
    (W : Fin 8 → ℝ) {K_free : Finset (Fin 7) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset 7} (heven : Even S.1.card) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile L hL0 hL1 hL2 W)
        K_free S =
      -(∑ τ : Fin 6 → Bool,
          let στ : Fin 7 → Bool := fun i ↦ if h : i.1 < 6 then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ *
            rhsVec (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile L hL0 hL1 hL2 W)
              K_free στ) / (2 : ℝ) ^ 6 := by
  simpa using disorderDerivedCoupling_even_eq_half_sum (by decide : 1 ≤ 7)
    (cube3DSupport L hL0 hL1 hL2) (cube3DEvenProfile_isCentSymm L hL0 hL1 hL2 W) hK_free heven

end Cube3DEven

/-! ### 4. Section 4.4 Example 2: Disproof for $W_1 = W_{14} = 2$ and exact $W_i = 1$ solution
(``, ``) -/

section Example3DEven2

/-- Free boundary couplings in Example 2 (``):
$K_{\omega^3,\omega^7} = K_{\omega^5,\omega^7} = K_{\omega^6,\omega^7} = 1$, all others $0$. -/
def example3DEven2FreeCoupling (T : Finset (Fin 7)) : ℝ :=
  if T = {3} ∨ T = {5} ∨ T = {6} then 1 else 0

lemma example3DEven2FreeCoupling_def (T : Finset (Fin 7)) :
    example3DEven2FreeCoupling T = if T = {3} ∨ T = {5} ∨ T = {6} then 1 else 0 := by
  rw [example3DEven2FreeCoupling]

lemma example3DEven2FreeCoupling_isEven : IsEvenFreeCoupling example3DEven2FreeCoupling := by
  rw [IsEvenFreeCoupling_def]; intro T hT; rw [example3DEven2FreeCoupling_def]
  split_ifs with hmem
  · exfalso; rcases hmem with rfl | rfl | rfl <;> exact absurd hT (by decide)
  · rfl

private lemma freeBoundaryEnergy_example3DEven2 (σ : Fin 7 → Bool) (σ7 : Bool) :
    freeBoundaryEnergy example3DEven2FreeCoupling σ σ7 =
      (isingSpin (σ 3) + isingSpin (σ 5) + isingSpin (σ 6)) * isingSpin σ7 := by
  rw [freeBoundaryEnergy_def]
  have hsum : (∑ T : Finset (Fin 7),
      example3DEven2FreeCoupling T * isingSpinProd T σ * isingSpin σ7) =
      ∑ T ∈ ({({3} : Finset (Fin 7)), {5}, {6}} : Finset (Finset (Fin 7))),
        example3DEven2FreeCoupling T * isingSpinProd T σ * isingSpin σ7 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [example3DEven2FreeCoupling_def, ite_eq_right_iff.mpr (fun hm ↦ absurd hm hT)]; ring
  rw [hsum, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [example3DEven2FreeCoupling_def, isingSpinProd_singleton, ↓reduceIte, true_or,
    or_true]
  ring

private lemma disorderDerivedCoupling_eq_full_sum {r : ℕ} (ω : Support r)
    (W : (ω.phiSubtype → Bool) → ℝ) (K_free : Finset (Fin r) → ℝ) (S : NonemptySubset r) :
    disorderDerivedCoupling ω W K_free S =
      -(∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ) / (2 : ℝ) ^ r := by
  rw [disorderDerivedCoupling_def]; congr 2
  rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin r → Bool ↦ σ ≠ fun _ ↦ true)
    (fun σ ↦ isingSpinProd S.1 σ * rhsVec ω W K_free σ)]
  have hzero : ∑ σ : { σ : Fin r → Bool // ¬ (σ ≠ fun _ ↦ true) },
      isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1 = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [not_not.mp σ.2, rhsVec_all_true, mul_zero]
  rw [hzero, add_zero]

private lemma sum_isingSpinProd_mul_eq_zero_of_mem {n : ℕ} (S : Finset (Fin n)) (k : Fin n)
    (hk : k ∈ S) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ σ : Fin n → Bool, g (Function.update σ k (!σ k)) = g σ) :
    ∑ σ : Fin n → Bool, isingSpinProd S σ * g σ = 0 := by
  let τ : (Fin n → Bool) → (Fin n → Bool) := fun σ ↦ Function.update σ k (!σ k)
  have hτ_inv : Function.Involutive τ := fun σ ↦ by ext i; by_cases hi : i = k <;> simp [τ, hi]
  have hterm : ∀ σ : Fin n → Bool,
      isingSpinProd S (τ σ) * g (τ σ) = -(isingSpinProd S σ * g σ) := fun σ ↦ by
    rw [hg σ, isingSpinProd_def, isingSpinProd_def, ← Finset.mul_prod_erase _ _ hk,
      ← Finset.mul_prod_erase _ _ hk]
    have hrest : (∏ i ∈ S.erase k, isingSpin (τ σ i)) = ∏ i ∈ S.erase k, isingSpin (σ i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [τ, (Finset.mem_erase.mp hi).1]
    rw [hrest, show isingSpin (τ σ k) = -isingSpin (σ k) by simp [τ]]; ring
  have hsum := Equiv.sum_comp hτ_inv.toPerm (fun σ ↦ isingSpinProd S σ * g σ)
  simp only [Function.Involutive.coe_toPerm] at hsum
  simp_rw [hterm, Finset.sum_neg_distrib] at hsum; linarith

/-- Eigenvector weights literally stated in Example 2 (``):
$W_1 = W_{14} = 2$ and $W_i = 1$ otherwise. -/
def example3DEven2WeightsPaper : Fin 16 → ℝ :=
  fun i ↦ if i.1 = 1 ∨ i.1 = 14 then 2 else 1

lemma example3DEven2WeightsPaper_def (i : Fin 16) :
    example3DEven2WeightsPaper i = if i.1 = 1 ∨ i.1 = 14 then 2 else 1 := by
  rw [example3DEven2WeightsPaper]

lemma example3DEven2WeightsPaper_pos (i : Fin 16) : 0 < example3DEven2WeightsPaper i := by
  rw [example3DEven2WeightsPaper_def]; split_ifs <;> norm_num

lemma example3DEven2WeightsPaper_eq_even (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsPaper =
      cube3DEvenProfile L hL0 hL1 hL2 (fun i ↦ if i.1 = 1 then 2 else 1) := by
  have hw : example3DEven2WeightsPaper =
      cube3DEvenWeights (fun i : Fin 8 ↦ if i.1 = 1 then 2 else 1) := by
    ext i; simp only [example3DEven2WeightsPaper_def, cube3DEvenWeights_def]
    fin_cases i <;> norm_num
  rw [cube3DEvenProfile_def, hw]

/-- Non-vacuity witness: all standing hypotheses of Section 4.4 and Example 2 hold jointly on
$\Pi_3$ at $L = (3, 2, 2)$ for `example3DEven2WeightsPaper`. -/
theorem example_3D_even_2_nonvacuous :
    let L : Fin 3 → ℕ := ![3, 2, 2]
    let ω := cube3DSupport L (by decide) (by decide) (by decide)
    let prof := cube3DProfile L (by decide) (by decide) (by decide) example3DEven2WeightsPaper
    ω.iMax < latticeSize L ∧ (∀ i, 0 < example3DEven2WeightsPaper i) ∧
      IsCentSymmProfile prof ∧ IsEvenFreeCoupling example3DEven2FreeCoupling := by
  refine ⟨cube3DSupport_iMax_lt_latticeSize ![3, 2, 2] (by decide) (by decide) (by decide),
    example3DEven2WeightsPaper_pos, ?_, example3DEven2FreeCoupling_isEven⟩
  rw [example3DEven2WeightsPaper_eq_even]
  exact cube3DEvenProfile_isCentSymm ![3, 2, 2] (by decide) (by decide) (by decide) _

private noncomputable def ex2PaperShift (σ1 σ3 σ5 σ6 : Bool) : ℝ :=
  Real.log (∑ σ7 : Bool,
    Real.exp ((isingSpin σ3 + isingSpin σ5 + isingSpin σ6) * isingSpin σ7) *
      example3DEven2WeightsPaper (cube3DBitIdx σ1 σ3 σ5 σ7))

private def ex2SplitEquiv : (Fin 4 → Bool) × (Fin 3 → Bool) ≃ (Fin 7 → Bool) where
  toFun p := ![p.2 0, p.1 0, p.2 1, p.1 1, p.2 2, p.1 2, p.1 3]
  invFun σ := (![σ 1, σ 3, σ 5, σ 6], ![σ 0, σ 2, σ 4])
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv σ := by ext i; fin_cases i <;> rfl

/-- **Erratum 3 Refutation** (``): for $W_1 = W_{14} = 2$ (other
$W_i = 1$) and $K_{\omega^3,\omega^7} = K_{\omega^5,\omega^7} = K_{\omega^6,\omega^7} = 1$,
$K_{\omega^0,\omega^2} = -\ln(2)/8 \ne 0$ and
$K_{\omega^3,\omega^5} \ne K_{\omega^3,\omega^6}$. -/
theorem example_3D_even_2_refuted_for_W1_W14_eq_2 (L : Fin 3 → ℕ)
    (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsPaper
    let K_sub := disorderDerivedCoupling ω prof example3DEven2FreeCoupling
    K_sub ⟨{0, 2}, by decide⟩ = -(Real.log 2) / 8 ∧
      K_sub ⟨{0, 2}, by decide⟩ ≠ 0 ∧
      K_sub ⟨{3, 5}, by decide⟩ ≠ K_sub ⟨{3, 6}, by decide⟩ := by
  intro ω prof K_sub
  let cTrue : ℝ := Real.log (∑ σ7 : Bool,
    Real.exp (freeBoundaryEnergy example3DEven2FreeCoupling (fun _ ↦ true) σ7) *
      example3DEven2WeightsPaper (cube3DBitIdx true true true σ7))
  have hrhs : ∀ σ : Fin 7 → Bool,
      rhsVec ω prof example3DEven2FreeCoupling σ =
        ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6) - cTrue -
        Real.log (example3DEven2WeightsPaper (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6))) := fun σ ↦ by
    rw [cube3D_rhsVec_eq, cube3DRhsVec_def]
    have hW0 : example3DEven2WeightsPaper 0 = 1 := by simp [example3DEven2WeightsPaper_def]
    simp only [hW0, Real.log_one, add_zero, ex2PaperShift,
      freeBoundaryEnergy_example3DEven2, cTrue]
  have hK02 : K_sub ⟨{0, 2}, by decide⟩ = -(Real.log 2) / 8 := by
    change disorderDerivedCoupling ω prof example3DEven2FreeCoupling ⟨{0, 2}, _⟩ = _
    rw [disorderDerivedCoupling_eq_full_sum]
    have hsplit : (∑ σ : Fin 7 → Bool,
        isingSpinProd ({0, 2} : Finset (Fin 7)) σ * rhsVec ω prof example3DEven2FreeCoupling σ) =
        (∑ σ : Fin 7 → Bool, isingSpinProd ({0, 2} : Finset (Fin 7)) σ *
          (ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6) - cTrue)) -
        ∑ σ : Fin 7 → Bool, isingSpinProd ({0, 2} : Finset (Fin 7)) σ *
          Real.log (example3DEven2WeightsPaper (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hrhs σ]; ring
    have hcancel0 : (∑ σ : Fin 7 → Bool, isingSpinProd ({0, 2} : Finset (Fin 7)) σ *
        (ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6) - cTrue)) = 0 :=
      sum_isingSpinProd_mul_eq_zero_of_mem {0, 2} 0 (by decide) _
        fun σ ↦ by simp [Function.update]
    have hterm_log : ∀ σ : Fin 7 → Bool,
        isingSpinProd ({0, 2} : Finset (Fin 7)) σ *
          Real.log (example3DEven2WeightsPaper (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6))) =
        if (σ 0 = false ∧ σ 2 = true ∧ σ 4 = true ∧ σ 6 = true) ∨
            (σ 0 = true ∧ σ 2 = false ∧ σ 4 = false ∧ σ 6 = false) then -Real.log 2 else 0 := by
      intro σ; rw [isingSpinProd_def, Finset.prod_pair (by decide)]
      cases h0 : σ 0 <;> cases h2 : σ 2 <;> cases h4 : σ 4 <;> cases h6 : σ 6 <;>
        simp [cube3DBitIdx_def, example3DEven2WeightsPaper_def]
    have hsum_log : (∑ σ : Fin 7 → Bool, isingSpinProd ({0, 2} : Finset (Fin 7)) σ *
        Real.log (example3DEven2WeightsPaper (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6)))) =
        -(16 : ℝ) * Real.log 2 := by
      simp_rw [hterm_log, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h16 : (Finset.univ.filter fun σ : Fin 7 → Bool ↦
          (σ 0 = false ∧ σ 2 = true ∧ σ 4 = true ∧ σ 6 = true) ∨
            (σ 0 = true ∧ σ 2 = false ∧ σ 4 = false ∧ σ 6 = false)).card = 16 := by decide
      rw [h16]; push_cast; ring
    rw [hsplit, hcancel0, zero_sub, hsum_log]; ring
  have hK02_ne : K_sub ⟨{0, 2}, by decide⟩ ≠ 0 := by
    rw [hK02]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hK35_ne_36 : K_sub ⟨{3, 5}, by decide⟩ ≠ K_sub ⟨{3, 6}, by decide⟩ := by
    have hsub_eq : ∀ (S : Finset (Fin 7)) (h3S : (3 : Fin 7) ∈ S) (hSne : S.Nonempty),
        K_sub ⟨S, hSne⟩ =
          -(∑ σ : Fin 7 → Bool, isingSpinProd S σ * ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) /
            (2 : ℝ) ^ 7 := by
      intro S h3S hSne
      change disorderDerivedCoupling ω prof example3DEven2FreeCoupling ⟨S, hSne⟩ = _
      rw [disorderDerivedCoupling_eq_full_sum]
      have hsplit : (∑ σ : Fin 7 → Bool,
          isingSpinProd S σ * rhsVec ω prof example3DEven2FreeCoupling σ) =
          (∑ σ : Fin 7 → Bool, isingSpinProd S σ * ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) -
          ∑ σ : Fin 7 → Bool, isingSpinProd S σ *
            (cTrue + Real.log (example3DEven2WeightsPaper
              (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6)))) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hrhs σ]; ring
      have hzero3 : (∑ σ : Fin 7 → Bool, isingSpinProd S σ *
          (cTrue + Real.log (example3DEven2WeightsPaper
            (cube3DBitIdx (σ 0) (σ 2) (σ 4) (σ 6))))) = 0 :=
        sum_isingSpinProd_mul_eq_zero_of_mem S 3 h3S _ fun σ ↦ by simp [Function.update]
      rw [hsplit, hzero3, sub_zero]
    rw [hsub_eq {3, 5} (by decide) (by decide), hsub_eq {3, 6} (by decide) (by decide)]
    have hdiff :
        (∑ σ : Fin 7 → Bool,
          isingSpinProd ({3, 5} : Finset (Fin 7)) σ * ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) -
        (∑ σ : Fin 7 → Bool,
          isingSpinProd ({3, 6} : Finset (Fin 7)) σ * ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) =
        32 * (Real.log (2 * Real.exp 1 + Real.exp (-1)) -
          Real.log (Real.exp 1 + Real.exp (-1))) := by
      rw [← Finset.sum_sub_distrib, ← Fintype.sum_equiv ex2SplitEquiv _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      have hinner : ∀ (a : Fin 4 → Bool) (b : Fin 3 → Bool),
          isingSpinProd ({3, 5} : Finset (Fin 7)) (ex2SplitEquiv (a, b)) *
              ex2PaperShift (ex2SplitEquiv (a, b) 1) (ex2SplitEquiv (a, b) 3)
                (ex2SplitEquiv (a, b) 5) (ex2SplitEquiv (a, b) 6) -
            isingSpinProd ({3, 6} : Finset (Fin 7)) (ex2SplitEquiv (a, b)) *
              ex2PaperShift (ex2SplitEquiv (a, b) 1) (ex2SplitEquiv (a, b) 3)
                (ex2SplitEquiv (a, b) 5) (ex2SplitEquiv (a, b) 6) =
          isingSpin (a 1) * (isingSpin (a 2) - isingSpin (a 3)) *
            ex2PaperShift (a 0) (a 1) (a 2) (a 3) := fun a b ↦ by
        rw [isingSpinProd_def, Finset.prod_pair (by decide),
          isingSpinProd_def, Finset.prod_pair (by decide)]
        have h1 : ex2SplitEquiv (a, b) 1 = a 0 := rfl
        have h3 : ex2SplitEquiv (a, b) 3 = a 1 := rfl
        have h5 : ex2SplitEquiv (a, b) 5 = a 2 := rfl
        have h6 : ex2SplitEquiv (a, b) 6 = a 3 := rfl
        rw [h1, h3, h5, h6]; ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      let g4 : Bool → Bool → Bool → Bool → ℝ := fun x1 x3 x5 x6 ↦
        isingSpin x3 * (isingSpin x5 - isingSpin x6) * ex2PaperShift x1 x3 x5 x6
      let e4 : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) :=
        { toFun := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2]
          invFun := fun a ↦ (a 0, a 1, a 2, a 3)
          left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
          right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
      have h4_eq : (∑ a : Fin 4 → Bool, isingSpin (a 1) * (isingSpin (a 2) - isingSpin (a 3)) *
          ex2PaperShift (a 0) (a 1) (a 2) (a 3)) =
          ∑ x1 : Bool, ∑ x3 : Bool, ∑ x5 : Bool, ∑ x6 : Bool, g4 x1 x3 x5 x6 := by
        rw [← Equiv.sum_comp e4 (fun a ↦ isingSpin (a 1) * (isingSpin (a 2) - isingSpin (a 3)) *
            ex2PaperShift (a 0) (a 1) (a 2) (a 3))]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ ↦ Finset.sum_congr rfl fun x3 _ ↦
          Finset.sum_congr rfl fun x5 _ ↦ Finset.sum_congr rfl fun x6 _ ↦ rfl
      rw [h4_eq]
      simp only [Fintype.sum_bool, g4, isingSpin_true, isingSpin_false, ex2PaperShift,
        cube3DBitIdx_def, example3DEven2WeightsPaper_def]
      norm_num; simp_rw [add_comm (Real.exp (-1)), mul_comm (Real.exp 1) 2]; ring
    intro heq
    have hdiff0 : (∑ σ : Fin 7 → Bool,
          isingSpinProd ({3, 5} : Finset (Fin 7)) σ * ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) -
        (∑ σ : Fin 7 → Bool, isingSpinProd ({3, 6} : Finset (Fin 7)) σ *
          ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) = 0 := by
      have hsub : (-(∑ σ : Fin 7 → Bool, isingSpinProd ({3, 5} : Finset (Fin 7)) σ *
          ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) / (2 : ℝ) ^ 7) -
        (-(∑ σ : Fin 7 → Bool, isingSpinProd ({3, 6} : Finset (Fin 7)) σ *
          ex2PaperShift (σ 1) (σ 3) (σ 5) (σ 6)) / (2 : ℝ) ^ 7) = 0 := sub_eq_zero.mpr heq
      linarith
    rw [hdiff] at hdiff0
    have hlog_lt : Real.log (Real.exp 1 + Real.exp (-1)) <
        Real.log (2 * Real.exp 1 + Real.exp (-1)) :=
      Real.log_lt_log (by positivity) (by linarith [Real.exp_pos 1])
    linarith
  exact ⟨hK02, hK02_ne, hK35_ne_36⟩

/-- Uniform eigenvector weights $W_i = 1$ ($i = 0, \dots, 15$) underlying the numerical
values in Example 2 (``). -/
def example3DEven2WeightsOnes : Fin 16 → ℝ := fun _ ↦ 1

lemma example3DEven2WeightsOnes_def (i : Fin 16) : example3DEven2WeightsOnes i = 1 := by
  rw [example3DEven2WeightsOnes]

private lemma sum_isingSpinProd_eq_ite {n : ℕ} (S : Finset (Fin n)) :
    ∑ σ : Fin n → Bool, isingSpinProd S σ = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [isingSpinProd_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS)]
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    simpa using sum_isingSpinProd_mul_eq_zero_of_mem S k hk (fun _ ↦ 1) (fun _ ↦ rfl)

private lemma sum_isingSpinProd_subset_eq_ite {n : ℕ} (S T : Finset (Fin n)) :
    ∑ σ : Fin n → Bool, isingSpinProd S σ * isingSpinProd T σ =
      if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [isingSpinProd_mul, sum_isingSpinProd_eq_ite, symmDiff_eq_empty]

private lemma example3DEven2_ones_rhsVec (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (σ : Fin 7 → Bool) :
    rhsVec (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes)
        example3DEven2FreeCoupling σ =
      ((3 : ℝ) - isingSpinProd {3, 5} σ - isingSpinProd {3, 6} σ - isingSpinProd {5, 6} σ) / 4 *
        Real.log (Real.cosh 1 / Real.cosh 3) := by
  rw [cube3D_rhsVec_eq, cube3DRhsVec_def]
  simp only [example3DEven2WeightsOnes_def, mul_one, Real.log_one, add_zero, sub_zero,
    freeBoundaryEnergy_example3DEven2, Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_neg]
  rw [show (1 + 1 + 1 : ℝ) = 3 by norm_num]
  have hcosh_s : ∀ x : ℝ, Real.exp x + Real.exp (-x) = 2 * Real.cosh x := fun x ↦ by
    rw [Real.cosh_eq]; ring
  rw [hcosh_s, hcosh_s]
  have hpos_s : 0 < 2 * Real.cosh (isingSpin (σ 3) + isingSpin (σ 5) + isingSpin (σ 6)) :=
    mul_pos two_pos (Real.cosh_pos _)
  rw [← Real.log_div hpos_s.ne' (mul_pos two_pos (Real.cosh_pos 3)).ne',
    show 2 * Real.cosh (isingSpin (σ 3) + isingSpin (σ 5) + isingSpin (σ 6)) /
      (2 * Real.cosh 3) = Real.cosh (isingSpin (σ 3) + isingSpin (σ 5) + isingSpin (σ 6)) /
      Real.cosh 3 by ring]
  rw [isingSpinProd_def, Finset.prod_pair (by decide),
    isingSpinProd_def, Finset.prod_pair (by decide),
    isingSpinProd_def, Finset.prod_pair (by decide)]
  cases h3 : σ 3 <;> cases h5 : σ 5 <;> cases h6 : σ 6 <;>
    simp [Real.cosh_neg] <;> norm_num

/-- Exact closed-form derived couplings for Example 2 with $W_i = 1$ ($i = 0, \dots, 15$). -/
theorem example_3D_even_2_ones_derivedCoupling (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (S : NonemptySubset 7) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes) example3DEven2FreeCoupling S =
      if S.1 = {3, 5} ∨ S.1 = {3, 6} ∨ S.1 = {5, 6} then
        (1 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3)
      else 0 := by
  let ω := cube3DSupport L hL0 hL1 hL2
  let prof := cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes
  rw [disorderDerivedCoupling_eq_full_sum]
  set c : ℝ := Real.log (Real.cosh 1 / Real.cosh 3)
  have hsum : (∑ σ : Fin 7 → Bool,
      isingSpinProd S.1 σ * rhsVec ω prof example3DEven2FreeCoupling σ) =
      -(c / 4) * ((if S.1 = {3, 5} then (2 : ℝ) ^ 7 else 0) +
        (if S.1 = {3, 6} then (2 : ℝ) ^ 7 else 0) +
        (if S.1 = {5, 6} then (2 : ℝ) ^ 7 else 0)) := by
    have hterm : ∀ σ : Fin 7 → Bool,
        isingSpinProd S.1 σ * rhsVec ω prof example3DEven2FreeCoupling σ =
          (c / 4) * (3 * isingSpinProd S.1 σ - isingSpinProd S.1 σ * isingSpinProd {3, 5} σ -
            isingSpinProd S.1 σ * isingSpinProd {3, 6} σ -
            isingSpinProd S.1 σ * isingSpinProd {5, 6} σ) := fun σ ↦ by
      rw [example3DEven2_ones_rhsVec]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSne : S.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp S.2
    rw [sum_isingSpinProd_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hSne),
      sum_isingSpinProd_subset_eq_ite S.1 {3, 5}, sum_isingSpinProd_subset_eq_ite S.1 {3, 6},
      sum_isingSpinProd_subset_eq_ite S.1 {5, 6}]
    ring
  rw [hsum]
  have hd1 : ({3, 5} : Finset (Fin 7)) ≠ {3, 6} := by decide
  have hd2 : ({3, 5} : Finset (Fin 7)) ≠ {5, 6} := by decide
  have hd3 : ({3, 6} : Finset (Fin 7)) ≠ {5, 6} := by decide
  by_cases h35 : S.1 = {3, 5}
  · simp [h35, hd1, hd2]; ring
  · by_cases h36 : S.1 = {3, 6}
    · simp [h36, hd1.symm, hd3]; ring
    · by_cases h56 : S.1 = {5, 6}
      · simp [h56, hd2.symm, hd3.symm]; ring
      · simp [h35, h36, h56]

/-- Exact closed-form $\lambda_{\max}$ for Example 2 with $W_i = 1$ ($i = 0, \dots, 15$). -/
theorem example_3D_even_2_ones_lambdaMax (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    disorderLambdaMax (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes) example3DEven2FreeCoupling =
      2 * Real.exp ((3 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3)) * Real.cosh 3 := by
  let ω := cube3DSupport L hL0 hL1 hL2
  let prof := cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes
  rw [disorderLambdaMax_def]
  have hsum_k : (∑ S : NonemptySubset 7,
      disorderDerivedCoupling ω prof example3DEven2FreeCoupling S) =
      (3 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3) := by
    dsimp only [ω, prof]
    simp_rw [example_3D_even_2_ones_derivedCoupling L hL0 hL1 hL2]
    let S35 : NonemptySubset 7 := ⟨{3, 5}, by decide⟩
    let S36 : NonemptySubset 7 := ⟨{3, 6}, by decide⟩
    let S56 : NonemptySubset 7 := ⟨{5, 6}, by decide⟩
    have hfilt : (∑ S : NonemptySubset 7,
        if S.1 = {3, 5} ∨ S.1 = {3, 6} ∨ S.1 = {5, 6} then
          (1 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3) else 0) =
        ∑ _S ∈ ({S35, S36, S56} : Finset (NonemptySubset 7)),
          (1 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, S35, S36, S56]
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum_k, cube3D_reducedProfileVec_eval]
  simp_rw [cube3D_shiftedProfileVec_eval_allTrue]
  simp only [example3DEven2WeightsOnes_def, mul_one, div_one, freeBoundaryEnergy_example3DEven2,
    Fintype.sum_bool, isingSpin_true, isingSpin_false]
  norm_num
  rw [show Real.exp 3 + Real.exp (-3) = 2 * Real.cosh 3 by rw [Real.cosh_eq]; ring]
  ring

/-- Verified numerical enclosures matching `` for $W_i = 1$. -/
theorem example_3D_even_2_ones_numerical (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 example3DEven2WeightsOnes
    let K_sub := disorderDerivedCoupling ω prof example3DEven2FreeCoupling
    let lam := disorderLambdaMax ω prof example3DEven2FreeCoupling
    |K_sub ⟨{3, 5}, by decide⟩ - (-0.468886918524 : ℝ)| < 1e-11 ∧
      |lam - (4.932346950116 : ℝ)| < 1e-10 ∧
      |Real.log lam - (1.595814929567 : ℝ)| < 1e-10 := by
  intro ω prof K_sub lam
  have hK_eq : K_sub ⟨{3, 5}, by decide⟩ =
      (1 / 4 : ℝ) * (Real.log (Real.cosh 1) - Real.log (Real.cosh 3)) := by
    change disorderDerivedCoupling ω prof example3DEven2FreeCoupling ⟨{3, 5}, _⟩ = _
    rw [example_3D_even_2_ones_derivedCoupling,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
      Real.log_div (Real.cosh_pos 1).ne' (Real.cosh_pos 3).ne']
  have hlam_eq : lam =
      2 * Real.exp ((3 / 4 : ℝ) * Real.log (Real.cosh 1 / Real.cosh 3)) * Real.cosh 3 :=
    example_3D_even_2_ones_lambdaMax L hL0 hL1 hL2
  have hlam_pos : 0 < lam := by
    rw [hlam_eq]; exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.cosh_pos 3)
  have hlog_lam_eq : Real.log lam =
      Real.log 2 + (3 / 4 : ℝ) * Real.log (Real.cosh 1) +
        (1 / 4 : ℝ) * Real.log (Real.cosh 3) := by
    rw [hlam_eq, Real.log_mul (mul_pos two_pos (Real.exp_pos _)).ne' (Real.cosh_pos 3).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (Real.cosh_pos 1).ne' (Real.cosh_pos 3).ne']; ring
  have hlog2 : (6931471805599 : ℝ) / 10000000000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471805600 : ℝ) / 10000000000000 := by
    have hb := @log_two_exp_sum_mem_Icc_of_ivl 0 0 1 1 1 1 6931471805599
      6931471805600 10000000000000 (by decide) (by decide) (by decide) (Or.inl Nat.one_pos)
      (by decide) (by decide)
    have h2 : ((1 : ℕ) : ℝ) / (1 : ℕ) * Real.exp ((0 : ℤ) / (1 : ℤ)) +
        ((1 : ℕ) : ℝ) / (1 : ℕ) * Real.exp ((0 : ℤ) / (1 : ℤ)) = (2 : ℝ) := by norm_num
    rw [h2] at hb; push_cast at hb; exact hb
  have hcosh1 : (4337808304830 : ℝ) / 10000000000000 ≤ Real.log (Real.cosh 1) ∧
      Real.log (Real.cosh 1) ≤ (4337808304831 : ℝ) / 10000000000000 := by
    have hb := @log_two_exp_sum_mem_Icc_of_ivl 1 (-1) 1 1 1 2 4337808304830
      4337808304831 10000000000000 (by decide) (by decide) (by decide) (Or.inl Nat.one_pos)
      (by decide) (by decide)
    have hc1 : ((1 : ℕ) : ℝ) / (2 : ℕ) * Real.exp ((1 : ℤ) / (1 : ℤ)) +
        ((1 : ℕ) : ℝ) / (2 : ℕ) * Real.exp ((-1 : ℤ) / (1 : ℤ)) = Real.cosh 1 := by
      rw [Real.cosh_eq]; push_cast; simp only [div_one]; ring
    rw [hc1] at hb; push_cast at hb; exact hb
  have hcosh3 : (23093285045777 : ℝ) / 10000000000000 ≤ Real.log (Real.cosh 3) ∧
      Real.log (Real.cosh 3) ≤ (23093285045778 : ℝ) / 10000000000000 := by
    have hb := @log_two_exp_sum_mem_Icc_of_ivl 3 (-3) 1 1 1 2 23093285045777
      23093285045778 10000000000000 (by decide) (by decide) (by decide) (Or.inl Nat.one_pos)
      (by decide) (by decide)
    have hc3 : ((1 : ℕ) : ℝ) / (2 : ℕ) * Real.exp ((3 : ℤ) / (1 : ℤ)) +
        ((1 : ℕ) : ℝ) / (2 : ℕ) * Real.exp ((-3 : ℤ) / (1 : ℤ)) = Real.cosh 3 := by
      rw [Real.cosh_eq]; push_cast; simp only [div_one]; ring
    rw [hc3] at hb; push_cast at hb; exact hb
  have hK_bnd : |K_sub ⟨{3, 5}, by decide⟩ - (-0.468886918524 : ℝ)| < 1e-11 := by
    rw [hK_eq, abs_lt]; constructor <;> linarith [hcosh1.1, hcosh1.2, hcosh3.1, hcosh3.2]
  have hlog_lam_bnd : |Real.log lam - (1.595814929567 : ℝ)| < 1e-10 := by
    rw [hlog_lam_eq, abs_lt]; constructor <;> linarith [hlog2.1, hlog2.2, hcosh1.1, hcosh1.2,
      hcosh3.1, hcosh3.2]
  have hlam_bnd : |lam - (4.932346950116 : ℝ)| < 1e-10 := by
    have hll_lo : (15958149295665 : ℝ) / 10000000000000 ≤ Real.log lam := by
      rw [hlog_lam_eq]; linarith [hlog2.1, hcosh1.1, hcosh3.1]
    have hll_hi : Real.log lam ≤ (15958149295668 : ℝ) / 10000000000000 := by
      rw [hlog_lam_eq]; linarith [hlog2.2, hcosh1.2, hcosh3.2]
    have hexp_lo := expIvlQ_sound 15958149295665 10000000000000 (by decide)
    have hexp_hi := expIvlQ_sound 15958149295668 10000000000000 (by decide)
    have hc_lo : ((15958149295665 : ℤ) : ℝ) / ((10000000000000 : ℤ) : ℝ) =
        (15958149295665 : ℝ) / 10000000000000 := by push_cast; rfl
    have hc_hi : ((15958149295668 : ℤ) : ℝ) / ((10000000000000 : ℤ) : ℝ) =
        (15958149295668 : ℝ) / 10000000000000 := by push_cast; rfl
    rw [hc_lo] at hexp_lo; rw [hc_hi] at hexp_hi
    have hlam_lo : ((expIvlQ 15958149295665 10000000000000).1 : ℝ) / expScaleD ≤ lam :=
      hexp_lo.1.trans ((Real.exp_le_exp.mpr hll_lo).trans_eq (Real.exp_log hlam_pos))
    have hlam_hi : lam ≤ ((expIvlQ 15958149295668 10000000000000).2 : ℝ) / expScaleD :=
      (Real.exp_log hlam_pos).symm.trans_le ((Real.exp_le_exp.mpr hll_hi).trans hexp_hi.2)
    have hdec_lo :
        (4932346950114 * 100000000 : ℕ) ≤ (expIvlQ 15958149295665 10000000000000).1 := by
      decide
    have hdec_hi :
        (expIvlQ 15958149295668 10000000000000).2 ≤ (4932346950117 * 100000000 : ℕ) := by
      decide
    have hE : (0 : ℝ) < expScaleD := expScaleD_pos
    have hnum_lo : (4.932346950114 : ℝ) ≤
        ((expIvlQ 15958149295665 10000000000000).1 : ℝ) / expScaleD := by
      rw [le_div_iff₀ hE, expScaleD_def]
      have hcast : ((4932346950114 * 100000000 : ℕ) : ℝ) ≤
          ((expIvlQ 15958149295665 10000000000000).1 : ℝ) := by exact_mod_cast hdec_lo
      push_cast at hcast ⊢; linarith
    have hnum_hi : ((expIvlQ 15958149295668 10000000000000).2 : ℝ) / expScaleD ≤
        (4.932346950117 : ℝ) := by
      rw [div_le_iff₀ hE, expScaleD_def]
      have hcast : ((expIvlQ 15958149295668 10000000000000).2 : ℝ) ≤
          ((4932346950117 * 100000000 : ℕ) : ℝ) := by exact_mod_cast hdec_hi
      push_cast at hcast ⊢; linarith
    rw [abs_lt]; constructor <;> linarith
  exact ⟨hK_bnd, hlam_bnd, hlog_lam_bnd⟩

end Example3DEven2

end Papers.arxiv_2103_08425

end
