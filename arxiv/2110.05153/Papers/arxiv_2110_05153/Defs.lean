module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Van Vu, Minh Hoang Trinh,
   "Decentralized sliding-mode control laws for the bearing-based formation tracking problem",
   arXiv:2110.05153 (v1), https://arxiv.org/abs/2110.05153. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Problem Formulation, Bearing Rigidity, and Lemma 1 (`arXiv:2110.05153v1`, Section 2)

Formalizes the mathematical setting, interaction digraph, graph Laplacian, bearing vectors,
orthogonal projection matrices `P_g = I_d - g gᵀ`, bearing Laplacian `ℬ`, infinitesimal bearing
rigidity (Assumption 1), sensing and bounded leader-velocity assumptions (Assumption 2), Problem 1,
and **Lemma 1** (`followerBearingLaplacian_posDef`: symmetry and positive definiteness of
`ℬ_ff ∈ ℝ^{df × df}` when `l ≥ 2`).
-/

@[expose] public section

open Filter Matrix Topology

namespace Papers.arxiv_2110_05153

/-! ### 1. Euclidean, 1-Norm, and ∞-Norm on `Fin d → ℝ` -/

section VectorNorms

variable {m : Type*} [Fintype m]

/-- Euclidean dot product on `m → ℝ`. -/
def vecDot (x y : m → ℝ) : ℝ :=
  ∑ i : m, x i * y i

/-- Euclidean 2-norm `‖x‖ = √(∑ i, x_i^2)` on `m → ℝ` (Section 1, Notations). -/
noncomputable def euclidNorm (x : m → ℝ) : ℝ :=
  Real.sqrt (vecDot x x)

/-- Manhattan 1-norm `‖x‖₁ = ∑ i, |x_i|` on `m → ℝ` (Section 1, Notations). -/
def l1Norm (x : m → ℝ) : ℝ :=
  ∑ i : m, |x i|

/-- Chebyshev ∞-norm `‖x‖_∞ = ‖x‖` on `m → ℝ` (Section 1, Notations). -/
def linftyNorm (x : m → ℝ) : ℝ :=
  ‖x‖

theorem vecDot_def (x y : m → ℝ) : vecDot x y = ∑ i : m, x i * y i := rfl

theorem euclidNorm_def (x : m → ℝ) : euclidNorm x = Real.sqrt (vecDot x x) := rfl

theorem l1Norm_def (x : m → ℝ) : l1Norm x = ∑ i : m, |x i| := rfl

theorem linftyNorm_def (x : m → ℝ) : linftyNorm x = ‖x‖ := rfl

@[simp]
theorem vecDot_zero_left (y : m → ℝ) : vecDot 0 y = 0 := by
  simp [vecDot]

@[simp]
theorem vecDot_zero_right (x : m → ℝ) : vecDot x 0 = 0 := by
  simp [vecDot]

theorem vecDot_comm (x y : m → ℝ) : vecDot x y = vecDot y x := by
  simp only [vecDot, mul_comm]

theorem vecDot_self_nonneg (x : m → ℝ) : 0 ≤ vecDot x x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

@[simp]
theorem euclidNorm_zero : euclidNorm (0 : m → ℝ) = 0 := by
  simp [euclidNorm]

theorem euclidNorm_nonneg (x : m → ℝ) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

theorem euclidNorm_sq (x : m → ℝ) : euclidNorm x ^ 2 = vecDot x x :=
  Real.sq_sqrt (vecDot_self_nonneg x)

theorem euclidNorm_eq_zero_iff {x : m → ℝ} : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (vecDot_self_nonneg x), vecDot]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)]
  simp [funext_iff]

theorem euclidNorm_pos_iff {x : m → ℝ} : 0 < euclidNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ fun hx ↦ h.2 (hx ▸ euclidNorm_zero).symm,
    fun h ↦ ⟨euclidNorm_nonneg x, fun h0 ↦ h (euclidNorm_eq_zero_iff.mp h0.symm)⟩⟩

theorem euclidNorm_smul (c : ℝ) (x : m → ℝ) : euclidNorm (c • x) = |c| * euclidNorm x := by
  have hdot : vecDot (c • x) (c • x) = c ^ 2 * vecDot x x := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [euclidNorm, hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm]

theorem euclidNorm_neg (x : m → ℝ) : euclidNorm (-x) = euclidNorm x := by
  simpa using euclidNorm_smul (-1 : ℝ) x

theorem vecDot_le_euclidNorm_mul (x y : m → ℝ) :
    vecDot x y ≤ euclidNorm x * euclidNorm y := by
  rw [euclidNorm, euclidNorm, ← Real.sqrt_mul (vecDot_self_nonneg x)]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [vecDot, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m) x y

theorem abs_vecDot_le_euclidNorm_mul (x y : m → ℝ) :
    |vecDot x y| ≤ euclidNorm x * euclidNorm y := by
  rw [abs_le]
  refine ⟨?_, vecDot_le_euclidNorm_mul x y⟩
  have h := vecDot_le_euclidNorm_mul (-x) y
  have hneg : vecDot (-x) y = -vecDot x y := by
    simp [vecDot, Finset.sum_neg_distrib]
  rw [hneg, euclidNorm_neg] at h
  linarith

theorem euclidNorm_add_le (x y : m → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  have hnonneg : 0 ≤ euclidNorm x + euclidNorm y :=
    add_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)
  refine (sq_le_sq₀ (euclidNorm_nonneg _) hnonneg).mp ?_
  rw [euclidNorm_sq, add_sq, euclidNorm_sq, euclidNorm_sq]
  have hexp : vecDot (x + y) (x + y) = vecDot x x + 2 * vecDot x y + vecDot y y := by
    simp only [vecDot, Pi.add_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  linarith [vecDot_le_euclidNorm_mul x y]

theorem euclidNorm_le_l1Norm (x : m → ℝ) : euclidNorm x ≤ l1Norm x := by
  rw [euclidNorm]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  rw [vecDot, l1Norm]
  have hsq : ∀ i ∈ (Finset.univ : Finset m), x i * x i = |x i| ^ 2 := fun i _ ↦ by
    rw [sq_abs, sq]
  rw [Finset.sum_congr rfl hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)

theorem linftyNorm_le_euclidNorm (x : m → ℝ) : linftyNorm x ≤ euclidNorm x := by
  rw [linftyNorm, pi_norm_le_iff_of_nonneg (euclidNorm_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, euclidNorm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, vecDot]
  simp_rw [← sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

theorem l1Norm_nonneg (x : m → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

theorem dotProduct_le_l1Norm_mul_linftyNorm (x y : m → ℝ) :
    x ⬝ᵥ y ≤ l1Norm x * linftyNorm y := by
  rw [dotProduct, l1Norm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : x i * y i ≤ |x i * y i| := le_abs_self _
  have h2 : |y i| ≤ linftyNorm y := norm_le_pi_norm y i
  rw [abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg (x i)))

/-- Kronecker-stacked vector `1_f ⊗ w ∈ ℝ^{f × d}` for `w ∈ ℝ^d`. -/
def kroneckerOneVec (f d : ℕ) (w : Fin d → ℝ) : Fin f × Fin d → ℝ :=
  fun p ↦ w p.2

@[simp]
theorem kroneckerOneVec_apply (f d : ℕ) (w : Fin d → ℝ) (i : Fin f) (k : Fin d) :
    kroneckerOneVec f d w (i, k) = w k := rfl

theorem linftyNorm_kroneckerOneVec_le (f d : ℕ) (w : Fin d → ℝ) :
    linftyNorm (kroneckerOneVec f d w) ≤ linftyNorm w := by
  change ‖kroneckerOneVec f d w‖ ≤ ‖w‖
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
  intro p
  exact norm_le_pi_norm w p.2

end VectorNorms

/-! ### 2. Bearing Vectors and Orthogonal Projection Matrices -/

section BearingAndProjection

variable {d : ℕ}

/-- Bearing vector `g_{ij} = (p_j - p_i) / ‖p_j - p_i‖ ∈ ℝ^d` from agent `i` to agent `j`
(Section 2, p. 2). -/
noncomputable def bearingVec (p_i p_j : Fin d → ℝ) : Fin d → ℝ :=
  (euclidNorm (p_j - p_i))⁻¹ • (p_j - p_i)

theorem bearingVec_def (p_i p_j : Fin d → ℝ) :
    bearingVec p_i p_j = (euclidNorm (p_j - p_i))⁻¹ • (p_j - p_i) := rfl

theorem bearingVec_eq_zero_of_eq {p_i p_j : Fin d → ℝ} (h : p_i = p_j) :
    bearingVec p_i p_j = 0 := by
  simp [bearingVec, h]

theorem euclidNorm_bearingVec {p_i p_j : Fin d → ℝ} (hne : p_i ≠ p_j) :
    euclidNorm (bearingVec p_i p_j) = 1 := by
  have hdiff : p_j - p_i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpos : 0 < euclidNorm (p_j - p_i) := euclidNorm_pos_iff.mpr hdiff
  rw [bearingVec, euclidNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem bearingVec_swap (p_i p_j : Fin d → ℝ) :
    bearingVec p_j p_i = -bearingVec p_i p_j := by
  have hsub : p_i - p_j = -(p_j - p_i) := (neg_sub p_j p_i).symm
  rw [bearingVec, bearingVec, hsub, euclidNorm_neg, smul_neg]

/-- Orthogonal projection matrix `P_g = I_d - g gᵀ ∈ ℝ^{d × d}` (Section 2, Eq. before Lemma 1). -/
def bearingProj (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - Matrix.vecMulVec g g

theorem bearingProj_def (g : Fin d → ℝ) :
    bearingProj g = 1 - Matrix.vecMulVec g g := rfl

@[simp]
theorem bearingProj_neg (g : Fin d → ℝ) : bearingProj (-g) = bearingProj g := by
  ext a b
  simp [bearingProj, Matrix.vecMulVec_apply]

theorem bearingProj_isSymm (g : Fin d → ℝ) : (bearingProj g).IsSymm := by
  ext a b
  simp [bearingProj, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]

theorem bearingProj_mulVec_apply (g x : Fin d → ℝ) :
    bearingProj g *ᵥ x = x - (vecDot g x) • g := by
  ext a
  dsimp [bearingProj, Matrix.mulVec, dotProduct, vecDot, Matrix.vecMulVec]
  simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, reduceIte, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by ring

theorem dotProduct_bearingProj_mulVec (g x : Fin d → ℝ) :
    x ⬝ᵥ (bearingProj g *ᵥ x) = vecDot x x - (vecDot g x) ^ 2 := by
  rw [bearingProj_mulVec_apply]
  have h1 : x ⬝ᵥ (x - (vecDot g x) • g) = vecDot x x - vecDot g x * vecDot g x := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecDot, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
  linarith [sq (vecDot g x)]

theorem dotProduct_bearingProj_mulVec_eq_sq {g : Fin d → ℝ} (hg : euclidNorm g = 1)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (bearingProj g *ᵥ x) = euclidNorm (bearingProj g *ᵥ x) ^ 2 := by
  have hgg : vecDot g g = 1 := by
    have h := euclidNorm_sq g
    rw [hg, one_pow] at h
    exact h.symm
  rw [euclidNorm_sq, dotProduct_bearingProj_mulVec]
  rw [bearingProj_mulVec_apply]
  let c : ℝ := vecDot g x
  have hexp : vecDot (x - c • g) (x - c • g) =
      vecDot x x - 2 * c * vecDot g x + c ^ 2 * vecDot g g := by
    simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
  change vecDot x x - c ^ 2 = vecDot (x - c • g) (x - c • g)
  rw [hexp, hgg]
  ring

theorem dotProduct_bearingProj_mulVec_nonneg {g : Fin d → ℝ} (hg : euclidNorm g = 1)
    (x : Fin d → ℝ) :
    0 ≤ x ⬝ᵥ (bearingProj g *ᵥ x) := by
  rw [dotProduct_bearingProj_mulVec_eq_sq hg x]
  exact sq_nonneg _

theorem bearingProj_mulVec_eq_zero_iff {g : Fin d → ℝ} (hg : euclidNorm g = 1)
    (x : Fin d → ℝ) :
    bearingProj g *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • g := by
  constructor
  · intro h0
    refine ⟨vecDot g x, ?_⟩
    have h1 := bearingProj_mulVec_apply g x
    rw [h0] at h1
    exact sub_eq_zero.mp h1.symm
  · rintro ⟨c, rfl⟩
    have hgg : vecDot g g = 1 := by
      have h := euclidNorm_sq g; rw [hg, one_pow] at h; exact h.symm
    have hdot : vecDot g (c • g) = c := by
      have : vecDot g (c • g) = c * vecDot g g := by
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      rw [this, hgg, mul_one]
    rw [bearingProj_mulVec_apply, hdot, sub_self]

theorem bearingProj_mulVec_bearingVec_sub {p_i p_j : Fin d → ℝ} :
    bearingProj (bearingVec p_i p_j) *ᵥ (p_i - p_j) = 0 := by
  by_cases h : p_i = p_j
  · simp [h]
  · rw [bearingProj_mulVec_eq_zero_iff (euclidNorm_bearingVec h)]
    have hdiff : p_j - p_i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hpos : 0 < euclidNorm (p_j - p_i) := euclidNorm_pos_iff.mpr hdiff
    refine ⟨-euclidNorm (p_j - p_i), ?_⟩
    rw [bearingVec, smul_smul, neg_mul, mul_inv_cancel₀ hpos.ne', neg_one_smul, neg_sub]

end BearingAndProjection

/-! ### 3. Leader-Follower Interaction Graph and Laplacian Matrix -/

section GraphAndLaplacian

/-- Leader-follower interaction digraph `𝒢 = (𝒱, ℰ)` with `l` leaders `Fin l` and `f` followers
`Fin f` (Section 2, lines 79–95):
- No self-loops;
- Communication between followers is bidirectional;
- Leaders have no outgoing sensing/communication neighbors (`𝒩_i = ∅` for `i ∈ ℒ`). -/
structure LeaderFollowerGraph (l f : ℕ) where
  /-- Directed sensing/communication edge `(i, j) ∈ ℰ` meaning agent `i` senses from `j`. -/
  adj : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Prop
  /-- Decidability of adjacency. -/
  [decAdj : DecidableRel adj]
  /-- No self-loops. -/
  loopless : ∀ i, ¬ adj i i
  /-- Leaders have no outgoing neighbors. -/
  leader_no_out : ∀ (i : Fin l) (j : Fin l ⊕ Fin f), ¬ adj (Sum.inl i) j
  /-- Follower-follower edges are bidirectional. -/
  follower_symm : ∀ (i j : Fin f), adj (Sum.inr i) (Sum.inr j) ↔ adj (Sum.inr j) (Sum.inr i)

namespace LeaderFollowerGraph

variable {l f : ℕ} (G : LeaderFollowerGraph l f)

/-- Typeclass instance exposing decidability of `G.adj`. -/
instance instDecidableRelAdj : DecidableRel G.adj := G.decAdj

/-- Neighbor set `𝒩_i = { j ∈ 𝒱 | (i, j) ∈ ℰ }` of agent `i`. -/
def neighbors (i : Fin l ⊕ Fin f) : Finset (Fin l ⊕ Fin f) :=
  Finset.univ.filter fun j ↦ G.adj i j

theorem neighbors_def (i : Fin l ⊕ Fin f) :
    G.neighbors i = Finset.univ.filter fun j ↦ G.adj i j := rfl

@[simp]
theorem mem_neighbors_iff {i j : Fin l ⊕ Fin f} : j ∈ G.neighbors i ↔ G.adj i j := by
  simp [neighbors]

@[simp]
theorem neighbors_inl (i : Fin l) : G.neighbors (Sum.inl i) = ∅ := by
  ext j
  simp [G.leader_no_out i j]

/-- Graph Laplacian `L = [l_{ij}] ∈ ℝ^{(l+f) × (l+f)}` (Section 2, Eq. (3)). -/
def laplacian : Matrix (Fin l ⊕ Fin f) (Fin l ⊕ Fin f) ℝ :=
  fun i j ↦
    if i = j then ((G.neighbors i).card : ℝ)
    else if G.adj i j then -1
    else 0

/-- Follower-follower Laplacian block `L_{ff} ∈ ℝ^{f × f}` (Section 2, Eq. (3)). -/
def followerLaplacian : Matrix (Fin f) (Fin f) ℝ :=
  G.laplacian.submatrix Sum.inr Sum.inr

theorem followerLaplacian_apply (i j : Fin f) :
    G.followerLaplacian i j =
      if i = j then ((G.neighbors (Sum.inr i)).card : ℝ)
      else if G.adj (Sum.inr i) (Sum.inr j) then -1
      else 0 := by
  simp [followerLaplacian, laplacian]

theorem followerLaplacian_isSymm : G.followerLaplacian.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, followerLaplacian_apply, eq_comm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, G.follower_symm i j]

/-- Quadratic form identity for `L_{ff}`:
`xᵀ L_{ff} x = (1/2) ∑_{i, j ∈ ℱ, j ∈ 𝒩_i} (x_i - x_j)^2 + ∑_{i ∈ ℱ} |𝒩_i ∩ ℒ| x_i^2`. -/
theorem dotProduct_followerLaplacian_mulVec (x : Fin f → ℝ) :
    x ⬝ᵥ (G.followerLaplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) +
      ∑ i : Fin f,
        ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) *
        x i ^ 2 := by
  have hcard : ∀ i : Fin f, ((G.neighbors (Sum.inr i)).card : ℝ) =
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) +
      ((Finset.univ.filter fun j : Fin f ↦ G.adj (Sum.inr i) (Sum.inr j)).card : ℝ) := by
    intro i
    have h1 : ((G.neighbors (Sum.inr i)).card : ℝ) =
        ∑ u : Fin l ⊕ Fin f, (if G.adj (Sum.inr i) u then (1 : ℝ) else 0) := by
      simp [neighbors, Finset.sum_boole]
    rw [h1, Fintype.sum_sum_type]
    simp [Finset.sum_boole]
  have hrow : ∀ i : Fin f, (G.followerLaplacian *ᵥ x) i =
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) * x i +
      ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then x i - x j else 0) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hdiag : ∀ j : Fin f, G.followerLaplacian i j * x j =
        (if i = j then ((G.neighbors (Sum.inr i)).card : ℝ) * x i else 0) +
        (if G.adj (Sum.inr i) (Sum.inr j) then -x j else 0) := by
      intro j
      rw [followerLaplacian_apply]
      by_cases hij : i = j
      · subst hij; simp [G.loopless (Sum.inr i)]
      · by_cases hadj : G.adj (Sum.inr i) (Sum.inr j) <;> simp [hij, hadj]
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
      hcard i, add_mul]
    rw [add_assoc]
    congr 1
    have hcnt :
        ((Finset.univ.filter fun j : Fin f ↦ G.adj (Sum.inr i) (Sum.inr j)).card : ℝ) * x i =
        ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then x i else 0) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hcnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.adj (Sum.inr i) (Sum.inr j) <;> simp [hadj, sub_eq_add_neg]
  simp_rw [dotProduct, hrow, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · have hswap : ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then x i * (x i - x j) else 0) =
        ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then x j * (x j - x i) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [G.follower_symm i j]
    have h2 : 2 * ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then x i * (x i - x j) else 0) =
        ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) := by
      calc 2 * ∑ i : Fin f, ∑ j : Fin f,
            (if G.adj (Sum.inr i) (Sum.inr j) then x i * (x i - x j) else 0)
          = (∑ i : Fin f, ∑ j : Fin f,
              (if G.adj (Sum.inr i) (Sum.inr j) then x i * (x i - x j) else 0)) +
            (∑ i : Fin f, ∑ j : Fin f,
              (if G.adj (Sum.inr i) (Sum.inr j) then x j * (x j - x i) else 0)) := by
            rw [two_mul, hswap]
        _ = ∑ i : Fin f, ∑ j : Fin f,
              (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hadj : G.adj (Sum.inr i) (Sum.inr j) <;> simp [hadj]; ring
    have hhalf : (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) =
        ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then 1 / 2 * (x i - x j) ^ 2 else 0) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    linarith
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Connectivity condition for `L_{ff} > 0` (Olfati-Saber, Fax, Murray 2007): every follower has
a directed sensing path to at least one leader. -/
def EveryFollowerReachesLeader : Prop :=
  ∀ i : Fin f, ∃ (k : Fin l), Relation.ReflTransGen G.adj (Sum.inr i) (Sum.inl k)

/-- `L_{ff}` is symmetric positive definite whenever every follower can reach at least one leader
(Section 2, Eq. (3), citing Olfati-Saber, Fax, Murray 2007). -/
theorem followerLaplacian_posDef (hconn : G.EveryFollowerReachesLeader) :
    G.followerLaplacian.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos G.followerLaplacian_isSymm fun x hx ↦ ?_
  have hquad := G.dotProduct_followerLaplacian_mulVec x
  have hs1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
      (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> positivity
  have hs2 : 0 ≤ ∑ i : Fin f,
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) * x i ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [star_trivial]
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have h1z : ∑ i : Fin f, ∑ j : Fin f,
      (if G.adj (Sum.inr i) (Sum.inr j) then (x i - x j) ^ 2 else 0) = 0 := by linarith
  have h2z : ∑ i : Fin f,
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) *
        x i ^ 2 = 0 := by linarith
  have hadj_eq : ∀ i j : Fin f, G.adj (Sum.inr i) (Sum.inr j) → x i = x j := by
    intro i j hadj
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h1z i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      split_ifs <;> positivity).mp hi j (Finset.mem_univ j)
    rw [ite_eq_left hadj] at hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  have hlead_zero : ∀ (i : Fin f) (k : Fin l), G.adj (Sum.inr i) (Sum.inl k) → x i = 0 := by
    intro i k hadj
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp h2z i (Finset.mem_univ i)
    have hpos :
        (0 : ℝ) < (Finset.univ.filter fun k' : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k')).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj⟩⟩
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left hpos.ne')
  ext i
  obtain ⟨k, hpath⟩ := hconn i
  suffices hgen : ∀ u, Relation.ReflTransGen G.adj u (Sum.inl k) →
      ∀ i' : Fin f, u = Sum.inr i' → x i' = 0 from hgen _ hpath i rfl
  intro u hpath'
  refine Relation.ReflTransGen.head_induction_on hpath' (fun i' h ↦ by cases h) ?_
  intro u' y huy _ ih i' hu
  subst hu
  cases y with
  | inl k₁ => exact hlead_zero i' k₁ huy
  | inr j' => exact (hadj_eq i' j' huy).trans (ih j' rfl)

end LeaderFollowerGraph

end GraphAndLaplacian

/-! ### 4. Bearing Laplacian, Infinitesimal Bearing Rigidity, and Lemma 1 -/

section BearingRigidity

variable {l f d : ℕ}

/-- Bearing Laplacian `ℬ = [ℬ_{ij}] ∈ ℝ^{((l+f)×d) × ((l+f)×d)}` (Section 2, Eq. before Lemma 1):
`ℬ_{ii} = ∑_{j ∈ 𝒩_i} P_{g_{ij}^*}`, `ℬ_{ij} = -P_{g_{ij}^*}` for `j ∈ 𝒩_i`, `0` otherwise. -/
def bearingLaplacian (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ) :
    Matrix ((Fin l ⊕ Fin f) × Fin d) ((Fin l ⊕ Fin f) × Fin d) ℝ :=
  fun p q ↦
    if p.1 = q.1 then ∑ j ∈ G.neighbors p.1, bearingProj (gStar p.1 j) p.2 q.2
    else if G.adj p.1 q.1 then -(bearingProj (gStar p.1 q.1) p.2 q.2)
    else 0

/-- Follower-follower block `ℬ_{ff} ∈ ℝ^{(f × d) × (f × d)}` of the bearing Laplacian
(Section 2, Lemma 1). -/
def followerBearingLaplacian (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ) :
    Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ :=
  (bearingLaplacian G gStar).submatrix (fun p ↦ (Sum.inr p.1, p.2)) (fun q ↦ (Sum.inr q.1, q.2))

theorem followerBearingLaplacian_apply (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (p q : Fin f × Fin d) :
    followerBearingLaplacian G gStar p q =
      if p.1 = q.1 then ∑ j ∈ G.neighbors (Sum.inr p.1), bearingProj (gStar (Sum.inr p.1) j) p.2 q.2
      else if G.adj (Sum.inr p.1) (Sum.inr q.1) then
        -(bearingProj (gStar (Sum.inr p.1) (Sum.inr q.1)) p.2 q.2)
      else 0 := by
  simp [followerBearingLaplacian, bearingLaplacian]

/-- Symmetry of `ℬ_{ff}` when desired bearings on bidirectional follower edges satisfy
`g_{ji}^* = -g_{ij}^*`. -/
theorem followerBearingLaplacian_isSymm (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (hanti : ∀ i j : Fin f, G.adj (Sum.inr i) (Sum.inr j) →
      gStar (Sum.inr j) (Sum.inr i) = -gStar (Sum.inr i) (Sum.inr j)) :
    (followerBearingLaplacian G gStar).IsSymm := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.transpose_apply, followerBearingLaplacian_apply]
  by_cases hpq : p1 = q1
  · subst hpq
    simp only [reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (congrFun (bearingProj_isSymm (gStar (Sum.inr p1) j)) p2) q2
  · have hqp : q1 ≠ p1 := Ne.symm hpq
    simp only [hpq, hqp, reduceIte]
    by_cases hadj : G.adj (Sum.inr p1) (Sum.inr q1)
    · have hadj' : G.adj (Sum.inr q1) (Sum.inr p1) := (G.follower_symm p1 q1).mp hadj
      simp only [hadj, hadj', reduceIte, hanti p1 q1 hadj, bearingProj_neg]
      have hsym :=
        congrFun (congrFun (bearingProj_isSymm (gStar (Sum.inr p1) (Sum.inr q1))) p2) q2
      simp only [Matrix.transpose_apply] at hsym
      rw [hsym]
    · have hadj' : ¬ G.adj (Sum.inr q1) (Sum.inr p1) :=
        fun h ↦ hadj ((G.follower_symm p1 q1).mpr h)
      simp [hadj, hadj']

/-- Quadratic form identity for `ℬ_{ff}`: for `x_F ∈ ℝ^{f × d}`,
`x_Fᵀ ℬ_{ff} x_F = (1/2) ∑_{i,j ∈ ℱ, j ∈ 𝒩_i} ‖P_{g_{ij}^*}(x_i - x_j)‖^2 +
∑_{i ∈ ℱ, k ∈ ℒ, k ∈ 𝒩_i} ‖P_{g_{ik}^*} x_i‖^2`. -/
theorem dotProduct_followerBearingLaplacian_mulVec (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (hunit : ∀ i j, G.adj i j → euclidNorm (gStar i j) = 1)
    (hanti : ∀ i j : Fin f, G.adj (Sum.inr i) (Sum.inr j) →
      gStar (Sum.inr j) (Sum.inr i) = -gStar (Sum.inr i) (Sum.inr j))
    (x : Fin f × Fin d → ℝ) :
    x ⬝ᵥ (followerBearingLaplacian G gStar *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
            (fun a ↦ x (i, a) - x (j, a))) ^ 2
        else 0) +
      ∑ i : Fin f, ∑ k : Fin l,
        (if G.adj (Sum.inr i) (Sum.inl k) then
          euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ (fun a ↦ x (i, a))) ^ 2
        else 0) := by
  let xi : Fin f → Fin d → ℝ := fun i a ↦ x (i, a)
  have hrow : ∀ (i : Fin f) (a : Fin d),
      (followerBearingLaplacian G gStar *ᵥ x) (i, a) =
      ∑ k : Fin l, (if G.adj (Sum.inr i) (Sum.inl k) then
        (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ xi i) a else 0) +
      ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then
        (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a else 0) := by
    intro i a
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsplit : ∀ j : Fin f,
        ∑ b : Fin d, followerBearingLaplacian G gStar (i, a) (j, b) * x (j, b) =
        (if i = j then
          ∑ u ∈ G.neighbors (Sum.inr i), (bearingProj (gStar (Sum.inr i) u) *ᵥ xi i) a else 0) +
        (if G.adj (Sum.inr i) (Sum.inr j) then
          -((bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ xi j) a) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp only [followerBearingLaplacian_apply, reduceIte, G.loopless (Sum.inr i), add_zero]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [Matrix.mulVec, dotProduct, xi]
      · by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
        · simp [followerBearingLaplacian_apply, hij, hadj, Matrix.mulVec, dotProduct, xi]
        · simp [followerBearingLaplacian_apply, hij, hadj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
    have hnb : ∑ u ∈ G.neighbors (Sum.inr i), (bearingProj (gStar (Sum.inr i) u) *ᵥ xi i) a =
        ∑ k : Fin l, (if G.adj (Sum.inr i) (Sum.inl k) then
          (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ xi i) a else 0) +
        ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then
          (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ xi i) a else 0) := by
      rw [LeaderFollowerGraph.neighbors, Finset.sum_filter, Fintype.sum_sum_type]
    rw [hnb, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
    · simp [hadj, ← sub_eq_add_neg, Matrix.mulVec_sub]
    · simp [hadj]
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · have hswap : ∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          x (i, a) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a else 0) =
        ∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          (-x (j, a)) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a
        else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
      · have hadj' : G.adj (Sum.inr j) (Sum.inr i) := (G.follower_symm i j).mp hadj
        simp only [hadj, hadj', reduceIte, hanti i j hadj, bearingProj_neg]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsub : xi j - xi i = -(xi i - xi j) := (neg_sub _ _).symm
        rw [hsub, Matrix.mulVec_neg, Pi.neg_apply]
        ring
      · have hadj' : ¬ G.adj (Sum.inr j) (Sum.inr i) :=
          fun h ↦ hadj ((G.follower_symm i j).mpr h)
        simp [hadj, hadj']
    have h2 : 2 * ∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          x (i, a) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a
        else 0) =
        ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
            (fun a ↦ x (i, a) - x (j, a))) ^ 2 else 0) := by
      calc 2 * ∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
            (if G.adj (Sum.inr i) (Sum.inr j) then
              x (i, a) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a else 0)
          = (∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
              (if G.adj (Sum.inr i) (Sum.inr j) then
                x (i, a) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a
              else 0)) +
            (∑ i : Fin f, ∑ j : Fin f, ∑ a : Fin d,
              (if G.adj (Sum.inr i) (Sum.inr j) then
                (-x (j, a)) * (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (xi i - xi j)) a
              else 0)) := by
            rw [two_mul, hswap]
        _ = ∑ i : Fin f, ∑ j : Fin f,
              (if G.adj (Sum.inr i) (Sum.inr j) then
                euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
                  (fun a ↦ x (i, a) - x (j, a))) ^ 2 else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
            · simp only [hadj, reduceIte]
              have hsq := dotProduct_bearingProj_mulVec_eq_sq (hunit _ _ hadj) (xi i - xi j)
              change _ = euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
                (xi i - xi j)) ^ 2
              rw [← hsq, dotProduct]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp only [xi, Pi.sub_apply]
              ring
            · simp [hadj]
    have hhalf : (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
            (fun a ↦ x (i, a) - x (j, a))) ^ 2
        else 0) =
        ∑ i : Fin f, ∑ j : Fin f,
        (if G.adj (Sum.inr i) (Sum.inr j) then
          1 / 2 * euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
            (fun a ↦ x (i, a) - x (j, a))) ^ 2
        else 0) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    linarith
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.adj (Sum.inr i) (Sum.inl k)
    · simp only [hadj, reduceIte]
      have hsq := dotProduct_bearingProj_mulVec_eq_sq (hunit _ _ hadj) (xi i)
      rw [← hsq, dotProduct]
    · simp [hadj]

/-- An **infinitesimal bearing motion** of `(G, p^*)` is a velocity/perturbation vector
`δp : (Fin l ⊕ Fin f) → Fin d → ℝ` satisfying `P_{g_{ij}^*} (δp_i - δp_j) = 0` for all
`(i, j) ∈ ℰ` (Zhao & Zelazo 2015, 2019). -/
def IsInfinitesimalBearingMotion (G : LeaderFollowerGraph l f)
    (pStar : (Fin l ⊕ Fin f) → Fin d → ℝ)
    (δp : (Fin l ⊕ Fin f) → Fin d → ℝ) : Prop :=
  ∀ i j, G.adj i j →
    bearingProj (bearingVec (pStar i) (pStar j)) *ᵥ (δp i - δp j) = 0

/-- A formation `(G, p^*)` in `ℝ^d` is **infinitesimally bearing rigid** if every infinitesimal
bearing motion is a trivial scaling-plus-translation `δp_i = c • p_i^* + t`
(Zhao & Zelazo 2015, Definition 3; 2019, Section 2). -/
def IsInfinitesimallyBearingRigid (G : LeaderFollowerGraph l f)
    (pStar : (Fin l ⊕ Fin f) → Fin d → ℝ) : Prop :=
  ∀ δp : (Fin l ⊕ Fin f) → Fin d → ℝ,
    IsInfinitesimalBearingMotion G pStar δp →
    ∃ (c : ℝ) (t : Fin d → ℝ), ∀ i, δp i = c • pStar i + t

/-- **Lemma 1** (`\label{Lemma 1}`): Suppose that Assumption 1 holds (`(G, p^*)` is infinitesimally
bearing rigid with `g_{ij}^* = (p_j^* - p_i^*) / ‖p_j^* - p_i^*‖`) and `l ≥ 2` (with distinct
leader desired positions). Then `ℬ_{ff} ∈ ℝ^{(f×d)×(f×d)}` is symmetric and positive definite. -/
theorem followerBearingLaplacian_posDef (G : LeaderFollowerGraph l f)
    (pStar : (Fin l ⊕ Fin f) → Fin d → ℝ)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (hl : 2 ≤ l)
    (hlead_distinct : ∀ k₁ k₂ : Fin l, k₁ ≠ k₂ → pStar (Sum.inl k₁) ≠ pStar (Sum.inl k₂))
    (hg_realize : ∀ i j, G.adj i j →
      pStar i ≠ pStar j ∧ gStar i j = bearingVec (pStar i) (pStar j))
    (hrigid : IsInfinitesimallyBearingRigid G pStar) :
    (followerBearingLaplacian G gStar).PosDef := by
  have hunit : ∀ i j, G.adj i j → euclidNorm (gStar i j) = 1 := fun i j hadj ↦ by
    rw [(hg_realize i j hadj).2]
    exact euclidNorm_bearingVec (hg_realize i j hadj).1
  have hanti : ∀ i j : Fin f, G.adj (Sum.inr i) (Sum.inr j) →
      gStar (Sum.inr j) (Sum.inr i) = -gStar (Sum.inr i) (Sum.inr j) := by
    intro i j hadj
    have hadj' := (G.follower_symm i j).mp hadj
    rw [(hg_realize _ _ hadj).2, (hg_realize _ _ hadj').2, bearingVec_swap]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (followerBearingLaplacian_isSymm G gStar hanti) fun x hx ↦ ?_
  have hquad := dotProduct_followerBearingLaplacian_mulVec G gStar hunit hanti x
  have hs1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin f, ∑ j : Fin f,
      (if G.adj (Sum.inr i) (Sum.inr j) then
        euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
          (fun a ↦ x (i, a) - x (j, a))) ^ 2
      else 0) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> positivity
  have hs2 : 0 ≤ ∑ i : Fin f, ∑ k : Fin l,
      (if G.adj (Sum.inr i) (Sum.inl k) then
        euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ (fun a ↦ x (i, a))) ^ 2
      else 0) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs <;> positivity
  rw [star_trivial]
  refine lt_of_le_of_ne (by linarith) fun heq ↦ hx ?_
  have h1z : ∑ i : Fin f, ∑ j : Fin f,
      (if G.adj (Sum.inr i) (Sum.inr j) then
        euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ
          (fun a ↦ x (i, a) - x (j, a))) ^ 2
      else 0) = 0 := by linarith
  have h2z : ∑ i : Fin f, ∑ k : Fin l,
      (if G.adj (Sum.inr i) (Sum.inl k) then
        euclidNorm (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ (fun a ↦ x (i, a))) ^ 2
      else 0) = 0 := by linarith
  let δp : (Fin l ⊕ Fin f) → Fin d → ℝ := fun u a ↦
    match u with
    | Sum.inl _ => 0
    | Sum.inr i => x (i, a)
  have hmotion : IsInfinitesimalBearingMotion G pStar δp := by
    intro u v hadj
    rw [← (hg_realize u v hadj).2]
    cases u with
    | inl k => exact absurd hadj (G.leader_no_out k v)
    | inr i =>
      cases v with
      | inl k =>
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h2z i (Finset.mem_univ i)
        have hk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hi k (Finset.mem_univ k)
        rw [ite_eq_left hadj] at hk
        have hzero := euclidNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hk)
        have hsub : δp (Sum.inr i) - δp (Sum.inl k) = fun a ↦ x (i, a) := by
          ext a; simp [δp]
        rw [hsub, hzero]
      | inr j =>
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp h1z i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hi j (Finset.mem_univ j)
        rw [ite_eq_left hadj] at hj
        have hzero := euclidNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hj)
        have hsub : δp (Sum.inr i) - δp (Sum.inr j) = fun a ↦ x (i, a) - x (j, a) := by
          ext a; simp [δp]
        rw [hsub, hzero]
  obtain ⟨c, t, hct⟩ := hrigid δp hmotion
  let k₀ : Fin l := ⟨0, by omega⟩
  let k₁ : Fin l := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁]
  have h0 := hct (Sum.inl k₀)
  have h1 := hct (Sum.inl k₁)
  simp only [δp] at h0 h1
  have hdiff : c • (pStar (Sum.inl k₀) - pStar (Sum.inl k₁)) = 0 := by
    rw [smul_sub]
    linear_combination h0.symm - h1.symm
  have hc : c = 0 := (smul_eq_zero.mp hdiff).resolve_right
    (sub_ne_zero.mpr (hlead_distinct k₀ k₁ hk01))
  have ht : t = 0 := by
    rw [hc, zero_smul, zero_add] at h0
    exact h0.symm
  ext ⟨i, a⟩
  have hi := congrFun (hct (Sum.inr i)) a
  simpa [δp, hc, ht] using hi

end BearingRigidity

/-! ### 5. Standing Assumptions 1 & 2 and Problem 1 -/

section ProblemFormulation

variable {l f d : ℕ}

/-- **Assumption 1** (`\label{Asumption 1}`): There exists a time-varying desired realization
`p^*` moving with the leaders (`p_i^*(t) = p_i(t)` for all `i ∈ ℒ`, so
`p^*(t) = p^*(0) + 1 ⊗ ∫ v_c`), realizing the desired bearings
`g_{ij}^* = (p_j^* - p_i^*) / ‖p_j^* - p_i^*‖`, such that `(G, p^*(t))` is infinitesimally
bearing rigid. -/
structure Assumption1 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (p : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (vc : ℝ → Fin d → ℝ) : Prop where
  /-- Dimension `d ≥ 2`. -/
  dim_ge_two : 2 ≤ d
  /-- At least two leaders `l ≥ 2`. -/
  leaders_ge_two : 2 ≤ l
  /-- Desired realization matches leaders' positions at all times. -/
  matches_leaders : ∀ (t : ℝ) (k : Fin l), pStar t (Sum.inl k) = p t (Sum.inl k)
  /-- Distinct leaders have distinct desired positions. -/
  leaders_distinct : ∀ (t : ℝ) (k₁ k₂ : Fin l), k₁ ≠ k₂ →
    pStar t (Sum.inl k₁) ≠ pStar t (Sum.inl k₂)
  /-- Every desired position has velocity `v_c(t)`. -/
  hasDeriv_pStar : ∀ (t : ℝ) (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ pStar s i) (vc t) t
  /-- Desired realization attains the desired bearings along every edge `(i, j) ∈ ℰ`. -/
  realizes_bearings : ∀ (t : ℝ) (i j : Fin l ⊕ Fin f), G.adj i j →
    pStar t i ≠ pStar t j ∧ gStar i j = bearingVec (pStar t i) (pStar t j)
  /-- Desired formation `(G, p^*(t))` is infinitesimally bearing rigid. -/
  infinitesimally_bearing_rigid : ∀ (t : ℝ), IsInfinitesimallyBearingRigid G (pStar t)

/-- **Assumption 2** (`\label{Asumption 2}`): Leaders move with common velocity `v_c(t)` having
continuous derivative `v̇_c(t)` and known bounds `‖v_c(t)‖ ≤ δ₁` and `‖v̇_c(t)‖ ≤ δ₂`
(`δ₁, δ₂ > 0`). -/
structure Assumption2 (p : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (vc dvc : ℝ → Fin d → ℝ) (δ₁ δ₂ : ℝ) : Prop where
  /-- Positive velocity bound `δ₁ > 0`. -/
  δ₁_pos : 0 < δ₁
  /-- Positive acceleration bound `δ₂ > 0`. -/
  δ₂_pos : 0 < δ₂
  /-- Leader kinematics `ṗ_i = v_c` for `i ∈ ℒ` (Eq. (1)). -/
  leader_motion : ∀ (t : ℝ) (k : Fin l), HasDerivAt (fun s ↦ p s (Sum.inl k)) (vc t) t
  /-- Derivative of common leader velocity `v̇_c`. -/
  hasDeriv_vc : ∀ t : ℝ, HasDerivAt vc (dvc t) t
  /-- Continuity of `v̇_c`. -/
  continuous_dvc : Continuous dvc
  /-- Uniform bound `‖v_c(t)‖ ≤ δ₁` for `t ≥ 0`. -/
  vc_bound : ∀ t ≥ (0 : ℝ), euclidNorm (vc t) ≤ δ₁
  /-- Uniform bound `‖v̇_c(t)‖ ≤ δ₂` for `t ≥ 0`. -/
  dvc_bound : ∀ t ≥ (0 : ℝ), euclidNorm (dvc t) ≤ δ₂

/-- **Problem 1** (`\label{Problem 1}`): Asymptotic bearing-based formation tracking goal
`g_{ij}(t) → g_{ij}^*`, `p_i(t) - p_i^*(t) → 0`, and `v_i(t) - v_c(t) → 0` as `t → ∞`. -/
def SolvesProblem1 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (vc : ℝ → Fin d → ℝ) : Prop :=
  (∀ i j, G.adj i j → Tendsto (fun t ↦ bearingVec (p t i) (p t j)) atTop (𝓝 (gStar i j))) ∧
  (∀ i, Tendsto (fun t ↦ p t i - pStar t i) atTop (𝓝 0)) ∧
  (∀ i, Tendsto (fun t ↦ v t i - vc t) atTop (𝓝 0))

end ProblemFormulation

end Papers.arxiv_2110_05153
