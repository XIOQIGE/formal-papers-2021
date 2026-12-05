module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual Adversary Bound to Quantum Query Algorithm (LMRŠS Compilation)

Unconditional, spectral-theorem-free proof (under standard Lean axioms) of the Lee–Mittmann–
Reichardt–Špalek–Szegedy (LMRŠS) / Belovs dual-adversary compilation theorem on
`Cslib.Quantum.runValue Cslib.Quantum.phaseStep`: any finite Boolean query problem admitting a
dual adversary solution of norm bound $W > 0$ is solved with success probability at least $2 / 3$
by a quantum phase-query algorithm making at most $2 (\lceil 20 (1 + 10 W) \rceil - 1) = O(W)$
queries.

This general engine powers our unconditional proof of Theorem 13 (`thm:belovs`, [Belovs15]) in
`Papers/arxiv_2109_02115/QuantumBIS.lean`.

## Main definitions

* `Papers.arxiv_2109_02115.DualAdversarySolution`: dual adversary vectors $(u_{x,j}, v_{x,j})$
  for a Boolean query problem $q : D \to \iota \to \mathrm{Bool}$ with norm bound $W$.
* `Papers.arxiv_2109_02115.dualAdversarySteps`, `dualAdversaryQueries`: walk-length and
  phase-query count $2 (T - 1) = O(W)$.
* `Papers.arxiv_2109_02115.dualAdversaryWorkspace`: finite workspace type used by the compiled
  `Cslib.Quantum.runValue Cslib.Quantum.phaseStep` circuit.

## Main results

* `Papers.arxiv_2109_02115.dualAdversary_to_quantumAlg`: compiles any `DualAdversarySolution`
  with cost $W > 0$ into a quantum phase-query algorithm on `Cslib.Quantum.runValue phaseStep`
  making $O(W)$ queries and recovering $x \in D$ with probability at least $2 / 3$.

## References

* A. Belovs, *Quantum algorithms for learning symmetric juntas via the adversary bound*,
  Computational Complexity 24(2):255–293, 2015.
* T. Lee, R. Mittal, B. W. Reichardt, R. Špalek, M. Szegedy, *Quantum query complexity of state
  conversion*, FOCS 2011.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Quantum
open scoped InnerProductSpace

/-- A dual adversary solution for learning $x \in D$ from Boolean oracle queries
$q(x, \cdot) : \iota \to \mathrm{Bool}$, with witness dimension $M$ and adversary bound $W > 0$. -/
structure DualAdversarySolution (D ι M : Type) [Fintype D] [Fintype ι] [Fintype M]
    [DecidableEq D] (q : D → ι → Bool) where
  /-- Left adversary witness vectors $u_{x, j} \in \mathbb{C}^M$. -/
  u : D → ι → EuclideanSpace ℂ M
  /-- Right adversary witness vectors $v_{x, j} \in \mathbb{C}^M$. -/
  v : D → ι → EuclideanSpace ℂ M
  /-- Dual adversary norm bound $W > 0$. -/
  W : ℝ
  /-- Positivity of $W$. -/
  hW_pos : 0 < W
  /-- Off-diagonal inner product constraint
  $\sum_{j : q(x,j) \ne q(y,j)} \langle u_{x,j}, v_{y,j} \rangle = 1 - \delta_{x,y}$. -/
  hinner : ∀ x y : D,
    (∑ j : ι, if q x j ≠ q y j then ⟪u x j, v y j⟫_ℂ else 0) = if x = y then 0 else 1
  /-- Left norm bound $\sum_j \|u_{x,j}\|^2 \le W$. -/
  hnormU : ∀ x : D, ∑ j : ι, ‖u x j‖ ^ 2 ≤ W
  /-- Right norm bound $\sum_j \|v_{x,j}\|^2 \le W$. -/
  hnormV : ∀ x : D, ∑ j : ι, ‖v x j‖ ^ 2 ≤ W

/-- Walk-register size $T(W) = \max(1, \lceil 20 (1 + 10 W) \rceil)$. -/
noncomputable def dualAdversarySteps (W : ℝ) : ℕ :=
  max 1 (Nat.ceil (20 * (1 + 10 * W)))

/-- Total number of quantum phase queries $2 (T(W) - 1) = O(W)$. -/
noncomputable def dualAdversaryQueries (W : ℝ) : ℕ :=
  2 * (dualAdversarySteps W - 1)

theorem dualAdversaryQueries_le {W : ℝ} (hW : 0 < W) :
    (dualAdversaryQueries W : ℝ) ≤ 40 + 400 * W := by
  have hpos : 0 < 20 * (1 + 10 * W) := by positivity
  have h1 : 1 ≤ Nat.ceil (20 * (1 + 10 * W)) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (20 * (1 + 10 * W))
    rw [h0, Nat.cast_zero] at hle
    linarith)
  have hmax : dualAdversarySteps W = Nat.ceil (20 * (1 + 10 * W)) := max_eq_right h1
  have hlt := Nat.ceil_lt_add_one hpos.le
  have hsub : ((dualAdversarySteps W - 1 : ℕ) : ℝ) = (dualAdversarySteps W : ℝ) - 1 := by
    rw [Nat.cast_sub (by rw [hmax]; exact h1), Nat.cast_one]
  unfold dualAdversaryQueries
  rw [Nat.cast_mul, Nat.cast_ofNat, hsub, hmax]
  linarith

/-- Workspace register type for the compiled phase-query circuit. -/
abbrev dualAdversaryWorkspace (D M : Type) (W : ℝ) : Type :=
  Fin (dualAdversarySteps W) × ((Unit ⊕ D) ⊕ (Bool × M))

section Compilation

variable {D ι M : Type} [Fintype D] [Fintype ι] [Fintype M]

/-- Basis index type of the inner reflection Hilbert space $\mathcal{H}$. -/
private abbrev AdvIdx (D ι M : Type) := (Unit ⊕ D) ⊕ (ι × Bool × M)

/-- Inner reflection Hilbert space
$\mathcal{H} = \mathbb{C}^{(\text{Unit} \oplus D) \oplus (\iota \times \text{Bool} \times M)}$. -/
private abbrev AdvSpace (D ι M : Type) := EuclideanSpace ℂ (AdvIdx D ι M)

private noncomputable def inKet : AdvSpace D ι M :=
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inl ()) => (1 : ℂ)
    | _ => 0

private noncomputable def sigmaKet (x : D) : AdvSpace D ι M :=
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inr y) =>
      let : Decidable (y = x) := Classical.propDecidable _
      if y = x then (1 : ℂ) else 0
    | _ => 0

private noncomputable def psiPlus (x : D) : AdvSpace D ι M :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (inKet + sigmaKet x)

private noncomputable def psiMinus (x : D) : AdvSpace D ι M :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (inKet - sigmaKet x)

private theorem norm_inKet : ‖(inKet : AdvSpace D ι M)‖ = 1 := by
  have hsq : ‖(inKet : AdvSpace D ι M)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (Sum.inl (Sum.inl ()))]
    · simp [inKet]
    · intro p _ hp
      rcases p with (⟨⟩ | y) | ⟨j, b, m⟩
      · exact False.elim (hp rfl)
      · simp [inKet]
      · simp [inKet]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  nlinarith [norm_nonneg (inKet : AdvSpace D ι M)]

private theorem inner_inKet_inKet : ⟪(inKet : AdvSpace D ι M), inKet⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_inKet]; norm_num

private theorem inner_inKet_sigmaKet (x : D) : ⟪(inKet : AdvSpace D ι M), sigmaKet x⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases p with (⟨⟩ | y) | ⟨j, b, m⟩ <;> simp [inKet, sigmaKet]

private theorem inner_sigmaKet_inKet (x : D) : ⟪(sigmaKet x : AdvSpace D ι M), inKet⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_inKet_sigmaKet, map_zero]

private theorem inner_sigmaKet_sigmaKet (x y : D) :
    ⟪(sigmaKet x : AdvSpace D ι M), sigmaKet y⟫_ℂ =
      let : Decidable (x = y) := Classical.propDecidable _
      if x = y then 1 else 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single (Sum.inl (Sum.inr x))]
    · simp [sigmaKet]
    · intro p _ hp
      rcases p with (⟨⟩ | z) | ⟨j, b, m⟩
      · simp [sigmaKet]
      · have hzx : z ≠ x := fun h => hp (by rw [h])
        simp [sigmaKet, hzx]
      · simp [sigmaKet]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with (⟨⟩ | z) | ⟨j, b, m⟩
    · simp [sigmaKet]
    · by_cases hzx : z = x
      · subst hzx; simp [sigmaKet, hxy]
      · simp [sigmaKet, hzx]
    · simp [sigmaKet]

private theorem inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inner_psiPlus_psiMinus (x y : D) :
    ⟪(psiPlus x : AdvSpace D ι M), psiMinus y⟫_ℂ =
      let : Decidable (x = y) := Classical.propDecidable _
      if x = y then 0 else (1 / 2 : ℂ) := by
  classical
  unfold psiPlus psiMinus
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
    inner_inKet_inKet, inner_inKet_sigmaKet, inner_sigmaKet_inKet, inner_sigmaKet_sigmaKet]
  simp only [map_inv₀, Complex.conj_ofReal, ← mul_assoc, inv_sqrt_two_sq]
  split_ifs <;> ring

private theorem norm_psiPlus (x : D) : ‖(psiPlus x : AdvSpace D ι M)‖ = 1 := by
  have hself : ⟪(psiPlus x : AdvSpace D ι M), psiPlus x⟫_ℂ = 1 := by
    unfold psiPlus
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_inKet_inKet, inner_inKet_sigmaKet, inner_sigmaKet_inKet, inner_sigmaKet_sigmaKet]
    simp only [map_inv₀, Complex.conj_ofReal, ← mul_assoc, inv_sqrt_two_sq, add_zero, zero_add,
      ↓reduceIte]
    norm_num
  rw [inner_self_eq_norm_sq_to_K] at hself
  have hsq : ‖(psiPlus x : AdvSpace D ι M)‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hself
    simpa [sq] using hre
  nlinarith [norm_nonneg (psiPlus x : AdvSpace D ι M)]

omit [Fintype D] [Fintype ι] [Fintype M] in
private theorem inKet_eq_psi_add (x : D) :
    (inKet : AdvSpace D ι M) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (psiPlus x + psiMinus x) := by
  unfold psiPlus psiMinus
  rw [← smul_add, smul_smul, inv_sqrt_two_sq]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

omit [Fintype D] [Fintype ι] [Fintype M] in
private theorem sigmaKet_eq_psi_sub (x : D) :
    (sigmaKet x : AdvSpace D ι M) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (psiPlus x - psiMinus x) := by
  unfold psiPlus psiMinus
  rw [← smul_sub, smul_smul, inv_sqrt_two_sq]
  ext p
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- Lifted left witness $\tilde u_x \in \mathcal{H}$ supported on `Sum.inr (j, q x j, m)`. -/
private noncomputable def uTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : AdvSpace D ι M :=
  WithLp.toLp 2 fun
    | Sum.inl _ => 0
    | Sum.inr (j, b, m) => if b = q x j then (sol.u x j).ofLp m else 0

/-- Lifted right witness $\tilde v_x \in \mathcal{H}$ supported on `Sum.inr (j, !q x j, m)`. -/
private noncomputable def vTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : AdvSpace D ι M :=
  WithLp.toLp 2 fun
    | Sum.inl _ => 0
    | Sum.inr (j, b, m) => if b = !(q x j) then (sol.v x j).ofLp m else 0

private theorem inner_uTilde_vTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x y : D) :
    ⟪uTilde sol x, vTilde sol y⟫_ℂ = if x = y then 0 else 1 := by
  rw [← sol.hinner x y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [Fintype.sum_sum_type]
  have hleft : ∑ a : Unit ⊕ D, (vTilde sol y).ofLp (Sum.inl a) *
      star ((uTilde sol x).ofLp (Sum.inl a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => by simp [uTilde, vTilde]
  rw [hleft, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [uTilde, vTilde]
  cases hqx : q x j <;> cases hqy : q y j <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private theorem norm_sq_uTilde_le [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : ‖uTilde sol x‖ ^ 2 ≤ sol.W := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hleft : ∑ a : Unit ⊕ D, ‖(uTilde sol x).ofLp (Sum.inl a)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ => by simp [uTilde]
  rw [hleft, zero_add, Fintype.sum_prod_type]
  have heq : ∀ j : ι, ∑ p : Bool × M, ‖(uTilde sol x).ofLp (Sum.inr (j, p))‖ ^ 2 =
      ‖sol.u x j‖ ^ 2 := by
    intro j
    rw [Fintype.sum_prod_type, Fintype.sum_bool, EuclideanSpace.norm_sq_eq]
    cases hqx : q x j <;> simp [uTilde, hqx]
  simp_rw [heq]
  exact sol.hnormU x

private theorem norm_sq_vTilde_le [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : ‖vTilde sol x‖ ^ 2 ≤ sol.W := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hleft : ∑ a : Unit ⊕ D, ‖(vTilde sol x).ofLp (Sum.inl a)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a _ => by simp [vTilde]
  rw [hleft, zero_add, Fintype.sum_prod_type]
  have heq : ∀ j : ι, ∑ p : Bool × M, ‖(vTilde sol x).ofLp (Sum.inr (j, p))‖ ^ 2 =
      ‖sol.v x j‖ ^ 2 := by
    intro j
    rw [Fintype.sum_prod_type, Fintype.sum_bool, EuclideanSpace.norm_sq_eq]
    cases hqx : q x j <;> simp [vTilde, hqx]
  simp_rw [heq]
  exact sol.hnormV x

private theorem inner_inl_inr_zero (ξ η : AdvSpace D ι M)
    (hξ : ∀ p, ξ.ofLp (Sum.inr p) = 0) (hη : ∀ a, η.ofLp (Sum.inl a) = 0) :
    ⟪ξ, η⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [Fintype.sum_sum_type]
  have h1 : ∑ a, η.ofLp (Sum.inl a) * star (ξ.ofLp (Sum.inl a)) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [hη a]
  have h2 : ∑ p, η.ofLp (Sum.inr p) * star (ξ.ofLp (Sum.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [hξ p]
  rw [h1, h2, add_zero]

private theorem inner_psiPlus_vTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x y : D) : ⟪psiPlus x, vTilde sol y⟫_ℂ = 0 :=
  inner_inl_inr_zero _ _ (fun _ => by simp [psiPlus, inKet, sigmaKet]) (fun _ => rfl)

private theorem inner_uTilde_psiMinus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x y : D) : ⟪uTilde sol x, psiMinus y⟫_ℂ = 0 := by
  rw [← inner_conj_symm,
    inner_inl_inr_zero _ _ (fun _ => by simp [psiMinus, inKet, sigmaKet]) (fun _ => rfl), map_zero]

private theorem inner_psiPlus_uTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x y : D) : ⟪psiPlus x, uTilde sol y⟫_ℂ = 0 :=
  inner_inl_inr_zero _ _ (fun _ => by simp [psiPlus, inKet, sigmaKet]) (fun _ => rfl)

/-- Scaling parameter $c = \frac{1}{20 \sqrt{W}}$ (corresponding to $\epsilon = 1 / 20$). -/
private noncomputable def advScale [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) : ℝ :=
  (20 * Real.sqrt sol.W)⁻¹

private theorem advScale_pos [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) :
    0 < advScale sol := by
  unfold advScale
  have := Real.sqrt_pos.mpr sol.hW_pos
  positivity

private noncomputable def wPlus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : AdvSpace D ι M :=
  psiPlus x - (((2 * advScale sol : ℝ)⁻¹ : ℝ) : ℂ) • uTilde sol x

private noncomputable def wMinus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : AdvSpace D ι M :=
  psiMinus x + ((advScale sol : ℝ) : ℂ) • vTilde sol x

private theorem inner_wPlus_wMinus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x y : D) : ⟪wPlus sol x, wMinus sol y⟫_ℂ = 0 := by
  unfold wPlus wMinus
  rw [inner_sub_left, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_psiPlus_psiMinus, inner_psiPlus_vTilde, inner_uTilde_psiMinus, inner_uTilde_vTilde]
  simp only [mul_zero, add_zero, zero_add, Complex.conj_ofReal]
  have hcne : (advScale sol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (advScale_pos sol).ne'
  have hprod : (((2 * advScale sol : ℝ)⁻¹ : ℝ) : ℂ) * ((advScale sol : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    push_cast
    field_simp [hcne]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte, mul_one]
    rw [hprod, sub_self]

private theorem norm_psiMinus_sub_wMinus_le [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    ‖psiMinus x - wMinus sol x‖ ≤ 1 / 20 := by
  have heq : psiMinus x - wMinus sol x = -(((advScale sol : ℝ) : ℂ) • vTilde sol x) := by
    unfold wMinus; abel
  rw [heq, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (advScale_pos sol).le]
  have hv : ‖vTilde sol x‖ ≤ Real.sqrt sol.W := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_sq_vTilde_le sol x)
  calc advScale sol * ‖vTilde sol x‖
      ≤ advScale sol * Real.sqrt sol.W := mul_le_mul_of_nonneg_left hv (advScale_pos sol).le
    _ = 1 / 20 := by
        unfold advScale
        have hsq := (Real.sqrt_pos.mpr sol.hW_pos).ne'
        field_simp [hsq]

private theorem norm_wPlus_le [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    ‖wPlus sol x‖ ≤ 1 + 10 * sol.W := by
  have htri : ‖wPlus sol x‖ ≤ ‖(psiPlus x : AdvSpace D ι M)‖ +
      ‖(((2 * advScale sol : ℝ)⁻¹ : ℝ) : ℂ) • uTilde sol x‖ :=
    norm_sub_le _ _
  have hu : ‖uTilde sol x‖ ≤ Real.sqrt sol.W := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_sq_uTilde_le sol x)
  have hscale_pos : 0 ≤ (2 * advScale sol)⁻¹ := by
    have := advScale_pos sol; positivity
  have hterm : ‖(((2 * advScale sol : ℝ)⁻¹ : ℝ) : ℂ) • uTilde sol x‖ ≤ 10 * sol.W := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hscale_pos]
    calc (2 * advScale sol)⁻¹ * ‖uTilde sol x‖
        ≤ (2 * advScale sol)⁻¹ * Real.sqrt sol.W := mul_le_mul_of_nonneg_left hu hscale_pos
      _ = 10 * sol.W := by
          unfold advScale
          rw [mul_inv, inv_inv]
          have hsq : Real.sqrt sol.W * Real.sqrt sol.W = sol.W :=
            Real.mul_self_sqrt sol.hW_pos.le
          nlinarith [hsq]
  rw [norm_psiPlus] at htri
  linarith

/-- Input-independent span $\Lambda = \mathrm{span}_{\mathbb{C}}\{w_x^+ : x \in D\}$. -/
private noncomputable def advLambda [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) :
    Submodule ℂ (AdvSpace D ι M) :=
  Submodule.span ℂ (Set.range (wPlus sol))

private theorem wPlus_mem_advLambda [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) : wPlus sol x ∈ advLambda sol :=
  Submodule.subset_span ⟨x, rfl⟩

private theorem wMinus_mem_advLambda_perp [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (y : D) : wMinus sol y ∈ (advLambda sol)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, rfl⟩
    exact inner_wPlus_wMinus sol x y
  · simp
  · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
  · intro r a _ ha; rw [inner_smul_left, ha, mul_zero]

/-- Reflection $R_\Lambda = \Lambda^\perp.\mathrm{reflection}$ (acts as $-I$ on $\Lambda$ and $+I$
on $\Lambda^\perp$). -/
private noncomputable def reflLambda [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) :
    AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M :=
  (advLambda sol)ᗮ.reflection

/-- Input-dependent reflection $R_{\mathcal{B}_x}$ on $\mathcal{H}$: fixes `Sum.inl _`, and
multiplies `Sum.inr (j, b, m)` by $-1$ if `b = q x j` and $+1$ otherwise. -/
private noncomputable def reflB (f : ι → Bool) : AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M where
  toFun ψ := WithLp.toLp 2 fun
    | Sum.inl s => ψ.ofLp (Sum.inl s)
    | Sum.inr (j, b, m) => (if b = f j then (-1 : ℂ) else 1) * ψ.ofLp (Sum.inr (j, b, m))
  invFun ψ := WithLp.toLp 2 fun
    | Sum.inl s => ψ.ofLp (Sum.inl s)
    | Sum.inr (j, b, m) => (if b = f j then (-1 : ℂ) else 1) * ψ.ofLp (Sum.inr (j, b, m))
  map_add' ψ₁ ψ₂ := by
    ext p; rcases p with s | ⟨j, b, m⟩ <;> simp [mul_add]
  map_smul' r ψ := by
    ext p; rcases p with s | ⟨j, b, m⟩
    · simp
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext p; rcases p with s | ⟨j, b, m⟩
    · rfl
    · simp only; split_ifs <;> ring
  right_inv ψ := by
    ext p; rcases p with s | ⟨j, b, m⟩
    · rfl
    · simp only; split_ifs <;> ring
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun
        | Sum.inl s => ψ.ofLp (Sum.inl s)
        | Sum.inr (j, b, m) =>
            (if b = f j then (-1 : ℂ) else 1) * ψ.ofLp (Sum.inr (j, b, m)) :
        AdvSpace D ι M)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with s | ⟨j, b, m⟩
      · rfl
      · change ‖(if b = f j then (-1 : ℂ) else 1) * ψ.ofLp (Sum.inr (j, b, m))‖ ^ 2 = _
        split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem reflB_apply_inl (f : ι → Bool) (ψ : AdvSpace D ι M) (s : Unit ⊕ D) :
    (reflB f ψ).ofLp (Sum.inl s) = ψ.ofLp (Sum.inl s) :=
  rfl

private theorem reflB_apply_inr (f : ι → Bool) (ψ : AdvSpace D ι M) (j : ι) (b : Bool) (m : M) :
    (reflB f ψ).ofLp (Sum.inr (j, b, m)) =
      (if b = f j then (-1 : ℂ) else 1) * ψ.ofLp (Sum.inr (j, b, m)) :=
  rfl

private theorem reflB_psiPlus (f : ι → Bool) (x : D) :
    reflB (M := M) f (psiPlus x) = psiPlus x := by
  ext p; rcases p with s | ⟨j, b, m⟩
  · exact reflB_apply_inl f (psiPlus x) s
  · rw [reflB_apply_inr]; simp [psiPlus, inKet, sigmaKet]

private theorem reflB_psiMinus (f : ι → Bool) (x : D) :
    reflB (M := M) f (psiMinus x) = psiMinus x := by
  ext p; rcases p with s | ⟨j, b, m⟩
  · exact reflB_apply_inl f (psiMinus x) s
  · rw [reflB_apply_inr]; simp [psiMinus, inKet, sigmaKet]

private theorem reflB_uTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    reflB (q x) (uTilde sol x) = -uTilde sol x := by
  ext p; rcases p with s | ⟨j, b, m⟩
  · rw [reflB_apply_inl]; simp [uTilde]
  · rw [reflB_apply_inr]
    simp only [uTilde, WithLp.ofLp_neg, Pi.neg_apply]
    split_ifs <;> ring

private theorem reflB_vTilde [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    reflB (q x) (vTilde sol x) = vTilde sol x := by
  ext p; rcases p with s | ⟨j, b, m⟩
  · exact reflB_apply_inl (q x) (vTilde sol x) s
  · rw [reflB_apply_inr]
    simp only [vTilde]
    cases b <;> cases q x j <;> simp

/-- Walk unitary $W_x = R_{\mathcal{B}_x} \circ R_\Lambda$. -/
private noncomputable def walkOp [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (f : ι → Bool) : AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M :=
  (reflLambda sol).trans (reflB f)

private theorem walkOp_wMinus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    walkOp sol (q x) (wMinus sol x) = wMinus sol x := by
  rw [walkOp, LinearIsometryEquiv.trans_apply, reflLambda,
    Submodule.reflection_mem_subspace_eq_self (wMinus_mem_advLambda_perp sol x)]
  unfold wMinus
  rw [map_add, map_smul, reflB_psiMinus, reflB_vTilde]

private theorem walkOp_symm_wMinus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    (walkOp sol (q x)).symm (wMinus sol x) = wMinus sol x := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (walkOp_wMinus sol x).symm

private theorem walkOp_wPlus [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (x : D) :
    wPlus sol x - walkOp sol (q x) (wPlus sol x) = (2 : ℂ) • psiPlus x := by
  rw [walkOp, LinearIsometryEquiv.trans_apply, reflLambda,
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg (wPlus_mem_advLambda sol x),
    map_neg]
  have hrb : reflB (q x) (wPlus sol x) = (2 : ℂ) • psiPlus x - wPlus sol x := by
    unfold wPlus
    rw [map_sub, map_smul, reflB_psiPlus, reflB_uTilde, smul_neg, sub_neg_eq_add]
    ext p
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrb]
  abel

/-! ### Phase-estimation reflection walk unitary on `Fin T × AdvIdx` -/

/-- Uniform superposition $|u_T\rangle = T^{-1/2} \sum_{t : \text{Fin } T} |t\rangle$. -/
private noncomputable def unifVec (T : ℕ) : EuclideanSpace ℂ (Fin T) :=
  WithLp.toLp 2 fun _ => (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹)

private theorem norm_unifVec {T : ℕ} (hT : 0 < T) : ‖unifVec T‖ = 1 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsq : ‖unifVec T‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [unifVec, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hTpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hTpos.ne'
  nlinarith [norm_nonneg (unifVec T)]

/-- Tensor product $|u_T\rangle \otimes \xi \in \mathbb{C}^{\text{Fin } T \times \text{AdvIdx}}$. -/
private noncomputable def tensorUnif (T : ℕ) (ξ : AdvSpace D ι M) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  WithLp.toLp 2 fun ⟨_, p⟩ => (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) * ξ.ofLp p

private theorem norm_tensorUnif {T : ℕ} (hT : 0 < T) (ξ : AdvSpace D ι M) :
    ‖tensorUnif T ξ‖ = ‖ξ‖ := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsq : ‖tensorUnif T ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [tensorUnif, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hTpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Apply a family of unitaries `F : Fin T → (AdvSpace ≃ₗᵢ AdvSpace)` fiberwise over `Fin T`. -/
private noncomputable def fiberWalk {T : ℕ}
    (F : Fin T → (AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M)) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  let curry := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.sigmaEquivProd (Fin T) (AdvIdx D ι M)).symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : Fin T => fun _ : AdvIdx D ι M => ℂ)
  curry.trans ((LinearIsometryEquiv.piLpCongrRight 2 F).trans curry.symm)

private theorem fiberWalk_apply {T : ℕ}
    (F : Fin T → (AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M))
    (φ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) (t : Fin T) (p : AdvIdx D ι M) :
    (fiberWalk F φ).ofLp (t, p) = (F t (WithLp.toLp 2 fun p' => φ.ofLp (t, p'))).ofLp p :=
  rfl

/-- Reflection $R_{u_T} \otimes I$ on $\mathbb{C}^{\text{Fin } T \times \text{AdvIdx}}$:
maps $\phi(t, p) \mapsto \phi(t, p) - \frac{2}{T} \sum_{s : \text{Fin } T} \phi(s, p)$. -/
private noncomputable def reflUnifTensor (T : ℕ) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  let e : (Fin T × AdvIdx D ι M) ≃ (AdvIdx D ι M × Fin T) := Equiv.prodComm _ _
  let reind := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let curry := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.sigmaEquivProd (AdvIdx D ι M) (Fin T)).symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : AdvIdx D ι M => fun _ : Fin T => ℂ)
  let R : EuclideanSpace ℂ (Fin T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T) :=
    (ℂ ∙ unifVec T)ᗮ.reflection
  reind.trans (curry.trans
    ((LinearIsometryEquiv.piLpCongrRight 2 (fun _ : AdvIdx D ι M => R)).trans
      (curry.symm.trans reind.symm)))

private theorem reflUnifTensor_apply {T : ℕ} (hT : 0 < T)
    (φ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) (t : Fin T) (p : AdvIdx D ι M) :
    (reflUnifTensor T φ).ofLp (t, p) =
      φ.ofLp (t, p) - (2 / (T : ℂ)) * ∑ s : Fin T, φ.ofLp (s, p) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let v : EuclideanSpace ℂ (Fin T) := WithLp.toLp 2 fun s => φ.ofLp (s, p)
  have hstep : (reflUnifTensor T φ).ofLp (t, p) = ((ℂ ∙ unifVec T)ᗮ.reflection v).ofLp t := rfl
  rw [hstep, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    norm_unifVec hT]
  have hconj : star (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) = (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) := by
    change starRingEnd ℂ (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) = _
    simp [Complex.conj_ofReal]
  have hsq : (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) =
      (T : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hTpos.le]
    push_cast; rfl
  have hinner : ⟪unifVec T, v⟫_ℂ =
      (∑ s : Fin T, φ.ofLp (s, p)) * (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    change φ.ofLp (s, p) * star (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) = _
    rw [hconj]
  rw [hinner]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.ofReal_one, one_pow, div_one, two_smul, unifVec, v]
  rw [mul_assoc, hsq]
  ring

/-- Controlled $W^t$ unitary on $\mathbb{C}^{\text{Fin } T \times \text{AdvIdx}}$. -/
private noncomputable def ctrlWalkPow (T : ℕ)
    (U : AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  fiberWalk fun t : Fin T => U ^ t.1

/-- Complete reflection-walk unitary
$V_x = \mathrm{ctrl}(W_x^{-1}) (R_{u_T} \otimes I) \mathrm{ctrl}(W_x)$. -/
private noncomputable def advWalkUnitary [DecidableEq D] {q : D → ι → Bool}
    (T : ℕ) (sol : DualAdversarySolution D ι M q) (f : ι → Bool) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  (ctrlWalkPow T (walkOp sol f)).trans
    ((reflUnifTensor T).trans (ctrlWalkPow T (walkOp sol f).symm))

private theorem ctrlWalkPow_tensorUnif (T : ℕ) (U : AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M)
    (ξ : AdvSpace D ι M) (t : Fin T) (p : AdvIdx D ι M) :
    (ctrlWalkPow T U (tensorUnif T ξ)).ofLp (t, p) =
      (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) * ((U ^ t.1) ξ).ofLp p := by
  rw [ctrlWalkPow, fiberWalk_apply]
  have hslice : (WithLp.toLp 2 fun p' => (tensorUnif T ξ).ofLp (t, p')) =
      (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) • ξ := by
    ext p'; rfl
  rw [hslice, map_smul]; rfl

private theorem lie_pow_succ_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (k : ℕ) (v : E) :
    (U ^ (k + 1)) v = U ((U ^ k) v) := by
  rw [pow_succ']
  rfl

private theorem lie_pow_succ_apply' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (k : ℕ) (v : E) :
    (U ^ (k + 1)) v = (U ^ k) (U v) := by
  rw [pow_succ]
  rfl

private theorem advWalkUnitary_wMinus [DecidableEq D] {q : D → ι → Bool}
    {T : ℕ} (hT : 0 < T) (sol : DualAdversarySolution D ι M q) (x : D) :
    advWalkUnitary T sol (q x) (tensorUnif T (wMinus sol x)) = -tensorUnif T (wMinus sol x) := by
  have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hfix : ∀ k : ℕ, ((walkOp sol (q x)) ^ k) (wMinus sol x) = wMinus sol x := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [lie_pow_succ_apply, ih, walkOp_wMinus]
  have hfix_inv : ∀ k : ℕ, (((walkOp sol (q x)).symm) ^ k) (wMinus sol x) = wMinus sol x :=
    fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [lie_pow_succ_apply, ih, walkOp_symm_wMinus]
  have h1 : ctrlWalkPow T (walkOp sol (q x)) (tensorUnif T (wMinus sol x)) =
      tensorUnif T (wMinus sol x) := by
    ext ⟨t, p⟩; rw [ctrlWalkPow_tensorUnif, hfix]; rfl
  have h2 : reflUnifTensor T (tensorUnif T (wMinus sol x)) = -tensorUnif T (wMinus sol x) := by
    ext ⟨t, p⟩
    rw [reflUnifTensor_apply hT]
    simp only [tensorUnif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      WithLp.ofLp_neg, Pi.neg_apply]
    field_simp [hTne]
    ring
  have h3 : ctrlWalkPow T (walkOp sol (q x)).symm (-tensorUnif T (wMinus sol x)) =
      -tensorUnif T (wMinus sol x) := by
    rw [map_neg]
    congr 1
    ext ⟨t, p⟩; rw [ctrlWalkPow_tensorUnif, hfix_inv]; rfl
  rw [advWalkUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    h1, h2, h3]

private theorem norm_advWalkUnitary_psiPlus_sub_le [DecidableEq D] {q : D → ι → Bool}
    {T : ℕ} (hT : 0 < T) (sol : DualAdversarySolution D ι M q)
    (hT_ge : 20 * (1 + 10 * sol.W) ≤ (T : ℝ)) (x : D) :
    ‖advWalkUnitary T sol (q x) (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x)‖ ≤
      1 / 10 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hinv_id : ctrlWalkPow T (walkOp sol (q x)).symm
      (ctrlWalkPow T (walkOp sol (q x)) (tensorUnif T (psiPlus x))) = tensorUnif T (psiPlus x) := by
    ext ⟨t, p⟩
    rw [ctrlWalkPow, fiberWalk_apply]
    have hslice : (WithLp.toLp 2 fun p' =>
          (ctrlWalkPow T (walkOp sol (q x)) (tensorUnif T (psiPlus x))).ofLp (t, p')) =
        (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) • ((walkOp sol (q x) ^ t.1) (psiPlus x)) := by
      ext p'; exact ctrlWalkPow_tensorUnif T (walkOp sol (q x)) (psiPlus x) t p'
    rw [hslice, map_smul]
    have hcancel : ∀ k : ℕ, ((walkOp sol (q x)).symm ^ k) ((walkOp sol (q x) ^ k) (psiPlus x)) =
        psiPlus x := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [lie_pow_succ_apply', lie_pow_succ_apply, LinearIsometryEquiv.symm_apply_apply, ih]
    rw [hcancel]; rfl
  set φ := ctrlWalkPow T (walkOp sol (q x)) (tensorUnif T (psiPlus x))
  have hnorm_eq :
      ‖advWalkUnitary T sol (q x) (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x)‖ =
      ‖reflUnifTensor T φ - φ‖ := by
    have hsub : advWalkUnitary T sol (q x) (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x) =
        ctrlWalkPow T (walkOp sol (q x)).symm (reflUnifTensor T φ - φ) := by
      rw [map_sub, hinv_id]
      rfl
    rw [hsub, (ctrlWalkPow T (walkOp sol (q x)).symm).norm_map]
  rw [hnorm_eq]
  set avg : AdvSpace D ι M :=
    ((T : ℂ)⁻¹) • (wPlus sol x - ((walkOp sol (q x)) ^ T) (wPlus sol x))
  have htele : (2 : ℂ) • (∑ t : Fin T, (walkOp sol (q x) ^ t.1) (psiPlus x)) =
      wPlus sol x - ((walkOp sol (q x)) ^ T) (wPlus sol x) := by
    rw [Finset.smul_sum]
    have hterm : ∀ t : Fin T, (2 : ℂ) • ((walkOp sol (q x) ^ t.1) (psiPlus x)) =
        (walkOp sol (q x) ^ t.1) (wPlus sol x) - (walkOp sol (q x) ^ (t.1 + 1)) (wPlus sol x) := by
      intro t
      rw [← map_smul, ← walkOp_wPlus sol x, map_sub, lie_pow_succ_apply']
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (walkOp sol (q x) ^ k) (wPlus sol x) - (walkOp sol (q x) ^ (k + 1)) (wPlus sol x))]
    have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k,
        ((walkOp sol (q x) ^ i) (wPlus sol x) - (walkOp sol (q x) ^ (i + 1)) (wPlus sol x)) =
        wPlus sol x - (walkOp sol (q x) ^ k) (wPlus sol x) := fun k => by
      induction k with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; abel
    exact htel T
  have hdiff_eq : reflUnifTensor T φ - φ = -tensorUnif T avg := by
    ext ⟨t, p⟩
    simp only [WithLp.ofLp_sub, Pi.sub_apply, reflUnifTensor_apply hT, WithLp.ofLp_neg,
      Pi.neg_apply, tensorUnif, avg, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      sub_sub_cancel_left]
    have hsum_p : (∑ s : Fin T, φ.ofLp (s, p)) =
        (((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) *
          (∑ s : Fin T, ((walkOp sol (q x) ^ s.1) (psiPlus x)).ofLp p) := by
      simp_rw [φ, ctrlWalkPow_tensorUnif, ← Finset.mul_sum]
    have htele_p : (2 : ℂ) * (∑ s : Fin T, ((walkOp sol (q x) ^ s.1) (psiPlus x)).ofLp p) =
        (wPlus sol x).ofLp p - (((walkOp sol (q x)) ^ T) (wPlus sol x)).ofLp p := by
      have := congrArg (fun ξ : AdvSpace D ι M => ξ.ofLp p) htele
      simpa [Finset.sum_apply, WithLp.ofLp_sub, Pi.sub_apply] using this
    rw [hsum_p]
    calc -(2 / (T : ℂ) * ((((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) *
            ∑ s : Fin T, ((walkOp sol (q x) ^ s.1) (psiPlus x)).ofLp p))
        = -((((Real.sqrt (T : ℝ) : ℝ) : ℂ)⁻¹) *
            ((T : ℂ)⁻¹ * (2 * ∑ s : Fin T, ((walkOp sol (q x) ^ s.1) (psiPlus x)).ofLp p))) := by
          ring
      _ = _ := by rw [htele_p]
  rw [hdiff_eq, norm_neg, norm_tensorUnif hT]
  have havg_le : ‖avg‖ ≤ 2 * ‖wPlus sol x‖ / (T : ℝ) := by
    unfold avg
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hsub : ‖wPlus sol x - ((walkOp sol (q x)) ^ T) (wPlus sol x)‖ ≤ 2 * ‖wPlus sol x‖ := by
      have htri := norm_sub_le (wPlus sol x) (((walkOp sol (q x)) ^ T) (wPlus sol x))
      have hpow_norm : ‖((walkOp sol (q x)) ^ T) (wPlus sol x)‖ = ‖wPlus sol x‖ :=
        ((walkOp sol (q x)) ^ T).norm_map _
      linarith
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have hw_le := norm_wPlus_le sol x
  calc ‖avg‖ ≤ 2 * ‖wPlus sol x‖ / (T : ℝ) := havg_le
    _ ≤ 2 * (1 + 10 * sol.W) / (T : ℝ) := by gcongr
    _ ≤ 1 / 10 := by rw [div_le_iff₀ hTpos]; linarith

private theorem norm_advWalkUnitary_inKet_sub_sigmaKet_lt [DecidableEq D] {q : D → ι → Bool}
    {T : ℕ} (hT : 0 < T) (sol : DualAdversarySolution D ι M q)
    (hT_ge : 20 * (1 + 10 * sol.W) ≤ (T : ℝ)) (x : D) :
    ‖advWalkUnitary T sol (q x) (tensorUnif T inKet) - tensorUnif T (sigmaKet x)‖ < 1 / 6 := by
  set V := advWalkUnitary T sol (q x)
  have hlin_add : tensorUnif T (inKet : AdvSpace D ι M) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (tensorUnif T (psiPlus x) + tensorUnif T (psiMinus x)) := by
    ext ⟨t, p⟩
    simp only [tensorUnif, inKet_eq_psi_add x, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hlin_sub : tensorUnif T (sigmaKet x : AdvSpace D ι M) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (tensorUnif T (psiPlus x) - tensorUnif T (psiMinus x)) := by
    ext ⟨t, p⟩
    simp only [tensorUnif, sigmaKet_eq_psi_sub x, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hdecomp : V (tensorUnif T inKet) - tensorUnif T (sigmaKet x) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        ((V (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x)) +
         (V (tensorUnif T (psiMinus x)) + tensorUnif T (psiMinus x))) := by
    rw [hlin_add, hlin_sub, map_smul, map_add, ← smul_sub]
    congr 1
    abel
  have hminus_le : ‖V (tensorUnif T (psiMinus x)) + tensorUnif T (psiMinus x)‖ ≤ 1 / 10 := by
    have hshift : V (tensorUnif T (psiMinus x)) + tensorUnif T (psiMinus x) =
        V (tensorUnif T (psiMinus x - wMinus sol x)) +
          tensorUnif T (psiMinus x - wMinus sol x) := by
      have ht_sub : tensorUnif T (psiMinus x - wMinus sol x) =
          tensorUnif T (psiMinus x) - tensorUnif T (wMinus sol x) := by
        ext ⟨t, p⟩
        simp only [tensorUnif, WithLp.ofLp_sub, Pi.sub_apply]
        ring
      rw [ht_sub, map_sub, advWalkUnitary_wMinus hT sol x]
      abel
    rw [hshift]
    calc ‖V (tensorUnif T (psiMinus x - wMinus sol x)) +
            tensorUnif T (psiMinus x - wMinus sol x)‖
        ≤ ‖V (tensorUnif T (psiMinus x - wMinus sol x))‖ +
            ‖tensorUnif T (psiMinus x - wMinus sol x)‖ := norm_add_le _ _
      _ = 2 * ‖psiMinus x - wMinus sol x‖ := by
          rw [V.norm_map, norm_tensorUnif hT]; ring
      _ ≤ 1 / 10 := by linarith [norm_psiMinus_sub_wMinus_le sol x]
  have hplus_le := norm_advWalkUnitary_psiPlus_sub_le hT sol hT_ge x
  rw [hdecomp, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have htri := norm_add_le (V (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x))
    (V (tensorUnif T (psiMinus x)) + tensorUnif T (psiMinus x))
  have hsqrt2 : (12 / 10 : ℝ) < Real.sqrt 2 := by
    have hsq : (12 / 10 : ℝ) ^ 2 < 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  calc (Real.sqrt 2)⁻¹ * ‖(V (tensorUnif T (psiPlus x)) - tensorUnif T (psiPlus x)) +
          (V (tensorUnif T (psiMinus x)) + tensorUnif T (psiMinus x))‖
      ≤ (Real.sqrt 2)⁻¹ * (1 / 10 + 1 / 10) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < 1 / 6 := by
        rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        linarith

/-! ### Realizing `advWalkUnitary` in `2 * (T - 1)` `Cslib.Quantum.runValue phaseStep` queries -/

section Circuit

variable [Nonempty ι]

/-- Canonical embedding of `Fin T × AdvIdx D ι M` into the `ValueState` basis
`ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))`. -/
private noncomputable def embedWalk (T : ℕ) :
    (Fin T × AdvIdx D ι M) ↪ (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) where
  toFun
    | (t, Sum.inl s) => (Classical.arbitrary ι, false, (t, Sum.inl s))
    | (t, Sum.inr (j, b, m)) => (j, true, (t, Sum.inr (b, m)))
  inj' := by
    rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h
    rcases z₁ with s₁ | ⟨j₁, b₁, m₁⟩ <;> rcases z₂ with s₂ | ⟨j₂, b₂, m₂⟩ <;> simp_all

/-- Isometric zero-extension along `embedWalk T`. -/
private noncomputable def extWalk (T : ℕ) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) →ₗᵢ[ℂ]
      ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (embedWalk T)

private theorem liftWalk_slice (T : ℕ)
    (U : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin T × AdvIdx D ι M))
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) :
    (WithLp.toLp 2 fun q =>
        let : Decidable (embedWalk T q ∈ Set.range (embedWalk T)) := Classical.propDecidable _
        if hq : embedWalk T q ∈ Set.range (embedWalk T) then
          (U (WithLp.toLp 2 fun q' => ψ.ofLp (embedWalk T q'))).ofLp hq.choose
        else ψ.ofLp (embedWalk T q)) =
      U (WithLp.toLp 2 fun q' => ψ.ofLp (embedWalk T q')) := by
  classical
  ext q
  have hmem : embedWalk T q ∈ Set.range (embedWalk T) := ⟨q, rfl⟩
  simp only [hmem, ↓reduceDIte]
  rw [(embedWalk T).injective hmem.choose_spec]

/-- Lift any unitary on `Fin T × AdvIdx` to `ValueState` via `embedWalk T` (acting as identity on
the orthogonal complement of the embedded coordinates). -/
private noncomputable def liftWalk (T : ℕ)
    (U : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) :
    ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) ≃ₗᵢ[ℂ]
      ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) where
  toFun ψ := WithLp.toLp 2 fun p =>
    let : Decidable (p ∈ Set.range (embedWalk T)) := Classical.propDecidable _
    if h : p ∈ Set.range (embedWalk T) then
      (U (WithLp.toLp 2 fun q => ψ.ofLp (embedWalk T q))).ofLp h.choose
    else ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p =>
    let : Decidable (p ∈ Set.range (embedWalk T)) := Classical.propDecidable _
    if h : p ∈ Set.range (embedWalk T) then
      (U.symm (WithLp.toLp 2 fun q => ψ.ofLp (embedWalk T q))).ofLp h.choose
    else ψ.ofLp p
  map_add' ψ₁ ψ₂ := by
    classical
    ext p
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs with h
    · exact congrArg (fun ξ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) => ξ.ofLp h.choose)
        (map_add U (WithLp.toLp 2 fun q => ψ₁.ofLp (embedWalk T q))
          (WithLp.toLp 2 fun q => ψ₂.ofLp (embedWalk T q)))
    · rfl
  map_smul' r ψ := by
    classical
    ext p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · exact congrArg (fun ξ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) => ξ.ofLp h.choose)
        (map_smul U r (WithLp.toLp 2 fun q => ψ.ofLp (embedWalk T q)))
    · rfl
  left_inv ψ := by
    classical
    ext p
    dsimp only
    split_ifs with h
    · rw [liftWalk_slice T U ψ, U.symm_apply_apply]; exact congrArg ψ.ofLp h.choose_spec
    · rfl
  right_inv ψ := by
    classical
    ext p
    dsimp only
    split_ifs with h
    · rw [liftWalk_slice T U.symm ψ, U.apply_symm_apply]; exact congrArg ψ.ofLp h.choose_spec
    · rfl
  norm_map' ψ := by
    classical
    let P := ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))
    let S : Finset P := Finset.univ.image (embedWalk T)
    have hmemS : ∀ p : P, p ∈ S ↔ p ∈ Set.range (embedWalk T) := by
      intro p; simp [S]
    have hsq : ‖(WithLp.toLp 2 fun p =>
        let : Decidable (p ∈ Set.range (embedWalk T)) := Classical.propDecidable _
        if h : p ∈ Set.range (embedWalk T) then
          (U (WithLp.toLp 2 fun q => ψ.ofLp (embedWalk T q))).ofLp h.choose
        else ψ.ofLp p : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ hab => (embedWalk T).injective hab),
          Finset.sum_image (fun a _ b _ hab => (embedWalk T).injective hab)]
        calc ∑ q : Fin T × AdvIdx D ι M, _
            = ‖U (WithLp.toLp 2 fun q' => ψ.ofLp (embedWalk T q'))‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hmem : embedWalk T q ∈ Set.range (embedWalk T) := ⟨q, rfl⟩
              simp only [hmem, ↓reduceDIte, (embedWalk T).injective hmem.choose_spec]
          _ = ∑ q : Fin T × AdvIdx D ι M, ‖ψ.ofLp (embedWalk T q)‖ ^ 2 := by
              rw [U.norm_map, EuclideanSpace.norm_sq_eq]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hnot : p ∉ Set.range (embedWalk T) := by
          rw [← hmemS]; exact (Finset.mem_compl.mp hp)
        simp [hnot]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem liftWalk_apply (T : ℕ)
    (U : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin T × AdvIdx D ι M))
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))))
    (p : ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) :
    (liftWalk T U ψ).ofLp p =
      let : Decidable (p ∈ Set.range (embedWalk T)) := Classical.propDecidable _
      if h : p ∈ Set.range (embedWalk T) then
        (U (WithLp.toLp 2 fun q => ψ.ofLp (embedWalk T q))).ofLp h.choose
      else ψ.ofLp p :=
  rfl

private theorem liftWalk_extWalk (T : ℕ)
    (U : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin T × AdvIdx D ι M))
    (φ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) :
    liftWalk T U (extWalk T φ) = extWalk T (U φ) := by
  classical
  ext p
  rw [liftWalk_apply]
  by_cases h : p ∈ Set.range (embedWalk T)
  · simp only [h, ↓reduceDIte]
    have hslice : (WithLp.toLp 2 fun q => (extWalk T φ).ofLp (embedWalk T q)) = φ := by
      ext q
      exact (embedWalk T).injective.extend_apply φ.ofLp 0 q
    rw [hslice]
    conv_rhs => rw [← h.choose_spec]
    exact ((embedWalk T).injective.extend_apply (U φ).ofLp 0 h.choose).symm
  · simp only [h, ↓reduceDIte]
    rw [extWalk, LinearIsometry.piLpExtendByZero_apply_eq_zero h,
      LinearIsometry.piLpExtendByZero_apply_eq_zero h]

/-- Involution on basis indices flipping the oracle control qubit on `Sum.inr _` when `t.1 ≤ k`. -/
private def toggleCtrlIdx (T k : ℕ) :
    (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) →
      (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))))
  | (j, ctrl, (t, Sum.inl s)) => (j, ctrl, (t, Sum.inl s))
  | (j, ctrl, (t, Sum.inr bm)) => (j, if t.1 ≤ k then !ctrl else ctrl, (t, Sum.inr bm))

omit [Fintype D] [Fintype ι] [Fintype M] [Nonempty ι] in
private theorem toggleCtrlIdx_involutive (T k : ℕ) (p) :
    toggleCtrlIdx (D := D) (ι := ι) (M := M) T k (toggleCtrlIdx T k p) = p := by
  rcases p with ⟨j, ctrl, ⟨t, s | bm⟩⟩
  · rfl
  · simp only [toggleCtrlIdx]; split_ifs <;> cases ctrl <;> rfl

/-- Involution flipping the oracle control qubit on `Sum.inr _` when `t.1 ≤ k`, disabling the
phase oracle on slices `t ≤ k`. -/
private noncomputable def toggleCtrl (T k : ℕ) :
    ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) ≃ₗᵢ[ℂ]
      ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (toggleCtrlIdx T k p)
  invFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (toggleCtrlIdx T k p)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  left_inv ψ := by ext p; exact congrArg ψ.ofLp (toggleCtrlIdx_involutive T k p)
  right_inv ψ := by ext p; exact congrArg ψ.ofLp (toggleCtrlIdx_involutive T k p)
  norm_map' ψ := by
    let e : (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) ≃
        (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) :=
      ⟨toggleCtrlIdx T k, toggleCtrlIdx T k, toggleCtrlIdx_involutive T k,
        toggleCtrlIdx_involutive T k⟩
    have hsq : ‖(WithLp.toLp 2 fun p => ψ.ofLp (e p) :
        ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Nonempty ι] in
private theorem toggleCtrl_apply_inl (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j ctrl t s) :
    (toggleCtrl T k ψ).ofLp (j, ctrl, (t, Sum.inl s)) = ψ.ofLp (j, ctrl, (t, Sum.inl s)) := rfl

omit [Nonempty ι] in
private theorem toggleCtrl_apply_inr (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j ctrl t bm) :
    (toggleCtrl T k ψ).ofLp (j, ctrl, (t, Sum.inr bm)) =
      ψ.ofLp (j, if t.1 ≤ k then !ctrl else ctrl, (t, Sum.inr bm)) := rfl

/-- Diagonal sign factor for `ctrlZFalse`. -/
private def ctrlZFalseSign (T k : ℕ) :
    (ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) → ℂ
  | (_, true, (t, Sum.inr (false, _))) => if k < t.1 then (-1 : ℂ) else 1
  | _ => 1

omit [Fintype D] [Fintype ι] [Fintype M] [Nonempty ι] in
private theorem ctrlZFalseSign_sq (T k : ℕ) (p) :
    ctrlZFalseSign (D := D) (ι := ι) (M := M) T k p * ctrlZFalseSign T k p = 1 := by
  rcases p with ⟨j, ctrl, ⟨t, s | ⟨b, m⟩⟩⟩
  · simp [ctrlZFalseSign]
  · cases ctrl <;> cases b <;> simp [ctrlZFalseSign]; split_ifs <;> ring

omit [Fintype D] [Fintype ι] [Fintype M] [Nonempty ι] in
private theorem norm_ctrlZFalseSign (T k : ℕ) (p) :
    ‖ctrlZFalseSign (D := D) (ι := ι) (M := M) T k p‖ = 1 := by
  rcases p with ⟨j, ctrl, ⟨t, s | ⟨b, m⟩⟩⟩
  · simp [ctrlZFalseSign]
  · cases ctrl <;> cases b <;> simp [ctrlZFalseSign]; split_ifs <;> simp

/-- Input-independent diagonal phase flip multiplying `(j, true, (t, Sum.inr (false, m)))` by `-1`
when `k < t.1`. -/
private noncomputable def ctrlZFalse (T k : ℕ) :
    ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) ≃ₗᵢ[ℂ]
      ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) where
  toFun ψ := WithLp.toLp 2 fun p => ctrlZFalseSign T k p * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p => ctrlZFalseSign T k p * ψ.ofLp p
  map_add' ψ₁ ψ₂ := by ext p; simp [mul_add]
  map_smul' r ψ := by
    ext p; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext p; change ctrlZFalseSign T k p * (ctrlZFalseSign T k p * ψ.ofLp p) = ψ.ofLp p
    rw [← mul_assoc, ctrlZFalseSign_sq, one_mul]
  right_inv ψ := by
    ext p; change ctrlZFalseSign T k p * (ctrlZFalseSign T k p * ψ.ofLp p) = ψ.ofLp p
    rw [← mul_assoc, ctrlZFalseSign_sq, one_mul]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun p => ctrlZFalseSign T k p * ψ.ofLp p :
        ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_ctrlZFalseSign, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [Nonempty ι] in
private theorem ctrlZFalse_apply_inl (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j ctrl t s) :
    (ctrlZFalse T k ψ).ofLp (j, ctrl, (t, Sum.inl s)) = ψ.ofLp (j, ctrl, (t, Sum.inl s)) := by
  change ctrlZFalseSign T k (j, ctrl, (t, Sum.inl s)) * _ = _
  cases ctrl <;> simp [ctrlZFalseSign]

omit [Nonempty ι] in
private theorem ctrlZFalse_apply_false (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j t bm) :
    (ctrlZFalse T k ψ).ofLp (j, false, (t, Sum.inr bm)) = ψ.ofLp (j, false, (t, Sum.inr bm)) := by
  change ctrlZFalseSign T k (j, false, (t, Sum.inr bm)) * _ = _
  simp [ctrlZFalseSign]

omit [Nonempty ι] in
private theorem ctrlZFalse_apply_true_false (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j t m) :
    (ctrlZFalse T k ψ).ofLp (j, true, (t, Sum.inr (false, m))) =
      (if k < t.1 then (-1 : ℂ) else 1) * ψ.ofLp (j, true, (t, Sum.inr (false, m))) := rfl

omit [Nonempty ι] in
private theorem ctrlZFalse_apply_true_true (T k : ℕ)
    (ψ : ValueState ι Bool (Fin T × ((Unit ⊕ D) ⊕ (Bool × M)))) (j t m) :
    (ctrlZFalse T k ψ).ofLp (j, true, (t, Sum.inr (true, m))) =
      ψ.ofLp (j, true, (t, Sum.inr (true, m))) := by
  change ctrlZFalseSign T k (j, true, (t, Sum.inr (true, m))) * _ = _
  simp [ctrlZFalseSign]

/-- Fiberwise controlled reflection `reflB f` on slices `k < t.1`. -/
private noncomputable def ctrlReflB (T k : ℕ) (f : ι → Bool) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  fiberWalk fun t : Fin T => if k < t.1 then reflB f else LinearIsometryEquiv.refl ℂ _

/-- Fiberwise controlled reflection `reflLambda sol` on slices `k < t.1`. -/
private noncomputable def ctrlReflLambda [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (T k : ℕ) :
    EuclideanSpace ℂ (Fin T × AdvIdx D ι M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
  fiberWalk fun t : Fin T => if k < t.1 then reflLambda sol else LinearIsometryEquiv.refl ℂ _

/-- One call to `valueOracle phaseStep f` conjugated by `toggleCtrl T k` and followed by
`ctrlZFalse T k` realizes `ctrlReflB T k f` on `extWalk T φ`! -/
private theorem oracle_simulates_ctrlReflB (T k : ℕ) (f : ι → Bool)
    (φ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) :
    ctrlZFalse T k (toggleCtrl T k (valueOracle Cslib.Quantum.phaseStep f
      (toggleCtrl T k (extWalk T φ)))) =
      extWalk T (ctrlReflB T k f φ) := by
  classical
  ext ⟨j, ctrl, ⟨t, pay⟩⟩
  cases pay with
  | inl s =>
    rw [ctrlZFalse_apply_inl, toggleCtrl_apply_inl, valueOracle_apply, phaseStep_apply,
      toggleCtrl_apply_inl]
    by_cases hmem : (j, ctrl, (t, Sum.inl s)) ∈ Set.range (embedWalk (M := M) T)
    · obtain ⟨⟨t', z'⟩, hz'⟩ := hmem
      rcases z' with s' | ⟨j', b', m'⟩
      · change (Classical.arbitrary ι, false, (t', Sum.inl s')) = (j, ctrl, (t, Sum.inl s)) at hz'
        simp only [Prod.mk.injEq, Sum.inl.injEq] at hz'
        rcases hz' with ⟨rfl, rfl, rfl, rfl⟩
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
        have he1 := (embedWalk (M := M) T).injective.extend_apply φ.ofLp 0 (t', Sum.inl s')
        have he2 := (embedWalk (M := M) T).injective.extend_apply (ctrlReflB T k f φ).ofLp 0
          (t', Sum.inl s')
        change Function.extend (embedWalk T) φ.ofLp 0 (embedWalk T (t', Sum.inl s')) =
          Function.extend (embedWalk T) (ctrlReflB T k f φ).ofLp 0 (embedWalk T (t', Sum.inl s'))
        rw [he1, he2, ctrlReflB, fiberWalk_apply]
        split_ifs <;> rfl
      · change (j', true, (t', Sum.inr (b', m'))) = (j, ctrl, (t, Sum.inl s)) at hz'
        simp at hz'
    · rw [extWalk, LinearIsometry.piLpExtendByZero_apply_eq_zero hmem,
        LinearIsometry.piLpExtendByZero_apply_eq_zero hmem, mul_zero]
  | inr bm =>
    rcases bm with ⟨b, m⟩
    cases ctrl
    · have hnotmem : (j, false, (t, Sum.inr (b, m))) ∉ Set.range (embedWalk (D := D) T) := by
        rintro ⟨⟨t', z'⟩, hz'⟩
        rcases z' with s' | ⟨j', b', m'⟩
        · change (Classical.arbitrary ι, false, (t', Sum.inl s')) = _ at hz'; simp at hz'
        · change (j', true, (t', Sum.inr (b', m'))) = _ at hz'; simp at hz'
      rw [ctrlZFalse_apply_false, toggleCtrl_apply_inr, valueOracle_apply, phaseStep_apply,
        toggleCtrl_apply_inr]
      by_cases hle : t.1 ≤ k
      · simp only [hle, ↓reduceIte, Bool.not_false, Bool.not_true]
        rw [extWalk, LinearIsometry.piLpExtendByZero_apply_eq_zero hnotmem,
          LinearIsometry.piLpExtendByZero_apply_eq_zero hnotmem, mul_zero]
      · simp only [hle, ↓reduceIte, Bool.false_and, Bool.false_eq_true, one_mul]
        rw [extWalk, LinearIsometry.piLpExtendByZero_apply_eq_zero hnotmem,
          LinearIsometry.piLpExtendByZero_apply_eq_zero hnotmem]
    · have hemb :
          (j, true, (t, Sum.inr (b, m))) = embedWalk (D := D) T (t, Sum.inr (j, b, m)) := rfl
      have h1 : (ctrlZFalse T k (toggleCtrl T k (valueOracle Cslib.Quantum.phaseStep f
          (toggleCtrl T k (extWalk T φ))))).ofLp (j, true, (t, Sum.inr (b, m))) =
          (if k < t.1 then (if b = f j then (-1 : ℂ) else 1) else 1) *
            φ.ofLp (t, Sum.inr (j, b, m)) := by
        by_cases hkt : k < t.1
        · have hnot : ¬ t.1 ≤ k := by omega
          cases b
          · rw [ctrlZFalse_apply_true_false, toggleCtrl_apply_inr, valueOracle_apply,
              phaseStep_apply, toggleCtrl_apply_inr]
            simp only [hkt, hnot, ↓reduceIte, Bool.true_and]
            change (-1 : ℂ) * ((if f j = true then (-1 : ℂ) else 1) *
              Function.extend (embedWalk T) φ.ofLp 0 (embedWalk T (t, Sum.inr (j, false, m)))) = _
            rw [(embedWalk T).injective.extend_apply φ.ofLp 0 (t, Sum.inr (j, false, m))]
            cases f j <;> simp
          · rw [ctrlZFalse_apply_true_true, toggleCtrl_apply_inr, valueOracle_apply,
              phaseStep_apply, toggleCtrl_apply_inr]
            simp only [hkt, hnot, ↓reduceIte, Bool.true_and]
            change (if f j = true then (-1 : ℂ) else 1) *
              Function.extend (embedWalk T) φ.ofLp 0 (embedWalk T (t, Sum.inr (j, true, m))) = _
            rw [(embedWalk T).injective.extend_apply φ.ofLp 0 (t, Sum.inr (j, true, m))]
            cases f j <;> simp
        · have hle : t.1 ≤ k := by omega
          cases b
          · rw [ctrlZFalse_apply_true_false, toggleCtrl_apply_inr, valueOracle_apply,
              phaseStep_apply, toggleCtrl_apply_inr]
            simp only [hkt, hle, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              Bool.not_false, one_mul]
            exact (embedWalk T).injective.extend_apply φ.ofLp 0 (t, Sum.inr (j, false, m))
          · rw [ctrlZFalse_apply_true_true, toggleCtrl_apply_inr, valueOracle_apply,
              phaseStep_apply, toggleCtrl_apply_inr]
            simp only [hkt, hle, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              Bool.not_false, one_mul]
            exact (embedWalk T).injective.extend_apply φ.ofLp 0 (t, Sum.inr (j, true, m))
      rw [h1, hemb]
      change _ = Function.extend (embedWalk T) (ctrlReflB T k f φ).ofLp 0
        (embedWalk T (t, Sum.inr (j, b, m)))
      rw [(embedWalk T).injective.extend_apply (ctrlReflB T k f φ).ofLp 0
        (t, Sum.inr (j, b, m)), ctrlReflB, fiberWalk_apply]
      split_ifs with hkt hbf
      · simp [reflB, hbf]
      · simp [reflB, hbf]
      · simp

/-- Compiled step unitaries realizing `advWalkUnitary` in `2 * (T - 1)` `runValue phaseStep`
queries. -/
private noncomputable def dualAdversaryU [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) :
    ℕ → ValueState ι Bool (dualAdversaryWorkspace D M sol.W) →ₗᵢ[ℂ]
      ValueState ι Bool (dualAdversaryWorkspace D M sol.W) :=
  let T := dualAdversarySteps sol.W
  let S := T - 1
  fun step =>
    if S = 0 then
      (liftWalk T (reflUnifTensor T)).toLinearIsometry
    else if step = 0 then
      ((liftWalk T (ctrlReflLambda sol T 0)).trans (toggleCtrl T 0)).toLinearIsometry
    else if step < S then
      let finishPrev := (toggleCtrl T (step - 1)).trans (ctrlZFalse T (step - 1))
      let prepNext := (liftWalk T (ctrlReflLambda sol T step)).trans (toggleCtrl T step)
      (finishPrev.trans prepNext).toLinearIsometry
    else if step = S then
      let finishPrev := (toggleCtrl T (S - 1)).trans (ctrlZFalse T (S - 1))
      let mid := liftWalk T (reflUnifTensor T)
      let prepInv0 := toggleCtrl T 0
      ((finishPrev.trans mid).trans prepInv0).toLinearIsometry
    else if step < 2 * S then
      let k := step - S - 1
      let finishPrev := ((toggleCtrl T k).trans (ctrlZFalse T k)).trans
        (liftWalk T (ctrlReflLambda sol T k))
      let prepNext := toggleCtrl T (k + 1)
      (finishPrev.trans prepNext).toLinearIsometry
    else if step = 2 * S then
      let k := S - 1
      (((toggleCtrl T k).trans (ctrlZFalse T k)).trans
        (liftWalk T (ctrlReflLambda sol T k))).toLinearIsometry
    else LinearIsometry.id

private theorem runValue_dualAdversary_eq [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) (f : ι → Bool) :
    let T := dualAdversarySteps sol.W
    runValue Cslib.Quantum.phaseStep (dualAdversaryU sol) (extWalk T (tensorUnif T inKet)) f
      (dualAdversaryQueries sol.W) =
      extWalk T (advWalkUnitary T sol f (tensorUnif T inKet)) := by
  intro T
  have hT_def : dualAdversarySteps sol.W = T := rfl
  set S := T - 1 with hS_def
  change runValue Cslib.Quantum.phaseStep (dualAdversaryU sol)
      (extWalk T (tensorUnif T inKet)) f (2 * S) = _
  by_cases hS0 : S = 0
  · have hT1 : T = 1 := by
      have hT : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      omega
    rw [hS0, mul_zero, runValue]
    simp only [dualAdversaryU, hT_def, ← hS_def, hS0, ↓reduceIte,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [liftWalk_extWalk]
    congr 1
    rw [advWalkUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
    have hpow0 : ∀ (U : AdvSpace D ι M ≃ₗᵢ[ℂ] AdvSpace D ι M)
        (φ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)), ctrlWalkPow T U φ = φ := by
      intro U φ
      ext ⟨t, p⟩
      have ht0 : t.1 = 0 := by omega
      rw [ctrlWalkPow, fiberWalk_apply, ht0, pow_zero]
      rfl
    rw [hpow0, hpow0]
  · let state1 (r : ℕ) : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
      fiberWalk (fun t : Fin T => (walkOp sol f) ^ (min t.1 r)) (tensorUnif T inKet)
    have hstep1 : ∀ r : ℕ,
        ctrlReflB T r f (ctrlReflLambda sol T r (state1 r)) = state1 (r + 1) := by
      intro r
      ext ⟨t, p⟩
      simp only [ctrlReflB, ctrlReflLambda, state1, fiberWalk_apply, WithLp.toLp_ofLp]
      by_cases hrt : r < t.1
      · have hmin1 : min t.1 r = r := Nat.min_eq_right (le_of_lt hrt)
        have hmin2 : min t.1 (r + 1) = r + 1 := Nat.min_eq_right hrt
        simp only [hrt, ↓reduceIte, hmin1, hmin2, lie_pow_succ_apply, walkOp,
          LinearIsometryEquiv.trans_apply]
      · have hmin1 : min t.1 r = t.1 := Nat.min_eq_left (by omega)
        have hmin2 : min t.1 (r + 1) = t.1 := Nat.min_eq_left (by omega)
        simp only [hrt, ↓reduceIte, hmin1, hmin2]
        rfl
    have hphase1 : ∀ r < S,
        runValue Cslib.Quantum.phaseStep (dualAdversaryU sol)
          (extWalk T (tensorUnif T inKet)) f r =
          toggleCtrl T r (extWalk T (ctrlReflLambda sol T r (state1 r))) := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [runValue]
        simp only [dualAdversaryU, hT_def, ← hS_def, hS0, ↓reduceIte,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
        have hs0 : state1 0 = tensorUnif T inKet := by
          ext ⟨t, p⟩; simp [state1, fiberWalk_apply]
        rw [hs0, liftWalk_extWalk]
      | succ r ih =>
        intro hlt
        have hr : r < S := Nat.lt_of_succ_lt hlt
        rw [runValue, ih hr]
        have hrs : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [dualAdversaryU, hT_def, ← hS_def, hS0, hrs, hlt, ↓reduceIte, Nat.add_sub_cancel,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
        rw [oracle_simulates_ctrlReflB, hstep1 r, liftWalk_extWalk]
    -- Midpoint: at `step = S`.
    have hstate1_S : state1 S = ctrlWalkPow T (walkOp sol f) (tensorUnif T inKet) := by
      ext ⟨t, p⟩
      have hmin : min t.1 S = t.1 := Nat.min_eq_left (by omega)
      simp only [state1, ctrlWalkPow, fiberWalk_apply, hmin]
    set φMid : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
      reflUnifTensor T (ctrlWalkPow T (walkOp sol f) (tensorUnif T inKet))
    have hmid : runValue Cslib.Quantum.phaseStep (dualAdversaryU sol)
        (extWalk T (tensorUnif T inKet)) f S =
        toggleCtrl T 0 (extWalk T φMid) := by
      have hSeq : S = (S - 1) + 1 := by omega
      conv_lhs => rw [hSeq, runValue]
      rw [hphase1 (S - 1) (by omega), ← hSeq]
      have hSne : ¬ S < S := Nat.lt_irrefl S
      simp only [dualAdversaryU, hT_def, ← hS_def, hS0, hSne, ↓reduceIte,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
      rw [oracle_simulates_ctrlReflB, hstep1 (S - 1), ← hSeq, hstate1_S, liftWalk_extWalk]
    -- Phase 2 invariant: for `r < S`, state after `S + r` queries equals
    -- `toggleCtrl T r (extWalk T (state2 r))`.
    let state2 (r : ℕ) : EuclideanSpace ℂ (Fin T × AdvIdx D ι M) :=
      fiberWalk (fun t : Fin T => ((walkOp sol f).symm) ^ (min t.1 r)) φMid
    have hstep2 : ∀ r : ℕ,
        ctrlReflLambda sol T r (ctrlReflB T r f (state2 r)) = state2 (r + 1) := by
      intro r
      ext ⟨t, p⟩
      simp only [ctrlReflLambda, ctrlReflB, state2, fiberWalk_apply, WithLp.toLp_ofLp]
      have hsymm_eq : (walkOp sol f).symm = (reflB f).trans (reflLambda sol) := by
        rw [walkOp, LinearIsometryEquiv.symm_trans]
        have hrb_symm : (reflB (D := D) (M := M) f).symm = reflB f := rfl
        have hrl_symm : (reflLambda sol).symm = reflLambda sol := Submodule.reflection_symm
        rw [hrb_symm, hrl_symm]
      by_cases hrt : r < t.1
      · have hmin1 : min t.1 r = r := Nat.min_eq_right (le_of_lt hrt)
        have hmin2 : min t.1 (r + 1) = r + 1 := Nat.min_eq_right hrt
        simp only [hrt, ↓reduceIte, hmin1, hmin2, lie_pow_succ_apply,
          hsymm_eq, LinearIsometryEquiv.trans_apply]
      · have hmin1 : min t.1 r = t.1 := Nat.min_eq_left (by omega)
        have hmin2 : min t.1 (r + 1) = t.1 := Nat.min_eq_left (by omega)
        simp only [hrt, ↓reduceIte, hmin1, hmin2]
        rfl
    have hphase2 : ∀ r < S,
        runValue Cslib.Quantum.phaseStep (dualAdversaryU sol)
          (extWalk T (tensorUnif T inKet)) f (S + r) =
          toggleCtrl T r (extWalk T (state2 r)) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hs0 : state2 0 = φMid := by ext ⟨t, p⟩; simp [state2, fiberWalk_apply]
        rw [add_zero, hmid, hs0]
      | succ r ih =>
        intro hlt
        have hr : r < S := Nat.lt_of_succ_lt hlt
        rw [← add_assoc, runValue, ih hr]
        have hne0 : S + r + 1 ≠ 0 := by omega
        have hnltS : ¬ S + r + 1 < S := by omega
        have hneS : S + r + 1 ≠ S := by omega
        have hlt2S : S + r + 1 < 2 * S := by omega
        have hk : S + r + 1 - S - 1 = r := by omega
        simp only [dualAdversaryU, hT_def, ← hS_def, hS0, hne0, hnltS, hneS, hlt2S, hk, ↓reduceIte,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
        rw [oracle_simulates_ctrlReflB, liftWalk_extWalk, hstep2 r]
    -- Final step `2 * S = S + (S - 1) + 1`.
    have h2S : 2 * S = (S + (S - 1)) + 1 := by omega
    conv_lhs => rw [h2S, runValue]
    rw [hphase2 (S - 1) (by omega), ← h2S]
    have hne0 : 2 * S ≠ 0 := by omega
    have hnltS : ¬ 2 * S < S := by omega
    have hneS : 2 * S ≠ S := by omega
    have hnlt2S : ¬ 2 * S < 2 * S := Nat.lt_irrefl _
    simp only [dualAdversaryU, hT_def, ← hS_def, hS0, hne0, hnltS, hneS, hnlt2S, ↓reduceIte,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
    rw [oracle_simulates_ctrlReflB, liftWalk_extWalk, hstep2 (S - 1)]
    congr 1
    have hS1 : S - 1 + 1 = S := by omega
    rw [hS1]
    ext ⟨t, p⟩
    have hmin : min t.1 S = t.1 := Nat.min_eq_left (by omega)
    simp only [state2, advWalkUnitary, LinearIsometryEquiv.trans_apply, ctrlWalkPow,
      fiberWalk_apply, hmin, φMid]

/-- **LMRŠS Dual Adversary Compilation Theorem**: any finite Boolean query problem admitting a
`DualAdversarySolution` of norm bound $W > 0$ can be solved on
`Cslib.Quantum.runValue Cslib.Quantum.phaseStep` in `dualAdversaryQueries W` $\le 40 + 400 W$
quantum phase queries, outputting $x$ with probability at least $2 / 3$. -/
theorem dualAdversary_to_quantumAlg [DecidableEq D] {q : D → ι → Bool}
    (sol : DualAdversarySolution D ι M q) :
    ∃ (U : ℕ → ValueState ι Bool (dualAdversaryWorkspace D M sol.W) →ₗᵢ[ℂ]
        ValueState ι Bool (dualAdversaryWorkspace D M sol.W))
      (ψ₀ : ValueState ι Bool (dualAdversaryWorkspace D M sol.W))
      (_ : ‖ψ₀‖ = 1),
      ∀ x : D,
        (2 / 3 : ℝ) ≤
          measureProb (runValue Cslib.Quantum.phaseStep U ψ₀ (q x) (dualAdversaryQueries sol.W))
            (Finset.univ.filter fun p =>
              (match p.2.2.2 with | Sum.inl (Sum.inr y) => decide (y = x) | _ => false) =
                true) := by
  let T := dualAdversarySteps sol.W
  have hT : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hT_ge : 20 * (1 + 10 * sol.W) ≤ (T : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (20 * (1 + 10 * sol.W))))
  have hnorm0 : ‖extWalk T (tensorUnif T (inKet : AdvSpace D ι M))‖ = 1 := by
    rw [(extWalk T).norm_map, norm_tensorUnif hT, norm_inKet]
  refine ⟨dualAdversaryU sol, extWalk T (tensorUnif T inKet), hnorm0, fun x => ?_⟩
  rw [runValue_dualAdversary_eq sol (q x)]
  let φ := advWalkUnitary T sol (q x) (tensorUnif T (inKet : AdvSpace D ι M))
  let σ := tensorUnif T (sigmaKet x : AdvSpace D ι M)
  have hdist : ‖φ - σ‖ < 1 / 6 := norm_advWalkUnitary_inKet_sub_sigmaKet_lt hT sol hT_ge x
  -- Restrict to the target sector `t ↦ (t, Sum.inl (Sum.inr x))`.
  let proj (ξ : EuclideanSpace ℂ (Fin T × AdvIdx D ι M)) : EuclideanSpace ℂ (Fin T) :=
    WithLp.toLp 2 fun t => ξ.ofLp (t, Sum.inl (Sum.inr x))
  have hproj_norm_le : ∀ ξ, ‖proj ξ‖ ≤ ‖ξ‖ := by
    intro ξ
    have hsq : ‖proj ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun t _ => ?_
      exact Finset.single_le_sum (f := fun p : AdvIdx D ι M => ‖ξ.ofLp (t, p)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ (Sum.inl (Sum.inr x)))
    nlinarith [norm_nonneg (proj ξ), norm_nonneg ξ]
  have hproj_sub : proj φ - proj σ = proj (φ - σ) := rfl
  have hproj_σ : ‖proj σ‖ = 1 := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hsq : ‖proj σ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [proj, σ, tensorUnif, sigmaKet, ↓reduceIte, mul_one, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hTpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hTpos.ne'
    nlinarith [norm_nonneg (proj σ)]
  have hproj_φ_ge : (5 / 6 : ℝ) < ‖proj φ‖ := by
    have hrev := norm_sub_norm_le (proj σ) (proj φ)
    have hdiff : ‖proj σ - proj φ‖ < 1 / 6 := by
      rw [norm_sub_rev, hproj_sub]
      exact lt_of_le_of_lt (hproj_norm_le (φ - σ)) hdist
    linarith
  have hsq_ge : (2 / 3 : ℝ) ≤ ‖proj φ‖ ^ 2 := by
    have : (2 / 3 : ℝ) < (5 / 6 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (proj φ)]
  -- Show `‖proj φ‖ ^ 2 ≤ measureProb (extWalk T φ) {p | ...}`.
  have hle_meas : ‖proj φ‖ ^ 2 ≤
      measureProb (extWalk T φ)
        (Finset.univ.filter fun p =>
          (match p.2.2.2 with | Sum.inl (Sum.inr y) => decide (y = x) | _ => false) = true) := by
    classical
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    let emb : Fin T ↪ ι × Bool × (Fin T × ((Unit ⊕ D) ⊕ (Bool × M))) :=
      { toFun := fun t => embedWalk T (t, Sum.inl (Sum.inr x))
        inj' := fun t₁ t₂ h => by
          have := (embedWalk T).injective h
          exact (Prod.ext_iff.mp this).1 }
    have hsub : Finset.univ.image emb ⊆
        Finset.univ.filter fun p =>
          (match p.2.2.2 with | Sum.inl (Sum.inr y) => decide (y = x) | _ => false) = true := by
      intro p hp
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change decide (x = x) = true
      simp
    have hsum_img : ∑ p ∈ Finset.univ.image emb, ‖(extWalk T φ).ofLp p‖ ^ 2 =
        ∑ t : Fin T, ‖(proj φ).ofLp t‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
      refine Finset.sum_congr rfl fun t _ => ?_
      change ‖Function.extend (embedWalk T) φ.ofLp 0 (embedWalk T (t, Sum.inl (Sum.inr x)))‖ ^ 2 = _
      rw [(embedWalk T).injective.extend_apply φ.ofLp 0 (t, Sum.inl (Sum.inr x))]
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact le_trans hsq_ge hle_meas

end Circuit

end Compilation

end Papers.arxiv_2109_02115
