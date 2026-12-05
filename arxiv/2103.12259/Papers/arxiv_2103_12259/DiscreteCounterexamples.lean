module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_12259.DiscreteLinearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Cubic-Lattice Counterexamples for Discrete Linearization Discrepancies

Formalizes in Lean under standard Lean axioms concrete three-dimensional cubic-lattice
(`Fin 3 → Fin 5`) counterexamples verifying three statement discrepancies in Sections 3.3–3.4 of
Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal poromechanics model for
dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

## Main declarations

- `erratum_force_pressure_sign_cubicGrid`: verifies opposite signs of
  $\partial \vec{\mathcal{T}}_b / \partial p_b$ and $\partial \vec{\mathcal{T}}_c / \partial p_l$
  against lines 669–670 under $\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} - p_w
  \boldsymbol{1}$ on the 3D cubic lattice (`Fin 3 → Fin 5`).
- `erratum_flow_twoHop_cubicGrid`: verifies nontrivial 2-hop pressure dependence of both
  $\mathcal{Q}_c$ and $\mathcal{Q}^s_c$ on $m \notin \{c\} \cup \mathcal{H}_c$ against the 1-hop
  bond-star expansions in lines 565–575 and 675–688.
- `erratum_nonlocalPressGrad_volume_factor`: verifies the neighbor volume factor $V_l$ versus
  $V_j$ in $\partial \widetilde{\boldsymbol{\nabla}\Phi}_{(c)} / \partial p_l$ against line 680.

## Source correspondence

- Section 3.4, lines 669–670 (`arXiv:2103.12259v1`): `erratum_force_pressure_sign_cubicGrid`.
- Sections 3.3–3.4, lines 565–575 and 675–688 (`arXiv:2103.12259v1`):
  `erratum_flow_twoHop_cubicGrid`.
- Section 3.4, line 680 (`arXiv:2103.12259v1`): `erratum_nonlocalPressGrad_volume_factor`.

## Formalization Notes

Provides compiling 3D cubic-lattice (`Fin 3 → Fin 5`) counterexamples for the three Sections
3.3–3.4 statement discrepancies documented in `README.md#formalization-notes` (Items 3–5):
opposite pressure-derivative signs in lines 669–670, 2-hop pressure dependence of discrete fluid
flow states against lines 565–575 and 675–688, and the neighbor volume index $V_l$ versus $V_j$
in line 680.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open scoped Matrix RealInnerProductSpace

private lemma hasDerivAt_update_add_one'' {ι : Type*} [Finite ι] [DecidableEq ι] (p : ι → ℝ)
    (i : ι) : HasDerivAt (fun t : ℝ ↦ Function.update p i (p i + t)) (Pi.single i (1 : ℝ)) 0 := by
  let _ := Fintype.ofFinite ι
  have heq : (fun t : ℝ ↦ Function.update p i (p i + t)) =
      fun t ↦ p + t • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext t k; by_cases hk : k = i <;> simp [hk, Function.update]
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add p

private lemma cubicGrid_boundary0_mem_iff (q : Fin 3 → Fin 5) :
    let b : Fin 3 → Fin 5 := fun k ↦ if k = 0 then 0 else 2
    q ∈ discreteCubicGridHorizon b ↔
      q = discreteCubicStepPlus b 0 ∨ q = discreteCubicStepPlus b 1 ∨
        q = discreteCubicStepMinus b 1 ∨ q = discreteCubicStepPlus b 2 ∨
        q = discreteCubicStepMinus b 2 := by
  intro b; rw [discreteCubicGridHorizon_mem_iff, Fin.sum_univ_three]
  have hb0 : (b 0 : ℕ) = 0 := by simp [b]
  have hb1 : (b 1 : ℕ) = 2 := by simp [b]
  have hb2 : (b 2 : ℕ) = 2 := by simp [b]
  constructor
  · intro hsum
    have ha : (q 0 : ℕ) = 0 ↔ q 0 = b 0 := by rw [Fin.ext_iff, hb0]
    have hb : (q 1 : ℕ) = 2 ↔ q 1 = b 1 := by rw [Fin.ext_iff, hb1]
    have hc : (q 2 : ℕ) = 2 ↔ q 2 = b 2 := by rw [Fin.ext_iff, hb2]
    have hd : ((q 0 : ℕ) = 1 ∧ q 1 = b 1 ∧ q 2 = b 2) ∨
        (q 0 = b 0 ∧ ((q 1 : ℕ) = 3 ∨ (q 1 : ℕ) = 1) ∧ q 2 = b 2) ∨
        (q 0 = b 0 ∧ q 1 = b 1 ∧ ((q 2 : ℕ) = 3 ∨ (q 2 : ℕ) = 1)) := by omega
    rcases hd with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1 | hq1, hq2⟩ | ⟨hq0, hq1, hq2 | hq2⟩
    · left; ext k; fin_cases k <;> simp [discreteCubicStepPlus_apply, b, hq0, hq1, hq2]
    · right; left; ext k; fin_cases k <;> simp [discreteCubicStepPlus_apply, b, hq0, hq1, hq2]
    · right; right; left; ext k; fin_cases k <;>
        simp [discreteCubicStepMinus_apply, b, hq0, hq1, hq2]
    · right; right; right; left; ext k; fin_cases k <;>
        simp [discreteCubicStepPlus_apply, b, hq0, hq1, hq2]
    · right; right; right; right; ext k; fin_cases k <;>
        simp [discreteCubicStepMinus_apply, b, hq0, hq1, hq2]
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      simp [discreteCubicStepPlus_apply, discreteCubicStepMinus_apply, b]

private lemma cubicGrid_boundary0_sum {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 → Fin 5) → M) :
    let b : Fin 3 → Fin 5 := fun k ↦ if k = 0 then 0 else 2
    ∑ q ∈ discreteCubicGridHorizon b, f q = f (discreteCubicStepPlus b 0) +
      (f (discreteCubicStepPlus b 1) + f (discreteCubicStepMinus b 1)) +
      (f (discreteCubicStepPlus b 2) + f (discreteCubicStepMinus b 2)) := by
  intro b
  let s : Finset (Fin 3 → Fin 5) :=
    {discreteCubicStepPlus b 0, discreteCubicStepPlus b 1, discreteCubicStepMinus b 1,
      discreteCubicStepPlus b 2, discreteCubicStepMinus b 2}
  have hs : discreteCubicGridHorizon b = s := by
    ext q; simp only [s, Finset.mem_insert, Finset.mem_singleton]
    exact cubicGrid_boundary0_mem_iff q
  rw [hs]
  have h1 : discreteCubicStepPlus b 0 ∉ ({discreteCubicStepPlus b 1, discreteCubicStepMinus b 1,
      discreteCubicStepPlus b 2, discreteCubicStepMinus b 2} : Finset (Fin 3 → Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;>
      have hk := congrFun h 0 <;>
      simp [discreteCubicStepPlus_apply, discreteCubicStepMinus_apply, b] at hk
  have h2 : discreteCubicStepPlus b 1 ∉ ({discreteCubicStepMinus b 1,
      discreteCubicStepPlus b 2, discreteCubicStepMinus b 2} : Finset (Fin 3 → Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;>
      have hk := congrFun h 1 <;>
      simp [discreteCubicStepPlus_apply, discreteCubicStepMinus_apply, b] at hk
  have h3 : discreteCubicStepMinus b 1 ∉ ({discreteCubicStepPlus b 2,
      discreteCubicStepMinus b 2} : Finset (Fin 3 → Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;>
      have hk := congrFun h 1 <;>
      simp [discreteCubicStepPlus_apply, discreteCubicStepMinus_apply, b] at hk
  have h4 : discreteCubicStepPlus b 2 ≠ discreteCubicStepMinus b 2 := by
    intro h; have hk := congrFun h 2
    simp [discreteCubicStepPlus_apply, discreteCubicStepMinus_apply, b] at hk
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_pair h4]; abel

/-- Source-erratum counterexample (Section 3.4, lines 669–670 of `arXiv:2103.12259v1`) on the 3D
uniform cubic lattice (`Fin 3 → Fin 5`):
with $\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} - p_w \boldsymbol{1}$, $\omega \equiv
\omega_c > 0$, $V \equiv V_0 > 0$, $\Delta x \ne 0$, and $\widetilde{\boldsymbol{F}} \equiv
\boldsymbol{1}$:
1. At boundary node $b = (0, 2, 2)$, the true self derivative $\partial \vec{\mathcal{T}}_b /
   \partial p_b$ equals $-\frac{1}{\Delta x}\boldsymbol{e}_0 \ne +\frac{1}{\Delta x}
   \boldsymbol{e}_0$ (opposite sign to line 669).
2. At interior node $c = (2, 2, 2)$ and neighbor $l = (3, 2, 2)$, the true neighbor derivative
   $\partial \vec{\mathcal{T}}_c / \partial p_l$ equals $-\frac{1}{2\Delta x}\boldsymbol{e}_0
   \ne +\frac{1}{2\Delta x}\boldsymbol{e}_0$ (opposite sign to line 670). -/
theorem erratum_force_pressure_sign_cubicGrid {Δx V₀ ωc : ℝ}
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc)
    (σBar : (Fin 3 → Fin 5) → Matrix (Fin 3) (Fin 3) ℝ) (p : (Fin 3 → Fin 5) → ℝ) :
    let x := discreteCubicGridPos Δx
    let H := discreteCubicGridHorizon
    let V : (Fin 3 → Fin 5) → ℝ := fun _ ↦ V₀
    let ω : (Fin 3 → Fin 5) → (Fin 3 → Fin 5) → ℝ := fun _ _ ↦ ωc
    let Ftilde : (Fin 3 → Fin 5) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let b : Fin 3 → Fin 5 := fun k ↦ if k = 0 then 0 else 2
    let c : Fin 3 → Fin 5 := fun _ ↦ 2
    let l := discreteCubicStepPlus c 0
    let printedSelf := ∑ j ∈ H b, (ω b j * V j) •
      WithLp.toLp 2 ((discreteShapeTensor x H V ω b)⁻¹.mulVec (discreteBond x b j).ofLp)
    let printedNeighbor := -(ω l c * V l) •
      WithLp.toLp 2 ((discreteShapeTensor x H V ω l)⁻¹.mulVec (discreteBond x l c).ofLp)
    HasDerivAt
        (fun t : ℝ ↦ discreteForceUnstab x H V ω σBar Ftilde (Function.update p b (p b + t)) b)
        (-EuclideanSpace.single 0 (1 / Δx)) 0 ∧
      printedSelf = EuclideanSpace.single 0 (1 / Δx) ∧
      (-EuclideanSpace.single 0 (1 / Δx) ≠ printedSelf) ∧
      HasDerivAt
        (fun t : ℝ ↦ discreteForceUnstab x H V ω σBar Ftilde (Function.update p l (p l + t)) c)
        (-EuclideanSpace.single 0 (1 / (2 * Δx))) 0 ∧
      printedNeighbor = EuclideanSpace.single 0 (1 / (2 * Δx)) ∧
      (-EuclideanSpace.single 0 (1 / (2 * Δx)) ≠ printedNeighbor) := by
  intro x H V ω Ftilde b c l printedSelf printedNeighbor
  have hc : ∀ k : Fin 3, 1 ≤ (c k : ℕ) ∧ (c k : ℕ) ≤ 3 := fun _ ↦ by
    change 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3; omega
  have hl : ∀ k : Fin 3, 1 ≤ (l k : ℕ) ∧ (l k : ℕ) ≤ 3 := fun k ↦ by
    fin_cases k <;> simp [l, discreteCubicStepPlus_apply, c]
  have hl_mem : l ∈ H c := by
    simp [H, l, c, discreteCubicStepPlus_apply, discreteCubicGridHorizon_mem_iff,
      Fin.sum_univ_three]
  have hl_ne : l ≠ c := fun h ↦ by
    have hk := congrFun h 0; simp [l, discreteCubicStepPlus_apply, c] at hk
  have hb_nmem : b ∉ H b := discreteCubicGridHorizon_self_not_mem b
  have hbp0 : discreteBond x b (discreteCubicStepPlus b 0) = EuclideanSpace.single 0 Δx := by
    ext k; fin_cases k <;> simp [x, discreteBond_def, discreteCubicGridPos_apply,
      discreteCubicStepPlus_apply, b]
  have hbp1 : discreteBond x b (discreteCubicStepPlus b 1) = EuclideanSpace.single 1 Δx := by
    ext k; fin_cases k <;> simp [x, discreteBond_def, discreteCubicGridPos_apply,
      discreteCubicStepPlus_apply, b]; ring
  have hbm1 : discreteBond x b (discreteCubicStepMinus b 1) = -EuclideanSpace.single 1 Δx := by
    ext k; fin_cases k <;> simp [x, discreteBond_def, discreteCubicGridPos_apply,
      discreteCubicStepMinus_apply, b]; ring
  have hbp2 : discreteBond x b (discreteCubicStepPlus b 2) = EuclideanSpace.single 2 Δx := by
    ext k; fin_cases k <;> simp [x, discreteBond_def, discreteCubicGridPos_apply,
      discreteCubicStepPlus_apply, b]; ring
  have hbm2 : discreteBond x b (discreteCubicStepMinus b 2) = -EuclideanSpace.single 2 Δx := by
    ext k; fin_cases k <;> simp [x, discreteBond_def, discreteCubicGridPos_apply,
      discreteCubicStepMinus_apply, b]; ring
  have hKb : discreteShapeTensor x H V ω b =
      Matrix.diagonal ![ωc * V₀ * Δx ^ 2, 2 * ωc * V₀ * Δx ^ 2, 2 * ωc * V₀ * Δx ^ 2] := by
    rw [discreteShapeTensor_def]; dsimp only [H]; rw [cubicGrid_boundary0_sum]
    rw [hbp0, hbp1, hbm1, hbp2, hbm2]; dsimp only [V, ω]; ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.vecMulVec_apply, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring
  have hKb_inv : (discreteShapeTensor x H V ω b)⁻¹ =
      Matrix.diagonal ![1 / (ωc * V₀ * Δx ^ 2), 1 / (2 * ωc * V₀ * Δx ^ 2),
        1 / (2 * ωc * V₀ * Δx ^ 2)] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hKb, Matrix.diagonal_mul_diagonal]
    ext r s; fin_cases r <;> fin_cases s <;> simp <;> field_simp
  have hprintedSelf : printedSelf = EuclideanSpace.single 0 (1 / Δx) := by
    dsimp only [printedSelf, H, ω, V]
    rw [cubicGrid_boundary0_sum, hbp0, hbp1, hbm1, hbp2, hbm2, hKb_inv]
    ext k; fin_cases k <;> simp [Matrix.mulVec_diagonal] <;> [field_simp; ring; ring]
  have htrueSelf : -(∑ j ∈ H b, (ω b j * (Ftilde b).det * V j) • WithLp.toLp 2
      (((Ftilde b)⁻¹ᵀ * (discreteShapeTensor x H V ω b)⁻¹).mulVec (discreteBond x b j).ofLp)) =
      -EuclideanSpace.single 0 (1 / Δx) := by
    have hF1 : (Ftilde b).det = 1 ∧ (Ftilde b)⁻¹ᵀ = 1 := by simp [Ftilde]
    simp only [hF1.1, hF1.2, mul_one, one_mul]; exact congrArg Neg.neg hprintedSelf
  have hderivSelf := (discreteForceUnstab_deriv_p_self x H V ω σBar Ftilde hb_nmem p).congr_deriv
    htrueSelf
  have hKl_inv : (discreteShapeTensor x H V ω l)⁻¹ =
      (1 / (2 * ωc * V₀ * Δx ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    discreteShapeTensor_inv_cubicGrid hl hΔx hV₀ hωc
  have hbond_lc : discreteBond x l c = -EuclideanSpace.single 0 Δx := by
    rw [discreteBond_swap, discreteBond_cubicStepPlus hc 0]
  have hprintedNbr : printedNeighbor = EuclideanSpace.single 0 (1 / (2 * Δx)) := by
    dsimp only [printedNeighbor, ω, V]; rw [hKl_inv, hbond_lc]
    ext k; fin_cases k <;> simp [Matrix.smul_mulVec, Matrix.one_mulVec]; field_simp
  have htrueNbr : ((ω l c * (Ftilde l).det * V l) • WithLp.toLp 2
      (((Ftilde l)⁻¹ᵀ * (discreteShapeTensor x H V ω l)⁻¹).mulVec (discreteBond x l c).ofLp)) =
      -EuclideanSpace.single 0 (1 / (2 * Δx)) := by
    have hF1 : (Ftilde l).det = 1 ∧ (Ftilde l)⁻¹ᵀ = 1 := by simp [Ftilde]
    simp only [hF1.1, hF1.2, mul_one, one_mul]
    have hneg : ((ω l c * V l) • WithLp.toLp 2
        ((discreteShapeTensor x H V ω l)⁻¹.mulVec (discreteBond x l c).ofLp)) =
        -printedNeighbor := by
      dsimp only [printedNeighbor]; simp [neg_smul]
    rw [hneg, hprintedNbr]
  have hderivNbr := (discreteForceUnstab_deriv_p_neighbor x H V ω σBar Ftilde hl_mem hl_ne
    p).congr_deriv htrueNbr
  have hne1 : -EuclideanSpace.single (0 : Fin 3) (1 / Δx) ≠
      EuclideanSpace.single (0 : Fin 3) (1 / Δx) := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (0 : Fin 3)) heq
    simp only [PiLp.neg_apply, PiLp.single_eq_same] at h0; exact (one_div_ne_zero hΔx) (by linarith)
  have hne2 : -EuclideanSpace.single (0 : Fin 3) (1 / (2 * Δx)) ≠
      EuclideanSpace.single (0 : Fin 3) (1 / (2 * Δx)) := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (0 : Fin 3)) heq
    simp only [PiLp.neg_apply, PiLp.single_eq_same] at h0
    exact (one_div_ne_zero (mul_ne_zero two_ne_zero hΔx)) (by linarith)
  refine ⟨hderivSelf, hprintedSelf, by rw [hprintedSelf]; exact hne1,
    hderivNbr, hprintedNbr, by rw [hprintedNbr]; exact hne2⟩

/-- Source-erratum counterexample (Sections 3.3–3.4, lines 565–575 and 675–688 of
`arXiv:2103.12259v1`) on the 3D uniform cubic lattice (`Fin 3 → Fin 5`):
at interior node $c = (2, 2, 2)$, neighbor $j = (3, 2, 2) \in \mathcal{H}_c$, and 2-hop neighbor
$m = (4, 2, 2) \notin \{c\} \cup \mathcal{H}_c$, both $\mathcal{Q}_c$ and $\mathcal{Q}^s_c$
depend nontrivially on $p_m$:
1. $m \ne c$ and $m \notin \mathcal{H}_c$.
2. $\partial \mathcal{Q}_c / \partial p_m = -\frac{k_w}{4\Delta x^2} \ne 0$ for $k_w \ne 0$.
3. $\partial \mathcal{Q}^s_c / \partial p_m = -\frac{G K_p \omega_c V_0}{2 \omega_0} \ne 0$ for
   $G K_p \ne 0$.
4. The pressure fields $p_0 \equiv 0$ and $p_1 = \mathbf{1}_{\{m\}}$ agree identically on
   $\{c\} \cup \mathcal{H}_c$ and produce distinct $\mathcal{Q}_c$ and distinct $\mathcal{Q}^s_c$.
-/
theorem erratum_flow_twoHop_cubicGrid {Δx V₀ ωc G Kp ω₀ kw : ℝ}
    (hΔx : Δx ≠ 0) (hV₀ : 0 < V₀) (hωc : 0 < ωc) (hGKp : G * Kp ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hkw : kw ≠ 0) (uddot : (Fin 3 → Fin 5) → EuclideanSpace ℝ (Fin 3))
    (p : (Fin 3 → Fin 5) → ℝ) :
    let x := discreteCubicGridPos Δx
    let H := discreteCubicGridHorizon
    let V : (Fin 3 → Fin 5) → ℝ := fun _ ↦ V₀
    let ω : (Fin 3 → Fin 5) → (Fin 3 → Fin 5) → ℝ := fun _ _ ↦ ωc
    let c : Fin 3 → Fin 5 := fun _ ↦ 2
    let j := discreteCubicStepPlus c 0
    let m := discreteCubicStepPlus j 0
    let p₀ : (Fin 3 → Fin 5) → ℝ := fun _ ↦ 0
    let p₁ : (Fin 3 → Fin 5) → ℝ := Pi.single m 1
    m ≠ c ∧ m ∉ H c ∧
      HasDerivAt (fun t : ℝ ↦ discreteFlowUnstab x H V ω kw uddot (Function.update p m (p m + t)) c)
        (-kw / (4 * Δx ^ 2)) 0 ∧
      (-kw / (4 * Δx ^ 2) ≠ 0) ∧
      HasDerivAt (fun t : ℝ ↦ discreteFlowStab x H V ω G Kp ω₀ (Function.update p m (p m + t)) c)
        (-G * Kp * ωc * V₀ / (2 * ω₀)) 0 ∧
      (-G * Kp * ωc * V₀ / (2 * ω₀) ≠ 0) ∧
      (∀ l ∈ insert c (H c), p₁ l = p₀ l) ∧
      discreteFlowUnstab x H V ω kw uddot p₁ c ≠ discreteFlowUnstab x H V ω kw uddot p₀ c ∧
      discreteFlowStab x H V ω G Kp ω₀ p₁ c ≠ discreteFlowStab x H V ω G Kp ω₀ p₀ c := by
  intro x H V ω c j m p₀ p₁
  have hc : ∀ k : Fin 3, 1 ≤ (c k : ℕ) ∧ (c k : ℕ) ≤ 3 := fun _ ↦ by
    change 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3; omega
  have hj_int : ∀ k : Fin 3, 1 ≤ (j k : ℕ) ∧ (j k : ℕ) ≤ 3 := fun k ↦ by
    fin_cases k <;> simp [j, discreteCubicStepPlus_apply, c]
  have hj_mem : j ∈ H c := by
    simp [H, j, c, discreteCubicStepPlus_apply, discreteCubicGridHorizon_mem_iff,
      Fin.sum_univ_three]
  have hm0 : (m 0 : ℕ) = 4 := by simp [m, j, discreteCubicStepPlus_apply, c]
  have hm1 : (m 1 : ℕ) = 2 := by simp [m, j, discreteCubicStepPlus_apply, c]
  have hm2 : (m 2 : ℕ) = 2 := by simp [m, j, discreteCubicStepPlus_apply, c]
  have hm_ne_c : m ≠ c := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0; omega
  have hm_nmem_c : m ∉ H c := by
    rw [discreteCubicGridHorizon_mem_iff, Fin.sum_univ_three, hm0, hm1, hm2]; simp [c]
  have hm_mem_j : m ∈ H j := by
    simp only [H, discreteCubicGridHorizon_mem_iff, Fin.sum_univ_three, hm0, hm1, hm2]
    have hj0 : (j 0 : ℕ) = 3 := by simp [j, discreteCubicStepPlus_apply, c]
    have hj1 : (j 1 : ℕ) = 2 := by simp [j, discreteCubicStepPlus_apply, c]
    have hj2 : (j 2 : ℕ) = 2 := by simp [j, discreteCubicStepPlus_apply, c]
    rw [hj0, hj1, hj2]; norm_num
  have hm_ne_star : ∀ q ∈ H c, m ≠ q := fun q hq hmq ↦ by subst hmq; exact hm_nmem_c hq
  have hm_nmem_other : ∀ q ∈ H c, q ≠ j → m ∉ H q := by
    intro q hq hqj hm_mem_q
    dsimp only [H] at hq hm_mem_q
    rw [discreteCubicGridHorizon_mem_iff, Fin.sum_univ_three] at hq hm_mem_q
    rw [hm0, hm1, hm2] at hm_mem_q
    simp [c] at hq
    have hq012 : (q 0 : ℕ) = 3 ∧ (q 1 : ℕ) = 2 ∧ (q 2 : ℕ) = 2 := by omega
    apply hqj; ext k
    fin_cases k <;> simp [j, discreteCubicStepPlus_apply, c, hq012.1, hq012.2.1, hq012.2.2]
  have hgrad_single : ∀ q ∈ H c,
      discreteNonlocalPressGrad x H V ω p₁ q =
        if q = j then (ωc * V₀) • WithLp.toLp 2
          ((discreteShapeTensor x H V ω j)⁻¹.mulVec (discreteBond x j m).ofLp) else 0 := by
    intro q hq
    split_ifs with hqj
    · subst hqj; rw [discreteNonlocalPressGrad_def]
      have hsum : (∑ r ∈ H j, (ω j r * discretePotState p₁ j r * V r) •
          discreteBond x j r) = (ωc * V₀) • discreteBond x j m := by
        calc ∑ r ∈ H j, (ω j r * discretePotState p₁ j r * V r) • discreteBond x j r
            = (ω j m * discretePotState p₁ j m * V m) • discreteBond x j m := by
              refine Finset.sum_eq_single m (fun r _ hrm ↦ ?_) (fun h ↦ absurd hm_mem_j h)
              have hmj := hm_ne_star j hj_mem; simp [discretePotState_def, p₁, hrm, hmj]
          _ = (ωc * V₀) • discreteBond x j m := by
              have hmj := hm_ne_star j hj_mem; simp [discretePotState_def, p₁, hmj, V, ω]
      rw [hsum, WithLp.ofLp_smul, Matrix.mulVec_smul]; rfl
    · rw [discreteNonlocalPressGrad_def]
      have h0 : (∑ r ∈ H q, (ω q r * discretePotState p₁ q r * V r) • discreteBond x q r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hmr : m ≠ r := fun h ↦ hm_nmem_other q hq hqj (h ▸ hr)
          have hmq := hm_ne_star q hq; simp [discretePotState_def, p₁, hmr.symm, hmq.symm]
      rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero]; rfl
  have hgrad_c : discreteNonlocalPressGrad x H V ω p₁ c = 0 := by
    rw [discreteNonlocalPressGrad_def]
    have h0 : (∑ r ∈ H c, (ω c r * discretePotState p₁ c r * V r) • discreteBond x c r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hmr := hm_ne_star r hr; simp [discretePotState_def, p₁, hm_ne_c.symm, hmr.symm]
    rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero]; rfl
  have hKj_inv : (discreteShapeTensor x H V ω j)⁻¹ =
      (1 / (2 * ωc * V₀ * Δx ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    discreteShapeTensor_inv_cubicGrid hj_int hΔx hV₀ hωc
  have hbond_jm : discreteBond x j m = EuclideanSpace.single 0 Δx :=
    discreteBond_cubicStepPlus hj_int 0
  have hbond_jc : discreteBond x j c = -EuclideanSpace.single 0 Δx := by
    rw [discreteBond_swap, discreteBond_cubicStepPlus hc 0]
  have hgrad_j_val : discreteNonlocalPressGrad x H V ω p₁ j =
      EuclideanSpace.single 0 (1 / (2 * Δx)) := by
    have hgj := hgrad_single j hj_mem
    simp only [↓reduceIte] at hgj
    rw [hgj, hKj_inv, hbond_jm]
    ext k; fin_cases k <;> simp; field_simp
  have hdot_grad_jc : dotProduct (discreteNonlocalPressGrad x H V ω p₁ j).ofLp
      ((discreteShapeTensor x H V ω j)⁻¹.mulVec (discreteBond x j c).ofLp) =
      -(1 / (4 * ωc * V₀ * Δx ^ 2)) := by
    rw [hgrad_j_val, hKj_inv, hbond_jc]
    simp [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec]
    field_simp; ring
  have hinner_grad_jc : ⟪discreteNonlocalPressGrad x H V ω p₁ j, discreteBond x j c⟫ =
      -(1 / 2 : ℝ) := by
    rw [hgrad_j_val, hbond_jc, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [dotProduct]; field_simp
  have hflowUnstab_p1 : discreteFlowUnstabLinearP x H V ω kw c p₁ = -kw / (4 * Δx ^ 2) := by
    rw [discreteFlowUnstabLinearP_apply, discreteFlowUnstab_def]
    calc ∑ q ∈ H c, (ω c q * dotProduct (discreteDarcyFlux x H V ω kw p₁ c - kw • 0).ofLp
            ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c q).ofLp) -
          ω q c * dotProduct (discreteDarcyFlux x H V ω kw p₁ q - kw • 0).ofLp
            ((discreteShapeTensor x H V ω q)⁻¹.mulVec (discreteBond x q c).ofLp)) * V q
        = (ω c j * dotProduct (discreteDarcyFlux x H V ω kw p₁ c - kw • 0).ofLp
            ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c j).ofLp) -
          ω j c * dotProduct (discreteDarcyFlux x H V ω kw p₁ j - kw • 0).ofLp
            ((discreteShapeTensor x H V ω j)⁻¹.mulVec (discreteBond x j c).ofLp)) * V j := by
          refine Finset.sum_eq_single j (fun q hq hqj ↦ ?_) (fun h ↦ absurd hj_mem h)
          rw [discreteDarcyFlux_def, discreteDarcyFlux_def, hgrad_c, hgrad_single q hq]
          simp [hqj]
      _ = -kw / (4 * Δx ^ 2) := by
          rw [discreteDarcyFlux_def, discreteDarcyFlux_def, hgrad_c]
          simp only [smul_zero, sub_zero, WithLp.ofLp_zero, zero_dotProduct, mul_zero, zero_sub,
            WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hdot_grad_jc]
          dsimp only [ω, V]; field_simp
  have hflowStab_p1 : discreteFlowStabLinear x H V ω G Kp ω₀ c p₁ =
      -G * Kp * ωc * V₀ / (2 * ω₀) := by
    rw [discreteFlowStabLinear_apply, discreteFlowStab_def]
    calc ∑ q ∈ H c, ((G * Kp / ω₀) * V q) *
            (ω c q * discreteNonuniformPot x H V ω p₁ c q -
              ω q c * discreteNonuniformPot x H V ω p₁ q c)
        = ((G * Kp / ω₀) * V j) * (ω c j * discreteNonuniformPot x H V ω p₁ c j -
            ω j c * discreteNonuniformPot x H V ω p₁ j c) := by
          refine Finset.sum_eq_single j (fun q hq hqj ↦ ?_) (fun h ↦ absurd hj_mem h)
          have hmq := hm_ne_star q hq
          rw [discreteNonuniformPot_def, discreteNonuniformPot_def, hgrad_c, hgrad_single q hq,
            discretePotState_def, discretePotState_def]
          simp [hqj, p₁, hm_ne_c.symm, hmq.symm]
      _ = -G * Kp * ωc * V₀ / (2 * ω₀) := by
          have hmj := hm_ne_star j hj_mem
          rw [discreteNonuniformPot_def, discreteNonuniformPot_def, hgrad_c, discretePotState_def,
            discretePotState_def, hinner_grad_jc]
          simp only [p₁, Pi.single_eq_of_ne hm_ne_c.symm, Pi.single_eq_of_ne hmj.symm, sub_self,
            inner_zero_left, zero_sub, mul_zero, zero_sub, neg_neg]
          dsimp only [ω, V]; ring
  have hupd0 : Function.update p m (p m + (0 : ℝ)) = p := by simp
  have hderivQ : HasDerivAt
      (fun t : ℝ ↦ discreteFlowUnstab x H V ω kw uddot (Function.update p m (p m + t)) c)
      (-kw / (4 * Δx ^ 2)) 0 := by
    have hf : HasFDerivAt (fun q ↦ discreteFlowUnstab x H V ω kw uddot q c)
        (discreteFlowUnstabLinearP x H V ω kw c) (Function.update p m (p m + (0 : ℝ))) := by
      rw [hupd0]; exact discreteFlowUnstab_hasFDerivAt_p x H V ω kw uddot c p
    have hcomp := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_one'' p m)
    exact hcomp.congr_deriv hflowUnstab_p1
  have hderivQs : HasDerivAt
      (fun t : ℝ ↦ discreteFlowStab x H V ω G Kp ω₀ (Function.update p m (p m + t)) c)
      (-G * Kp * ωc * V₀ / (2 * ω₀)) 0 := by
    have hf : HasFDerivAt (fun q ↦ discreteFlowStab x H V ω G Kp ω₀ q c)
        (discreteFlowStabLinear x H V ω G Kp ω₀ c) (Function.update p m (p m + (0 : ℝ))) := by
      rw [hupd0]; exact discreteFlowStab_hasFDerivAt x H V ω G Kp ω₀ c p
    have hcomp := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_one'' p m)
    have hp1_eq : (Pi.single m (1 : ℝ) : (Fin 3 → Fin 5) → ℝ) = p₁ := rfl
    refine hcomp.congr_deriv ?_
    rw [hp1_eq]; exact hflowStab_p1
  have hQ_diff : discreteFlowUnstab x H V ω kw uddot p₁ c ≠
      discreteFlowUnstab x H V ω kw uddot p₀ c := by
    have hsplit : discreteFlowUnstab x H V ω kw uddot p₁ c -
        discreteFlowUnstab x H V ω kw uddot p₀ c = -kw / (4 * Δx ^ 2) := by
      have h0grad : ∀ k, discreteNonlocalPressGrad x H V ω p₀ k = 0 := fun k ↦
        discreteNonlocalPressGrad_const x H V ω 0 k
      have hsub : discreteFlowUnstab x H V ω kw uddot p₁ c -
          discreteFlowUnstab x H V ω kw uddot p₀ c = discreteFlowUnstabLinearP x H V ω kw c p₁ := by
        rw [discreteFlowUnstabLinearP_apply, discreteFlowUnstab_def, discreteFlowUnstab_def,
          discreteFlowUnstab_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [discreteDarcyFlux_def, h0grad, Pi.zero_apply, smul_zero, sub_zero, zero_sub,
          WithLp.ofLp_sub, WithLp.ofLp_neg, sub_dotProduct, neg_dotProduct]; ring
      rw [hsub, hflowUnstab_p1]
    intro heq; rw [heq, sub_self] at hsplit
    exact div_ne_zero (neg_ne_zero.mpr hkw) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔx))
      hsplit.symm
  have hQs_diff : discreteFlowStab x H V ω G Kp ω₀ p₁ c ≠
      discreteFlowStab x H V ω G Kp ω₀ p₀ c := by
    have h0 : discreteFlowStab x H V ω G Kp ω₀ p₀ c = 0 := by
      rw [discreteFlowStab_def]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [discreteNonuniformPot_def, discretePotState_def,
        discreteNonlocalPressGrad_const x H V ω 0, p₀]
    rw [h0, ← discreteFlowStabLinear_apply, hflowStab_p1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_mul G Kp ▸ neg_ne_zero.mpr hGKp) hωc.ne')
      hV₀.ne') (mul_ne_zero two_ne_zero hω₀)
  refine ⟨hm_ne_c, hm_nmem_c, hderivQ,
    div_ne_zero (neg_ne_zero.mpr hkw) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔx)),
    hderivQs, div_ne_zero (mul_ne_zero (mul_ne_zero (neg_mul G Kp ▸ neg_ne_zero.mpr hGKp)
      hωc.ne') hV₀.ne') (mul_ne_zero two_ne_zero hω₀),
    fun r hr ↦ ?_, hQ_diff, hQs_diff⟩
  rcases Finset.mem_insert.mp hr with rfl | hrc <;>
    [simp [p₁, p₀, hm_ne_c.symm]; simp [p₁, p₀, (hm_ne_star r hrc).symm]]

/-- Source-erratum counterexample for Section 3.4 line 680 (`arXiv:2103.12259v1`):
on the 3D cubic lattice (`Fin 3 → Fin 5`) with non-uniform cell volumes (`V l ≠ V j`), the exact
derivative $\partial \widetilde{\boldsymbol{\nabla}\Phi}_{(c)} / \partial \underline{\Phi}_{cl}$
(here via $p_l$) carries the neighbor volume $V_l$ rather than $V_j$. -/
theorem erratum_nonlocalPressGrad_volume_factor {Δx ωc : ℝ} (hΔx : Δx ≠ 0) (hωc : ωc ≠ 0)
    (V : (Fin 3 → Fin 5) → ℝ) (p : (Fin 3 → Fin 5) → ℝ) :
    let x := discreteCubicGridPos Δx; let H := discreteCubicGridHorizon
    let ω : (Fin 3 → Fin 5) → (Fin 3 → Fin 5) → ℝ := fun _ _ ↦ ωc
    let c : Fin 3 → Fin 5 := fun _ ↦ 2
    let l := discreteCubicStepPlus c 0; let j := discreteCubicStepMinus c 0
    IsUnit (discreteShapeTensor x H V ω c).det → V l ≠ V j →
      HasDerivAt
          (fun t : ℝ ↦ discreteNonlocalPressGrad x H V ω (Function.update p l (p l + t)) c)
          ((ωc * V l) • WithLp.toLp 2
            ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp)) 0 ∧
        ((ωc * V l) • WithLp.toLp 2
            ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp) ≠
          (ωc * V j) • WithLp.toLp 2
            ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp)) := by
  intro x H ω c l j hK hV
  have hc : ∀ k : Fin 3, 1 ≤ (c k : ℕ) ∧ (c k : ℕ) ≤ 3 := fun _ ↦ by
    change 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3; omega
  have hl_mem : l ∈ H c := by
    simp [H, l, c, discreteCubicStepPlus_apply, discreteCubicGridHorizon_mem_iff,
      Fin.sum_univ_three]
  have hl_ne : l ≠ c := fun h ↦ by
    have hk := congrFun h 0; simp [l, discreteCubicStepPlus_apply, c] at hk
  have hderiv := discreteNonlocalPressGrad_deriv_neighbor x H V ω hl_mem hl_ne p
  have hvec_ne : WithLp.toLp 2
      ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp) ≠ 0 := by
    intro h0
    have hmul : ((discreteShapeTensor x H V ω c).mulVec
        ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp)) = 0 := by
      have h0' : (discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp = 0 := by
        simpa using congrArg WithLp.ofLp h0
      rw [h0', Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec] at hmul
    have hbond : discreteBond x c l = EuclideanSpace.single 0 Δx := discreteBond_cubicStepPlus hc 0
    have h0' := congrFun hmul 0; rw [hbond] at h0'
    simp only [PiLp.ofLp_single, Pi.single_eq_same] at h0'; exact hΔx h0'
  refine ⟨hderiv, fun heq ↦ ?_⟩
  have hsub : ((ωc * V l - ωc * V j) • WithLp.toLp 2
      ((discreteShapeTensor x H V ω c)⁻¹.mulVec (discreteBond x c l).ofLp)) = 0 := by
    rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hc0 | hv0
  · exact hV (mul_left_cancel₀ hωc (sub_eq_zero.mp hc0))
  · exact hvec_ne hv0

end Papers.arxiv_2103_12259

end
