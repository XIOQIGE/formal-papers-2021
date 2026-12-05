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
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2103_12259.DiscreteTangents

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Exact Correspondence Model Linearizations

Formalizes in Lean under standard Lean axioms Section 3.4 (material-point Fréchet linearizations
and exact nodal directional derivatives of the correspondence solid and fluid operators) of
Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal poromechanics model for
dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

## Main declarations

- **Solid correspondence linearizations**: `discreteNonlocalDefGradLinear`,
  `discreteNonlocalDefGrad_hasFDerivAt`, `discreteNonlocalDefGrad_deriv_neighbor`,
  `discreteNonlocalDefGrad_deriv_self`, `discreteNonuniformDefLinear`,
  `discreteNonuniformDef_hasFDerivAt`, `discreteForceStabLinear`,
  `discreteForceStab_hasFDerivAt`, `discreteForceUnstab_hasFDerivAt_u`,
  `discreteForceUnstabLinearP`, `discreteForceUnstab_hasFDerivAt_p`,
  `discreteForceUnstab_deriv_p_self`, `discreteForceUnstab_deriv_p_neighbor`.
- **Fluid correspondence linearizations**: `discreteNonlocalPressGradLinear`,
  `discreteNonlocalPressGrad_hasFDerivAt`, `discreteNonlocalPressGrad_deriv_neighbor`,
  `discreteNonuniformPotLinear`, `discreteNonuniformPot_hasFDerivAt`,
  `discreteFlowStabLinear`, `discreteFlowStab_hasFDerivAt`, `discreteFlowUnstabLinearP`,
  `discreteFlowUnstab_hasFDerivAt_p`.

## Source correspondence

- Section 3.4 (lines 650–689): material-point Fréchet linearizations of the correspondence solid
  and fluid operators and exact nodal derivatives.

## Formalization Notes

See `Papers.arxiv-2103.12259.DiscreteCounterexamples` for concrete 3D cubic-lattice counterexamples
to the Section 3.4 pressure-derivative signs (lines 669–670), 1-hop vs 2-hop fluid linearization
stencils (lines 565–575 and 675–688), and volume-index factor $V_j$ vs $V_l$ (line 680).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

private lemma hasDerivAt_update_add_smul' {ι W : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ι → W) (i : ι) (e : W) :
    HasDerivAt (fun t : ℝ ↦ Function.update f i (f i + t • e)) (Pi.single i e) 0 := by
  let _ := Fintype.ofFinite ι
  have heq : (fun t : ℝ ↦ Function.update f i (f i + t • e)) =
      fun t ↦ f + t • (Pi.single i e : ι → W) := by
    ext t k; by_cases hk : k = i <;> simp [hk, Function.update]
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i e : ι → W)).const_add f

private lemma hasDerivAt_update_add_one' {ι : Type*} [Finite ι] [DecidableEq ι] (p : ι → ℝ)
    (i : ι) : HasDerivAt (fun t : ℝ ↦ Function.update p i (p i + t)) (Pi.single i (1 : ℝ)) 0 := by
  simpa using hasDerivAt_update_add_smul' p i (1 : ℝ)

/-! ### Section 3.4: Exact Correspondence Model Linearizations -/

/-- Linear part of `discreteNonlocalDefGrad` at node `i` with respect to nodal displacements
$\boldsymbol{u}$:
$D_{\boldsymbol{u}}\widetilde{\boldsymbol{F}}_{(i)}(\delta\boldsymbol{u}) =
\left(\sum_{j \in \mathcal{H}_i} \omega_{ij} V_j \, (\delta\boldsymbol{u}_j -
\delta\boldsymbol{u}_i) \otimes \boldsymbol{\xi}_{(ij)}\right) \boldsymbol{K}_{(i)}^{-1}$. -/
def discreteNonlocalDefGradLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (v j - v i) (discreteBond x i j)) *
          (discreteShapeTensor x H V ω i)⁻¹
      map_add' := fun v₁ v₂ ↦ by
        rw [← Matrix.add_mul, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_add]; congr 1; ext a b
        simp [Matrix.vecMulVec_apply]; ring
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, ← Matrix.smul_mul]
        congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext a b; simp [Matrix.vecMulVec_apply]; ring }

/-- Evaluation identity for `discreteNonlocalDefGradLinear`. -/
@[simp, grind =] theorem discreteNonlocalDefGradLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    discreteNonlocalDefGradLinear x H V ω i v =
      (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (v j - v i) (discreteBond x i j)) *
        (discreteShapeTensor x H V ω i)⁻¹ := rfl

/-- Exact Fréchet derivative of `discreteNonlocalDefGrad` with respect to nodal displacements
$\boldsymbol{u}$. -/
theorem discreteNonlocalDefGrad_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (u : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w ↦ discreteNonlocalDefGrad x H V ω w i)
      (discreteNonlocalDefGradLinear x H V ω i) u := by
  have haff : (fun w ↦ discreteNonlocalDefGrad x H V ω w i) =
      fun w ↦ (∑ j ∈ H i, (ω i j * V j) •
        Matrix.vecMulVec (discreteBond x i j) (discreteBond x i j)) *
          (discreteShapeTensor x H V ω i)⁻¹ + discreteNonlocalDefGradLinear x H V ω i w := by
    ext w a b
    have hsplit : discreteNonlocalDefGrad x H V ω w i =
        (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec (discreteBond x i j) (discreteBond x i j)) *
          (discreteShapeTensor x H V ω i)⁻¹ + discreteNonlocalDefGradLinear x H V ω i w := by
      rw [discreteNonlocalDefGrad_def, discreteNonlocalDefGradLinear_apply, ← Matrix.add_mul]
      congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [discreteDefState_eq_bond_add, ← smul_add]; congr 1; ext r s
      simp [Matrix.vecMulVec_apply]; ring
    rw [hsplit]
  rw [haff]
  exact (discreteNonlocalDefGradLinear x H V ω i).hasFDerivAt.const_add _

/-- Exact neighbor-node displacement derivative of $\widetilde{\boldsymbol{F}}_{(i)}$ for
$l \in \mathcal{H}_i$ ($l \ne i$):
$\partial \widetilde{\boldsymbol{F}}_{(i)} / \partial \boldsymbol{u}_l(\boldsymbol{v}) =
\omega_{il} V_l (\boldsymbol{v} \otimes \boldsymbol{\xi}_{(il)}) \boldsymbol{K}_{(i)}^{-1}$.
-/
theorem discreteNonlocalDefGrad_deriv_neighbor {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    {i l : ι} (hl : l ∈ H i) (hli : l ≠ i) (u : ι → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun t : ℝ ↦ discreteNonlocalDefGrad x H V ω (Function.update u l (u l + t • v)) i)
      (((ω i l * V l) • Matrix.vecMulVec v (discreteBond x i l)) *
        (discreteShapeTensor x H V ω i)⁻¹) 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun w ↦ discreteNonlocalDefGrad x H V ω w i)
      (discreteNonlocalDefGradLinear x H V ω i) (Function.update u l (u l + (0 : ℝ) • v)) := by
    simpa using discreteNonlocalDefGrad_hasFDerivAt x H V ω i u
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_smul' u l v)
  refine hc.congr_deriv ?_
  change (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec
      ((Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) j -
        (Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) i) (discreteBond x i j)) *
      (discreteShapeTensor x H V ω i)⁻¹ = _
  congr 1
  rw [Finset.sum_eq_single l]
  · have hval : (Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) l -
        (Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) i = v := by
      ext a; simp [hli.symm]
    rw [hval]
  · intro j _ hjl
    have hzero : (Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) j -
        (Pi.single l v : ι → EuclideanSpace ℝ (Fin d)) i = 0 := by
      ext a; simp [hjl, hli.symm]
    rw [hzero]; ext a b; simp
  · intro h; exact absurd hl h

/-- Exact self-node displacement derivative of $\widetilde{\boldsymbol{F}}_{(i)}$ ($i \notin
\mathcal{H}_i$):
$\partial \widetilde{\boldsymbol{F}}_{(i)} / \partial \boldsymbol{u}_i(\boldsymbol{v}) =
-\left(\sum_{j \in \mathcal{H}_i} \omega_{ij} V_j (\boldsymbol{v} \otimes
\boldsymbol{\xi}_{(ij)})\right) \boldsymbol{K}_{(i)}^{-1}$. -/
theorem discreteNonlocalDefGrad_deriv_self {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    {i : ι} (hi : i ∉ H i) (u : ι → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun t : ℝ ↦ discreteNonlocalDefGrad x H V ω (Function.update u i (u i + t • v)) i)
      (-(∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec v (discreteBond x i j)) *
        (discreteShapeTensor x H V ω i)⁻¹) 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun w ↦ discreteNonlocalDefGrad x H V ω w i)
      (discreteNonlocalDefGradLinear x H V ω i) (Function.update u i (u i + (0 : ℝ) • v)) := by
    simpa using discreteNonlocalDefGrad_hasFDerivAt x H V ω i u
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_smul' u i v)
  refine hc.congr_deriv ?_
  change (∑ j ∈ H i, (ω i j * V j) • Matrix.vecMulVec
      ((Pi.single i v : ι → EuclideanSpace ℝ (Fin d)) j -
        (Pi.single i v : ι → EuclideanSpace ℝ (Fin d)) i) (discreteBond x i j)) *
      (discreteShapeTensor x H V ω i)⁻¹ = _
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  have hval : (Pi.single i v : ι → EuclideanSpace ℝ (Fin d)) j -
      (Pi.single i v : ι → EuclideanSpace ℝ (Fin d)) i = -v := by
    ext a; simp [hji]
  rw [hval]; ext a b; simp [Matrix.vecMulVec_apply]

/-- Linear part of `discreteNonuniformDef` with respect to nodal displacements $\boldsymbol{u}$. -/
def discreteNonuniformDefLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δu ↦
        (δu j - δu i) - WithLp.toLp 2
          ((discreteNonlocalDefGradLinear x H V ω i δu).mulVec (discreteBond x i j).ofLp)
      map_add' := fun u₁ u₂ ↦ by
        have hadd := (discreteNonlocalDefGradLinear x H V ω i).map_add u₁ u₂
        ext a; simp [hadd, Matrix.add_mulVec]; ring
      map_smul' := fun r u₁ ↦ by
        have hsmul := (discreteNonlocalDefGradLinear x H V ω i).map_smul r u₁
        ext a; simp [hsmul, Matrix.smul_mulVec]; ring }

/-- Evaluation identity for `discreteNonuniformDefLinear`. -/
@[simp, grind =] theorem discreteNonuniformDefLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) (δu : ι → EuclideanSpace ℝ (Fin d)) :
    discreteNonuniformDefLinear x H V ω i j δu =
      (δu j - δu i) - WithLp.toLp 2
        ((discreteNonlocalDefGradLinear x H V ω i δu).mulVec (discreteBond x i j).ofLp) := rfl

/-- Exact Fréchet derivative of `discreteNonuniformDef` with respect to nodal displacements
$\boldsymbol{u}$. -/
theorem discreteNonuniformDef_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) (u : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w ↦ discreteNonuniformDef x H V ω w i j)
      (discreteNonuniformDefLinear x H V ω i j) u := by
  let c₀ : EuclideanSpace ℝ (Fin d) :=
    discreteBond x i j - WithLp.toLp 2
      (((∑ k ∈ H i, (ω i k * V k) • Matrix.vecMulVec (discreteBond x i k) (discreteBond x i k)) *
        (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp)
  have haff : (fun w ↦ discreteNonuniformDef x H V ω w i j) =
      fun w ↦ c₀ + discreteNonuniformDefLinear x H V ω i j w := by
    ext w a
    have hsplit : discreteNonlocalDefGrad x H V ω w i =
        (∑ k ∈ H i, (ω i k * V k) • Matrix.vecMulVec (discreteBond x i k) (discreteBond x i k)) *
          (discreteShapeTensor x H V ω i)⁻¹ + discreteNonlocalDefGradLinear x H V ω i w := by
      rw [discreteNonlocalDefGrad_def, discreteNonlocalDefGradLinear_apply, ← Matrix.add_mul]
      congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [discreteDefState_eq_bond_add, ← smul_add]; congr 1; ext r s
      simp [Matrix.vecMulVec_apply]; ring
    rw [discreteNonuniformDef_def, discreteDefState_eq_bond_add, hsplit, Matrix.add_mulVec]
    simp [c₀]; ring
  rw [haff]
  exact (discreteNonuniformDefLinear x H V ω i j).hasFDerivAt.const_add c₀

/-- Linear part of `discreteForceStab` with respect to nodal displacements $\boldsymbol{u}$
(retaining both 1-hop and 2-hop contributions through $\widetilde{\boldsymbol{F}}_{(j)}$). -/
def discreteForceStabLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G C ω₀ : ℝ) (i : ι) :
    (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ H i, ((G * C / ω₀) * V j) •
    (ω i j • discreteNonuniformDefLinear x H V ω i j -
      ω j i • discreteNonuniformDefLinear x H V ω j i)

/-- Evaluation identity for `discreteForceStabLinear`. -/
@[simp, grind =] theorem discreteForceStabLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G C ω₀ : ℝ) (i : ι) (δu : ι → EuclideanSpace ℝ (Fin d)) :
    discreteForceStabLinear x H V ω G C ω₀ i δu = ∑ j ∈ H i, ((G * C / ω₀) * V j) •
      (ω i j • discreteNonuniformDefLinear x H V ω i j δu -
        ω j i • discreteNonuniformDefLinear x H V ω j i δu) := by simp [discreteForceStabLinear]

/-- Exact Fréchet derivative of `discreteForceStab` wrt nodal displacements $\boldsymbol{u}$. -/
theorem discreteForceStab_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G C ω₀ : ℝ) (i : ι) (u : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w ↦ discreteForceStab x H V ω G C ω₀ w i)
      (discreteForceStabLinear x H V ω G C ω₀ i) u := by
  have heq : (fun w ↦ discreteForceStab x H V ω G C ω₀ w i) =
      fun w ↦ ∑ j ∈ H i, ((G * C / ω₀) * V j) •
        (ω i j • discreteNonuniformDef x H V ω w i j -
          ω j i • discreteNonuniformDef x H V ω w j i) := by ext w; rw [discreteForceStab_def]
  rw [heq]
  have hj_deriv : ∀ j ∈ H i, HasFDerivAt (fun w ↦ ((G * C / ω₀) * V j) •
      (ω i j • discreteNonuniformDef x H V ω w i j -
        ω j i • discreteNonuniformDef x H V ω w j i))
      (((G * C / ω₀) * V j) • (ω i j • discreteNonuniformDefLinear x H V ω i j -
        ω j i • discreteNonuniformDefLinear x H V ω j i)) u := fun j _ ↦ by
    change HasFDerivAt
      (((G * C / ω₀) * V j) • (ω i j • (fun w ↦ discreteNonuniformDef x H V ω w i j) -
        ω j i • (fun w ↦ discreteNonuniformDef x H V ω w j i))) _ u
    exact (((discreteNonuniformDef_hasFDerivAt x H V ω i j u).const_smul (ω i j)).sub
      ((discreteNonuniformDef_hasFDerivAt x H V ω j i u).const_smul (ω j i))).const_smul _
  exact (HasFDerivAt.fun_sum hj_deriv).congr_fderiv
    (by ext δu; simp [discreteForceStabLinear_apply])

/-- Exact chain-rule Fréchet derivative of the unstabilized correspondence force density
$\vec{\mathcal{T}}_i(\boldsymbol{u})$ for differentiable Piola stress maps $\boldsymbol{P}_{(k)}$.
-/
theorem discreteForceUnstab_hasFDerivAt_u {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (P : ι → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (DP : ι → Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (hPi : HasFDerivAt (P i) (DP i) (discreteNonlocalDefGrad x H V ω u i))
    (hPj : ∀ j ∈ H i, HasFDerivAt (P j) (DP j) (discreteNonlocalDefGrad x H V ω u j)) :
    HasFDerivAt (fun w ↦ ∑ j ∈ H i, V j •
        (ω i j • WithLp.toLp 2 ((P i (discreteNonlocalDefGrad x H V ω w i) *
            (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp) -
          ω j i • WithLp.toLp 2 ((P j (discreteNonlocalDefGrad x H V ω w j) *
            (discreteShapeTensor x H V ω j)⁻¹).mulVec (discreteBond x j i).ofLp)))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun δu ↦ ∑ j ∈ H i, V j •
            (ω i j • WithLp.toLp 2 ((DP i (discreteNonlocalDefGradLinear x H V ω i δu) *
                (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp) -
              ω j i • WithLp.toLp 2 ((DP j (discreteNonlocalDefGradLinear x H V ω j δu) *
                (discreteShapeTensor x H V ω j)⁻¹).mulVec (discreteBond x j i).ofLp))
           map_add' := fun δu₁ δu₂ ↦ by
            have hi := (discreteNonlocalDefGradLinear x H V ω i).map_add δu₁ δu₂
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj := (discreteNonlocalDefGradLinear x H V ω j).map_add δu₁ δu₂
            ext a; simp [hi, hj, Matrix.add_mul, Matrix.add_mulVec]; ring
           map_smul' := fun r δu ↦ by
            have hi := (discreteNonlocalDefGradLinear x H V ω i).map_smul r δu
            simp only [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj := (discreteNonlocalDefGradLinear x H V ω j).map_smul r δu
            ext a; simp [hi, hj, Matrix.smul_mulVec]; ring } :
          (ι → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) u := by
  let postCLM : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := fun Kinv ξ ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ WithLp.toLp 2 ((A * Kinv).mulVec ξ.ofLp)
        map_add' := fun A₁ A₂ ↦ by ext a; simp [Matrix.add_mul, Matrix.add_mulVec]
        map_smul' := fun r A ↦ by ext a; simp [Matrix.smul_mulVec] }
  have hj_deriv : ∀ j ∈ H i, HasFDerivAt (fun w ↦ V j •
      (ω i j • postCLM (discreteShapeTensor x H V ω i)⁻¹ (discreteBond x i j)
          (P i (discreteNonlocalDefGrad x H V ω w i)) -
        ω j i • postCLM (discreteShapeTensor x H V ω j)⁻¹ (discreteBond x j i)
          (P j (discreteNonlocalDefGrad x H V ω w j))))
      (V j • (ω i j • ((postCLM (discreteShapeTensor x H V ω i)⁻¹ (discreteBond x i j)).comp
            ((DP i).comp (discreteNonlocalDefGradLinear x H V ω i))) -
          ω j i • ((postCLM (discreteShapeTensor x H V ω j)⁻¹ (discreteBond x j i)).comp
            ((DP j).comp (discreteNonlocalDefGradLinear x H V ω j))))) u := fun j hj ↦ by
    have hiF := (postCLM (discreteShapeTensor x H V ω i)⁻¹ (discreteBond x i j)).hasFDerivAt.comp
      u (hPi.comp u (discreteNonlocalDefGrad_hasFDerivAt x H V ω i u))
    have hjF := (postCLM (discreteShapeTensor x H V ω j)⁻¹ (discreteBond x j i)).hasFDerivAt.comp
      u ((hPj j hj).comp u (discreteNonlocalDefGrad_hasFDerivAt x H V ω j u))
    exact ((hiF.const_smul (ω i j)).sub (hjF.const_smul (ω j i))).const_smul (V j)
  refine (HasFDerivAt.fun_sum hj_deriv).congr_fderiv ?_; ext δu a
  simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]; rfl

/-- Exact linear part of `discreteForceUnstab` with respect to nodal pore pressures $p$ at node
`i`:
$D_p \vec{\mathcal{T}}_i(\delta p) = \sum_{j \in \mathcal{H}_i} V_j \left(-\omega_{ij} J_i
\widetilde{\boldsymbol{F}}_{(i)}^{-\mathsf{T}} \boldsymbol{K}_{(i)}^{-1}\boldsymbol{\xi}_{(ij)}
\, \delta p_i + \omega_{ji} J_j \widetilde{\boldsymbol{F}}_{(j)}^{-\mathsf{T}}
\boldsymbol{K}_{(j)}^{-1}\boldsymbol{\xi}_{(ji)} \, \delta p_j\right)$. -/
def discreteForceUnstabLinearP {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (i : ι) :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δp ↦ ∑ j ∈ H i, V j •
        (-(ω i j * (Ftilde i).det * δp i) • WithLp.toLp 2
            (((Ftilde i)⁻¹ᵀ * (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp) +
          (ω j i * (Ftilde j).det * δp j) • WithLp.toLp 2
            (((Ftilde j)⁻¹ᵀ * (discreteShapeTensor x H V ω j)⁻¹).mulVec (discreteBond x j i).ofLp))
      map_add' := fun q₁ q₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext a; simp; ring
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext a; simp; ring }

/-- Evaluation identity for `discreteForceUnstabLinearP`. -/
@[simp, grind =] theorem discreteForceUnstabLinearP_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (i : ι) (δp : ι → ℝ) :
    discreteForceUnstabLinearP x H V ω Ftilde i δp = ∑ j ∈ H i, V j •
      (-(ω i j * (Ftilde i).det * δp i) • WithLp.toLp 2
          (((Ftilde i)⁻¹ᵀ * (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp) +
        (ω j i * (Ftilde j).det * δp j) • WithLp.toLp 2
          (((Ftilde j)⁻¹ᵀ * (discreteShapeTensor x H V ω j)⁻¹).mulVec (discreteBond x j i).ofLp)) :=
  rfl

/-- Exact Fréchet derivative of `discreteForceUnstab` with respect to nodal pore pressures $p$. -/
theorem discreteForceUnstab_hasFDerivAt_p {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (i : ι) (p : ι → ℝ) :
    HasFDerivAt (fun q ↦ discreteForceUnstab x H V ω σBar Ftilde q i)
      (discreteForceUnstabLinearP x H V ω Ftilde i) p := by
  let c₀ : EuclideanSpace ℝ (Fin d) := discreteForceUnstab x H V ω σBar Ftilde 0 i
  have haff : (fun q ↦ discreteForceUnstab x H V ω σBar Ftilde q i) =
      fun q ↦ c₀ + discreteForceUnstabLinearP x H V ω Ftilde i q := by
    ext q a
    simp only [c₀, discreteForceUnstab_def, discreteTotalForceBond_def, totalCauchyStress_def,
      discreteForceUnstabLinearP_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_add, Pi.add_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.zero_apply, zero_smul, sub_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [haff]
  exact (discreteForceUnstabLinearP x H V ω Ftilde i).hasFDerivAt.const_add c₀

/-- Exact self-node pressure derivative of `discreteForceUnstab` ($i \notin \mathcal{H}_i$):
$\frac{\partial \vec{\mathcal{T}}_i}{\partial p_i} = -\sum_{j \in \mathcal{H}_i}
\omega_{ij} J_i \widetilde{\boldsymbol{F}}_{(i)}^{-\mathsf{T}} \boldsymbol{K}_{(i)}^{-1}
\boldsymbol{\xi}_{(ij)} V_j$ (carrying the exact minus sign required by
$\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} - p_w \boldsymbol{1}$). -/
theorem discreteForceUnstab_deriv_p_self {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) {i : ι} (hi : i ∉ H i) (p : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ discreteForceUnstab x H V ω σBar Ftilde (Function.update p i (p i + t)) i)
      (-(∑ j ∈ H i, (ω i j * (Ftilde i).det * V j) • WithLp.toLp 2
        (((Ftilde i)⁻¹ᵀ * (discreteShapeTensor x H V ω i)⁻¹).mulVec (discreteBond x i j).ofLp)))
      0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun q ↦ discreteForceUnstab x H V ω σBar Ftilde q i)
      (discreteForceUnstabLinearP x H V ω Ftilde i) (Function.update p i (p i + 0)) := by
    simpa using discreteForceUnstab_hasFDerivAt_p x H V ω σBar Ftilde i p
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_one' p i)
  refine hc.congr_deriv ?_
  rw [discreteForceUnstabLinearP_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  ext a; simp [hji]; ring

/-- Exact neighbor-node pressure derivative of `discreteForceUnstab` at $l \in \mathcal{H}_i$
($l \ne i$):
$\frac{\partial \vec{\mathcal{T}}_i}{\partial p_l} = +\omega_{li} J_l
\widetilde{\boldsymbol{F}}_{(l)}^{-\mathsf{T}} \boldsymbol{K}_{(l)}^{-1}
\boldsymbol{\xi}_{(li)} V_l$ (carrying the exact plus sign required by
$\boldsymbol{\sigma} = \overline{\boldsymbol{\sigma}} - p_w \boldsymbol{1}$). -/
theorem discreteForceUnstab_deriv_p_neighbor {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) {i l : ι} (hl : l ∈ H i) (hli : l ≠ i)
    (p : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ discreteForceUnstab x H V ω σBar Ftilde (Function.update p l (p l + t)) i)
      ((ω l i * (Ftilde l).det * V l) • WithLp.toLp 2
        (((Ftilde l)⁻¹ᵀ * (discreteShapeTensor x H V ω l)⁻¹).mulVec (discreteBond x l i).ofLp))
      0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun q ↦ discreteForceUnstab x H V ω σBar Ftilde q i)
      (discreteForceUnstabLinearP x H V ω Ftilde i) (Function.update p l (p l + 0)) := by
    simpa using discreteForceUnstab_hasFDerivAt_p x H V ω σBar Ftilde i p
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_one' p l)
  refine hc.congr_deriv ?_
  rw [discreteForceUnstabLinearP_apply, Finset.sum_eq_single l]
  · ext a; simp [hli.symm]; ring
  · intro j _ hjl; ext a; simp [hjl, hli.symm]
  · intro h; exact absurd hl h

/-- Linear part of `discreteNonlocalPressGrad` at node `i` with respect to nodal pressures $p$. -/
def discreteNonlocalPressGradLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δp ↦ discreteNonlocalPressGrad x H V ω δp i
      map_add' := fun p₁ p₂ ↦ by
        rw [discreteNonlocalPressGrad_def, discreteNonlocalPressGrad_def,
          discreteNonlocalPressGrad_def]
        have hsum : (∑ j ∈ H i, (ω i j * discretePotState (p₁ + p₂) i j * V j) •
            discreteBond x i j).ofLp =
            (∑ j ∈ H i, (ω i j * discretePotState p₁ i j * V j) • discreteBond x i j).ofLp +
            (∑ j ∈ H i, (ω i j * discretePotState p₂ i j * V j) • discreteBond x i j).ofLp := by
          ext a; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Pi.add_apply, discretePotState_def]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, Matrix.mulVec_add]; rfl
      map_smul' := fun r p₁ ↦ by
        rw [discreteNonlocalPressGrad_def, discreteNonlocalPressGrad_def]
        have hsum : (∑ j ∈ H i, (ω i j * discretePotState (r • p₁) i j * V j) •
            discreteBond x i j).ofLp = r • (∑ j ∈ H i,
              (ω i j * discretePotState p₁ i j * V j) • discreteBond x i j).ofLp := by
          ext a; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, discretePotState_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, Matrix.mulVec_smul]; rfl }

/-- Evaluation identity for `discreteNonlocalPressGradLinear`. -/
@[simp, grind =] theorem discreteNonlocalPressGradLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (δp : ι → ℝ) :
    discreteNonlocalPressGradLinear x H V ω i δp = discreteNonlocalPressGrad x H V ω δp i := rfl

/-- Exact Fréchet derivative of `discreteNonlocalPressGrad` with respect to nodal pressures $p$. -/
theorem discreteNonlocalPressGrad_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (p : ι → ℝ) :
    HasFDerivAt (fun q ↦ discreteNonlocalPressGrad x H V ω q i)
      (discreteNonlocalPressGradLinear x H V ω i) p :=
  (discreteNonlocalPressGradLinear x H V ω i).hasFDerivAt

/-- Exact neighbor-node derivative of $\widetilde{\boldsymbol{\nabla}\Phi}_{(i)}$ for
$l \in \mathcal{H}_i$ ($l \ne i$):
$\partial \widetilde{\boldsymbol{\nabla}\Phi}_{(i)} / \partial p_l = \omega_{il} V_l
\boldsymbol{K}_{(i)}^{-1}\boldsymbol{\xi}_{(il)}$ (confirming the $V_l$ volume factor). -/
theorem discreteNonlocalPressGrad_deriv_neighbor {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    {i l : ι} (hl : l ∈ H i) (hli : l ≠ i) (p : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ discreteNonlocalPressGrad x H V ω (Function.update p l (p l + t)) i)
      ((ω i l * V l) • WithLp.toLp 2
        ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i l).ofLp)) 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun q ↦ discreteNonlocalPressGrad x H V ω q i)
      (discreteNonlocalPressGradLinear x H V ω i) (Function.update p l (p l + 0)) := by
    simpa using discreteNonlocalPressGrad_hasFDerivAt x H V ω i p
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_one' p l)
  refine hc.congr_deriv ?_
  rw [discreteNonlocalPressGradLinear_apply, discreteNonlocalPressGrad_def]
  have hsum : (∑ j ∈ H i, (ω i j * discretePotState (Pi.single l (1 : ℝ)) i j * V j) •
      discreteBond x i j) = (ω i l * V l) • discreteBond x i l := by
    rw [Finset.sum_eq_single l]
    · simp [discretePotState_def, hli.symm]
    · intro j _ hjl; simp [discretePotState_def, hjl, hli.symm]
    · intro h; exact absurd hl h
  rw [hsum, WithLp.ofLp_smul, Matrix.mulVec_smul]; rfl

/-- Linear part of `discreteNonuniformPot` with respect to nodal pressures $p$. -/
def discreteNonuniformPotLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δp ↦ discreteNonuniformPot x H V ω δp i j
      map_add' := fun p₁ p₂ ↦ by
        simp only [discreteNonuniformPot_def, discretePotState_def, Pi.add_apply]
        have hadd : discreteNonlocalPressGrad x H V ω (p₁ + p₂) i =
            discreteNonlocalPressGrad x H V ω p₁ i + discreteNonlocalPressGrad x H V ω p₂ i :=
          (discreteNonlocalPressGradLinear x H V ω i).map_add p₁ p₂
        rw [hadd, inner_add_left]; ring
      map_smul' := fun r p₁ ↦ by
        simp only [discreteNonuniformPot_def, discretePotState_def, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have hsmul : discreteNonlocalPressGrad x H V ω (r • p₁) i =
            r • discreteNonlocalPressGrad x H V ω p₁ i :=
          (discreteNonlocalPressGradLinear x H V ω i).map_smul r p₁
        rw [hsmul, inner_smul_left, starRingEnd_apply, star_trivial]; ring }

/-- Evaluation identity for `discreteNonuniformPotLinear`. -/
@[simp, grind =] theorem discreteNonuniformPotLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) (δp : ι → ℝ) :
    discreteNonuniformPotLinear x H V ω i j δp = discreteNonuniformPot x H V ω δp i j := rfl

/-- Exact Fréchet derivative of `discreteNonuniformPot` with respect to nodal pressures $p$. -/
theorem discreteNonuniformPot_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i j : ι) (p : ι → ℝ) :
    HasFDerivAt (fun q ↦ discreteNonuniformPot x H V ω q i j)
      (discreteNonuniformPotLinear x H V ω i j) p :=
  (discreteNonuniformPotLinear x H V ω i j).hasFDerivAt

/-- Exact linear operator of `discreteFlowStab` with respect to nodal pressures $p$
(incorporating full 2-hop dependence through $\widetilde{\boldsymbol{\nabla}\Phi}_{(j)}$). -/
def discreteFlowStabLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ : ℝ) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j ∈ H i, ((G * Kp / ω₀) * V j) •
    (ω i j • discreteNonuniformPotLinear x H V ω i j -
      ω j i • discreteNonuniformPotLinear x H V ω j i)

/-- Evaluation identity for `discreteFlowStabLinear`. -/
@[simp, grind =] theorem discreteFlowStabLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ : ℝ) (i : ι) (δp : ι → ℝ) :
    discreteFlowStabLinear x H V ω G Kp ω₀ i δp = discreteFlowStab x H V ω G Kp ω₀ δp i := by
  simp [discreteFlowStabLinear, discreteFlowStab_def]

/-- Exact Fréchet derivative of `discreteFlowStab` with respect to nodal pressures $p$. -/
theorem discreteFlowStab_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ : ℝ) (i : ι) (p : ι → ℝ) :
    HasFDerivAt (fun q ↦ discreteFlowStab x H V ω G Kp ω₀ q i)
      (discreteFlowStabLinear x H V ω G Kp ω₀ i) p := by
  have heq : (fun q ↦ discreteFlowStab x H V ω G Kp ω₀ q i) =
      fun q ↦ ∑ j ∈ H i, ((G * Kp / ω₀) * V j) •
        (ω i j • discreteNonuniformPot x H V ω q i j -
          ω j i • discreteNonuniformPot x H V ω q j i) := by
    ext q; rw [discreteFlowStab_def]; rfl
  rw [heq]
  have hj_deriv : ∀ j ∈ H i, HasFDerivAt (fun q ↦ ((G * Kp / ω₀) * V j) •
      (ω i j • discreteNonuniformPot x H V ω q i j -
        ω j i • discreteNonuniformPot x H V ω q j i))
      (((G * Kp / ω₀) * V j) • (ω i j • discreteNonuniformPotLinear x H V ω i j -
        ω j i • discreteNonuniformPotLinear x H V ω j i)) p := fun j _ ↦ by
    change HasFDerivAt
      (((G * Kp / ω₀) * V j) • (ω i j • (fun q ↦ discreteNonuniformPot x H V ω q i j) -
        ω j i • (fun q ↦ discreteNonuniformPot x H V ω q j i))) _ p
    exact (((discreteNonuniformPot_hasFDerivAt x H V ω i j p).const_smul (ω i j)).sub
      ((discreteNonuniformPot_hasFDerivAt x H V ω j i p).const_smul (ω j i))).const_smul _
  exact (HasFDerivAt.fun_sum hj_deriv).congr_fderiv (by ext δp; simp [discreteFlowStabLinear])

/-- Exact linear part of `discreteFlowUnstab` with respect to nodal pressures $p$
(incorporating full 2-hop dependence through $\boldsymbol{q}_{w,j} = -k_w
\widetilde{\boldsymbol{\nabla}\Phi}_{(j)}$). -/
def discreteFlowUnstabLinearP {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (kw : ℝ) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δp ↦ discreteFlowUnstab x H V ω kw 0 δp i
      map_add' := fun p₁ p₂ ↦ by
        simp only [discreteFlowUnstab_def, discreteDarcyFlux_def, Pi.zero_apply, smul_zero,
          sub_zero]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hi := (discreteNonlocalPressGradLinear x H V ω i).map_add p₁ p₂
        have hj := (discreteNonlocalPressGradLinear x H V ω j).map_add p₁ p₂
        simp only [discreteNonlocalPressGradLinear_apply] at hi hj
        rw [hi, hj, smul_add, smul_add, WithLp.ofLp_add, WithLp.ofLp_add, add_dotProduct,
          add_dotProduct]; ring
      map_smul' := fun r p₁ ↦ by
        simp only [discreteFlowUnstab_def, discreteDarcyFlux_def, Pi.zero_apply, smul_zero,
          sub_zero, RingHom.id_apply, smul_eq_mul]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hi := (discreteNonlocalPressGradLinear x H V ω i).map_smul r p₁
        have hj := (discreteNonlocalPressGradLinear x H V ω j).map_smul r p₁
        simp only [discreteNonlocalPressGradLinear_apply] at hi hj
        rw [hi, hj]
        simp only [smul_comm (-kw) r, WithLp.ofLp_smul, smul_eq_mul, smul_dotProduct]; ring }

/-- Evaluation identity for `discreteFlowUnstabLinearP`. -/
@[simp, grind =] theorem discreteFlowUnstabLinearP_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (kw : ℝ) (i : ι) (δp : ι → ℝ) :
    discreteFlowUnstabLinearP x H V ω kw i δp = discreteFlowUnstab x H V ω kw 0 δp i := rfl

/-- Exact Fréchet derivative of `discreteFlowUnstab` with respect to nodal pressures $p$. -/
theorem discreteFlowUnstab_hasFDerivAt_p {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (kw : ℝ) (uddot : ι → EuclideanSpace ℝ (Fin d)) (i : ι) (p : ι → ℝ) :
    HasFDerivAt (fun q ↦ discreteFlowUnstab x H V ω kw uddot q i)
      (discreteFlowUnstabLinearP x H V ω kw i) p := by
  let c₀ : ℝ := discreteFlowUnstab x H V ω kw uddot 0 i
  have h0grad : ∀ k, discreteNonlocalPressGrad x H V ω 0 k = 0 := fun k ↦
    discreteNonlocalPressGrad_const x H V ω 0 k
  have haff : (fun q ↦ discreteFlowUnstab x H V ω kw uddot q i) =
      fun q ↦ c₀ + discreteFlowUnstabLinearP x H V ω kw i q := by
    ext q; simp only [c₀, discreteFlowUnstab_def, discreteDarcyFlux_def,
      discreteFlowUnstabLinearP_apply, Pi.zero_apply, smul_zero, sub_zero, h0grad]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zero_sub, WithLp.ofLp_sub, WithLp.ofLp_neg, sub_dotProduct,
      neg_dotProduct]; ring
  rw [haff]; exact (discreteFlowUnstabLinearP x H V ω kw i).hasFDerivAt.const_add c₀

end Papers.arxiv_2103_12259

end
