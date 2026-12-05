module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.KojimaGenEq
public import Papers.arxiv_2111_05680.LowerQuadraticGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Linearized Kojima Operators, `Aff C(x*)`, and Smooth Branch Calculus

Formalizes the affine-span characterization of the upper critical cone,
`HasUpperJUC.hasPropertyA`, the linearized operators `genEqLinear` and `kojimaLinear`, smooth
indicator Kojima branches `kojimaSmooth`, and their exact Fréchet derivatives under `$C^2$` data
from Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `affineSpan_upperCriticalCone_eq`: affine span of `\mathrm{Aff}\, C(x*)`.
- `ConstrainedMinimax.HasUpperJUC.hasPropertyA`: upper JUC implies Property A.
- `ConstrainedMinimax.genEqLinear`, `ConstrainedMinimax.kojimaLinear`,
  `ConstrainedMinimax.kojimaSmooth`: linearized operators and smooth Kojima branches.
- `hasFDerivAt_genEqMap`, `contDiffAt_kojimaSmooth`, `hasFDerivAt_kojimaSmooth`: exact
  differentiability and derivative formulas for `genEqMap` and `kojimaSmooth`.
-/

public section

open Filter Set Matrix
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Affine Span of Upper Critical Cone (`eq:Skerhg`) and `HasUpperJUC.hasPropertyA` -/

section AffineCriticalCone

/-- **Affine span characterization of the upper-level critical cone**: under
upper KKT and upper LICQ, `\mathrm{Aff}\, C(x*)` equals the subspace where `\nabla H(x*) d = 0` and
`\nabla G_i(x*) d = 0` for all `i` with `v_i > 0`. -/
theorem affineSpan_upperCriticalCone_eq {X Y ιH ιG ιh ιg : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hkkt : P.HasUpperKKT x u v y μ lam) (hlicq : P.HasUpperLICQ x) :
    (affineSpan ℝ (P.upperCriticalCone x y μ lam) : Set X) =
      {d : X | (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
        ∀ i ∈ P.upperActive x, 0 < v i → fderiv ℝ (P.upperIneq i) x d = 0} := by
  let S : Submodule ℝ X := {
    carrier := {d : X | (∀ j : ιH, fderiv ℝ (P.upperEq j) x d = 0) ∧
      ∀ i ∈ P.upperActive x, 0 < v i → fderiv ℝ (P.upperIneq i) x d = 0}
    add_mem' := fun {a b} ha hb ↦ ⟨fun j ↦ by simp [ha.1 j, hb.1 j],
      fun i hi hv ↦ by simp [ha.2 i hi hv, hb.2 i hi hv]⟩
    zero_mem' := ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
    smul_mem' := fun c {a} ha ↦ ⟨fun j ↦ by simp [ha.1 j],
      fun i hi hv ↦ by simp [ha.2 i hi hv]⟩ }
  have hv_inact : ∀ i : ιG, i ∉ P.upperActive x → v i = 0 := fun i hi ↦
    (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right (P.mem_upperActive_iff.not.1 hi)
  have hsub : P.upperCriticalCone x y μ lam ⊆ (S : Set X) := fun d hd ↦ by
    refine ⟨hd.1, fun i hi hv ↦ ?_⟩
    have hstat := congr_arg (fun L : StrongDual ℝ X ↦ L d) hkkt.2.2.2
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hstat
    have hHu : ∑ j : ιH, u j * fderiv ℝ (P.upperEq j) x d = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hd.1 j, mul_zero]
    have hnp : ∀ k : ιG, v k * fderiv ℝ (P.upperIneq k) x d ≤ 0 := fun k ↦ by
      by_cases hk : k ∈ P.upperActive x
      · exact mul_nonpos_of_nonneg_of_nonpos (hkkt.2.1 k) (hd.2.1 k hk)
      · rw [hv_inact k hk, zero_mul]
    have hsum_nn : 0 ≤ ∑ k : ιG, v k * fderiv ℝ (P.upperIneq k) x d := by
      linarith [hd.2.2, hstat, hHu]
    have hsum0 : ∑ k : ιG, v k * fderiv ℝ (P.upperIneq k) x d = 0 :=
      le_antisymm (Finset.sum_nonpos fun k _ ↦ hnp k) hsum_nn
    have hterm : v i * fderiv ℝ (P.upperIneq i) x d = 0 := neg_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun k ↦ -(v k * fderiv ℝ (P.upperIneq k) x d))
        (fun k _ ↦ neg_nonneg.2 (hnp k))).1 (by simp [hsum0]) i (Finset.mem_univ i)
    exact (mul_eq_zero.1 hterm).resolve_left hv.ne'
  refine subset_antisymm ?_ fun d hd ↦ ?_
  · exact (affineSpan_le (k := ℝ) (V := X) (P := X) (Q := S.toAffineSubspace)).2 hsub
  · let φ : X → ℝ := fun x' ↦ P.lagrangian x' y μ lam
    have htop := ((P.upperProgram φ).hasLICQ_iff_range_eq_top x).1
      ((P.hasUpperLICQ_iff_upperProgram φ x).1 hlicq)
    let target : ιH ⊕ {i : ιG // (P.upperProgram φ).ineqCon i x = 0} → ℝ :=
      Sum.elim (fun _ ↦ 0) (fun i ↦ if 0 < v i.1 then 0 else 1)
    obtain ⟨d₀, hd₀⟩ : target ∈ (ContinuousLinearMap.pi
        (Sum.elim (fun j : ιH ↦ fderiv ℝ ((P.upperProgram φ).eqCon j) x)
          (fun i : {i : ιG // (P.upperProgram φ).ineqCon i x = 0} ↦
            fderiv ℝ ((P.upperProgram φ).ineqCon i.1) x))).range := by
      rw [htop]; trivial
    change ContinuousLinearMap.pi
        (Sum.elim (fun j : ιH ↦ fderiv ℝ ((P.upperProgram φ).eqCon j) x)
          (fun i : {i : ιG // (P.upperProgram φ).ineqCon i x = 0} ↦
            fderiv ℝ ((P.upperProgram φ).ineqCon i.1) x)) d₀ = target at hd₀
    have hd₀_H : ∀ j : ιH, fderiv ℝ (P.upperEq j) x d₀ = 0 := fun j ↦ by
      have h1 := congr_fun hd₀ (.inl j)
      rw [ContinuousLinearMap.pi_apply, Sum.elim_inl,
        show (P.upperProgram φ).eqCon j = P.upperEq j from funext (P.upperProgram_eqCon φ j)] at h1
      simpa [target] using h1
    have hd₀_G : ∀ i ∈ P.upperActive x,
        fderiv ℝ (P.upperIneq i) x d₀ = if 0 < v i then 0 else -1 := fun i hi ↦ by
      have hi' : (P.upperProgram φ).ineqCon i x = 0 := by simpa using hi
      have h1 := congr_fun hd₀ (.inr ⟨i, hi'⟩)
      rw [ContinuousLinearMap.pi_apply, Sum.elim_inr] at h1
      have hneg : fderiv ℝ ((P.upperProgram φ).ineqCon i) x = -fderiv ℝ (P.upperIneq i) x := by
        change fderiv ℝ (fun z ↦ -P.upperIneq i z) x = _; exact fderiv_fun_neg
      rw [hneg, neg_apply] at h1
      dsimp [target] at h1
      split_ifs at h1 ⊢ <;> linarith
    have hL_of_S : ∀ w : X, w ∈ S → fderiv ℝ φ x w = 0 := fun w hw ↦ by
      have hstat := congr_arg (fun L : StrongDual ℝ X ↦ L w) hkkt.2.2.2
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at hstat
      have hHu : ∑ j : ιH, u j * fderiv ℝ (P.upperEq j) x w = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hw.1 j, mul_zero]
      have hGv : ∑ i : ιG, v i * fderiv ℝ (P.upperIneq i) x w = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i ∈ P.upperActive x
          · by_cases hv : 0 < v i
            · rw [hw.2 i hi hv, mul_zero]
            · have hv0 : v i = 0 := le_antisymm (not_lt.1 hv) (hkkt.2.1 i)
              rw [hv0, zero_mul]
          · rw [hv_inact i hi, zero_mul]
      change fderiv ℝ φ x w + _ + _ = 0 at hstat; linarith
    have hd₀_S : d₀ ∈ S := ⟨hd₀_H, fun i hi hv ↦ by simp [hd₀_G i hi, hv]⟩
    have h0C : (0 : X) ∈ P.upperCriticalCone x y μ lam :=
      ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, by simp⟩
    have hd₀C : d₀ ∈ P.upperCriticalCone x y μ lam :=
      ⟨hd₀_H, fun i hi ↦ by rw [hd₀_G i hi]; split_ifs <;> norm_num, (hL_of_S d₀ hd₀_S).le⟩
    let M : ℝ := 1 + ∑ i : ιG, |fderiv ℝ (P.upperIneq i) x d|
    have hM_pos : 0 < M := by positivity
    let t : ℝ := M⁻¹
    have ht : 0 < t := inv_pos.2 hM_pos
    have hdtC : d₀ + t • d ∈ P.upperCriticalCone x y μ lam := by
      refine ⟨fun j ↦ by simp [hd₀_H j, hd.1 j], fun i hi ↦ ?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul, hd₀_G i hi]
        by_cases hv : 0 < v i
        · simp [hv, hd.2 i hi hv]
        · simp only [hv, ↓reduceIte]
          have hle : |fderiv ℝ (P.upperIneq i) x d| ≤ M := by
            have hmem := Finset.single_le_sum (fun k _ ↦ abs_nonneg (fderiv ℝ (P.upperIneq k) x d))
              (Finset.mem_univ i)
            linarith
          have hmul : t * fderiv ℝ (P.upperIneq i) x d ≤ 1 := by
            calc t * fderiv ℝ (P.upperIneq i) x d
                ≤ t * |fderiv ℝ (P.upperIneq i) x d| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
              _ ≤ t * M := mul_le_mul_of_nonneg_left hle ht.le
              _ = 1 := inv_mul_cancel₀ hM_pos.ne'
          linarith
      · exact (hL_of_S (d₀ + t • d) (S.add_mem hd₀_S (S.smul_mem t hd))).le
    let A := affineSpan ℝ (P.upperCriticalCone x y μ lam)
    have h0A : (0 : X) ∈ A := subset_affineSpan ℝ _ h0C
    have hd₀A : d₀ ∈ A := subset_affineSpan ℝ _ hd₀C
    have hdtA : d₀ + t • d ∈ A := subset_affineSpan ℝ _ hdtC
    have hdir : t • d ∈ A.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hdtA hd₀A
    have hd_dir : d ∈ A.direction := by
      simpa [inv_smul_smul₀ ht.ne'] using A.direction.smul_mem t⁻¹ hdir
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hd_dir h0A

/-- **Upper JUC implies Property A**: under `HasUpperStrictCompl`, `affineSpan ℝ C(x*) = C(x*)`,
so upper-level SSOSC on `C(x*)` gives strict positivity of the reduced Schur Hessian on
`\mathrm{Aff}\, C(x*) \setminus \{0\}`. -/
theorem ConstrainedMinimax.HasUpperJUC.hasPropertyA {n m : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ιH ιG ιh ιg)
    {x : EuclideanSpace ℝ (Fin n)} {u : ιH → ℝ} {v : ιG → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hjuc : P.HasUpperJUC x u v y μ lam) : P.HasPropertyA x u v y μ lam := by
  rcases hjuc with ⟨hkkt, hlicq, hsc, hlow, hssosc⟩
  refine ⟨hkkt, hlicq, hlow, fun d hd_aff hd_ne ↦ ?_⟩
  rw [affineSpan_upperCriticalCone_eq P hkkt hlicq] at hd_aff
  have hv_inact : ∀ i : ιG, i ∉ P.upperActive x → v i = 0 := fun i hi ↦
    (mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_right (P.mem_upperActive_iff.not.1 hi)
  have hd_cone : d ∈ P.upperCriticalCone x y μ lam := by
    refine ⟨hd_aff.1, fun i hi ↦ ?_, ?_⟩
    · have hv_pos : 0 < v i := by linarith [hsc i hi, P.mem_upperActive_iff.1 hi]
      exact (hd_aff.2 i hi hv_pos).le
    · have hstat := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) hkkt.2.2.2
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at hstat
      have hHu : ∑ j : ιH, u j * fderiv ℝ (P.upperEq j) x d = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hd_aff.1 j, mul_zero]
      have hGv : ∑ i : ιG, v i * fderiv ℝ (P.upperIneq i) x d = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hi : i ∈ P.upperActive x
          · have hv_pos : 0 < v i := by linarith [hsc i hi, P.mem_upperActive_iff.1 hi]
            rw [hd_aff.2 i hi hv_pos, mul_zero]
          · rw [hv_inact i hi, zero_mul]
      linarith
  exact hssosc d hd_cone hd_ne

end AffineCriticalCone

/-! ### 2. Linearized Operators and Smooth Kojima Branches -/

private lemma pd_ext {X Y ιH ιG ιh ιg : Type*} {a b : PrimalDual X Y ιH ιG ιh ιg}
    (hx : a.1.1 = b.1.1) (hu : a.1.2.1 = b.1.2.1) (hw : a.1.2.2 = b.1.2.2)
    (hy : a.2.1 = b.2.1) (hμ : a.2.2.1 = b.2.2.1) (hξ : a.2.2.2 = b.2.2.2) : a = b :=
  Prod.ext (Prod.ext hx (Prod.ext hu hw)) (Prod.ext hy (Prod.ext hμ hξ))

section LinearOperators

variable {X Y ιH ιG ιh ιg : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

private noncomputable def pdCLM
    (f : PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (c : ℝ) (a : PrimalDual X Y ιH ιG ιh ιg), f (c • a) = c • f a)
    (hcont : Continuous f) :
    PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg where
  toFun := f
  map_add' := hadd
  map_smul' := hsmul
  cont := hcont

private lemma continuous_sum_univ {Z M ι : Type*} [TopologicalSpace Z] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] [Fintype ι]
    {f : ι → Z → M} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun z ↦ ∑ i : ι, f i z) := by
  classical
  have haux : ∀ s : Finset ι, Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z :=
        funext fun z ↦ Finset.sum_insert ha
      rw [heq]; exact (hf a).add ih
  exact haux Finset.univ

private lemma continuous_sum_pi_smul {Z E ι : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {g : Z → ι → ℝ} (hg : ∀ k : ι, Continuous (fun z ↦ g z k)) (v : ι → E) :
    Continuous (fun z ↦ ∑ k : ι, g z k • v k) :=
  continuous_sum_univ fun k ↦ (hg k).smul continuous_const

private noncomputable def maskProjCLM [DecidableEq ιG] [DecidableEq ιg]
    (β : Finset ιG) (α : Finset ιg) :
    PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
  pdCLM (fun d ↦ ((d.1.1, d.1.2.1, fun i ↦ if i ∈ β then d.1.2.2 i else 0),
      (d.2.1, d.2.2.1, fun j ↦ if j ∈ α then d.2.2.2 j else 0)))
    (fun _ _ ↦ pd_ext rfl rfl (funext fun _ ↦ by simp; split_ifs <;> ring) rfl rfl
      (funext fun _ ↦ by simp; split_ifs <;> ring))
    (fun _ _ ↦ pd_ext rfl rfl (funext fun _ ↦ by simp) rfl rfl (funext fun _ ↦ by simp))
    (by
      have hw : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_fst)
      have hξ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      refine ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_pi fun i ↦ by
            by_cases hi : i ∈ β
            · simp only [hi, ↓reduceIte]; exact (continuous_apply i).comp hw
            · simp only [hi, ↓reduceIte]; exact continuous_const))).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
            (continuous_pi fun j ↦ by
              by_cases hj : j ∈ α
              · simp only [hj, ↓reduceIte]; exact (continuous_apply j).comp hξ
              · simp only [hj, ↓reduceIte]; exact continuous_const))))

private noncomputable def maskShiftCLM [DecidableEq ιG] [DecidableEq ιg]
    (β : Finset ιG) (α : Finset ιg) :
    PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
  pdCLM (fun d ↦ (((0 : X), (0 : ιH → ℝ), fun i ↦ -(if i ∈ β then 0 else d.1.2.2 i)),
      ((0 : Y), (0 : ιh → ℝ), fun j ↦ if j ∈ α then 0 else d.2.2.2 j)))
    (fun _ _ ↦ pd_ext (by simp) (by simp) (funext fun _ ↦ by simp; split_ifs <;> ring)
      (by simp) (by simp) (funext fun _ ↦ by simp; split_ifs <;> ring))
    (fun _ _ ↦ pd_ext (by simp) (by simp) (funext fun _ ↦ by simp)
      (by simp) (by simp) (funext fun _ ↦ by simp))
    (by
      have hw : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_fst)
      have hξ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      refine (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun i ↦ by
        by_cases hi : i ∈ β
        · simp only [hi, ↓reduceIte, neg_zero]; exact continuous_const
        · simp only [hi, ↓reduceIte]; exact ((continuous_apply i).comp hw).neg))).prodMk
        (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun j ↦ by
          by_cases hj : j ∈ α
          · simp only [hj, ↓reduceIte]; exact continuous_const
          · simp only [hj, ↓reduceIte]; exact (continuous_apply j).comp hξ))))

/-- Linearization `D\mathcal{H}(x, u, v, y, \mu, \lambda)` of `ConstrainedMinimax.genEqMap`
for arbitrary normed inner-product spaces `X, Y`. -/
noncomputable def ConstrainedMinimax.genEqLinear (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
  let Lxx : X →L[ℝ] StrongDual ℝ X := fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦
    P.lagrangian z y μ lam) x') x
  let Lxy : Y →L[ℝ] StrongDual ℝ X := fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦
    P.lagrangian x' y' μ lam) x) y
  let Lyx : X →L[ℝ] StrongDual ℝ Y := fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦
    P.lagrangian x' y' μ lam) y) x
  let Lyy : Y →L[ℝ] StrongDual ℝ Y := fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦
    P.lagrangian x z μ lam) y') y
  let H2 : ιH → X →L[ℝ] StrongDual ℝ X := fun j ↦ fderiv ℝ (fderiv ℝ (P.upperEq j)) x
  let G2 : ιG → X →L[ℝ] StrongDual ℝ X := fun i ↦ fderiv ℝ (fderiv ℝ (P.upperIneq i)) x
  let L1 : PrimalDual X Y ιH ιG ιh ιg → StrongDual ℝ X := fun d ↦
    Lxx d.1.1 + Lxy d.2.1 +
      (∑ i : ιh, d.2.2.1 i • fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x) -
      (∑ j : ιg, d.2.2.2 j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x) +
      (∑ j : ιH, u j • H2 j d.1.1) + (∑ j : ιH, d.1.2.1 j • fderiv ℝ (P.upperEq j) x) +
      (∑ i : ιG, v i • G2 i d.1.1) + (∑ i : ιG, d.1.2.2 i • fderiv ℝ (P.upperIneq i) x)
  let L2 : PrimalDual X Y ιH ιG ιh ιg → StrongDual ℝ Y := fun d ↦
    Lyx d.1.1 + Lyy d.2.1 +
      (∑ i : ιh, d.2.2.1 i • fderiv ℝ (P.lowerEq i x) y) -
      (∑ j : ιg, d.2.2.2 j • fderiv ℝ (P.lowerIneq j x) y)
  pdCLM
    (fun d ↦ (((InnerProductSpace.toDual ℝ X).symm (L1 d),
        fun j ↦ fderiv ℝ (P.upperEq j) x d.1.1,
        fun i ↦ -fderiv ℝ (P.upperIneq i) x d.1.1),
      ((InnerProductSpace.toDual ℝ Y).symm (L2 d),
        fun i ↦ fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x d.1.1 + fderiv ℝ (P.lowerEq i x) y d.2.1,
        fun j ↦ -(fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x d.1.1 +
          fderiv ℝ (P.lowerIneq j x) y d.2.1))))
    (fun a b ↦ by
      have hL1 : L1 (a + b) = L1 a + L1 b := by
        ext z
        simp only [L1, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul, smul_add,
          Finset.sum_add_distrib, add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul]
        ring
      have hL2 : L2 (a + b) = L2 a + L2 b := by
        ext z
        simp only [L2, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib, add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul]
        ring
      exact pd_ext (by simp [hL1, map_add]) (funext fun _ ↦ map_add ..)
        (funext fun _ ↦ by simp [map_add]; ring) (by simp [hL2, map_add])
        (funext fun _ ↦ by simp [map_add]; ring) (funext fun _ ↦ by simp [map_add]; ring))
    (fun c a ↦ by
      have hL1 : L1 (c • a) = c • L1 a := by
        ext z
        simp only [L1, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
          mul_smul, smul_comm _ c, ← Finset.smul_sum, add_apply, sub_apply,
          FunLike.coe_sum, Finset.sum_apply, smul_apply]
        ring
      have hL2 : L2 (c • a) = c • L2 a := by
        ext z
        simp only [L2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
          mul_smul, ← Finset.smul_sum, add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply]
        ring
      exact pd_ext (by simp [hL1, map_smul]) (funext fun _ ↦ by simp [map_smul])
        (funext fun _ ↦ by simp [map_smul]) (by simp [hL2, map_smul])
        (funext fun _ ↦ by simp [map_smul]; ring) (funext fun _ ↦ by simp [map_smul]; ring))
    (by
      have hx : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.1 :=
        continuous_fst.comp continuous_fst
      have hu : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_fst)
      have hw : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_fst)
      have hy : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.1 :=
        continuous_fst.comp continuous_snd
      have hμ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      have hξ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      have hL1c : Continuous L1 :=
        ((((((((Lxx.continuous.comp hx).add (Lxy.continuous.comp hy)).add
          (continuous_sum_pi_smul (fun i ↦ (continuous_apply i).comp hμ) _)).sub
          (continuous_sum_pi_smul (fun j ↦ (continuous_apply j).comp hξ) _)).add
          (continuous_sum_univ fun j ↦ ((H2 j).continuous.comp hx).const_smul (u j))).add
          (continuous_sum_pi_smul (fun j ↦ (continuous_apply j).comp hu) _)).add
          (continuous_sum_univ fun i ↦ ((G2 i).continuous.comp hx).const_smul (v i))).add
          (continuous_sum_pi_smul (fun i ↦ (continuous_apply i).comp hw) _))
      have hL2c : Continuous L2 :=
        (((Lyx.continuous.comp hx).add (Lyy.continuous.comp hy)).add
          (continuous_sum_pi_smul (fun i ↦ (continuous_apply i).comp hμ) _)).sub
          (continuous_sum_pi_smul (fun j ↦ (continuous_apply j).comp hξ) _)
      refine (((InnerProductSpace.toDual ℝ X).symm.continuous.comp hL1c).prodMk
        ((continuous_pi fun j ↦ (fderiv ℝ (P.upperEq j) x).continuous.comp hx).prodMk
          (continuous_pi fun i ↦
            ((fderiv ℝ (P.upperIneq i) x).continuous.comp hx).neg))).prodMk
        (((InnerProductSpace.toDual ℝ Y).symm.continuous.comp hL2c).prodMk
          ((continuous_pi fun i ↦
            ((fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x).continuous.comp hx).add
              ((fderiv ℝ (P.lowerEq i x) y).continuous.comp hy)).prodMk
            (continuous_pi fun j ↦
              (((fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x).continuous.comp hx).add
                ((fderiv ℝ (P.lowerIneq j x) y).continuous.comp hy)).neg))))

/-- Linearized Kojima operator at `(x, u, v, y, μ, lam)` with active lower set `α` and upper
complementarity weights `wgt : ιG → ℝ`. -/
noncomputable def ConstrainedMinimax.kojimaLinear [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (α : Finset ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) (wgt : ιG → ℝ) :
    PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
  let proj : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
    pdCLM (fun d ↦ ((d.1.1, d.1.2.1, fun i ↦ wgt i * d.1.2.2 i),
        (d.2.1, d.2.2.1, fun j ↦ if j ∈ α then d.2.2.2 j else 0)))
      (fun _ _ ↦ pd_ext rfl rfl (funext fun _ ↦ by simp; ring) rfl rfl
        (funext fun _ ↦ by simp; split_ifs <;> ring))
      (fun _ _ ↦ pd_ext rfl rfl (funext fun _ ↦ by simp; ring) rfl rfl
        (funext fun _ ↦ by simp))
      (by
        have hw : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_fst)
        have hξ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_snd)
        refine ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp hw)))).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
              (continuous_pi fun j ↦ by
                by_cases hj : j ∈ α
                · simp only [hj, ↓reduceIte]; exact (continuous_apply j).comp hξ
                · simp only [hj, ↓reduceIte]; exact continuous_const))))
  let shift : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg :=
    pdCLM (fun d ↦ (((0 : X), (0 : ιH → ℝ), fun i ↦ -((1 - wgt i) * d.1.2.2 i)),
        ((0 : Y), (0 : ιh → ℝ), fun j ↦ if j ∈ α then 0 else d.2.2.2 j)))
      (fun _ _ ↦ pd_ext (by simp) (by simp) (funext fun _ ↦ by simp; ring) (by simp) (by simp)
        (funext fun _ ↦ by simp; split_ifs <;> ring))
      (fun _ _ ↦ pd_ext (by simp) (by simp) (funext fun _ ↦ by simp; ring) (by simp) (by simp)
        (funext fun _ ↦ by simp))
      (by
        have hw : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_fst)
        have hξ : Continuous fun d : PrimalDual X Y ιH ιG ιh ιg ↦ d.2.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_snd)
        refine (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun i ↦
          (continuous_const.mul ((continuous_apply i).comp hw)).neg))).prodMk
          (continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun j ↦ by
            by_cases hj : j ∈ α
            · simp only [hj, ↓reduceIte]; exact continuous_const
            · simp only [hj, ↓reduceIte]; exact (continuous_apply j).comp hξ))))
  flipUpperIneq.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((P.genEqLinear x u v y μ lam).comp proj) + shift

/-- Definitional expansion of `ConstrainedMinimax.kojimaLinear` on each primal-dual component. -/
theorem ConstrainedMinimax.kojimaLinear_apply [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (α : Finset ιg)
    (x : X) (u : ιH → ℝ) (v : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) (wgt : ιG → ℝ)
    (d : PrimalDual X Y ιH ιG ιh ιg) :
    P.kojimaLinear α x u v y μ lam wgt d =
      (((InnerProductSpace.toDual ℝ X).symm
          (fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lagrangian z y μ lam) x') x d.1.1 +
            fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y d.2.1 +
            (∑ i : ιh, d.2.2.1 i • fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x) -
            (∑ j ∈ α, d.2.2.2 j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x) +
            (∑ j : ιH, u j • fderiv ℝ (fderiv ℝ (P.upperEq j)) x d.1.1) +
            (∑ j : ιH, d.1.2.1 j • fderiv ℝ (P.upperEq j) x) +
            (∑ i : ιG, v i • fderiv ℝ (fderiv ℝ (P.upperIneq i)) x d.1.1) +
            (∑ i : ιG, (wgt i * d.1.2.2 i) • fderiv ℝ (P.upperIneq i) x)),
        fun j ↦ fderiv ℝ (P.upperEq j) x d.1.1,
        fun i ↦ fderiv ℝ (P.upperIneq i) x d.1.1 - (1 - wgt i) * d.1.2.2 i),
       ((InnerProductSpace.toDual ℝ Y).symm
          (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x d.1.1 +
            fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y d.2.1 +
            (∑ i : ιh, d.2.2.1 i • fderiv ℝ (P.lowerEq i x) y) -
            (∑ j ∈ α, d.2.2.2 j • fderiv ℝ (P.lowerIneq j x) y)),
        fun i ↦ fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x d.1.1 + fderiv ℝ (P.lowerEq i x) y d.2.1,
        fun j ↦ -(fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x d.1.1 +
          fderiv ℝ (P.lowerIneq j x) y d.2.1) + if j ∈ α then 0 else d.2.2.2 j)) := by
  have hsub (f : ιg → StrongDual ℝ X) :
      (∑ j : ιg, (if j ∈ α then d.2.2.2 j else 0) • f j) = ∑ j ∈ α, d.2.2.2 j • f j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ α),
        (if j ∈ α then d.2.2.2 j else 0) • f j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hsubY (f : ιg → StrongDual ℝ Y) :
      (∑ j : ιg, (if j ∈ α then d.2.2.2 j else 0) • f j) = ∑ j ∈ α, d.2.2.2 j • f j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ α),
        (if j ∈ α then d.2.2.2 j else 0) • f j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  dsimp only [ConstrainedMinimax.kojimaLinear, ConstrainedMinimax.genEqLinear, pdCLM]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, hsub, hsubY]
  exact pd_ext (by simp) (funext fun _ ↦ by simp)
    (funext fun _ ↦ by simp [sub_eq_add_neg]) (by simp) (funext fun _ ↦ by simp)
    (funext fun _ ↦ by simp)

/-- Smooth local Kojima branch `F_{\beta,\alpha}` replacing `posPart`/`negPart` by indicator
masks on `β : Finset ιG` and `α : Finset ιg`. -/
noncomputable def ConstrainedMinimax.kojimaSmooth [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (β : Finset ιG) (α : Finset ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) : PrimalDual X Y ιH ιG ιh ιg :=
  flipUpperIneq (P.genEqMap ((z.1.1, z.1.2.1, fun i ↦ if i ∈ β then z.1.2.2 i else 0),
      (z.2.1, z.2.2.1, fun j ↦ if j ∈ α then z.2.2.2 j else 0))) +
    ineqPad (-fun i ↦ if i ∈ β then 0 else z.1.2.2 i) (fun j ↦ if j ∈ α then 0 else z.2.2.2 j)

/-- Under strict sign agreement on `(β, α)` for `w` and `ξ`, `P.kojimaMap` coincides with
`P.kojimaSmooth β α`. -/
theorem ConstrainedMinimax.kojimaMap_eq_kojimaSmooth [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (β : Finset ιG) (α : Finset ιg)
    {z : PrimalDual X Y ιH ιG ιh ιg}
    (hw : (∀ i ∈ β, 0 ≤ z.1.2.2 i) ∧ (∀ i ∉ β, z.1.2.2 i ≤ 0))
    (hξ : (∀ j ∈ α, 0 ≤ z.2.2.2 j) ∧ (∀ j ∉ α, z.2.2.2 j ≤ 0)) :
    P.kojimaMap z = P.kojimaSmooth β α z := by
  have hpw : posPart z.1.2.2 = fun i ↦ if i ∈ β then z.1.2.2 i else 0 := funext fun i ↦ by
    by_cases hi : i ∈ β <;> simp [posPart_apply, hi, hw.1, hw.2]
  have hnw : negPart z.1.2.2 = fun i ↦ if i ∈ β then 0 else z.1.2.2 i := funext fun i ↦ by
    by_cases hi : i ∈ β <;> simp [negPart_apply, hi, hw.1, hw.2]
  have hpξ : posPart z.2.2.2 = fun j ↦ if j ∈ α then z.2.2.2 j else 0 := funext fun j ↦ by
    by_cases hj : j ∈ α <;> simp [posPart_apply, hj, hξ.1, hξ.2]
  have hnξ : negPart z.2.2.2 = fun j ↦ if j ∈ α then 0 else z.2.2.2 j := funext fun j ↦ by
    by_cases hj : j ∈ α <;> simp [negPart_apply, hj, hξ.1, hξ.2]
  rw [kojimaMap_eq_flipUpperIneq_genEqMap_add, ConstrainedMinimax.kojimaSmooth, projPos_def,
    hpw, hnw, hpξ, hnξ]

end LinearOperators

private lemma hasFDerivAt_fst_fderiv_eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {x : X} {y : Y}
    (hF : ContDiffAt ℝ 2 F (x, y)) :
    HasFDerivAt (fun q : X × Y ↦ fderiv ℝ (fun x' ↦ F (x', q.2)) q.1)
      (ContinuousLinearMap.coprod
        (fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ F (z, y)) x') x)
        (fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ F (x', y')) x) y)) (x, y) := by
  let Fx : X × Y → StrongDual ℝ X := fun q ↦ fderiv ℝ (fun x' ↦ F (x', q.2)) q.1
  have hFx_cd : ContDiffAt ℝ 1 Fx (x, y) := contDiffAt_fst_fderiv hF le_rfl
  have hFx_fd := (hFx_cd.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : fderiv ℝ Fx (x, y) ∘L ContinuousLinearMap.inl ℝ X Y =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ F (z, y)) x') x := by
    change fderiv ℝ Fx (x, y) ∘L ContinuousLinearMap.inl ℝ X Y =
      fderiv ℝ (Fx ∘ fun x' ↦ (x', y)) x
    exact (hFx_fd.comp x (hasFDerivAt_prodMk_left x y)).fderiv.symm
  have h2 : fderiv ℝ Fx (x, y) ∘L ContinuousLinearMap.inr ℝ X Y =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ F (x', y')) x) y := by
    change fderiv ℝ Fx (x, y) ∘L ContinuousLinearMap.inr ℝ X Y = fderiv ℝ (Fx ∘ Prod.mk x) y
    exact (hFx_fd.comp y (hasFDerivAt_prodMk_right x y)).fderiv.symm
  refine hFx_fd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hp : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hp, map_add]
  have h1' := congr_arg (fun L : X →L[ℝ] StrongDual ℝ X ↦ L p.1) h1
  have h2' := congr_arg (fun L : Y →L[ℝ] StrongDual ℝ X ↦ L p.2) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1' h2'
  rw [h1', h2']; simp

private lemma hasFDerivAt_snd_fderiv_eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X × Y → ℝ} {x : X} {y : Y}
    (hF : ContDiffAt ℝ 2 F (x, y)) :
    HasFDerivAt (fun q : X × Y ↦ fderiv ℝ (fun y' ↦ F (q.1, y')) q.2)
      (ContinuousLinearMap.coprod
        (fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y) x)
        (fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ F (x, z)) y') y)) (x, y) := by
  let Fy : X × Y → StrongDual ℝ Y := fun q ↦ fderiv ℝ (fun y' ↦ F (q.1, y')) q.2
  have hFy_cd : ContDiffAt ℝ 1 Fy (x, y) := hF.fderiv_slice le_rfl
  have hFy_fd := (hFy_cd.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : fderiv ℝ Fy (x, y) ∘L ContinuousLinearMap.inl ℝ X Y =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ F (x', y')) y) x := by
    change fderiv ℝ Fy (x, y) ∘L ContinuousLinearMap.inl ℝ X Y =
      fderiv ℝ (Fy ∘ fun x' ↦ (x', y)) x
    exact (hFy_fd.comp x (hasFDerivAt_prodMk_left x y)).fderiv.symm
  have h2 : fderiv ℝ Fy (x, y) ∘L ContinuousLinearMap.inr ℝ X Y =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ F (x, z)) y') y := by
    change fderiv ℝ Fy (x, y) ∘L ContinuousLinearMap.inr ℝ X Y = fderiv ℝ (Fy ∘ Prod.mk x) y
    exact (hFy_fd.comp y (hasFDerivAt_prodMk_right x y)).fderiv.symm
  refine hFy_fd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hp : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hp, map_add]
  have h1' := congr_arg (fun L : X →L[ℝ] StrongDual ℝ Y ↦ L p.1) h1
  have h2' := congr_arg (fun L : Y →L[ℝ] StrongDual ℝ Y ↦ L p.2) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1' h2'
  rw [h1', h2']; simp

section LinearOperators

variable {X Y ιH ιG ιh ιg : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Fréchet differentiability of `P.genEqMap` with derivative `P.genEqLinear` under `$C^2$` data. -/
theorem hasFDerivAt_genEqMap (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (x, y))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) x)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) x) :
    HasFDerivAt P.genEqMap (P.genEqLinear x u v y μ lam) ((x, u, v), (y, μ, lam)) := by
  let z₀ : PrimalDual X Y ιH ιG ιh ιg := ((x, u, v), (y, μ, lam))
  let px : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] X :=
    ContinuousLinearMap.fst ℝ X ((ιH → ℝ) × (ιG → ℝ)) |>.comp
      (ContinuousLinearMap.fst ℝ _ _)
  let pu : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] (ιH → ℝ) :=
    ContinuousLinearMap.fst ℝ (ιH → ℝ) (ιG → ℝ) |>.comp
      ((ContinuousLinearMap.snd ℝ X _).comp (ContinuousLinearMap.fst ℝ _ _))
  let pv : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] (ιG → ℝ) :=
    ContinuousLinearMap.snd ℝ (ιH → ℝ) (ιG → ℝ) |>.comp
      ((ContinuousLinearMap.snd ℝ X _).comp (ContinuousLinearMap.fst ℝ _ _))
  let py : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] Y :=
    ContinuousLinearMap.fst ℝ Y ((ιh → ℝ) × (ιg → ℝ)) |>.comp
      (ContinuousLinearMap.snd ℝ _ _)
  let pμ : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] (ιh → ℝ) :=
    ContinuousLinearMap.fst ℝ (ιh → ℝ) (ιg → ℝ) |>.comp
      ((ContinuousLinearMap.snd ℝ Y _).comp (ContinuousLinearMap.snd ℝ _ _))
  let plam : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] (ιg → ℝ) :=
    ContinuousLinearMap.snd ℝ (ιh → ℝ) (ιg → ℝ) |>.comp
      ((ContinuousLinearMap.snd ℝ Y _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pxy : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] X × Y := px.prod py
  have hpxy_t : Tendsto pxy (𝓝 z₀) (𝓝 (x, y)) := pxy.continuous.continuousAt.tendsto
  have hxy_ev : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (z.1.1, z.2.1) ∧
      (∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (z.1.1, z.2.1)) ∧
      (∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (z.1.1, z.2.1)) :=
    hpxy_t.eventually ((hobj.eventually (by simp)).and
      ((Filter.eventually_all.2 fun i ↦ (hlowerEq i).eventually (by simp)).and
        (Filter.eventually_all.2 fun j ↦ (hlowerIneq j).eventually (by simp))))
  have hLx_eq : (fun z : PrimalDual X Y ιH ιG ιh ιg ↦
      fderiv ℝ (fun x' ↦ P.lagrangian x' z.2.1 z.2.2.1 z.2.2.2) z.1.1) =ᶠ[𝓝 z₀] fun z ↦
      fderiv ℝ (fun x' ↦ P.obj x' z.2.1) z.1.1 +
        (∑ i : ιh, z.2.2.1 i • fderiv ℝ (fun x' ↦ P.lowerEq i x' z.2.1) z.1.1) -
        (∑ j : ιg, z.2.2.2 j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' z.2.1) z.1.1) :=
    hxy_ev.mono fun z hz ↦ by
      have hf1 : DifferentiableAt ℝ (fun x' ↦ P.obj x' z.2.1) z.1.1 :=
        (hz.1.comp z.1.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
      have hh1 : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerEq i x' z.2.1) z.1.1 := fun i ↦
        ((hz.2.1 i).comp z.1.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          two_ne_zero
      have hg1 : ∀ j, DifferentiableAt ℝ (fun x' ↦ P.lowerIneq j x' z.2.1) z.1.1 := fun j ↦
        ((hz.2.2 j).comp z.1.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          two_ne_zero
      dsimp only
      rw [show (fun x' ↦ P.lagrangian x' z.2.1 z.2.2.1 z.2.2.2) = fun x' ↦ P.obj x' z.2.1 +
          (∑ i : ιh, z.2.2.1 i * P.lowerEq i x' z.2.1) -
          (∑ j : ιg, z.2.2.2 j * P.lowerIneq j x' z.2.1) from
        funext fun x' ↦ P.lagrangian_apply ..]
      exact fderiv_combo _ _ _ z.2.2.1 z.2.2.2 z.1.1 hf1 hh1 hg1
  have hLy_eq : (fun z : PrimalDual X Y ιH ιG ιh ιg ↦
      fderiv ℝ (fun y' ↦ P.lagrangian z.1.1 y' z.2.2.1 z.2.2.2) z.2.1) =ᶠ[𝓝 z₀] fun z ↦
      fderiv ℝ (P.obj z.1.1) z.2.1 +
        (∑ i : ιh, z.2.2.1 i • fderiv ℝ (P.lowerEq i z.1.1) z.2.1) -
        (∑ j : ιg, z.2.2.2 j • fderiv ℝ (P.lowerIneq j z.1.1) z.2.1) :=
    hxy_ev.mono fun z hz ↦ by
      obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hz.1 hz.2.1 hz.2.2
      exact fderiv_y_lagrangian P z.1.1 z.2.1 z.2.2.1 z.2.2.2 h1 h2 h3
  have hLx_fd := (((hasFDerivAt_fst_fderiv_eval hobj).comp z₀ pxy.hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) i).comp pμ).hasFDerivAt.smul
        ((hasFDerivAt_fst_fderiv_eval (hlowerEq i)).comp z₀ pxy.hasFDerivAt))).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) j).comp plam).hasFDerivAt.smul
        ((hasFDerivAt_fst_fderiv_eval (hlowerIneq j)).comp z₀ pxy.hasFDerivAt))
  have hLy_fd := (((hasFDerivAt_snd_fderiv_eval hobj).comp z₀ pxy.hasFDerivAt).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) i).comp pμ).hasFDerivAt.smul
        ((hasFDerivAt_snd_fderiv_eval (hlowerEq i)).comp z₀ pxy.hasFDerivAt))).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) j).comp plam).hasFDerivAt.smul
        ((hasFDerivAt_snd_fderiv_eval (hlowerIneq j)).comp z₀ pxy.hasFDerivAt))
  have hLx_c := hLx_fd.congr_of_eventuallyEq hLx_eq
  have hLy_c := hLy_fd.congr_of_eventuallyEq hLy_eq
  have hLx_x : fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lagrangian z y μ lam) x') x =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.obj z y) x') x +
        (∑ i : ιh, μ i • fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lowerEq i z y) x') x) -
        (∑ j : ιg, lam j • fderiv ℝ (fun x' ↦ fderiv ℝ (fun z ↦ P.lowerIneq j z y) x') x) := by
    have hev : (fun x' ↦ fderiv ℝ (fun z ↦ P.lagrangian z y μ lam) x') =ᶠ[𝓝 x] fun x' ↦
        fderiv ℝ (fun z ↦ P.obj z y) x' +
          (∑ i : ιh, μ i • fderiv ℝ (fun z ↦ P.lowerEq i z y) x') -
          (∑ j : ιg, lam j • fderiv ℝ (fun z ↦ P.lowerIneq j z y) x') := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hobj.eventually (by simp)).and
          ((Filter.eventually_all.2 fun i ↦ (hlowerEq i).eventually (by simp)).and
            (Filter.eventually_all.2 fun j ↦ (hlowerIneq j).eventually (by simp))))] with
          x' hx'
      have hfd1 := (hx'.1.comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        two_ne_zero
      have hhd1 : ∀ i, DifferentiableAt ℝ (fun z ↦ P.lowerEq i z y) x' := fun i ↦
        ((hx'.2.1 i).comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
      have hgd1 : ∀ j, DifferentiableAt ℝ (fun z ↦ P.lowerIneq j z y) x' := fun j ↦
        ((hx'.2.2 j).comp x' (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
      rw [show (fun z ↦ P.lagrangian z y μ lam) = fun z ↦ P.obj z y +
          (∑ i : ιh, μ i * P.lowerEq i z y) - (∑ j : ιg, lam j * P.lowerIneq j z y) from
        funext fun z ↦ P.lagrangian_apply ..]
      exact fderiv_combo _ _ _ μ lam x' hfd1 hhd1 hgd1
    rw [hev.fderiv_eq]
    have h0 := (((hobj.comp x (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((((hlowerEq i).comp x (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.const_smul (μ i)
    have h2 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((((hlowerIneq j).comp x (contDiffAt_id.prodMk contDiffAt_const)).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.const_smul (lam j)
    exact ((h0.add h1).sub h2).fderiv
  have hLx_y : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) y =
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.obj x' y') x) y +
        (∑ i : ιh, μ i • fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lowerEq i x' y') x) y) -
        (∑ j : ιg, lam j • fderiv ℝ (fun y' ↦ fderiv ℝ (fun x' ↦ P.lowerIneq j x' y') x) y) := by
    have hev : (fun y' ↦ fderiv ℝ (fun x' ↦ P.lagrangian x' y' μ lam) x) =ᶠ[𝓝 y] fun y' ↦
        fderiv ℝ (fun x' ↦ P.obj x' y') x +
          (∑ i : ιh, μ i • fderiv ℝ (fun x' ↦ P.lowerEq i x' y') x) -
          (∑ j : ιg, lam j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' y') x) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        ((hobj.eventually (by simp)).and
          ((Filter.eventually_all.2 fun i ↦ (hlowerEq i).eventually (by simp)).and
            (Filter.eventually_all.2 fun j ↦ (hlowerIneq j).eventually (by simp))))] with
          y' hy'
      have hfd1 := (hy'.1.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        two_ne_zero
      have hhd1 : ∀ i, DifferentiableAt ℝ (fun x' ↦ P.lowerEq i x' y') x := fun i ↦
        ((hy'.2.1 i).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
      have hgd1 : ∀ j, DifferentiableAt ℝ (fun x' ↦ P.lowerIneq j x' y') x := fun j ↦
        ((hy'.2.2 j).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt two_ne_zero
      rw [show (fun x' ↦ P.lagrangian x' y' μ lam) = fun x' ↦ P.obj x' y' +
          (∑ i : ιh, μ i * P.lowerEq i x' y') - (∑ j : ιg, lam j * P.lowerIneq j x' y') from
        funext fun x' ↦ P.lagrangian_apply ..]
      exact fderiv_combo _ _ _ μ lam x hfd1 hhd1 hgd1
    rw [hev.fderiv_eq]
    have h0 := (((contDiffAt_fst_fderiv hobj le_rfl).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (((contDiffAt_fst_fderiv (hlowerEq i) le_rfl).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (μ i)
    have h2 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (((contDiffAt_fst_fderiv (hlowerIneq j) le_rfl).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (lam j)
    exact ((h0.add h1).sub h2).fderiv
  have hLy_x : fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) x =
      fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.obj x' y') y) x +
        (∑ i : ιh, μ i • fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lowerEq i x' y') y) x) -
        (∑ j : ιg, lam j • fderiv ℝ (fun x' ↦ fderiv ℝ (fun y' ↦ P.lowerIneq j x' y') y) x) := by
    have hev : (fun x' ↦ fderiv ℝ (fun y' ↦ P.lagrangian x' y' μ lam) y) =ᶠ[𝓝 x] fun x' ↦
        fderiv ℝ (P.obj x') y +
          (∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x') y) -
          (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x') y) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
        ((hobj.eventually (by simp)).and
          ((Filter.eventually_all.2 fun i ↦ (hlowerEq i).eventually (by simp)).and
            (Filter.eventually_all.2 fun j ↦ (hlowerIneq j).eventually (by simp))))] with
          x' hx'
      obtain ⟨h1, h2, h3⟩ := lower_differentiableAt_y P hx'.1 hx'.2.1 hx'.2.2
      exact fderiv_y_lagrangian P x' y μ lam h1 h2 h3
    rw [hev.fderiv_eq]
    have h0 := (((hobj.fderiv_slice le_rfl).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((((hlowerEq i).fderiv_slice le_rfl).comp x
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (μ i)
    have h2 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((((hlowerIneq j).fderiv_slice le_rfl).comp x
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (lam j)
    exact ((h0.add h1).sub h2).fderiv
  have hLy_y := fderiv2_y_lagrangian P x y μ lam hobj hlowerEq hlowerIneq
  have hsumH := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp pu).hasFDerivAt.smul
      ((((hupperEq j).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.comp z₀ px.hasFDerivAt)
  have hsumG := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp pv).hasFDerivAt.smul
      ((((hupperIneq i).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).hasFDerivAt.comp z₀ px.hasFDerivAt)
  have hX := (InnerProductSpace.toDual ℝ X).symm.hasFDerivAt.comp z₀
    ((hLx_c.add hsumH).add hsumG)
  have hY := (InnerProductSpace.toDual ℝ Y).symm.hasFDerivAt.comp z₀ hLy_c
  have hH := hasFDerivAt_pi.2 fun j ↦
    ((hupperEq j).differentiableAt two_ne_zero).hasFDerivAt.comp z₀ px.hasFDerivAt
  have hG := hasFDerivAt_pi.2 fun i ↦
    (((hupperIneq i).differentiableAt two_ne_zero).hasFDerivAt.comp z₀ px.hasFDerivAt).neg
  have hh := hasFDerivAt_pi.2 fun i ↦
    ((hlowerEq i).differentiableAt two_ne_zero).hasFDerivAt.comp z₀ pxy.hasFDerivAt
  have hg := hasFDerivAt_pi.2 fun j ↦
    (((hlowerIneq j).differentiableAt two_ne_zero).hasFDerivAt.comp z₀ pxy.hasFDerivAt).neg
  have hfull := ((hX.prodMk (hH.prodMk hG)).prodMk (hY.prodMk (hh.prodMk hg))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ P.genEqMap_def z)
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  have hlowerEq_xy (i : ιh) :
      fderiv ℝ (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (x, y) (d.1.1, d.2.1) =
        fderiv ℝ (fun x' ↦ P.lowerEq i x' y) x d.1.1 + fderiv ℝ (P.lowerEq i x) y d.2.1 := by
    have hd := ((hlowerEq i).differentiableAt two_ne_zero).hasFDerivAt
    have hx := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
    have hy := (hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
    have h1 := congr_arg (fun L : StrongDual ℝ X ↦ L d.1.1) hx
    have h2 := congr_arg (fun L : StrongDual ℝ Y ↦ L d.2.1) hy
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at h1 h2
    have hp : (d.1.1, d.2.1) = (d.1.1, 0) + (0, d.2.1) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hp, map_add, ← h1, ← h2]
    rfl
  have hlowerIneq_xy (j : ιg) :
      fderiv ℝ (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (x, y) (d.1.1, d.2.1) =
        fderiv ℝ (fun x' ↦ P.lowerIneq j x' y) x d.1.1 + fderiv ℝ (P.lowerIneq j x) y d.2.1 := by
    have hd := ((hlowerIneq j).differentiableAt two_ne_zero).hasFDerivAt
    have hx := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
    have hy := (hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv
    have h1 := congr_arg (fun L : StrongDual ℝ X ↦ L d.1.1) hx
    have h2 := congr_arg (fun L : StrongDual ℝ Y ↦ L d.2.1) hy
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at h1 h2
    have hp : (d.1.1, d.2.1) = (d.1.1, 0) + (0, d.2.1) :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hp, map_add, ← h1, ← h2]
    rfl
  dsimp only [ConstrainedMinimax.genEqLinear, pdCLM]
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, sub_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, pxy, px, py, pu, pv, pμ, plam, z₀]
  apply Prod.ext
  · apply Prod.ext
    · change (InnerProductSpace.toDual ℝ X).symm _ = (InnerProductSpace.toDual ℝ X).symm _
      congr 1
      rw [hLx_x, hLx_y]
      simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_add, Finset.sum_add_distrib]
      abel
    · apply Prod.ext
      · exact funext fun j ↦ by simp [ContinuousLinearMap.pi_apply]
      · exact funext fun i ↦ by simp [ContinuousLinearMap.pi_apply, neg_apply]
  · apply Prod.ext
    · change (InnerProductSpace.toDual ℝ Y).symm _ = (InnerProductSpace.toDual ℝ Y).symm _
      congr 1
      rw [hLy_x, hLy_y]
      simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        smul_add, Finset.sum_add_distrib]
      abel
    · apply Prod.ext
      · exact funext fun i ↦ by simp [ContinuousLinearMap.pi_apply, hlowerEq_xy i]
      · exact funext fun j ↦ by simp [ContinuousLinearMap.pi_apply, neg_apply, hlowerIneq_xy j]

/-- `$C^1$` regularity of `P.kojimaSmooth β α` at any `z` where `(z.1.1, z.2.1)` has `$C^2$`
problem data. -/
theorem contDiffAt_kojimaSmooth [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (β : Finset ιG) (α : Finset ιg)
    {z : PrimalDual X Y ιH ιG ιh ιg}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (z.1.1, z.2.1))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (z.1.1, z.2.1))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (z.1.1, z.2.1))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) z.1.1)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) z.1.1) :
    ContDiffAt ℝ 1 (P.kojimaSmooth β α) z := by
  let proj : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg := maskProjCLM β α
  let shift : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg := maskShiftCLM β α
  have hgen : ContDiffAt ℝ 1 P.genEqMap (proj z) :=
    contDiffAt_genEqMap P hobj hlowerEq hlowerIneq hupperEq hupperIneq
  have heq : P.kojimaSmooth β α =
      fun w ↦ flipUpperIneq (P.genEqMap (proj w)) + shift w := by
    ext w <;> rfl
  rw [heq]
  exact ((flipUpperIneq.toContinuousLinearEquiv.contDiff.contDiffAt.comp (proj z) hgen).comp z
    proj.contDiff.contDiffAt).add shift.contDiff.contDiffAt

/-- Exact Fréchet derivative of `P.kojimaSmooth β α` at `z`. -/
theorem hasFDerivAt_kojimaSmooth [DecidableEq ιG] [DecidableEq ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (β : Finset ιG) (α : Finset ιg)
    {z : PrimalDual X Y ιH ιG ιh ιg}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (z.1.1, z.2.1))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (z.1.1, z.2.1))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (z.1.1, z.2.1))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) z.1.1)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) z.1.1) :
    HasFDerivAt (P.kojimaSmooth β α)
      (P.kojimaLinear α z.1.1 z.1.2.1 (fun i ↦ if i ∈ β then z.1.2.2 i else 0)
        z.2.1 z.2.2.1 (fun j ↦ if j ∈ α then z.2.2.2 j else 0)
        (fun i ↦ if i ∈ β then 1 else 0)) z := by
  let proj : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg := maskProjCLM β α
  let shift : PrimalDual X Y ιH ιG ιh ιg →L[ℝ] PrimalDual X Y ιH ιG ιh ιg := maskShiftCLM β α
  have hgen := hasFDerivAt_genEqMap P (u := z.1.2.1) (v := fun i ↦ if i ∈ β then z.1.2.2 i else 0)
    (μ := z.2.2.1) (lam := fun j ↦ if j ∈ α then z.2.2.2 j else 0)
    hobj hlowerEq hlowerIneq hupperEq hupperIneq
  have htot := (flipUpperIneq.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    (hgen.comp z proj.hasFDerivAt)).add shift.hasFDerivAt
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [P.kojimaLinear_apply]
  have hω : ∀ i : ιG, (if i ∈ β then (1 : ℝ) else 0) * d.1.2.2 i =
      if i ∈ β then d.1.2.2 i else 0 := fun i ↦ by split_ifs <;> simp
  have hω' : ∀ i : ιG, (1 - if i ∈ β then (1 : ℝ) else 0) * d.1.2.2 i =
      if i ∈ β then 0 else d.1.2.2 i := fun i ↦ by split_ifs <;> simp
  have hsubX : (∑ j : ιg, (if j ∈ α then d.2.2.2 j else 0) • fderiv ℝ (fun x' ↦
      P.lowerIneq j x' z.2.1) z.1.1) =
      ∑ j ∈ α, d.2.2.2 j • fderiv ℝ (fun x' ↦ P.lowerIneq j x' z.2.1) z.1.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ α),
        (if j ∈ α then d.2.2.2 j else 0) • fderiv ℝ (fun x' ↦ P.lowerIneq j x' z.2.1) z.1.1 =
        0 := Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have hsubY : (∑ j : ιg, (if j ∈ α then d.2.2.2 j else 0) • fderiv ℝ (P.lowerIneq j z.1.1) z.2.1)
      = ∑ j ∈ α, d.2.2.2 j • fderiv ℝ (P.lowerIneq j z.1.1) z.2.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ α)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ α),
        (if j ∈ α then d.2.2.2 j else 0) • fderiv ℝ (P.lowerIneq j z.1.1) z.2.1 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.1 hj).2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  dsimp only [ConstrainedMinimax.genEqLinear, proj, shift, maskProjCLM, maskShiftCLM, pdCLM]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, hω, hω', hsubX, hsubY]
  exact pd_ext (by simp) (funext fun _ ↦ by simp)
    (funext fun _ ↦ by simp [sub_eq_add_neg]) (by simp) (funext fun _ ↦ by simp)
    (funext fun _ ↦ by simp)

end LinearOperators

end Papers.arxiv_2111_05680
