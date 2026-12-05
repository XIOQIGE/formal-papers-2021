module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Quantitative Banach Space Invariants $\alpha_Y(X)$, $\beta_Y(X)$, and $\theta_Y(X)$

This module formalizes the three quantitative isomorphic invariants $\alpha_Y(X)$, $\beta_Y(X)$,
and $\theta_Y(X)$ introduced in Chen, Kania, and Ruan (`arXiv:2108.03057`, Sections 1–2),
valued in `ℝ≥0∞` so that $\inf \emptyset = \infty$, together with the canonical sequence and
function spaces $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$,
$(\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}$, and $L_1([0,1])$.

## Main declarations

- `Papers.arxiv_2108_03057.Ell1EllInftySum`: the $\ell_1$-sum
  $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$.
- `Papers.arxiv_2108_03057.DyadicEll1EllInftySum`: the dyadic $\ell_1$-sum
  $(\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}$.
- `Papers.arxiv_2108_03057.L1UnitInterval`: the Lebesgue space $L_1([0,1])$.
- `Papers.arxiv_2108_03057.alpha`: the isomorphic containment invariant $\alpha_Y(X)$.
- `Papers.arxiv_2108_03057.beta`: the complemented containment invariant $\beta_Y(X)$.
- `Papers.arxiv_2108_03057.coNorm`, `Papers.arxiv_2108_03057.IsLambdaQuotientMap`: the
  surjectivity co-norm $\mathrm{co}(T)$ and $\lambda$-quotient map predicate.
- `Papers.arxiv_2108_03057.theta`: the dual-complemented quotient invariant $\theta_Y(X)$.
- `Papers.arxiv_2108_03057.beta_dual_le_theta`, `Papers.arxiv_2108_03057.theta_le_beta`:
  Equation (1.1), $\beta_{Y^*}(X^*) \le \theta_Y(X) \le \beta_Y(X)$.
- `Papers.arxiv_2108_03057.alpha_eq_one_iff`, `Papers.arxiv_2108_03057.beta_eq_one_iff`,
  `Papers.arxiv_2108_03057.theta_eq_one_iff`: $(1+\varepsilon)$-characterizations at value `1`.

## Source correspondence

- `main.tex` (Section 1, lines 148–165; Section 2, lines 203–212):
  defines $\alpha_Y(X)$, $\beta_Y(X)$, $\theta_Y(X)$, $\lambda$-quotient maps, proves
  $\beta_{Y^*}(X^*) \le \theta_Y(X) \le \beta_Y(X)$, and states the value-`1` characterizations.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_03057

/-! ### Canonical Banach spaces -/

/-- The $\ell_1$-direct sum $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$, indexed by `n : ℕ`
with `(n + 1)`-dimensional $\ell_\infty$ summands. -/
abbrev Ell1EllInftySum : Type :=
  lp (fun n : ℕ ↦ lp (fun _ : Fin (n + 1) ↦ ℝ) ⊤) 1

/-- The dyadic $\ell_1$-direct sum $Z = (\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}$. -/
abbrev DyadicEll1EllInftySum : Type :=
  lp (fun n : ℕ ↦ lp (fun _ : Fin (2 ^ n) ↦ ℝ) ⊤) 1

/-- The real Lebesgue space $L_1([0,1])$ with respect to Lebesgue measure restricted to
`unitInterval`. -/
abbrev L1UnitInterval : Type :=
  MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict unitInterval)

/-! ### Quantitative invariants $\alpha_Y(X)$, $\beta_Y(X)$, and $\theta_Y(X)$ -/

section Definitions

variable (Y X : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The quantitative isomorphic containment invariant
$\alpha_Y(X) = \inf \{ \mathrm{d}(Y, Z) : Z \text{ is a closed subspace of } X \} \in [0, \infty]$,
with $\alpha_Y(X) = \infty$ when $X$ contains no closed subspace isomorphic to $Y$. -/
noncomputable def alpha : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ (Z : Submodule ℝ X), IsClosed (Z : Set X) ∧
    Nonempty (Y ≃L[ℝ] Z) ∧ d = ENNReal.ofReal (TauCeti.banachMazurDist ℝ Y Z) }

/-- Defining formula for `alpha`. -/
theorem alpha_def :
    alpha Y X = sInf { d : ℝ≥0∞ | ∃ (Z : Submodule ℝ X), IsClosed (Z : Set X) ∧
      Nonempty (Y ≃L[ℝ] Z) ∧ d = ENNReal.ofReal (TauCeti.banachMazurDist ℝ Y Z) } :=
  rfl

/-- The quantitative complemented containment invariant
$\beta_Y(X) = \inf \{ \|A\|\|B\| : A \in \mathscr{B}(X, Y),\, B \in \mathscr{B}(Y, X),\,
A B = I_Y \} \in [0, \infty]$. -/
noncomputable def beta : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ (A : X →L[ℝ] Y) (B : Y →L[ℝ] X),
    A.comp B = ContinuousLinearMap.id ℝ Y ∧ d = ENNReal.ofReal (‖A‖ * ‖B‖) }

/-- Defining formula for `beta`. -/
theorem beta_def :
    beta Y X = sInf { d : ℝ≥0∞ | ∃ (A : X →L[ℝ] Y) (B : Y →L[ℝ] X),
      A.comp B = ContinuousLinearMap.id ℝ Y ∧ d = ENNReal.ofReal (‖A‖ * ‖B‖) } :=
  rfl

/-- The quantitative dual-complemented quotient invariant
$\theta_Y(X) = \inf \{ \|A\|\|S\| : A \in \mathscr{B}(X, Y),\, S \in \mathscr{B}(X^*, Y^*),\,
S A^* = I_{Y^*} \} \in [0, \infty]$. -/
noncomputable def theta : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ (A : X →L[ℝ] Y) (S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y),
    S.comp (ContinuousLinearMap.precomp ℝ A) = ContinuousLinearMap.id ℝ (StrongDual ℝ Y) ∧
      d = ENNReal.ofReal (‖A‖ * ‖S‖) }

/-- Defining formula for `theta`. -/
theorem theta_def :
    theta Y X = sInf { d : ℝ≥0∞ | ∃ (A : X →L[ℝ] Y) (S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y),
      S.comp (ContinuousLinearMap.precomp ℝ A) = ContinuousLinearMap.id ℝ (StrongDual ℝ Y) ∧
        d = ENNReal.ofReal (‖A‖ * ‖S‖) } :=
  rfl

end Definitions

section CoNorm

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The surjectivity co-norm $\mathrm{co}(T) = \inf \{ r \ge 0 : B_Y \subseteq
\overline{r T(B_X)} \} \in [0, \infty]$ of a bounded linear operator `T : X →L[ℝ] Y`. -/
noncomputable def coNorm (T : X →L[ℝ] Y) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r ∧
    closedBall (0 : Y) 1 ⊆ closure (r • (T '' closedBall (0 : X) 1)) }

/-- Defining formula for `coNorm`. -/
theorem coNorm_def (T : X →L[ℝ] Y) :
    coNorm T = sInf { c : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r ∧
      closedBall (0 : Y) 1 ⊆ closure (r • (T '' closedBall (0 : X) 1)) } :=
  rfl

/-- A surjective bounded linear operator `T : X →L[ℝ] Y` is a **$\lambda$-quotient map**
($\lambda \ge 1$) if `‖T‖ * coNorm T ≤ λ`. -/
def IsLambdaQuotientMap (lam : ℝ) (T : X →L[ℝ] Y) : Prop :=
  1 ≤ lam ∧ Function.Surjective T ∧ ENNReal.ofReal ‖T‖ * coNorm T ≤ ENNReal.ofReal lam

/-- Defining equivalence for `IsLambdaQuotientMap`. -/
theorem isLambdaQuotientMap_def (lam : ℝ) (T : X →L[ℝ] Y) :
    IsLambdaQuotientMap lam T ↔
      1 ≤ lam ∧ Function.Surjective T ∧ ENNReal.ofReal ‖T‖ * coNorm T ≤ ENNReal.ofReal lam :=
  Iff.rfl

/-- A norm-one surjective operator is a `1`-quotient map if and only if it is a `(1 + ε)`-quotient
map for every `ε > 0`. -/
theorem isLambdaQuotientMap_one_iff_forall {T : X →L[ℝ] Y}
    (hsurj : Function.Surjective T) (hnorm : ‖T‖ = 1) :
    IsLambdaQuotientMap 1 T ↔ ∀ ε : ℝ, 0 < ε → IsLambdaQuotientMap (1 + ε) T := by
  refine ⟨fun ⟨_, _, hle⟩ ε hε ↦ ⟨by linarith, hsurj, hle.trans ?_⟩, fun hall ↦ ?_⟩
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine ⟨le_rfl, hsurj, ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_⟩
    have h1 := (hall (δ : ℝ) (NNReal.coe_pos.mpr hδ)).2.2
    rw [hnorm, ENNReal.ofReal_one, one_mul] at h1 ⊢
    calc coNorm T ≤ ENNReal.ofReal (1 + (δ : ℝ)) := h1
      _ = 1 + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg δ), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]

end CoNorm

/-! ### Basic bounds, monotonicity, and Equation (1.1) -/

section BasicProperties

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma norm_precomp_apply_le (A : X →L[ℝ] Y) (φ : StrongDual ℝ Y) :
    ‖ContinuousLinearMap.precomp ℝ A φ‖ ≤ ‖A‖ * ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  simp only [ContinuousLinearMap.precomp_apply]
  calc ‖φ (A x)‖ ≤ ‖φ‖ * ‖A x‖ := φ.le_opNorm (A x)
    _ ≤ ‖φ‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg φ)
    _ = ‖A‖ * ‖φ‖ * ‖x‖ := by ring

/-- Upper bound on `alpha Y X` from an isomorphic closed subspace. -/
theorem alpha_le_of_equiv {W : Submodule ℝ X} (hW : IsClosed (W : Set X)) (e : Y ≃L[ℝ] W) :
    alpha Y X ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ Y W) :=
  sInf_le ⟨W, hW, ⟨e⟩, rfl⟩

/-- Upper bound on `alpha Y X` from a continuous linear isomorphism `e : Y ≃L[ℝ] W` via operator
norms `‖e‖ * ‖e⁻¹‖`. -/
theorem alpha_le_of_equiv_norm {W : Submodule ℝ X} (hW : IsClosed (W : Set X)) (e : Y ≃L[ℝ] W) :
    alpha Y X ≤ ENNReal.ofReal (‖(e : Y →L[ℝ] W)‖ * ‖(e.symm : W →L[ℝ] Y)‖) :=
  (alpha_le_of_equiv hW e).trans (ENNReal.ofReal_le_ofReal (TauCeti.banachMazurDist_le e))

/-- When `Y` is nontrivial, `1 ≤ alpha Y X`. -/
theorem one_le_alpha [Nontrivial Y] : 1 ≤ alpha Y X := by
  refine le_sInf ?_
  rintro d ⟨W, _, ⟨e⟩, rfl⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (TauCeti.one_le_banachMazurDist ⟨e⟩)

/-- If `Y` embeds linearly isometrically into `Z` (with `[CompleteSpace Y]`), then
`alpha Y X ≤ alpha Z X`. -/
theorem alpha_le_of_linearIsometry [CompleteSpace Y] (j : Y →ₗᵢ[ℝ] Z) :
    alpha Y X ≤ alpha Z X := by
  refine le_sInf ?_
  rintro d ⟨W, hW, ⟨e₀⟩, rfl⟩
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hne : Nonempty (Z ≃L[ℝ] W) := ⟨e₀⟩
  obtain ⟨e, he_norm⟩ := TauCeti.banachMazurDist_lt_iff.mp
    (lt_add_of_pos_right (TauCeti.banachMazurDist ℝ Z W) hδ_pos)
  let f : Y →L[ℝ] W := (e : Z →L[ℝ] W).comp j.toContinuousLinearMap
  let M : Submodule ℝ W := LinearMap.range f.toLinearMap
  have hinj : Function.Injective f.toLinearMap := e.injective.comp j.injective
  let eYM_lin : Y ≃ₗ[ℝ] M := LinearEquiv.ofInjective f.toLinearMap hinj
  have hinv_bound : ∀ m : M, ‖eYM_lin.symm m‖ ≤ ‖(e.symm : W →L[ℝ] Z)‖ * ‖m‖ := by
    rintro ⟨_, y, rfl⟩
    have h1 : eYM_lin.symm ⟨f y, ⟨y, rfl⟩⟩ = y :=
      hinj (LinearEquiv.ofInjective_symm_apply f.toLinearMap ⟨f y, ⟨y, rfl⟩⟩)
    change ‖eYM_lin.symm ⟨f y, ⟨y, rfl⟩⟩‖ ≤ ‖(e.symm : W →L[ℝ] Z)‖ * ‖(⟨f y, ⟨y, rfl⟩⟩ : M)‖
    rw [h1]
    have hnorm_y : ‖y‖ = ‖e.symm (f y)‖ := by
      have : e.symm (f y) = j y := by
        simp only [f, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
      rw [this, j.norm_map]
    rw [hnorm_y]
    exact (e.symm : W →L[ℝ] Z).le_opNorm (f y)
  let eYM_inv_clm : M →L[ℝ] Y :=
    eYM_lin.symm.toLinearMap.mkContinuous ‖(e.symm : W →L[ℝ] Z)‖ hinv_bound
  let eYM : Y ≃L[ℝ] M :=
    { eYM_lin with
      continuous_toFun := f.continuous.subtype_mk _
      continuous_invFun := eYM_inv_clm.continuous }
  let W' : Submodule ℝ X := M.map W.subtype
  have hw_mem : ∀ w' : W', ∃ m : M, ((m : W) : X) = (w' : X) := fun w' ↦ by
    rcases Submodule.mem_map.mp w'.2 with ⟨m, hm, hmx⟩
    exact ⟨⟨m, hm⟩, hmx⟩
  let hWW' : M ≃ₗᵢ[ℝ] W' :=
    { toFun := fun m ↦ ⟨((m : W) : X), Submodule.mem_map_of_mem m.2⟩
      invFun := fun w' ↦ Classical.choose (hw_mem w')
      left_inv := fun m ↦ Subtype.ext (Subtype.ext
        (Classical.choose_spec (hw_mem ⟨((m : W) : X), Submodule.mem_map_of_mem m.2⟩)))
      right_inv := fun w' ↦ Subtype.ext (Classical.choose_spec (hw_mem w'))
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      norm_map' := fun _ ↦ rfl }
  let eYW' : Y ≃L[ℝ] W' := eYM.trans hWW'.toContinuousLinearEquiv
  have hW'closed : IsClosed (W' : Set X) := by
    have hW'complete : CompleteSpace W' :=
      Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
        obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
          ((eYW'.symm : W' →L[ℝ] Y).lipschitzWith.cauchySeq_comp hu)
        refine ⟨eYW' y, ?_⟩
        have hlim := (eYW'.continuous.tendsto y).comp hy
        exact hlim.congr fun n ↦ eYW'.apply_symm_apply (u n)
    exact (completeSpace_coe_iff_isComplete.mp hW'complete).isClosed
  refine (alpha_le_of_equiv_norm hW'closed eYW').trans ?_
  have hnorm1 : ‖(eYW' : Y →L[ℝ] W')‖ ≤ ‖(e : Z →L[ℝ] W)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖((eYW' y : W') : X)‖ ≤ ‖(e : Z →L[ℝ] W)‖ * ‖y‖
    have hval : ((eYW' y : W') : X) = (e (j y) : X) := rfl
    rw [hval]
    calc ‖(e (j y) : X)‖ = ‖e (j y)‖ := rfl
      _ ≤ ‖(e : Z →L[ℝ] W)‖ * ‖j y‖ := (e : Z →L[ℝ] W).le_opNorm (j y)
      _ = ‖(e : Z →L[ℝ] W)‖ * ‖y‖ := by rw [j.norm_map]
  have hnorm2 : ‖(eYW'.symm : W' →L[ℝ] Y)‖ ≤ ‖(e.symm : W →L[ℝ] Z)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w' ↦ ?_
    obtain ⟨m, rfl⟩ := hWW'.surjective w'
    have h1 : (eYW'.symm : W' →L[ℝ] Y) (hWW' m) = eYM_lin.symm m := by
      change eYM.symm (hWW'.symm (hWW' m)) = eYM_lin.symm m
      rw [hWW'.symm_apply_apply]
      rfl
    rw [h1, hWW'.norm_map]
    exact hinv_bound m
  have hprod : ‖(eYW' : Y →L[ℝ] W')‖ * ‖(eYW'.symm : W' →L[ℝ] Y)‖ ≤
      TauCeti.banachMazurDist ℝ Z W + (δ : ℝ) := by
    calc ‖(eYW' : Y →L[ℝ] W')‖ * ‖(eYW'.symm : W' →L[ℝ] Y)‖
        ≤ ‖(e : Z →L[ℝ] W)‖ * ‖(e.symm : W →L[ℝ] Z)‖ :=
          mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ TauCeti.banachMazurDist ℝ Z W + (δ : ℝ) := he_norm.le
  calc ENNReal.ofReal (‖(eYW' : Y →L[ℝ] W')‖ * ‖(eYW'.symm : W' →L[ℝ] Y)‖)
      ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ Z W + (δ : ℝ)) :=
        ENNReal.ofReal_le_ofReal hprod
    _ = ENNReal.ofReal (TauCeti.banachMazurDist ℝ Z W) + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add TauCeti.banachMazurDist_nonneg (NNReal.coe_nonneg δ),
          ENNReal.ofReal_coe_nnreal]

/-- Isometric invariance of `alpha Y X` in the first argument `Y`. -/
theorem alpha_congr_left [CompleteSpace Y] [CompleteSpace Z] (e : Y ≃ₗᵢ[ℝ] Z) :
    alpha Y X = alpha Z X :=
  le_antisymm (alpha_le_of_linearIsometry e.toLinearIsometry)
    (alpha_le_of_linearIsometry e.symm.toLinearIsometry)

/-- Upper bound on `beta Y X` from an operator factorization `A ∘ B = id`. -/
theorem beta_le_of_factor (A : X →L[ℝ] Y) (B : Y →L[ℝ] X)
    (hAB : A.comp B = ContinuousLinearMap.id ℝ Y) :
    beta Y X ≤ ENNReal.ofReal (‖A‖ * ‖B‖) :=
  sInf_le ⟨A, B, hAB, rfl⟩

/-- When `Y` is nontrivial, `1 ≤ beta Y X`. -/
theorem one_le_beta [Nontrivial Y] : 1 ≤ beta Y X := by
  refine le_sInf ?_
  rintro d ⟨A, B, hAB, rfl⟩
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ Y‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖A.comp B‖ := by rw [hAB]
    _ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le A B

/-- If `Y` embeds as a `1`-complemented subspace of `Z`, then `beta Y X ≤ beta Z X`. -/
theorem beta_le_of_one_complemented (J : Y →L[ℝ] Z) (P : Z →L[ℝ] Y)
    (hPJ : P.comp J = ContinuousLinearMap.id ℝ Y) (hnorm : ‖P‖ * ‖J‖ ≤ 1) :
    beta Y X ≤ beta Z X := by
  refine le_sInf ?_
  rintro d ⟨A, B, hAB, rfl⟩
  let A' : X →L[ℝ] Y := P.comp A
  let B' : Y →L[ℝ] X := B.comp J
  have hA'B' : A'.comp B' = ContinuousLinearMap.id ℝ Y := by
    ext y
    have h := DFunLike.congr_fun hAB (J y)
    have hp := DFunLike.congr_fun hPJ y
    simp only [A', B', ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h hp ⊢
    rw [h, hp]
  refine (beta_le_of_factor A' B' hA'B').trans (ENNReal.ofReal_le_ofReal ?_)
  calc ‖A'‖ * ‖B'‖ ≤ (‖P‖ * ‖A‖) * (‖B‖ * ‖J‖) :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le P A)
          (ContinuousLinearMap.opNorm_comp_le B J) (norm_nonneg _) (by positivity)
    _ = (‖P‖ * ‖J‖) * (‖A‖ * ‖B‖) := by ring
    _ ≤ 1 * (‖A‖ * ‖B‖) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = ‖A‖ * ‖B‖ := one_mul _

/-- Isometric invariance of `beta Y X` in the first argument `Y`. -/
theorem beta_congr_left (e : Y ≃ₗᵢ[ℝ] Z) : beta Y X = beta Z X := by
  have h1 : beta Y X ≤ beta Z X := by
    refine beta_le_of_one_complemented e.toLinearIsometry.toContinuousLinearMap
      e.symm.toLinearIsometry.toContinuousLinearMap ?_ ?_
    · ext y
      simp
    · calc ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ *
            ‖e.toLinearIsometry.toContinuousLinearMap‖
          ≤ 1 * 1 := mul_le_mul e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
              e.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have h2 : beta Z X ≤ beta Y X := by
    refine beta_le_of_one_complemented e.symm.toLinearIsometry.toContinuousLinearMap
      e.toLinearIsometry.toContinuousLinearMap ?_ ?_
    · ext z
      simp
    · calc ‖e.toLinearIsometry.toContinuousLinearMap‖ *
            ‖e.symm.toLinearIsometry.toContinuousLinearMap‖
          ≤ 1 * 1 := mul_le_mul e.toLinearIsometry.norm_toContinuousLinearMap_le
              e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact le_antisymm h1 h2

/-- Upper bound on `theta Y X` from `S ∘ A^* = id`. -/
theorem theta_le_of_factor (A : X →L[ℝ] Y) (S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y)
    (hSA : S.comp (ContinuousLinearMap.precomp ℝ A) = ContinuousLinearMap.id ℝ (StrongDual ℝ Y)) :
    theta Y X ≤ ENNReal.ofReal (‖A‖ * ‖S‖) :=
  sInf_le ⟨A, S, hSA, rfl⟩

private lemma theta_le_of_linearIsometryEquiv (u : Y ≃ₗᵢ[ℝ] Z) :
    theta Z X ≤ theta Y X := by
  refine le_sInf ?_
  rintro d ⟨T, S, hST, rfl⟩
  let uFwd : Y →L[ℝ] Z := u.toLinearIsometry.toContinuousLinearMap
  let uBwd : Z →L[ℝ] Y := u.symm.toLinearIsometry.toContinuousLinearMap
  let T' : X →L[ℝ] Z := uFwd.comp T
  let S' : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z := (ContinuousLinearMap.precomp ℝ uBwd).comp S
  have hS'T' : S'.comp (ContinuousLinearMap.precomp ℝ T') =
      ContinuousLinearMap.id ℝ (StrongDual ℝ Z) := by
    ext φ z
    let φY : StrongDual ℝ Y := ContinuousLinearMap.precomp ℝ uFwd φ
    have h := DFunLike.congr_fun (DFunLike.congr_fun hST φY) (u.symm z)
    simp only [S', T', φY, uFwd, uBwd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.id_apply,
      u.apply_symm_apply] at h ⊢
    exact h
  refine (theta_le_of_factor T' S' hS'T').trans (ENNReal.ofReal_le_ofReal ?_)
  have hT' : ‖T'‖ ≤ ‖T‖ := by
    calc ‖T'‖ ≤ ‖uFwd‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right u.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg T)
      _ = ‖T‖ := one_mul _
  let preBwd : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Z := ContinuousLinearMap.precomp ℝ uBwd
  have hS_pre : ‖preBwd‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound preBwd (zero_le_one : (0 : ℝ) ≤ 1) fun φ ↦ ?_
    rw [one_mul]
    calc ‖preBwd φ‖
        ≤ ‖uBwd‖ * ‖φ‖ := norm_precomp_apply_le uBwd φ
      _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right
          u.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg φ)
      _ = ‖φ‖ := one_mul _
  have hS' : ‖S'‖ ≤ ‖S‖ := by
    calc ‖S'‖ ≤ ‖ContinuousLinearMap.precomp ℝ uBwd‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right hS_pre (norm_nonneg S)
      _ = ‖S‖ := one_mul _
  exact mul_le_mul hT' hS' (norm_nonneg _) (norm_nonneg _)

/-- Isometric invariance of `theta Y X` in the first argument `Y`. -/
theorem theta_congr_left (e : Y ≃ₗᵢ[ℝ] Z) : theta Y X = theta Z X :=
  le_antisymm (theta_le_of_linearIsometryEquiv e.symm) (theta_le_of_linearIsometryEquiv e)

/-- **Equation (1.1), first inequality**: $\beta_{Y^*}(X^*) \le \theta_Y(X)$. -/
theorem beta_dual_le_theta : beta (StrongDual ℝ Y) (StrongDual ℝ X) ≤ theta Y X := by
  refine le_sInf ?_
  rintro d ⟨A, S, hSA, rfl⟩
  have hpre : ‖ContinuousLinearMap.precomp ℝ A‖ ≤ ‖A‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_precomp_apply_le A)
  refine (beta_le_of_factor S (ContinuousLinearMap.precomp ℝ A) hSA).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc ‖S‖ * ‖ContinuousLinearMap.precomp ℝ A‖
      ≤ ‖S‖ * ‖A‖ := mul_le_mul_of_nonneg_left hpre (norm_nonneg S)
    _ = ‖A‖ * ‖S‖ := mul_comm _ _

/-- **Equation (1.1), second inequality**: $\theta_Y(X) \le \beta_Y(X)$. -/
theorem theta_le_beta : theta Y X ≤ beta Y X := by
  refine le_sInf ?_
  rintro d ⟨A, B, hAB, rfl⟩
  let S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y := ContinuousLinearMap.precomp ℝ B
  have hpre : ‖S‖ ≤ ‖B‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) (norm_precomp_apply_le B)
  have hSA : S.comp (ContinuousLinearMap.precomp ℝ A) =
      ContinuousLinearMap.id ℝ (StrongDual ℝ Y) := by
    ext φ y
    have hy := DFunLike.congr_fun hAB y
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.id_apply] at hy ⊢
    rw [hy]
  refine (theta_le_of_factor A S hSA).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left hpre (norm_nonneg A)

/-- When `Y` is nontrivial, `1 ≤ theta Y X`. -/
theorem one_le_theta [Nontrivial Y] : 1 ≤ theta Y X := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨φ, _, hφ_apply⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy)
  have hnt : Nontrivial (StrongDual ℝ Y) := ⟨⟨φ, 0, fun h ↦ by
    rw [h, zero_apply] at hφ_apply
    exact norm_ne_zero_iff.mpr hy hφ_apply.symm⟩⟩
  exact one_le_beta.trans beta_dual_le_theta

end BasicProperties

/-! ### Value-`1` $(1 + \varepsilon)$-characterizations -/

section OneCharacterizations

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- $\alpha_Y(X) = 1$ if and only if for every $\varepsilon > 0$, $X$ contains a closed subspace
whose Banach–Mazur distance to $Y$ is at most $1 + \varepsilon$ (for nontrivial $Y$). -/
theorem alpha_eq_one_iff [Nontrivial Y] :
    alpha Y X = 1 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (Z : Submodule ℝ X), IsClosed (Z : Set X) ∧ Nonempty (Y ≃L[ℝ] Z) ∧
        TauCeti.banachMazurDist ℝ Y Z ≤ 1 + ε := by
  constructor
  · intro hα ε hε
    have hlt : alpha Y X < ENNReal.ofReal (1 + ε) := by
      rw [hα, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [alpha_def] at hlt
    obtain ⟨d, ⟨Z, hZ, he, rfl⟩, hd⟩ := sInf_lt_iff.mp hlt
    exact ⟨Z, hZ, he, ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hd).le⟩
  · intro hall
    refine le_antisymm ?_ one_le_alpha
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨Z, hZ, he, hdist⟩ := hall (δ : ℝ) (NNReal.coe_pos.mpr hδ)
    calc alpha Y X ≤ ENNReal.ofReal (TauCeti.banachMazurDist ℝ Y Z) := alpha_le_of_equiv hZ he.some
      _ ≤ ENNReal.ofReal (1 + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hdist
      _ = 1 + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg δ), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]

/-- $\beta_Y(X) = 1$ if and only if for every $\varepsilon > 0$, $X$ contains a closed subspace $M$
that is $(1+\varepsilon)$-isomorphic to $Y$ and admits a projection $P : X \toL[\mathbb{R}] M$
with $\|P\| \le 1 + \varepsilon$ (for nontrivial $Y$). -/
theorem beta_eq_one_iff [Nontrivial Y] :
    beta Y X = 1 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ (M : Submodule ℝ X), IsClosed (M : Set X) ∧ Nonempty (Y ≃L[ℝ] M) ∧
        TauCeti.banachMazurDist ℝ Y M ≤ 1 + ε ∧
        ∃ P : X →L[ℝ] M, (∀ m : M, P m = m) ∧ ‖P‖ ≤ 1 + ε := by
  constructor
  · intro hβ ε hε
    have hlt : beta Y X < ENNReal.ofReal (1 + ε) := by
      rw [hβ, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [beta_def] at hlt
    obtain ⟨d, ⟨A, B, hAB, rfl⟩, hd⟩ := sInf_lt_iff.mp hlt
    have hAB_norm : ‖A‖ * ‖B‖ < 1 + ε :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hd
    have hAB_ge_one : 1 ≤ ‖A‖ * ‖B‖ := by
      calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ Y‖ := ContinuousLinearMap.norm_id.symm
        _ = ‖A.comp B‖ := by rw [hAB]
        _ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le A B
    have hB_pos : 0 < ‖B‖ := by
      by_contra hB0
      have hB_eq : ‖B‖ = 0 := le_antisymm (not_lt.mp hB0) (norm_nonneg B)
      rw [hB_eq, mul_zero] at hAB_ge_one
      linarith
    let A' : X →L[ℝ] Y := ‖B‖ • A
    let B' : Y →L[ℝ] X := (‖B‖⁻¹) • B
    have hA'B' : A'.comp B' = ContinuousLinearMap.id ℝ Y := by
      ext y
      have hy := DFunLike.congr_fun hAB y
      simp only [A', B', ContinuousLinearMap.comp_apply, smul_apply,
        map_smul, smul_smul, ContinuousLinearMap.id_apply] at hy ⊢
      rw [inv_mul_cancel₀ hB_pos.ne', one_smul]
      exact hy
    have hB'_norm : ‖B'‖ = 1 := by
      simp only [B', norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hB_pos.le),
        inv_mul_cancel₀ hB_pos.ne']
    have hA'_norm : ‖A'‖ < 1 + ε := by
      simp only [A', norm_smul, Real.norm_eq_abs, abs_of_nonneg hB_pos.le]
      linarith
    let M : Submodule ℝ X := LinearMap.range B'.toLinearMap
    let Q : X →L[ℝ] X := B'.comp A'
    have hM_eq_ker : (M : Set X) =
        ((LinearMap.ker (ContinuousLinearMap.id ℝ X - Q).toLinearMap : Submodule ℝ X) : Set X) := by
      ext x
      simp only [M, Q, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, sub_eq_zero]
      constructor
      · rintro ⟨y, rfl⟩
        have hy := DFunLike.congr_fun hA'B' y
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
        rw [hy]
      · intro hx
        exact ⟨A' x, hx.symm⟩
    have hM_closed : IsClosed (M : Set X) := by
      rw [hM_eq_ker]
      exact (ContinuousLinearMap.id ℝ X - Q).isClosed_ker
    let U_lin : Y ≃ₗ[ℝ] M :=
      { toFun := fun y ↦ ⟨B' y, ⟨y, rfl⟩⟩
        invFun := fun m ↦ A' m.1
        map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add B' y₁ y₂)
        map_smul' := fun r y ↦ Subtype.ext (map_smul B' r y)
        left_inv := fun y ↦ DFunLike.congr_fun hA'B' y
        right_inv := fun ⟨x, y, hy⟩ ↦ Subtype.ext (by
          subst hy
          exact congrArg B' (DFunLike.congr_fun hA'B' y)) }
    let U : Y ≃L[ℝ] M :=
      { U_lin with
        continuous_toFun := B'.continuous.subtype_mk _
        continuous_invFun := A'.continuous.comp continuous_subtype_val }
    have hU_norm : ‖(U : Y →L[ℝ] M)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one : (0 : ℝ) ≤ 1) fun y ↦ ?_
      rw [one_mul]
      change ‖B' y‖ ≤ ‖y‖
      calc ‖B' y‖ ≤ ‖B'‖ * ‖y‖ := B'.le_opNorm y
        _ = ‖y‖ := by rw [hB'_norm, one_mul]
    have hUinv_norm : ‖(U.symm : M →L[ℝ] Y)‖ ≤ ‖A'‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A') fun m ↦ A'.le_opNorm m.1
    let P : X →L[ℝ] M := (U : Y →L[ℝ] M).comp A'
    have hP_proj : ∀ m : M, P m = m := by
      rintro ⟨x, y, rfl⟩
      have hy := DFunLike.congr_fun hA'B' y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
      exact Subtype.ext (congrArg B' hy)
    have hP_norm : ‖P‖ ≤ 1 + ε := by
      calc ‖P‖ ≤ ‖(U : Y →L[ℝ] M)‖ * ‖A'‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖A'‖ := mul_le_mul_of_nonneg_right hU_norm (norm_nonneg A')
        _ = ‖A'‖ := one_mul _
        _ ≤ 1 + ε := hA'_norm.le
    refine ⟨M, hM_closed, ⟨U⟩, (TauCeti.banachMazurDist_le U).trans ?_, P, hP_proj, hP_norm⟩
    calc ‖(U : Y →L[ℝ] M)‖ * ‖(U.symm : M →L[ℝ] Y)‖
        ≤ 1 * ‖A'‖ := mul_le_mul hU_norm hUinv_norm (norm_nonneg _) zero_le_one
      _ = ‖A'‖ := one_mul _
      _ ≤ 1 + ε := hA'_norm.le
  · intro hall
    refine le_antisymm ?_ one_le_beta
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let η : ℝ := min 1 ((δ : ℝ) / 5)
    have hη : 0 < η := lt_min zero_lt_one (by linarith)
    obtain ⟨M, _, ⟨U₀⟩, hdist, P, hP_proj, hP_norm⟩ := hall η hη
    have hdist_lt : TauCeti.banachMazurDist ℝ Y M < 1 + 2 * η := by linarith
    have hne : Nonempty (Y ≃L[ℝ] M) := ⟨U₀⟩
    obtain ⟨U, hU_norm⟩ := TauCeti.banachMazurDist_lt_iff.mp hdist_lt
    let A : X →L[ℝ] Y := (U.symm : M →L[ℝ] Y).comp P
    let B : Y →L[ℝ] X := M.subtypeL.comp (U : Y →L[ℝ] M)
    have hAB : A.comp B = ContinuousLinearMap.id ℝ Y := by
      ext y
      change U.symm (P ((U y : M) : X)) = y
      rw [hP_proj (U y), U.symm_apply_apply]
    have hB_norm : ‖B‖ ≤ ‖(U : Y →L[ℝ] M)‖ := by
      calc ‖B‖ ≤ ‖M.subtypeL‖ * ‖(U : Y →L[ℝ] M)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖(U : Y →L[ℝ] M)‖ := mul_le_mul_of_nonneg_right (Submodule.norm_subtypeL_le M)
            (norm_nonneg _)
        _ = ‖(U : Y →L[ℝ] M)‖ := one_mul _
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ (δ : ℝ) / 5 := min_le_right _ _
    have hprod : ‖A‖ * ‖B‖ ≤ 1 + (δ : ℝ) := by
      calc ‖A‖ * ‖B‖ ≤ (‖(U.symm : M →L[ℝ] Y)‖ * ‖P‖) * ‖(U : Y →L[ℝ] M)‖ :=
            mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hB_norm (norm_nonneg _)
              (by positivity)
        _ = ‖P‖ * (‖(U : Y →L[ℝ] M)‖ * ‖(U.symm : M →L[ℝ] Y)‖) := by ring
        _ ≤ (1 + η) * (1 + 2 * η) := mul_le_mul hP_norm hU_norm.le (by positivity) (by linarith)
        _ = 1 + 3 * η + 2 * η ^ 2 := by ring
        _ ≤ 1 + 3 * ((δ : ℝ) / 5) + 2 * (1 * ((δ : ℝ) / 5)) := by nlinarith
        _ = 1 + (δ : ℝ) := by ring
    calc beta Y X ≤ ENNReal.ofReal (‖A‖ * ‖B‖) := beta_le_of_factor A B hAB
      _ ≤ ENNReal.ofReal (1 + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hprod
      _ = 1 + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg δ), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]

private lemma hahnBanach_ball_inclusion {A : X →L[ℝ] Y} {c : ℝ} (hc : 0 < c)
    (hdual : ∀ φ : StrongDual ℝ Y, ‖φ‖ ≤ c * ‖ContinuousLinearMap.precomp ℝ A φ‖) :
    closedBall (0 : Y) 1 ⊆ closure (c • (A '' closedBall (0 : X) 1)) := by
  intro y hy
  by_contra hnot
  let K : Set Y := closure (c • (A '' closedBall (0 : X) 1))
  have hK_conv : Convex ℝ K :=
    (((convex_closedBall (0 : X) 1).linear_image A.toLinearMap).smul c).closure
  have hK_closed : IsClosed K := isClosed_closure
  obtain ⟨φ, u, huy, hKu⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnot
  have h0K : (0 : Y) ∈ K := subset_closure ⟨0, ⟨0, mem_closedBall_self zero_le_one, map_zero A⟩,
    smul_zero c⟩
  have hu_lt_zero : u < 0 := by simpa using hKu 0 h0K
  have hbound : ∀ x ∈ closedBall (0 : X) 1, ‖φ (A x)‖ ≤ (-u) / c := by
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hmem : c • A x ∈ K := subset_closure ⟨A x, ⟨x, hx, rfl⟩, rfl⟩
      have h1 := (hKu _ hmem).le
      simp only [map_smul, smul_eq_mul] at h1
      have hdiv : u / c ≤ φ (A x) := (div_le_iff₀' hc).mpr h1
      linarith [show (-u) / c = -(u / c) by ring]
    · have hneg : -x ∈ closedBall (0 : X) 1 := by simpa using hx
      have hmem : c • A (-x) ∈ K := subset_closure ⟨A (-x), ⟨-x, hneg, rfl⟩, rfl⟩
      have h1 := (hKu _ hmem).le
      simp only [map_neg, smul_neg, map_smul, smul_eq_mul] at h1
      rw [le_div_iff₀ hc]
      linarith
  have hop : ‖ContinuousLinearMap.precomp ℝ A φ‖ ≤ (-u) / c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (by linarith) hc.le) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx1 : ‖x‖⁻¹ • x ∈ closedBall (0 : X) 1 := by
        simp [mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hb := hbound (‖x‖⁻¹ • x) hx1
      simp only [map_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos)] at hb
      simp only [ContinuousLinearMap.precomp_apply]
      calc ‖φ (A x)‖ = ‖x‖ * (‖x‖⁻¹ * ‖φ (A x)‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
        _ ≤ ‖x‖ * ((-u) / c) := mul_le_mul_of_nonneg_left hb hx_pos.le
        _ = (-u) / c * ‖x‖ := mul_comm _ _
  have hφ_le : ‖φ‖ ≤ -u := by
    calc ‖φ‖ ≤ c * ‖ContinuousLinearMap.precomp ℝ A φ‖ := hdual φ
      _ ≤ c * ((-u) / c) := mul_le_mul_of_nonneg_left hop hc.le
      _ = -u := mul_div_cancel₀ (-u) hc.ne'
  have hy_norm : ‖y‖ ≤ 1 := by simpa [dist_zero_right] using hy
  have h1 : -φ y ≤ ‖φ‖ * ‖y‖ := (neg_le_abs _).trans (φ.le_opNorm y)
  have h2 : ‖φ‖ * ‖y‖ ≤ (-u) * 1 := mul_le_mul hφ_le hy_norm (norm_nonneg y) (by linarith)
  linarith

private lemma surjective_of_closedBall_subset_closure [CompleteSpace X]
    {A : X →L[ℝ] Y} {c : ℝ} (hc : 0 < c)
    (hball : closedBall (0 : Y) 1 ⊆ closure (c • (A '' closedBall (0 : X) 1))) :
    Function.Surjective A := by
  have hstep : ∀ y : Y, ∃ x : X, ‖A x - y‖ ≤ (1 / 2) * ‖y‖ ∧ ‖x‖ ≤ c * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp, by simp⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy1 : ‖y‖⁻¹ • y ∈ closedBall (0 : Y) 1 := by
        simp [mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp (hball hy1) (1 / 2) (by norm_num)
      rcases hw_mem with ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
      have hx₀_norm : ‖x₀‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx₀
      let x : X := (‖y‖ * c) • x₀
      refine ⟨x, ?_, ?_⟩
      · have heq : A x - y = ‖y‖ • (c • A x₀ - ‖y‖⁻¹ • y) := by
          simp only [x, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hy_pos]
        have hd : ‖c • A x₀ - ‖y‖⁻¹ • y‖ ≤ 1 / 2 := by
          simpa [dist_eq_norm, norm_sub_rev] using hw_dist.le
        calc ‖y‖ * ‖c • A x₀ - ‖y‖⁻¹ • y‖ ≤ ‖y‖ * (1 / 2) :=
              mul_le_mul_of_nonneg_left hd hy_pos.le
          _ = (1 / 2) * ‖y‖ := mul_comm _ _
      · simp only [x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy_pos.le hc.le)]
        calc ‖y‖ * c * ‖x₀‖ ≤ ‖y‖ * c * 1 :=
              mul_le_mul_of_nonneg_left hx₀_norm (mul_nonneg hy_pos.le hc.le)
          _ = c * ‖y‖ := by ring
  choose g hg using hstep
  intro y
  let h : Y → Y := fun z ↦ z - A (g z)
  have hle : ∀ z, ‖h z‖ ≤ (1 / 2) * ‖z‖ := fun z ↦ by
    simpa [h, norm_sub_rev] using (hg z).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ']
      calc ‖h (h^[n] y)‖ ≤ (1 / 2) * ‖h^[n] y‖ := hle _
        _ ≤ (1 / 2) * ((1 / 2) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2) ^ (n + 1) * ‖y‖ := by rw [pow_succ']; ring
  let u : ℕ → X := fun n ↦ g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (c * ‖y‖) := fun n ↦ by
    calc ‖u n‖ ≤ c * ‖h^[n] y‖ := (hg _).2
      _ ≤ c * ((1 / 2) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnle n) hc.le
      _ = (1 / 2) ^ n * (c * ‖y‖) := by ring
  have sNu : Summable (fun n ↦ ‖u n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ule
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  let x : X := ∑' n, u n
  have fsumeq : ∀ n : ℕ, A (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [map_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']
      simp only [h]
      abel
  have hlim1 : Tendsto (fun n ↦ A (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (A x)) :=
    (A.continuous.tendsto x).comp sNu.of_norm.hasSum.tendsto_sum_nat
  simp only [fsumeq] at hlim1
  have hlim2 : Tendsto (fun n ↦ y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul
      tendsto_const_nhds
  refine ⟨x, ?_⟩
  have heq : A x = y - 0 := tendsto_nhds_unique hlim1 hlim2
  simpa using heq

/-- $\theta_Y(X) = 1$ if and only if for every $\varepsilon > 0$, there exists a
$(1+\varepsilon)$-quotient map $T : X \toL[\mathbb{R}] Y$ such that $T^*[Y^*]$ is
$(1+\varepsilon)$-complemented in $X^*$ (for nontrivial Banach spaces $X, Y$). -/
theorem theta_eq_one_iff [Nontrivial Y] [CompleteSpace X] :
    theta Y X = 1 ↔ ∀ ε : ℝ, 0 < ε →
      ∃ T : X →L[ℝ] Y, IsLambdaQuotientMap (1 + ε) T ∧
        ∃ P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X,
          LinearMap.range P.toLinearMap =
            LinearMap.range (ContinuousLinearMap.precomp ℝ T).toLinearMap ∧
          P.comp P = P ∧ ‖P‖ ≤ 1 + ε := by
  constructor
  · intro hθ ε hε
    have hlt : theta Y X < ENNReal.ofReal (1 + ε) := by
      rw [hθ, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [theta_def] at hlt
    obtain ⟨d, ⟨A, S, hSA, rfl⟩, hd⟩ := sInf_lt_iff.mp hlt
    have hAS_norm : ‖A‖ * ‖S‖ < 1 + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hd
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    obtain ⟨φ₀, _, hφ₀_apply⟩ := exists_dual_vector ℝ y₀ (norm_ne_zero_iff.mpr hy₀)
    have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ by
      rw [h, zero_apply] at hφ₀_apply
      exact norm_ne_zero_iff.mpr hy₀ hφ₀_apply.symm
    have hAS_ge_one : 1 ≤ ‖A‖ * ‖S‖ := by
      have h1 := DFunLike.congr_fun hSA φ₀
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      have hle1 : ‖φ₀‖ ≤ ‖S‖ * (‖A‖ * ‖φ₀‖) := by
        calc ‖φ₀‖ = ‖S (ContinuousLinearMap.precomp ℝ A φ₀)‖ := by rw [h1]
          _ ≤ ‖S‖ * ‖ContinuousLinearMap.precomp ℝ A φ₀‖ := S.le_opNorm _
          _ ≤ ‖S‖ * (‖A‖ * ‖φ₀‖) :=
              mul_le_mul_of_nonneg_left (norm_precomp_apply_le A φ₀) (norm_nonneg S)
      have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
      nlinarith [norm_nonneg A, norm_nonneg S]
    have hS_pos : 0 < ‖S‖ := by
      by_contra hS0
      have hS_eq : ‖S‖ = 0 := le_antisymm (not_lt.mp hS0) (norm_nonneg S)
      rw [hS_eq, mul_zero] at hAS_ge_one
      linarith
    have hdual_lb : ∀ φ : StrongDual ℝ Y, ‖φ‖ ≤ ‖S‖ * ‖ContinuousLinearMap.precomp ℝ A φ‖ := by
      intro φ
      have h1 := DFunLike.congr_fun hSA φ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      calc ‖φ‖ = ‖S (ContinuousLinearMap.precomp ℝ A φ)‖ := by rw [h1]
        _ ≤ ‖S‖ * ‖ContinuousLinearMap.precomp ℝ A φ‖ := S.le_opNorm _
    have hball := hahnBanach_ball_inclusion hS_pos hdual_lb
    have hsurj := surjective_of_closedBall_subset_closure hS_pos hball
    have hco : coNorm A ≤ ENNReal.ofReal ‖S‖ := sInf_le ⟨‖S‖, hS_pos.le, rfl, hball⟩
    have hquot : IsLambdaQuotientMap (1 + ε) A := by
      refine ⟨by linarith, hsurj, ?_⟩
      calc ENNReal.ofReal ‖A‖ * coNorm A
          ≤ ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖S‖ :=
            mul_le_mul_of_nonneg_left hco zero_le
        _ = ENNReal.ofReal (‖A‖ * ‖S‖) := (ENNReal.ofReal_mul (norm_nonneg A)).symm
        _ ≤ ENNReal.ofReal (1 + ε) := ENNReal.ofReal_le_ofReal hAS_norm.le
    let Astar : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ A
    let P : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := Astar.comp S
    refine ⟨A, hquot, P, ?_, ?_, ?_⟩
    · ext ψ
      simp only [P, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply]
      refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨S ξ, hξ⟩, fun ⟨φ, hφ⟩ ↦ ⟨Astar φ, ?_⟩⟩
      have h1 := DFunLike.congr_fun hSA φ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      rw [h1, hφ]
    · ext ψ x
      have h1 := DFunLike.congr_fun hSA (S ψ)
      simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 ⊢
      rw [h1]
    · calc ‖P‖ ≤ ‖Astar‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A‖ * ‖S‖ := mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.opNorm_le_bound Astar (norm_nonneg A) (norm_precomp_apply_le A))
            (norm_nonneg S)
        _ ≤ 1 + ε := hAS_norm.le
  · intro hall
    refine le_antisymm ?_ one_le_theta
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let η : ℝ := min 1 ((δ : ℝ) / 5)
    have hη : 0 < η := lt_min zero_lt_one (by linarith)
    obtain ⟨T, ⟨_, hsurj, hquot⟩, P, hP_range, hP_idem, hP_norm⟩ := hall η hη
    let Tstar : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ T
    have hT_pos : 0 < ‖T‖ := by
      by_contra hT0
      have hT_eq : ‖T‖ = 0 := le_antisymm (not_lt.mp hT0) (norm_nonneg T)
      obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
      obtain ⟨x₀, hx₀⟩ := hsurj y₀
      have : T x₀ = 0 := by
        rw [← norm_le_zero_iff]
        calc ‖T x₀‖ ≤ ‖T‖ * ‖x₀‖ := T.le_opNorm x₀
          _ = 0 * ‖x₀‖ := by rw [hT_eq]
          _ = 0 := zero_mul _
      exact hy₀ (hx₀ ▸ this)
    have hco_lt : coNorm T < ENNReal.ofReal ((1 + 2 * η) / ‖T‖) := by
      have h1 : ENNReal.ofReal ‖T‖ * coNorm T < ENNReal.ofReal (1 + 2 * η) := by
        calc ENNReal.ofReal ‖T‖ * coNorm T ≤ ENNReal.ofReal (1 + η) := hquot
          _ < ENNReal.ofReal (1 + 2 * η) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rw [ENNReal.ofReal_div_of_pos hT_pos]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (mul_comm (coNorm T) _ ▸ h1)
    rw [coNorm_def] at hco_lt
    obtain ⟨c, ⟨r, hr_nonneg, rfl, hball⟩, hrc⟩ := sInf_lt_iff.mp hco_lt
    have hr_lt : r < (1 + 2 * η) / ‖T‖ :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hT_pos)).mp hrc
    have hdual_lb : ∀ φ : StrongDual ℝ Y, ‖φ‖ ≤ r * ‖Tstar φ‖ := by
      intro φ
      have hball_bound : ∀ y ∈ closedBall (0 : Y) 1, ‖φ y‖ ≤ r * ‖Tstar φ‖ := by
        intro y hy
        have hy_mem := hball hy
        refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
        by_cases hφ0 : φ = 0
        · simp [hφ0, hε₁.le]
        · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
          obtain ⟨w, hw_mem, hw_dist⟩ :=
            Metric.mem_closure_iff.mp hy_mem (ε₁ / ‖φ‖) (div_pos hε₁ hφ_pos)
          rcases hw_mem with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hx_norm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
          have hdiff : ‖φ y - r * (Tstar φ x)‖ ≤ ε₁ := by
            have heq : φ y - r * (Tstar φ x) = φ (y - r • T x) := by
              simp [Tstar, ContinuousLinearMap.precomp_apply, map_sub, map_smul, smul_eq_mul]
            rw [heq]
            calc ‖φ (y - r • T x)‖ ≤ ‖φ‖ * ‖y - r • T x‖ := φ.le_opNorm _
              _ ≤ ‖φ‖ * (ε₁ / ‖φ‖) :=
                  mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hw_dist.le) hφ_pos.le
              _ = ε₁ := mul_div_cancel₀ ε₁ hφ_pos.ne'
          calc ‖φ y‖ ≤ ‖r * (Tstar φ x)‖ + ‖φ y - r * (Tstar φ x)‖ := norm_le_insert' _ _
            _ ≤ r * (‖Tstar φ‖ * ‖x‖) + ε₁ := by
                rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
                gcongr
                exact (Tstar φ).le_opNorm x
            _ ≤ r * (‖Tstar φ‖ * 1) + ε₁ := by gcongr
            _ = r * ‖Tstar φ‖ + ε₁ := by ring
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hr_nonneg (norm_nonneg _)) fun y ↦ ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hy1 : ‖y‖⁻¹ • y ∈ closedBall (0 : Y) 1 := by
          simp [mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hy_pos.ne']
        have hb := hball_bound (‖y‖⁻¹ • y) hy1
        simp only [map_smul, smul_eq_mul, norm_mul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hy_pos)] at hb
        calc ‖φ y‖ = ‖y‖ * (‖y‖⁻¹ * ‖φ y‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul]
          _ ≤ ‖y‖ * (r * ‖Tstar φ‖) := mul_le_mul_of_nonneg_left hb hy_pos.le
          _ = r * ‖Tstar φ‖ * ‖y‖ := mul_comm _ _
    have hinj : Function.Injective Tstar := by
      intro φ₁ φ₂ h
      have h0 : Tstar (φ₁ - φ₂) = 0 := by rw [map_sub, h, sub_self]
      have h1 := hdual_lb (φ₁ - φ₂)
      rw [h0, norm_zero, mul_zero] at h1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    have hex : ∀ ψ : StrongDual ℝ X, ∃ φ : StrongDual ℝ Y, Tstar φ = P ψ := fun ψ ↦ by
      have hmem : P ψ ∈ LinearMap.range Tstar.toLinearMap := by
        rw [← hP_range]
        exact ⟨ψ, rfl⟩
      exact hmem
    let choosePhi : StrongDual ℝ X → StrongDual ℝ Y := fun ψ ↦ Classical.choose (hex ψ)
    have hchoosePhi : ∀ ψ, Tstar (choosePhi ψ) = P ψ := fun ψ ↦ Classical.choose_spec (hex ψ)
    let S_lin : StrongDual ℝ X →ₗ[ℝ] StrongDual ℝ Y :=
      { toFun := choosePhi
        map_add' := fun ψ₁ ψ₂ ↦ hinj (by
          rw [map_add, hchoosePhi, hchoosePhi, hchoosePhi, map_add])
        map_smul' := fun a ψ ↦ hinj (by
          simp only [RingHom.id_apply, map_smul, hchoosePhi]) }
    let S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y :=
      S_lin.mkContinuous (r * ‖P‖) fun ψ ↦ by
        calc ‖S_lin ψ‖ ≤ r * ‖Tstar (choosePhi ψ)‖ := hdual_lb (choosePhi ψ)
          _ = r * ‖P ψ‖ := by rw [hchoosePhi ψ]
          _ ≤ r * (‖P‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (P.le_opNorm ψ) hr_nonneg
          _ = r * ‖P‖ * ‖ψ‖ := by ring
    have hST : S.comp Tstar = ContinuousLinearMap.id ℝ (StrongDual ℝ Y) := by
      ext φ y
      have hmem : Tstar φ ∈ LinearMap.range P.toLinearMap := by
        rw [hP_range]
        exact ⟨φ, rfl⟩
      obtain ⟨ξ, hξ⟩ := hmem
      have hP_fix : P (Tstar φ) = Tstar φ := by
        rw [← hξ]
        exact DFunLike.congr_fun hP_idem ξ
      have hfix : choosePhi (Tstar φ) = φ := hinj (by rw [hchoosePhi, hP_fix])
      change (choosePhi (Tstar φ)) y = φ y
      rw [hfix]
    have hS_norm : ‖S‖ ≤ r * (1 + η) := by
      calc ‖S‖ ≤ r * ‖P‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
        _ ≤ r * (1 + η) := mul_le_mul_of_nonneg_left hP_norm hr_nonneg
    have hprod : ‖T‖ * ‖S‖ ≤ 1 + (δ : ℝ) := by
      have h1 : ‖T‖ * r ≤ 1 + 2 * η := (lt_div_iff₀' hT_pos).mp hr_lt |>.le
      have hη1 : η ≤ 1 := min_le_left _ _
      have hη2 : η ≤ (δ : ℝ) / 5 := min_le_right _ _
      calc ‖T‖ * ‖S‖ ≤ ‖T‖ * (r * (1 + η)) := mul_le_mul_of_nonneg_left hS_norm hT_pos.le
        _ = (‖T‖ * r) * (1 + η) := by ring
        _ ≤ (1 + 2 * η) * (1 + η) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = 1 + 3 * η + 2 * η ^ 2 := by ring
        _ ≤ 1 + 3 * ((δ : ℝ) / 5) + 2 * (1 * ((δ : ℝ) / 5)) := by nlinarith
        _ = 1 + (δ : ℝ) := by ring
    calc theta Y X ≤ ENNReal.ofReal (‖T‖ * ‖S‖) := theta_le_of_factor T S hST
      _ ≤ ENNReal.ofReal (1 + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hprod
      _ = 1 + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg δ), ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]

end OneCharacterizations

end Papers.arxiv_2108_03057
