/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import «Papers».arxiv_2104_05870.DomainAndViscosity
public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Sobolev Spaces on Hypercubes and $C^2(\overline{\Omega})$ Embedding

This module formalizes the Hilbert-space setup and Sobolev embedding of Section 4 of Klibanov,
Nguyen, and Tran (`arXiv:2104.05870`):

1. **Sobolev Hilbert spaces (`HpSpace`, `H1Space`, `H2Space`)**: the spaces
   $H^p(\Omega) = W^{p,2}((-R, R)^d)$, $H^1(\Omega)$, and $H^2(\Omega)$ equipped with the $L^2$
   inner product of all weak partial derivatives up to order $p$, completeness, and continuous
   lower-order projections `toH1L` and `toH2L`.
2. **Sobolev embedding $H^p(\Omega) \hookrightarrow C^2(\overline{\Omega})$ (`sobolevC2Rep`)**: for
   $p > \lceil d/2 \rceil + 2$ (equivalently $d < 2(p - 2)$), every $u \in H^p(\Omega)$ admits a
   representative in $C^2(\overline{\Omega})$ agreeing almost everywhere with `u`, its weak
   gradient, and its weak Laplacian on $\Omega$, with uniform $C^2(\overline{\Omega})$ norm control
   (`exists_c2_bound_sobolevC2Rep`) and continuous point-evaluation and boundary-normal-trace
   functionals (`continuous_eval_sobolevC2Rep`, `continuous_partialZ_sobolevC2Rep`).
3. **Admissible set $H$ and closed test subspace $H_0$ (`admissibleSet`, `testSubspace`)**:
   the closed convex affine set $H = \{u \in H^p(\Omega) : u|_{\partial\Omega} = f,\,
   u_z|_{\Gamma^+} = g\}$ and the closed Hilbert subspace
   $H_0 = \{u \in H^p(\Omega) : u|_{\partial\Omega} = 0,\, u_z|_{\Gamma^+} = 0\}$.

## Main declarations

* `HpSpace`, `H1Space`, `H2Space`, `toH1L`, `toH2L`, `sobolevC2Rep`, `contDiffOn_sobolevC2Rep`,
  `sobolevC2Rep_ae_eq_value`, `gradient_sobolevC2Rep_ae_eq`, `laplacian_sobolevC2Rep_ae_eq`,
  `exists_c2_bound_sobolevC2Rep`, `continuous_eval_sobolevC2Rep`,
  `continuous_partialZ_sobolevC2Rep`, `admissibleSet`, `testSubspace`, `isClosed_testSubspace`,
  `isClosed_admissibleSet`, `convex_admissibleSet`, `sub_mem_testSubspace`,
  `add_mem_admissibleSet`.

## Source correspondence

Section 4 (lines 749--767) of `paper-revision-no_color.tex`
(`arXiv:2104.05870`): Sobolev embedding $H^p(\Omega) \hookrightarrow C^2(\overline{\Omega})$ for
$p > \lceil d/2 \rceil + 2$, admissible set $H$, and test subspace $H_0$.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2104_05870

/-! ### Section 4.1: Sobolev Hilbert Spaces on $\Omega = (-R, R)^d$ -/

section HilbertSetup

/-- First-order weak Sobolev space $H^1(\Omega) = W^{1,2}((-R, R)^d)$. -/
abbrev H1Space (d : ℕ) (R : ℝ) := TauCeti.Wkp volume (cubeOpen d R) 2 1

/-- Second-order weak Sobolev space $H^2(\Omega) = W^{2,2}((-R, R)^d)$. -/
abbrev H2Space (d : ℕ) (R : ℝ) := TauCeti.Wkp volume (cubeOpen d R) 2 2

/-- Continuous linear projection from `W^{p,2}(Ω)` to `W^{m,2}(Ω)` for `m ≤ p`. -/
def wkpCastLe {d : ℕ} {R : ℝ} : (p m : ℕ) → m ≤ p →
    TauCeti.Wkp volume (cubeOpen d R) 2 p →L[ℝ] TauCeti.Wkp volume (cubeOpen d R) 2 m
  | p, m, hmp =>
    if h : m = p then h ▸ ContinuousLinearMap.id ℝ _
    else match p with
      | 0 => absurd hmp (by omega)
      | p' + 1 => (wkpCastLe p' m (by omega)).comp (TauCeti.Wkp.lowerOrderL p')

theorem wkpCastLe_self {d : ℕ} {R : ℝ} (p : ℕ) (u : TauCeti.Wkp volume (cubeOpen d R) 2 p) :
    wkpCastLe p p le_rfl u = u := by unfold wkpCastLe; simp

theorem wkpCastLe_succ_of_lt {d : ℕ} {R : ℝ} {p m : ℕ} (hm : m < p + 1)
    (u : TauCeti.Wkp volume (cubeOpen d R) 2 (p + 1)) :
    wkpCastLe (p + 1) m (by omega) u = wkpCastLe p m (by omega) (TauCeti.Wkp.lowerOrder p u) := by
  have hne : m ≠ p + 1 := by omega
  conv_lhs => unfold wkpCastLe
  simp only [hne, ↓reduceDIte, ContinuousLinearMap.comp_apply]
  exact congrArg (wkpCastLe p m (by omega)) (TauCeti.Wkp.lowerOrderL_apply p u)

theorem value_wkpCastLe {d : ℕ} {R : ℝ} :
    ∀ (p m : ℕ) (hmp : m ≤ p) (u : TauCeti.Wkp volume (cubeOpen d R) 2 p),
      TauCeti.Wkp.value m (wkpCastLe p m hmp u) = TauCeti.Wkp.value p u
  | p, m, hmp, u => by
    by_cases h : m = p
    · subst h; rw [wkpCastLe_self]
    · cases p with
      | zero => omega
      | succ p' => rw [wkpCastLe_succ_of_lt (by omega), value_wkpCastLe p' m (by omega),
          TauCeti.Wkp.value_succ]

theorem norm_wkpCastLe_le {d : ℕ} {R : ℝ} :
    ∀ (p m : ℕ) (hmp : m ≤ p) (u : TauCeti.Wkp volume (cubeOpen d R) 2 p),
      ‖wkpCastLe p m hmp u‖ ≤ ‖u‖
  | p, m, hmp, u => by
    by_cases h : m = p
    · subst h; rw [wkpCastLe_self]
    · cases p with
      | zero => omega
      | succ p' =>
          rw [wkpCastLe_succ_of_lt (by omega)]
          exact (norm_wkpCastLe_le p' m (by omega) _).trans (TauCeti.Wkp.norm_lowerOrder_le p' u)

/-- Recursive `L²` product target representing iterated derivatives in the Frobenius/Euclidean
inner product so that every order carries a genuine Hilbert space structure. -/
abbrev WithHilbertGrad (d : ℕ) : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin d)
  | j + 1 => PiLp 2 (fun _ : Fin d ↦ WithHilbertGrad d j)

instance instNormedAddCommGroupWithHilbertGrad (d j : ℕ) :
    NormedAddCommGroup (WithHilbertGrad d j) := by induction j <;> infer_instance
instance instInnerProductSpaceWithHilbertGrad (d j : ℕ) :
    InnerProductSpace ℝ (WithHilbertGrad d j) := by induction j <;> infer_instance
instance instCompleteSpaceWithHilbertGrad (d j : ℕ) :
    CompleteSpace (WithHilbertGrad d j) := by induction j <;> infer_instance

/-- Continuous linear map sending an operator-normed `IteratedGradient` to its coordinate
representation in `WithHilbertGrad d j`. -/
def toHilbertGrad (d : ℕ) :
    (j : ℕ) → TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j →L[ℝ] WithHilbertGrad d j
  | 0 => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  | j + 1 =>
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d ↦ WithHilbertGrad d j)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin d ↦
        (toHilbertGrad d j).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)))

private theorem toHilbertGrad_succ_apply (d j : ℕ)
    (A : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) (j + 1)) (i : Fin d) :
    (toHilbertGrad d (j + 1) A).ofLp i = toHilbertGrad d j (A (EuclideanSpace.single i 1)) := rfl

/-- The Hilbert norm on `WithHilbertGrad d j` dominates the operator norm on `IteratedGradient`. -/
private theorem norm_le_norm_toHilbertGrad (d : ℕ) :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j),
      ‖A‖ ≤ ‖toHilbertGrad d j A‖
  | 0, A => le_rfl
  | j + 1, A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    have hAv : A v = ∑ i : Fin d, v i • A (EuclideanSpace.single i (1 : ℝ)) := by
      conv_lhs => rw [hv]; simp [map_sum, map_smul]
    calc ‖A v‖ = ‖∑ i : Fin d, v i • A (EuclideanSpace.single i (1 : ℝ))‖ := by rw [hAv]
      _ ≤ ∑ i : Fin d, ‖v i • A (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |v i| * ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by simp [norm_smul]
      _ ≤ ∑ i : Fin d, |v i| * ‖toHilbertGrad d j (A (EuclideanSpace.single i (1 : ℝ)))‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_norm_toHilbertGrad d j _) (abs_nonneg _)
      _ ≤ √(∑ i : Fin d, |v i| ^ 2) *
            √(∑ i : Fin d, ‖toHilbertGrad d j (A (EuclideanSpace.single i (1 : ℝ)))‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖toHilbertGrad d (j + 1) A‖ * ‖v‖ := by
          rw [mul_comm, EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
          simp only [Real.norm_eq_abs]; rfl

/-- Ambient Hilbert space of `L²` value and `L²` Hilbert-gradient components up to order `p`. -/
abbrev AmbientHilbert (d : ℕ) (R : ℝ) (p : ℕ) : Type :=
  WithLp 2 (Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) ×
    PiLp 2 (fun j : Fin p ↦ Lp (WithHilbertGrad d j.1) 2
      (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))))))

/-- Linear embedding of `TauCeti.Wkp volume (cubeOpen d R) 2 p` into `AmbientHilbert d R p`. -/
def toAmbientHilbert {d : ℕ} {R : ℝ} {p : ℕ} :
    TauCeti.Wkp volume (cubeOpen d R) 2 p →ₗ[ℝ] AmbientHilbert d R p where
  toFun u := WithLp.toLp 2 (TauCeti.Wkp.value p u, WithLp.toLp 2 fun j : Fin p ↦
    (toHilbertGrad d j.1).compLp (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u)))
  map_add' u v := by
    apply WithLp.ofLp_injective 2; ext1; · simp [TauCeti.Wkp.value_add]
    apply WithLp.ofLp_injective 2; funext j
    have h0 := ((TauCeti.Wkp.iteratedGradientL j.1).comp (wkpCastLe p (j.1 + 1) j.2)).map_add u v
    simp only [ContinuousLinearMap.comp_apply] at h0
    simp_rw [← TauCeti.Wkp.iteratedGradientL_apply]
    have h1 := ((toHilbertGrad d j.1).compLpL 2
      (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))))).map_add
      (TauCeti.Wkp.iteratedGradientL j.1 (wkpCastLe p (j.1 + 1) j.2 u))
      (TauCeti.Wkp.iteratedGradientL j.1 (wkpCastLe p (j.1 + 1) j.2 v))
    change (toHilbertGrad d j.1).compLp (TauCeti.Wkp.iteratedGradientL j.1 _) =
      (toHilbertGrad d j.1).compLp _ + (toHilbertGrad d j.1).compLp _; rw [h0]; exact h1
  map_smul' c u := by
    apply WithLp.ofLp_injective 2; ext1; · simp [TauCeti.Wkp.value_smul]
    apply WithLp.ofLp_injective 2; funext j
    have h0 := ((TauCeti.Wkp.iteratedGradientL j.1).comp
      (wkpCastLe p (j.1 + 1) j.2)).map_smul c u
    simp only [ContinuousLinearMap.comp_apply] at h0
    simp_rw [← TauCeti.Wkp.iteratedGradientL_apply]
    have h1 := ((toHilbertGrad d j.1).compLpL 2
      (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))))).map_smul c
      (TauCeti.Wkp.iteratedGradientL j.1 (wkpCastLe p (j.1 + 1) j.2 u))
    change (toHilbertGrad d j.1).compLp (TauCeti.Wkp.iteratedGradientL j.1 _) =
      c • (toHilbertGrad d j.1).compLp _; rw [h0]; exact h1

theorem toAmbientHilbert_injective {d : ℕ} {R : ℝ} {p : ℕ} :
    Function.Injective (toAmbientHilbert (d := d) (R := R) (p := p)) := fun _ _ huv ↦
  TauCeti.Wkp.ext p (congrArg (fun z : AmbientHilbert d R p ↦ (WithLp.ofLp z).1) huv)

private theorem norm_sq_toAmbientHilbert {d : ℕ} {R : ℝ} {p : ℕ}
    (u : TauCeti.Wkp volume (cubeOpen d R) 2 p) :
    ‖toAmbientHilbert (d := d) (R := R) (p := p) u‖ ^ 2 = ‖TauCeti.Wkp.value p u‖ ^ 2 +
      ∑ j : Fin p, ‖(toHilbertGrad d j.1).compLp
        (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u))‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl

private theorem norm_iteratedGradient_le_norm_compLp_toHilbertGrad {d : ℕ} {R : ℝ} (j : ℕ)
    (w : Lp (TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin d)) j) 2
      (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖w‖ ≤ ‖(toHilbertGrad d j).compLp w‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(toHilbertGrad d j).coeFn_compLp w] with x hx
  rw [hx]; exact norm_le_norm_toHilbertGrad d j (w x)

private theorem norm_wkpCastLe_sq_le_sum {d : ℕ} {R : ℝ} {p : ℕ}
    (u : TauCeti.Wkp volume (cubeOpen d R) 2 p) : ∀ (m : ℕ) (hm : m ≤ p),
    ‖wkpCastLe p m hm u‖ ^ 2 ≤ ‖TauCeti.Wkp.value p u‖ ^ 2 +
      ∑ j : Fin m, ‖(toHilbertGrad d j.1).compLp
        (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) (by omega) u))‖ ^ 2
  | 0, hm => by
    have h0 : wkpCastLe p 0 hm u = TauCeti.Wkp.value p u := by
      simpa [TauCeti.Wkp.value_zero] using value_wkpCastLe p 0 hm u
    simp [h0]
  | m + 1, hm => by
    have hsplit := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m
      (wkpCastLe p (m + 1) hm u)
    have hlow :
        TauCeti.Wkp.lowerOrder m (wkpCastLe p (m + 1) hm u) = wkpCastLe p m (by omega) u := by
      apply TauCeti.Wkp.ext m; rw [← TauCeti.Wkp.value_succ, value_wkpCastLe, value_wkpCastLe]
    have hgrad_sq : ‖TauCeti.Wkp.iteratedGradient m (wkpCastLe p (m + 1) hm u)‖ ^ 2 ≤
        ‖(toHilbertGrad d m).compLp
          (TauCeti.Wkp.iteratedGradient m (wkpCastLe p (m + 1) hm u))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedGradient_le_norm_compLp_toHilbertGrad m _) 2
    calc ‖wkpCastLe p (m + 1) hm u‖ ^ 2
        = ‖wkpCastLe p m (by omega) u‖ ^ 2 +
            ‖TauCeti.Wkp.iteratedGradient m (wkpCastLe p (m + 1) hm u)‖ ^ 2 := by rw [hsplit, hlow]
      _ ≤ (‖TauCeti.Wkp.value p u‖ ^ 2 + ∑ j : Fin m, ‖(toHilbertGrad d j.1).compLp
            (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) (by omega) u))‖ ^ 2) +
          ‖(toHilbertGrad d m).compLp
            (TauCeti.Wkp.iteratedGradient m (wkpCastLe p (m + 1) hm u))‖ ^ 2 :=
          add_le_add (norm_wkpCastLe_sq_le_sum u m (by omega)) hgrad_sq
      _ = ‖TauCeti.Wkp.value p u‖ ^ 2 + ∑ j : Fin (m + 1), ‖(toHilbertGrad d j.1).compLp
            (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) (by omega) u))‖ ^ 2 := by
          rw [Fin.sum_univ_castSucc, add_assoc]; rfl

private theorem norm_wkpCastLe_le_norm_toAmbientHilbert {d : ℕ} {R : ℝ} {p : ℕ}
    {m : ℕ} (hm : m ≤ p) (u : TauCeti.Wkp volume (cubeOpen d R) 2 p) :
    ‖wkpCastLe p m hm u‖ ≤ ‖toAmbientHilbert (d := d) (R := R) (p := p) u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_; rw [norm_sq_toAmbientHilbert]
  refine (norm_wkpCastLe_sq_le_sum u m hm).trans ?_; gcongr
  let emb : Fin m ↪ Fin p := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  calc ∑ i : Fin m, ‖(toHilbertGrad d i.1).compLp
          (TauCeti.Wkp.iteratedGradient i.1 (wkpCastLe p (i.1 + 1) (by omega) u))‖ ^ 2
      = ∑ j ∈ Finset.univ.map emb, ‖(toHilbertGrad d j.1).compLp
          (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u))‖ ^ 2 := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    _ ≤ ∑ j : Fin p, ‖(toHilbertGrad d j.1).compLp
          (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private theorem exists_norm_toAmbientHilbert_le (d : ℕ) (R : ℝ) (p : ℕ) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume (cubeOpen d R) 2 p,
      ‖toAmbientHilbert (d := d) (R := R) (p := p) u‖ ≤ C * ‖u‖ := by
  refine ⟨√(1 + ∑ j : Fin p, ‖toHilbertGrad d j.1‖ ^ 2), Real.sqrt_pos.2 (by positivity),
    fun u ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
  rw [norm_sq_toAmbientHilbert, mul_pow, Real.sq_sqrt (by positivity)]
  have hval : ‖TauCeti.Wkp.value p u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 := by
    rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.Wkp.norm_value_le p u) 2
  have hsum : ∑ j : Fin p, ‖(toHilbertGrad d j.1).compLp
        (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u))‖ ^ 2 ≤
      (∑ j : Fin p, ‖toHilbertGrad d j.1‖ ^ 2) * ‖u‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ‖(toHilbertGrad d j.1).compLp
        (TauCeti.Wkp.iteratedGradient j.1 (wkpCastLe p (j.1 + 1) j.2 u))‖ ≤
        ‖toHilbertGrad d j.1‖ * ‖u‖ :=
      ((toHilbertGrad d j.1).norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left ((TauCeti.Wkp.norm_iteratedGradient_le j.1 _).trans
          (norm_wkpCastLe_le p (j.1 + 1) j.2 u)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
  linarith

/-- The Sobolev Hilbert space $H^p(\Omega) = W^{p,2}((-R, R)^d)$ equipped with the $L^2$ inner
product of all weak partial derivatives up to order $p$. -/
structure HpSpace (d : ℕ) (R : ℝ) (p : ℕ) where
  /-- The underlying `TauCeti.Wkp` Sobolev function in $W^{p,2}((-R, R)^d)$. -/
  toWkp : TauCeti.Wkp volume (cubeOpen d R) 2 p

namespace HpSpace

variable {d : ℕ} {R : ℝ} {p : ℕ}

@[ext] theorem ext {u v : HpSpace d R p} (h : u.toWkp = v.toWkp) : u = v := by
  cases u; cases v; congr

theorem toWkp_injective :
    Function.Injective (toWkp : HpSpace d R p → TauCeti.Wkp volume (cubeOpen d R) 2 p) :=
  fun _ _ h ↦ ext h

/-- Embed an element of `HpSpace d R p` into the ambient Hilbert space `AmbientHilbert d R p`. -/
def toAmbient (u : HpSpace d R p) : AmbientHilbert d R p :=
  toAmbientHilbert (d := d) (R := R) (p := p) u.toWkp

theorem toAmbient_injective :
    Function.Injective (toAmbient : HpSpace d R p → AmbientHilbert d R p) :=
  (toAmbientHilbert_injective (d := d) (R := R) (p := p)).comp toWkp_injective

noncomputable instance instAddCommGroup : AddCommGroup (HpSpace d R p) :=
  let _ : Zero (HpSpace d R p) := ⟨⟨0⟩⟩
  let _ : Add (HpSpace d R p) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp⟩⟩
  let _ : Neg (HpSpace d R p) := ⟨fun u ↦ ⟨-u.toWkp⟩⟩
  let _ : Sub (HpSpace d R p) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp⟩⟩
  let _ : SMul ℕ (HpSpace d R p) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩
  let _ : SMul ℤ (HpSpace d R p) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩
  Function.Injective.addCommGroup toWkp toWkp_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (HpSpace d R p) :=
  let _ : SMul ℝ (HpSpace d R p) := ⟨fun c u ↦ ⟨c • u.toWkp⟩⟩
  Function.Injective.module ℝ
    ({ toFun := toWkp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : HpSpace d R p →+ _)
    toWkp_injective (fun _ _ ↦ rfl)

@[simp] theorem toWkp_zero : (0 : HpSpace d R p).toWkp = 0 := rfl
@[simp] theorem toWkp_add (u v : HpSpace d R p) : (u + v).toWkp = u.toWkp + v.toWkp := rfl
@[simp] theorem toWkp_neg (u : HpSpace d R p) : (-u).toWkp = -u.toWkp := rfl
@[simp] theorem toWkp_sub (u v : HpSpace d R p) : (u - v).toWkp = u.toWkp - v.toWkp := rfl
@[simp] theorem toWkp_smul (c : ℝ) (u : HpSpace d R p) : (c • u).toWkp = c • u.toWkp := rfl

@[simp] theorem toAmbient_zero : (0 : HpSpace d R p).toAmbient = 0 :=
  (toAmbientHilbert (d := d) (R := R) (p := p)).map_zero
@[simp] theorem toAmbient_add (u v : HpSpace d R p) :
    (u + v).toAmbient = u.toAmbient + v.toAmbient :=
  (toAmbientHilbert (d := d) (R := R) (p := p)).map_add u.toWkp v.toWkp
@[simp] theorem toAmbient_neg (u : HpSpace d R p) : (-u).toAmbient = -u.toAmbient :=
  (toAmbientHilbert (d := d) (R := R) (p := p)).map_neg u.toWkp
@[simp] theorem toAmbient_sub (u v : HpSpace d R p) :
    (u - v).toAmbient = u.toAmbient - v.toAmbient :=
  (toAmbientHilbert (d := d) (R := R) (p := p)).map_sub u.toWkp v.toWkp
@[simp] theorem toAmbient_smul (c : ℝ) (u : HpSpace d R p) :
    (c • u).toAmbient = c • u.toAmbient :=
  (toAmbientHilbert (d := d) (R := R) (p := p)).map_smul c u.toWkp

/-- Linear embedding of `HpSpace d R p` into `AmbientHilbert d R p`. -/
def toAmbientLM (d : ℕ) (R : ℝ) (p : ℕ) : HpSpace d R p →ₗ[ℝ] AmbientHilbert d R p where
  toFun := toAmbient; map_add' := toAmbient_add; map_smul' := toAmbient_smul

theorem toAmbientLM_injective :
    Function.Injective (toAmbientLM d R p).toAddMonoidHom := toAmbient_injective

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HpSpace d R p) :=
  NormedAddCommGroup.induced (HpSpace d R p) (AmbientHilbert d R p)
    (toAmbientLM d R p).toAddMonoidHom toAmbientLM_injective

noncomputable instance instNormedSpace : NormedSpace ℝ (HpSpace d R p) :=
  NormedSpace.induced ℝ (HpSpace d R p) (AmbientHilbert d R p) (toAmbientLM d R p)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (HpSpace d R p) :=
  InnerProductSpace.induced (toAmbientLM d R p)

theorem norm_def_ambient (u : HpSpace d R p) : ‖u‖ = ‖toAmbient u‖ := by rfl

theorem norm_sq_eq_inner (u : HpSpace d R p) : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ :=
  (real_inner_self_eq_norm_sq u).symm

theorem norm_toWkp_le (u : HpSpace d R p) : ‖u.toWkp‖ ≤ ‖u‖ := by
  rw [norm_def_ambient, toAmbient]
  simpa [wkpCastLe_self] using norm_wkpCastLe_le_norm_toAmbientHilbert le_rfl u.toWkp

/-- Continuous linear map forgetting the Hilbert inner product back to `TauCeti.Wkp`. -/
def toWkpL (d : ℕ) (R : ℝ) (p : ℕ) :
    HpSpace d R p →L[ℝ] TauCeti.Wkp volume (cubeOpen d R) 2 p :=
  LinearMap.mkContinuous { toFun := toWkp, map_add' := toWkp_add, map_smul' := toWkp_smul } 1
    fun u ↦ by rw [one_mul]; exact norm_toWkp_le u

@[simp] theorem toWkpL_apply (u : HpSpace d R p) : toWkpL d R p u = u.toWkp := by rfl

instance instCompleteSpace : CompleteSpace (HpSpace d R p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_wkp : CauchySeq fun n ↦ (u n).toWkp := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← toWkp_sub]
    exact (norm_toWkp_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hu_wkp; refine ⟨⟨w⟩, ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_norm_toAmbientHilbert_le d R p
  rw [Metric.tendsto_atTop] at hw ⊢; intro ε hε; obtain ⟨N, hN⟩ := hw (ε / C) (div_pos hε hC)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  calc ‖u n - ⟨w⟩‖ = ‖toAmbientHilbert (d := d) (R := R) (p := p) ((u n).toWkp - w)‖ :=
        norm_def_ambient _
    _ ≤ C * ‖(u n).toWkp - w‖ := hbound _
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN n hn) hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

end HpSpace

/-- Continuous linear projection from $H^p(\Omega)$ to $H^1(\Omega)$ for $1 \le p$. -/
def toH1L (d : ℕ) (R : ℝ) (p : ℕ) (hp : 1 ≤ p) : HpSpace d R p →L[ℝ] H1Space d R :=
  (wkpCastLe p 1 hp).comp (HpSpace.toWkpL d R p)

theorem toH1L_apply (d : ℕ) (R : ℝ) (p : ℕ) (hp : 1 ≤ p) (u : HpSpace d R p) :
    toH1L d R p hp u = wkpCastLe p 1 hp u.toWkp := by rfl

theorem norm_toH1L_le (d : ℕ) (R : ℝ) (p : ℕ) (hp : 1 ≤ p) (u : HpSpace d R p) :
    ‖toH1L d R p hp u‖ ≤ ‖u‖ := by
  rw [toH1L_apply, HpSpace.norm_def_ambient, HpSpace.toAmbient]
  exact norm_wkpCastLe_le_norm_toAmbientHilbert hp u.toWkp

theorem value_toH1L (d : ℕ) (R : ℝ) (p : ℕ) (hp : 1 ≤ p) (u : HpSpace d R p) :
    TauCeti.Wkp.value 1 (toH1L d R p hp u) = TauCeti.Wkp.value p u.toWkp := by
  rw [toH1L_apply]; exact value_wkpCastLe p 1 hp u.toWkp

/-- Continuous linear projection from $H^p(\Omega)$ to $H^2(\Omega)$ for $2 \le p$. -/
def toH2L (d : ℕ) (R : ℝ) (p : ℕ) (hp : 2 ≤ p) : HpSpace d R p →L[ℝ] H2Space d R :=
  (wkpCastLe p 2 hp).comp (HpSpace.toWkpL d R p)

theorem toH2L_apply (d : ℕ) (R : ℝ) (p : ℕ) (hp : 2 ≤ p) (u : HpSpace d R p) :
    toH2L d R p hp u = wkpCastLe p 2 hp u.toWkp := by rfl

theorem norm_toH2L_le (d : ℕ) (R : ℝ) (p : ℕ) (hp : 2 ≤ p) (u : HpSpace d R p) :
    ‖toH2L d R p hp u‖ ≤ ‖u‖ := by
  rw [toH2L_apply, HpSpace.norm_def_ambient, HpSpace.toAmbient]
  exact norm_wkpCastLe_le_norm_toAmbientHilbert hp u.toWkp

theorem value_toH2L (d : ℕ) (R : ℝ) (p : ℕ) (hp : 2 ≤ p) (u : HpSpace d R p) :
    TauCeti.Wkp.value 2 (toH2L d R p hp u) = TauCeti.Wkp.value p u.toWkp := by
  rw [toH2L_apply]; exact value_wkpCastLe p 2 hp u.toWkp

end HilbertSetup

/-! ### Section 4.2: Sobolev Embedding $H^p(\Omega) \hookrightarrow C^2(\overline{\Omega})$ -/

section SobolevEmbedding

/-- Equivalently `⌈d / 2⌉ + 2 < p` implies `d < 2 * (p - 2)`. -/
theorem dim_lt_two_mul_sub_two {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    d < 2 * (p - 2) := by
  have hp3 : 3 ≤ p := by have : 0 ≤ Nat.ceil ((d : ℝ) / 2) := Nat.zero_le _; omega
  have hd_half : (d : ℝ) / 2 ≤ ((p - 3 : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hd_le : d ≤ 2 * (p - 3) := by exact_mod_cast (by linarith : (d : ℝ) ≤ 2 * ((p - 3 : ℕ) : ℝ))
  omega

private def splitFirstLIE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 ((EuclideanSpace.consEquivL ℝ n).symm x)
  invFun z := EuclideanSpace.consEquivL ℝ n (WithLp.ofLp z)
  map_add' _ _ := WithLp.ofLp_injective 2 (by simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 (by simp)
  left_inv x := by simp
  right_inv _ := WithLp.ofLp_injective 2 (by simp)
  norm_map' x := by
    change ‖WithLp.toLp 2 ((EuclideanSpace.consEquivL ℝ n).symm x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [EuclideanSpace.consEquivL_symm_apply, Real.norm_eq_abs, sq_abs]; rfl
private def cubeSplitLIE (d : ℕ) [NeZero d] :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.sub_add_cancel (NeZero.pos d)).symm)).trans (splitFirstLIE (d - 1))
private def cubeOpenSplit (d : ℕ) [NeZero d] (R : ℝ) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨cubeSplitLIE d '' (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
    (cubeSplitLIE d).toHomeomorph.isOpenMap _ (cubeOpen d R).isOpen⟩
private theorem cubeSplitLIE_symm_preimage_cubeOpen (d : ℕ) [NeZero d] (R : ℝ) :
    (cubeOpenSplit d R : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (cubeSplitLIE d).symm ⁻¹' (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y
  change y ∈ cubeSplitLIE d '' (cubeOpen d R : Set _) ↔ (cubeSplitLIE d).symm y ∈ cubeOpen d R
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨(cubeSplitLIE d).symm y, hy, by simp⟩⟩
private theorem closure_cubeOpenSplit {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) :
    closure (cubeOpenSplit d R : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      cubeSplitLIE d '' cubeClosed d R := by
  change closure ((cubeSplitLIE d).toHomeomorph '' (cubeOpen d R : Set _)) = _
  rw [← (cubeSplitLIE d).toHomeomorph.image_closure, closure_cubeOpen_eq d hR]; rfl

private theorem exists_wkp_comp_linearIsometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃ₗᵢ[ℝ] Y)
    {U : Opens X} {V : Opens Y} (hUV : (U : Set X) = e ⁻¹' V) :
    ∀ (k : ℕ) (w : TauCeti.Wkp volume V 2 k), ∃ u : TauCeti.Wkp volume U 2 k,
      (TauCeti.Wkp.value k u : X → ℝ) =ᵐ[volume.restrict U] fun x ↦ TauCeti.Wkp.value k w (e x)
  | 0, w => by
    have hmp : MeasurePreserving e (volume.restrict (U : Set X)) (volume.restrict (V : Set Y)) := by
      simpa only [← hUV] using e.measurePreserving.restrict_preimage V.isOpen.measurableSet
    refine ⟨Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value 0 w), ?_⟩
    rw [TauCeti.Wkp.value_zero]; exact Lp.coeFn_compMeasurePreserving (TauCeti.Wkp.value 0 w) hmp
  | k + 1, w => by
    have hmp : MeasurePreserving e (volume.restrict (U : Set X)) (volume.restrict (V : Set Y)) := by
      simpa only [← hUV] using e.measurePreserving.restrict_preimage V.isOpen.measurableSet
    let val := Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value (k + 1) w)
    have hval : (val : X → ℝ) =ᵐ[volume.restrict (U : Set X)]
        fun x ↦ TauCeti.Wkp.value (k + 1) w (e x) :=
      Lp.coeFn_compMeasurePreserving (TauCeti.Wkp.value (k + 1) w) hmp
    set bX := stdOrthonormalBasis ℝ X
    obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn bX val k fun i ↦ by
      obtain ⟨d, hd⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value k w (e (bX i))
      obtain ⟨du, hdu⟩ := exists_wkp_comp_linearIsometryEquiv e hUV k d; refine ⟨du, ?_⟩
      have h1 : HasWeakFDerivOn volume V (TauCeti.Wkp.value (k + 1) w)
          (fun y ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k w) y)) := by
        have hf := TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder k w)
        rwa [TauCeti.Wkp.value_firstOrder] at hf
      have h2 := (h1.comp_continuousLinearEquiv e.toContinuousLinearEquiv e.measurePreserving
        (hUV ▸ mapsTo_preimage e V)).hasWeakLineDerivOn (bX i)
      have h3 : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k w) (e x))
          (e (bX i))) =ᵐ[volume.restrict (U : Set X)] fun x ↦ TauCeti.Wkp.value k d (e x) :=
        hmp.quasiMeasurePreserving.ae_eq_comp ((h1.hasWeakLineDerivOn (e (bX i))).ae_eq hd)
      exact ((h2.congr_ae_deriv h3).congr_ae hval.symm).congr_ae_deriv hdu.symm
    exact ⟨u, hu ▸ hval⟩

private def wkpPullSplitL (d : ℕ) [NeZero d] (R : ℝ) (k : ℕ) :
    TauCeti.Wkp volume (cubeOpen d R) 2 k →L[ℝ] TauCeti.Wkp volume (cubeOpenSplit d R) 2 k := by
  let e := (cubeSplitLIE d).symm
  have hUV : (cubeOpenSplit d R : Set _) = e ⁻¹' (cubeOpen d R : Set _) :=
    cubeSplitLIE_symm_preimage_cubeOpen d R
  have hmp : MeasurePreserving e (volume.restrict (cubeOpenSplit d R : Set _))
      (volume.restrict (cubeOpen d R : Set _)) := by
    simpa only [← hUV] using
      e.measurePreserving.restrict_preimage (cubeOpen d R).isOpen.measurableSet
  let f : TauCeti.Wkp volume (cubeOpen d R) 2 k → TauCeti.Wkp volume (cubeOpenSplit d R) 2 k :=
    fun w ↦ Classical.choose (exists_wkp_comp_linearIsometryEquiv e hUV k w)
  have hf_val : ∀ w, TauCeti.Wkp.value k (f w) =
      Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value k w) := fun w ↦
    Lp.ext ((Classical.choose_spec (exists_wkp_comp_linearIsometryEquiv e hUV k w)).trans
      (Lp.coeFn_compMeasurePreserving (TauCeti.Wkp.value k w) hmp).symm)
  let lin : TauCeti.Wkp volume (cubeOpen d R) 2 k →ₗ[ℝ]
      TauCeti.Wkp volume (cubeOpenSplit d R) 2 k :=
    { toFun := f
      map_add' := fun u v ↦ by
        apply TauCeti.Wkp.ext k
        rw [TauCeti.Wkp.value_add, hf_val, hf_val, hf_val, TauCeti.Wkp.value_add, map_add]
      map_smul' := fun c u ↦ by
        apply TauCeti.Wkp.ext k; simp only [RingHom.id_apply, TauCeti.Wkp.value_smul, hf_val]
        change (Lp.compMeasurePreservingₗᵢ ℝ e hmp) (c • TauCeti.Wkp.value k u) =
          c • (Lp.compMeasurePreservingₗᵢ ℝ e hmp) (TauCeti.Wkp.value k u)
        exact map_smul _ c _ }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u w y hu hy ↦ ?_
  have h1 :
      Tendsto (fun n ↦ TauCeti.Wkp.value k (lin (u n))) atTop (𝓝 (TauCeti.Wkp.value k y)) := by
    have ht := ((TauCeti.Wkp.valueL k).continuous.tendsto y).comp hy
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply k] using ht
  have h2 : Tendsto (fun n ↦ Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value k (u n))) atTop
      (𝓝 (Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value k w))) := by
    have hval : Tendsto (fun n ↦ TauCeti.Wkp.value k (u n)) atTop (𝓝 (TauCeti.Wkp.value k w)) := by
      have ht := ((TauCeti.Wkp.valueL k).continuous.tendsto w).comp hu
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply k] using ht
    exact ((Lp.compMeasurePreservingₗᵢ ℝ e hmp).continuous.tendsto _).comp hval
  rw [show (fun n ↦ TauCeti.Wkp.value k (lin (u n))) =
      fun n ↦ Lp.compMeasurePreserving e hmp (TauCeti.Wkp.value k (u n)) from
    funext fun n ↦ hf_val (u n)] at h1
  apply TauCeti.Wkp.ext k; change TauCeti.Wkp.value k y = TauCeti.Wkp.value k (f w)
  rw [hf_val]; exact tendsto_nhds_unique h1 h2

private theorem value_wkpPullSplitL_ae (d : ℕ) [NeZero d] (R : ℝ) (k : ℕ)
    (w : TauCeti.Wkp volume (cubeOpen d R) 2 k) :
    (TauCeti.Wkp.value k (wkpPullSplitL d R k w) : _ → ℝ) =ᵐ[volume.restrict
      (cubeOpenSplit d R : Set _)] fun y ↦ TauCeti.Wkp.value k w ((cubeSplitLIE d).symm y) := by
  have hcoe : wkpPullSplitL d R k w = Classical.choose (exists_wkp_comp_linearIsometryEquiv
      (cubeSplitLIE d).symm (cubeSplitLIE_symm_preimage_cubeOpen d R) k w) := by
    simp only [wkpPullSplitL, ContinuousLinearMap.coeFn_ofSeqClosedGraph]; rfl
  rw [hcoe]; exact Classical.choose_spec (exists_wkp_comp_linearIsometryEquiv
    (cubeSplitLIE d).symm (cubeSplitLIE_symm_preimage_cubeOpen d R) k w)

private theorem exists_morreySplitHolderL (d : ℕ) [NeZero d] (R : ℝ) (k : ℕ) (hk : d < 2 * k) :
    ∃ T : TauCeti.Wkp volume (cubeOpenSplit d R) 2 k →L[ℝ]
      HolderSpace (1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) /
        ((k : ℝ≥0) * 2))
        (closure (cubeOpenSplit d R : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) ℝ,
      ∀ w, ∀ᵐ y ∂volume, ∀ hy : y ∈ cubeOpenSplit d R,
        T w ⟨y, subset_closure hy⟩ = TauCeti.Wkp.value k w y := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hLip := Convex.exists_isLipschitzDomainWith_image_of_isBounded (convex_cubeOpen d R)
    (cubeOpen d R).isOpen (isBounded_cubeOpen d R) (cubeSplitLIE d).toAffineIsometryEquiv
  have hbdd : IsBounded (cubeOpenSplit d R : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    (cubeSplitLIE d).lipschitzWith.isBounded_image (isBounded_cubeOpen d R)
  have hkp : (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) <
      (k : ℝ≥0) * 2 := by
    rw [← (cubeSplitLIE d).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : d < k * 2)
  exact TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith
    (p := (2 : ℝ≥0)) hkp (Classical.choose_spec hLip) hbdd

private def morreySplitHolderL (d : ℕ) [NeZero d] (R : ℝ) (k : ℕ) (hk : d < 2 * k) :
    TauCeti.Wkp volume (cubeOpenSplit d R) 2 k →L[ℝ]
      HolderSpace (1 - (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) /
        ((k : ℝ≥0) * 2))
        (closure (cubeOpenSplit d R : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) ℝ :=
  Classical.choose (exists_morreySplitHolderL d R k hk)

private theorem morreySplitHolderL_ae (d : ℕ) [NeZero d] (R : ℝ) (k : ℕ) (hk : d < 2 * k)
    (w : TauCeti.Wkp volume (cubeOpenSplit d R) 2 k) :
    ∀ᵐ y ∂volume, ∀ hy : y ∈ cubeOpenSplit d R,
      morreySplitHolderL d R k hk w ⟨y, subset_closure hy⟩ = TauCeti.Wkp.value k w y :=
  Classical.choose_spec (exists_morreySplitHolderL d R k hk) w

private def morreyCubeEval (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (k : ℕ) (hk : d < 2 * k) :
    TauCeti.Wkp volume (cubeOpen d R) 2 k →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
  let _ := Classical.propDecidable
  let T := (morreySplitHolderL d R k hk).comp (wkpPullSplitL d R k)
  { toFun := fun w x ↦ if hx : x ∈ cubeClosed d R then
      T w ⟨cubeSplitLIE d x, by rw [closure_cubeOpenSplit hR]; exact ⟨x, hx, rfl⟩⟩ else 0
    map_add' := fun u v ↦ by
      ext x; by_cases hx : x ∈ cubeClosed d R
      · simp only [Pi.add_apply, hx, ↓reduceDIte, map_add, HolderSpace.add_apply]
      · simp only [Pi.add_apply, hx, ↓reduceDIte, add_zero]
    map_smul' := fun c u ↦ by
      ext x; by_cases hx : x ∈ cubeClosed d R
      · simp only [hx, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, map_smul, HolderSpace.smul_apply,
          RingHom.id_apply]
      · simp only [hx, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply] }

private theorem morreyCubeEval_apply {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R) (k : ℕ)
    (hk : d < 2 * k) (w : TauCeti.Wkp volume (cubeOpen d R) 2 k) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cubeClosed d R) :
    morreyCubeEval d R hR k hk w x =
      (morreySplitHolderL d R k hk).comp (wkpPullSplitL d R k) w
        ⟨cubeSplitLIE d x, by rw [closure_cubeOpenSplit hR]; exact ⟨x, hx, rfl⟩⟩ := by
  dsimp only [morreyCubeEval, LinearMap.coe_mk, AddHom.coe_mk]
  exact dite_eq_left hx

private theorem morreyCubeEval_spec (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (k : ℕ)
    (hk : d < 2 * k) :
    (∀ w, ContinuousOn (morreyCubeEval d R hR k hk w) (cubeClosed d R)) ∧
    (∀ w, morreyCubeEval d R hR k hk w =ᵐ[volume.restrict
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))] TauCeti.Wkp.value k w) ∧
    (∃ C > 0, ∀ (w : TauCeti.Wkp volume (cubeOpen d R) 2 k) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ cubeClosed d R → |morreyCubeEval d R hR k hk w x| ≤ C * ‖w‖) := by
  let T := (morreySplitHolderL d R k hk).comp (wkpPullSplitL d R k)
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, ⟨‖T‖ + 1, by positivity, fun w x hx ↦ ?_⟩⟩
  · have hmap : Continuous (fun z : cubeClosed d R ↦
        (⟨cubeSplitLIE d z.1, by rw [closure_cubeOpenSplit hR]; exact ⟨z.1, z.2, rfl⟩⟩ :
          closure (cubeOpenSplit d R : Set _))) :=
      ((cubeSplitLIE d).continuous.comp continuous_subtype_val).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]; convert (T w).continuous.comp hmap using 1
    ext ⟨x, hx⟩; exact morreyCubeEval_apply hR k hk w hx
  · have hmp : MeasurePreserving (cubeSplitLIE d)
        (volume.restrict (cubeOpen d R : Set _)) (volume.restrict (cubeOpenSplit d R : Set _)) := by
      have hpre : (cubeOpen d R : Set _) = (cubeSplitLIE d) ⁻¹' (cubeOpenSplit d R : Set _) := by
        ext x; change x ∈ cubeOpen d R ↔ cubeSplitLIE d x ∈ cubeSplitLIE d '' (cubeOpen d R : Set _)
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ (cubeSplitLIE d).injective hxy ▸ hy⟩
      simpa only [← hpre] using (cubeSplitLIE d).measurePreserving.restrict_preimage
        (cubeOpenSplit d R).isOpen.measurableSet
    have hT_ae := (cubeSplitLIE d).measurePreserving.quasiMeasurePreserving.tendsto_ae
      (morreySplitHolderL_ae d R k hk (wkpPullSplitL d R k w))
    have hpull_ae := hmp.quasiMeasurePreserving.ae_eq_comp (value_wkpPullSplitL_ae d R k w)
    filter_upwards [ae_restrict_mem (cubeOpen d R).isOpen.measurableSet,
      ae_restrict_of_ae hT_ae, hpull_ae] with x hxΩ h1 h2
    have hxsplit : cubeSplitLIE d x ∈ (cubeOpenSplit d R : Set _) := ⟨x, hxΩ, rfl⟩
    have hval := morreyCubeEval_apply hR k hk w (cubeOpen_subset_cubeClosed d R hxΩ)
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at h2 hval
    rw [hval, h1 hxsplit, h2]; simp
  · rw [morreyCubeEval_apply hR k hk w hx]
    have hpt : |T w ⟨cubeSplitLIE d x, by
        rw [closure_cubeOpenSplit hR]; exact ⟨x, hx, rfl⟩⟩| ≤ ‖T w‖ := by
      simpa [Real.norm_eq_abs] using (T w).norm_apply_le _
    exact hpt.trans
      ((T.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)))

private theorem setIntegral_testFunction_mul (d : ℕ) (R : ℝ)
    (ψ : 𝓓(cubeOpen d R, ℝ)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in cubeOpen d R, ψ x * g x = ∫ x, ψ x * g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [Function.notMem_support.1 fun hmem ↦ hx (ψ.tsupport_subset (subset_tsupport _ hmem)),
      zero_mul]

private def wkpLineDerivL (d : ℕ) (R : ℝ) (m : ℕ) (i : Fin d) :
    TauCeti.Wkp volume (cubeOpen d R) 2 (m + 1) →L[ℝ] TauCeti.Wkp volume (cubeOpen d R) 2 m := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let f : TauCeti.Wkp volume (cubeOpen d R) 2 (m + 1) → TauCeti.Wkp volume (cubeOpen d R) 2 m :=
    fun w ↦ Classical.choose (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m w e)
  have hf : ∀ w, HasWeakLineDerivOn volume (cubeOpen d R)
      (TauCeti.Wkp.value (m + 1) w) (TauCeti.Wkp.value m (f w)) e :=
    fun w ↦ Classical.choose_spec (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m w e)
  let lin : TauCeti.Wkp volume (cubeOpen d R) 2 (m + 1) →ₗ[ℝ]
      TauCeti.Wkp volume (cubeOpen d R) 2 m :=
    { toFun := f
      map_add' := fun u v ↦ by
        apply TauCeti.Wkp.ext m
        have hsum : HasWeakLineDerivOn volume (cubeOpen d R) (TauCeti.Wkp.value (m + 1) (u + v))
            (fun x ↦ TauCeti.Wkp.value m (f u) x + TauCeti.Wkp.value m (f v) x) e := by
          rw [TauCeti.Wkp.value_add]; exact ((hf u).add (hf v)).congr_ae (Lp.coeFn_add _ _).symm
        apply Lp.ext; rw [TauCeti.Wkp.value_add]
        exact ((hf (u + v)).ae_eq hsum).trans (Lp.coeFn_add (TauCeti.Wkp.value m (f u)) _).symm
      map_smul' := fun c u ↦ by
        apply TauCeti.Wkp.ext m
        have hsmul : HasWeakLineDerivOn volume (cubeOpen d R) (TauCeti.Wkp.value (m + 1) (c • u))
            (c • (TauCeti.Wkp.value m (f u) : EuclideanSpace ℝ (Fin d) → ℝ)) e := by
          rw [TauCeti.Wkp.value_smul]; exact ((hf u).const_smul c).congr_ae (Lp.coeFn_smul c _).symm
        apply Lp.ext; simp only [RingHom.id_apply, TauCeti.Wkp.value_smul]
        exact ((hf (c • u)).ae_eq hsmul).trans (Lp.coeFn_smul c (TauCeti.Wkp.value m (f u))).symm }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u w y hu hy ↦ ?_
  apply TauCeti.Wkp.ext m; apply Lp.ext
  change (TauCeti.Wkp.value m y : _ → ℝ) =ᵐ[volume.restrict (cubeOpen d R : Set _)]
    TauCeti.Wkp.value m (f w)
  refine ((hf w).ae_eq ?_).symm; rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, Lp.locallyIntegrableOn _ (by norm_num),
    Lp.locallyIntegrableOn _ (by norm_num), fun φ ↦ ?_⟩
  let dφ : 𝓓(cubeOpen d R, ℝ) := TestFunction.lineDerivCLM ℝ e φ
  have hdφ : ∀ x, dφ x = lineDeriv ℝ (φ : _ → ℝ) x e :=
    fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have h1 : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * TauCeti.Wkp.value (m + 1) (u n) x)
      atTop (𝓝 (∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * TauCeti.Wkp.value (m + 1) w x)) := by
    let ψ₁ : Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :=
      testFunctionLp 2 dφ
    have hcont : Continuous (fun z :
        Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) ↦ ⟪ψ₁, z⟫_ℝ) :=
      continuous_const.inner continuous_id
    have hval_u : Tendsto (fun n ↦ TauCeti.Wkp.value (m + 1) (u n)) atTop
        (𝓝 (TauCeti.Wkp.value (m + 1) w)) := by
      have ht := ((TauCeti.Wkp.valueL (m + 1)).continuous.tendsto w).comp hu
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply (m + 1)] using ht
    have hind : ∀ z : Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))),
        ⟪ψ₁, z⟫_ℝ = ∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * z x := fun z ↦ by
      rw [L2.inner_def]
      have hae : (fun a ↦ ⟪(ψ₁ : _ → ℝ) a, z a⟫_ℝ) =ᵐ[volume.restrict (cubeOpen d R : Set _)]
          fun x ↦ dφ x * z x := by
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 dφ] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hae, setIntegral_testFunction_mul d R dφ]; simp_rw [hdφ]
    simpa only [Function.comp_def, hind] using
      (hcont.tendsto (TauCeti.Wkp.value (m + 1) w)).comp hval_u
  have h2 : Tendsto (fun n ↦ -∫ x, φ x * TauCeti.Wkp.value m (lin (u n)) x) atTop
      (𝓝 (-∫ x, φ x * TauCeti.Wkp.value m y x)) := by
    let ψ₂ : Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :=
      testFunctionLp 2 φ
    have hcont : Continuous (fun z :
        Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) ↦ -⟪ψ₂, z⟫_ℝ) :=
      (continuous_const.inner continuous_id).neg
    have hval_y : Tendsto (fun n ↦ TauCeti.Wkp.value m (lin (u n))) atTop
        (𝓝 (TauCeti.Wkp.value m y)) := by
      have ht := ((TauCeti.Wkp.valueL m).continuous.tendsto y).comp hy
      simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply m] using ht
    have hind : ∀ z : Lp ℝ 2 (volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))),
        -⟪ψ₂, z⟫_ℝ = -∫ x, φ x * z x := fun z ↦ by
      rw [L2.inner_def, ← setIntegral_testFunction_mul d R φ]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    simpa only [Function.comp_def, hind] using (hcont.tendsto (TauCeti.Wkp.value m y)).comp hval_y
  have heq : (fun n ↦ ∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * TauCeti.Wkp.value (m + 1) (u n) x) =
      fun n ↦ -∫ x, φ x * TauCeti.Wkp.value m (lin (u n)) x := funext fun n ↦ by
    change ∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * TauCeti.Wkp.value (m + 1) (u n) x =
      -∫ x, φ x * TauCeti.Wkp.value m (f (u n)) x
    simpa only [smul_eq_mul] using (hasWeakLineDerivOn_iff_testFunction.1 (hf (u n))).2.2.2 φ
  rw [heq] at h1; simpa only [smul_eq_mul] using tendsto_nhds_unique h1 h2

private theorem hasWeakLineDerivOn_wkpLineDerivL (d : ℕ) (R : ℝ) (m : ℕ) (i : Fin d)
    (w : TauCeti.Wkp volume (cubeOpen d R) 2 (m + 1)) :
    HasWeakLineDerivOn volume (cubeOpen d R) (TauCeti.Wkp.value (m + 1) w)
      (TauCeti.Wkp.value m (wkpLineDerivL d R m i w)) (EuclideanSpace.single i 1) := by
  have hcoe : wkpLineDerivL d R m i w = Classical.choose
      (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m w (EuclideanSpace.single i 1)) := by
    simp only [wkpLineDerivL, ContinuousLinearMap.coeFn_ofSeqClosedGraph]; rfl
  rw [hcoe]
  exact Classical.choose_spec
    (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m w (EuclideanSpace.single i 1))

private theorem continuousOn_sum_univ {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {n : ℕ} {s : Set α} {f : Fin n → α → β}
    (hf : ∀ i : Fin n, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) s := by
  classical
  exact Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun i S hi ih ↦
    ((hf i).add ih).congr fun x _ ↦ by simp [Finset.sum_insert hi]

private theorem hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {df : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f (cubeClosed d R))
    (hdf_cont : ∀ i : Fin d, ContinuousOn (df i) (cubeClosed d R))
    (hweak : ∀ i : Fin d,
      HasWeakLineDerivOn volume (cubeOpen d R) f (df i) (EuclideanSpace.single i 1)) :
    let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      fun x ↦ ∑ i : Fin d, (df i x) • (EuclideanSpace.proj i)
    (∀ x ∈ cubeClosed d R, HasFDerivWithinAt f (U x) (cubeClosed d R) x) ∧
    (∀ x ∈ cubeClosed d R, ‖U x‖ ≤ ∑ i : Fin d, |df i x|) := by
  intro U
  have hU_cont : ContinuousOn U (cubeClosed d R) :=
    continuousOn_sum_univ fun i ↦ (hdf_cont i).smul continuousOn_const
  have hU_bound : ∀ x ∈ cubeClosed d R, ‖U x‖ ≤ ∑ i : Fin d, |df i x| := fun x _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun v ↦ by simpa using PiLp.norm_apply_le v i) (abs_nonneg _))
  have hweakF : HasWeakFDerivOn volume (cubeOpen d R) f U := by
    rw [hasWeakFDerivOn_iff]; intro v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    have hUv : (fun x ↦ U x v) = fun x ↦ ∑ i : Fin d, v i * df i x := by
      funext x; simp [U, sum_apply, mul_comm]
    rw [hUv, hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, (hf_cont.mono (cubeOpen_subset_cubeClosed d R)).locallyIntegrableOn
      (cubeOpen d R).isOpen.measurableSet,
      (continuousOn_sum_univ fun i ↦ continuousOn_const.mul
        ((hdf_cont i).mono (cubeOpen_subset_cubeClosed d R))).locallyIntegrableOn
        (cubeOpen d R).isOpen.measurableSet, fun φ ↦ ?_⟩
    have hline : ∀ x, lineDeriv ℝ (φ : _ → ℝ) x v =
        ∑ i : Fin d, v i * lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) := fun x ↦ by
      have hdiff : DifferentiableAt ℝ (φ : _ → ℝ) x := (φ.contDiff.differentiable (by simp)) x
      rw [hdiff.lineDeriv_eq_fderiv]; conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul, hdiff.lineDeriv_eq_fderiv]
    have h1 : ∀ i : Fin d, IntegrableOn (fun x ↦
        v i * (lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x))
        (cubeOpen d R) := fun i ↦ by
      let dφi : 𝓓(cubeOpen d R, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ
      have hdφi : ∀ x, dφi x = lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) :=
        fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
      have h0 := ((hasWeakLineDerivOn_iff_testFunction.1 (hweak i)).2.1
        |>.integrable_smul_left_of_hasCompactSupport dφi.continuous dφi.hasCompactSupport
          dφi.tsupport_subset).const_mul (v i)
      exact (show Integrable (fun x ↦
          v i * (lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x)) volume from
        by convert h0 using 1; ext x; rw [hdφi x, smul_eq_mul]).integrableOn
    have h2 : ∀ i : Fin d, IntegrableOn (fun x ↦ v i * (φ x * df i x)) (cubeOpen d R) := fun i ↦ by
      have h0 := ((hasWeakLineDerivOn_iff_testFunction.1 (hweak i)).2.2.1
        |>.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
          φ.tsupport_subset).const_mul (v i)
      exact (show Integrable (fun x ↦ v i * (φ x * df i x)) volume from by
        simpa only [smul_eq_mul] using h0).integrableOn
    let dφv : 𝓓(cubeOpen d R, ℝ) := TestFunction.lineDerivCLM ℝ v φ
    have hdφv : (dφv : _ → ℝ) = fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v :=
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
    have hrew1 : (∫ x, lineDeriv ℝ (φ : _ → ℝ) x v • f x) = ∑ i : Fin d, v i *
        ∫ x in cubeOpen d R, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x := by
      have h0 : (∫ x, lineDeriv ℝ (φ : _ → ℝ) x v • f x) =
          ∫ x in cubeOpen d R, lineDeriv ℝ (φ : _ → ℝ) x v * f x := by
        simpa only [smul_eq_mul, hdφv] using (setIntegral_testFunction_mul d R dφv f).symm
      rw [h0, show (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v * f x) = fun x ↦ ∑ i : Fin d,
          v i * (lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x) from
        funext fun x ↦ by
          rw [hline x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦ h1 i]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hrew2 : (∫ x, φ x • ∑ i : Fin d, v i * df i x) =
        ∑ i : Fin d, v i * ∫ x in cubeOpen d R, φ x * df i x := by
      have h0 : (∫ x, φ x • ∑ i : Fin d, v i * df i x) =
          ∫ x in cubeOpen d R, φ x * ∑ i : Fin d, v i * df i x := by
        simpa only [smul_eq_mul] using
          (setIntegral_testFunction_mul d R φ (fun x ↦ ∑ i : Fin d, v i * df i x)).symm
      rw [h0, show (fun x ↦ φ x * ∑ i : Fin d, v i * df i x) = fun x ↦ ∑ i : Fin d,
          v i * (φ x * df i x) from
        funext fun x ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        integral_finsetSum Finset.univ fun i _ ↦ h2 i]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hrew1, hrew2]
    have heq_i : ∀ i : Fin d,
        (∫ x in cubeOpen d R, lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x) =
        -∫ x in cubeOpen d R, φ x * df i x := fun i ↦ by
      let dφi : 𝓓(cubeOpen d R, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ
      have hdφi : ∀ x, dφi x = lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) :=
        fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
      have hlhs : (∫ x in cubeOpen d R,
            lineDeriv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1) * f x) = ∫ x, dφi x * f x :=
        (setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ by rw [hdφi x]).trans
          (setIntegral_testFunction_mul d R dφi f)
      rw [hlhs, setIntegral_testFunction_mul d R φ (df i)]
      simpa only [hdφi, smul_eq_mul] using (hasWeakLineDerivOn_iff_testFunction.1 (hweak i)).2.2.2 φ
    simp_rw [heq_i]; simp [Finset.sum_neg_distrib]
  have hf_open : ∀ z ∈ (cubeOpen d R : Set _), HasFDerivAt f (U z) z := fun z hz ↦
    hweakF.hasFDerivAt_of_continuousOn (hf_cont.mono (cubeOpen_subset_cubeClosed d R))
      (hU_cont.mono (cubeOpen_subset_cubeClosed d R)) hz
  refine ⟨fun x hx ↦ ?_, hU_bound⟩
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_cubeClosed d R).uniformContinuousOn_of_continuous hU_cont) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun y hy_dist hy_mem ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hdiff_bound : ‖f y - f x - U x (y - x)‖ ≤ (ε / 2) * ‖y - x‖ := by
    let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hs_pos : ∀ n : ℕ, 0 < s n := fun _ ↦
      sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith))
    have hs_lt_one : ∀ n : ℕ, s n < 1 := fun _ ↦ sub_lt_self _ (by positivity)
    have hs_tendsto : Tendsto s atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1) using 1
        ext n; simp [Function.comp_apply, Nat.cast_add]; ring
      simpa [s] using tendsto_const_nhds.sub h0
    have hmem_open : ∀ {z : EuclideanSpace ℝ (Fin d)}, z ∈ cubeClosed d R →
        ∀ n : ℕ, s n • z ∈ (cubeOpen d R : Set _) := fun {z} hz n i ↦ by
      have hzi := hz i; have h1 := hs_pos n; have h2 := hs_lt_one n
      simp only [PiLp.smul_apply, smul_eq_mul, mem_Ioo]
      constructor <;> nlinarith [hR, hzi.1, hzi.2]
    have hstep_n : ∀ n : ℕ, ‖f (s n • y) - f (s n • x) - U (s n • x) (s n • y - s n • x)‖ ≤
          (ε / 2) * ‖s n • y - s n • x‖ := fun n ↦ by
      let xn := s n • x; let yn := s n • y
      have hseg : segment ℝ xn yn ⊆ (cubeOpen d R : Set _) :=
        (convex_cubeOpen d R).segment_subset (hmem_open hx n) (hmem_open hy_mem n)
      have hnorm_g : ∀ z ∈ segment ℝ xn yn, ‖U z - U xn‖ ≤ ε / 2 := fun z hz ↦ by
        rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz; dsimp only
        have hz_mem : (1 - t) • xn + t • yn ∈ segment ℝ xn yn := by
          rw [segment_eq_image]; exact ⟨t, ht, rfl⟩
        have hzx : dist ((1 - t) • xn + t • yn) xn < δ := by
          rw [dist_eq_norm, show (1 - t) • xn + t • yn - xn = (t * s n) • (y - x) by
            ext i; simp [xn, yn]; ring,
            norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 (hs_pos n).le)]
          have hts : t * s n ≤ 1 := by nlinarith [ht.1, ht.2, hs_pos n, hs_lt_one n]
          exact ((mul_le_mul_of_nonneg_right hts (norm_nonneg _)).trans_eq (one_mul _)).trans_lt
            (by simpa [dist_eq_norm] using hy_dist)
        rw [← dist_eq_norm]
        exact (hδ_unif _ (cubeOpen_subset_cubeClosed d R (hseg hz_mem)) _
          (cubeOpen_subset_cubeClosed d R (hmem_open hx n)) hzx).le
      have hmv := (convex_segment xn yn).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ ((hf_open z (hseg hz)).sub (U xn).hasFDerivAt).hasFDerivWithinAt)
        hnorm_g (left_mem_segment ℝ xn yn) (right_mem_segment ℝ xn yn)
      dsimp only [Pi.sub_apply] at hmv
      rwa [show (f yn - U xn yn) - (f xn - U xn xn) = f yn - f xn - U xn (yn - xn) by
        rw [map_sub]; ring] at hmv
    have hx_tendsto : Tendsto (fun n ↦ s n • x) atTop (𝓝 x) := by
      simpa using hs_tendsto.smul (tendsto_const_nhds (x := x))
    have hy_tendsto : Tendsto (fun n ↦ s n • y) atTop (𝓝 y) := by
      simpa using hs_tendsto.smul (tendsto_const_nhds (x := y))
    have htend_cl : ∀ {β : Type} [TopologicalSpace β] {g : EuclideanSpace ℝ (Fin d) → β}
        {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ cubeClosed d R), ContinuousOn g (cubeClosed d R) →
        Tendsto (fun n ↦ g (s n • z)) atTop (𝓝 (g z)) := fun {β} _ {g z} hz hg ↦
      (hg.continuousWithinAt hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using hs_tendsto.smul (tendsto_const_nhds (x := z)))
          (Eventually.of_forall fun n ↦ cubeOpen_subset_cubeClosed d R (hmem_open hz n)))
    have happly : Tendsto (fun n ↦ U (s n • x) (s n • y - s n • x)) atTop (𝓝 (U x (y - x))) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (U x, y - x)).comp
        ((htend_cl hx hU_cont).prodMk_nhds (hy_tendsto.sub hx_tendsto))
    exact le_of_tendsto_of_tendsto (((htend_cl hy_mem hf_cont).sub (htend_cl hx hf_cont)).sub
      happly).norm (tendsto_const_nhds.mul (hy_tendsto.sub hx_tendsto).norm)
      (Eventually.of_forall hstep_n)
  by_cases hyx : y = x
  · subst hyx; simp [hε]
  · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    calc ‖y - x‖⁻¹ * ‖f y - f x - U x (y - x)‖ ≤ ‖y - x‖⁻¹ * ((ε / 2) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left hdiff_bound (inv_nonneg.2 hnorm_pos.le)
      _ = ε / 2 := by field_simp [hnorm_pos.ne']
      _ < ε := half_lt_self hε

private theorem wkp_value_cast {d : ℕ} {R : ℝ} {p q : ℕ} (h : p = q)
    (w : TauCeti.Wkp volume (cubeOpen d R) 2 p) :
    TauCeti.Wkp.value q (h ▸ w) = TauCeti.Wkp.value p w := by subst h; rfl

private theorem wkp_norm_cast {d : ℕ} {R : ℝ} {p q : ℕ} (h : p = q)
    (w : TauCeti.Wkp volume (cubeOpen d R) 2 p) : ‖h ▸ w‖ = ‖w‖ := by subst h; rfl

/-- The $C^2(\overline{\Omega})$ Sobolev embedding representative of $u \in H^p(\Omega)$ for
$p > \lceil d/2 \rceil + 2$. -/
def sobolevC2Rep (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : HpSpace d R p →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun u := morreyCubeEval d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
    (wkpCastLe p (p - 2) (by omega) u.toWkp)
  map_add' u v := by simp [map_add]
  map_smul' c u := by simp [map_smul]

private theorem hp_eq_sub_two_add_one_add_one {d p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    p = p - 2 + 1 + 1 := by have : 0 ≤ Nat.ceil ((d : ℝ) / 2) := Nat.zero_le _; omega

private def wkpAsTwoAbove {d : ℕ} {R : ℝ} {p : ℕ} (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (u : HpSpace d R p) : TauCeti.Wkp volume (cubeOpen d R) 2 (p - 2 + 1 + 1) :=
  hp_eq_sub_two_add_one_add_one hp ▸ u.toWkp

private def sobolevD1 (d : ℕ) (R : ℝ) (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (u : HpSpace d R p) (j : Fin d) : TauCeti.Wkp volume (cubeOpen d R) 2 (p - 2) :=
  wkpLineDerivL d R (p - 2) j (TauCeti.Wkp.lowerOrder (p - 2 + 1) (wkpAsTwoAbove hp u))

private def sobolevD2 (d : ℕ) (R : ℝ) (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p)
    (u : HpSpace d R p) (i j : Fin d) : TauCeti.Wkp volume (cubeOpen d R) 2 (p - 2) :=
  wkpLineDerivL d R (p - 2) i (wkpLineDerivL d R (p - 2 + 1) j (wkpAsTwoAbove hp u))

/-- Shared first- and second-order weak/classical derivative bundle for `sobolevC2Rep`. -/
private theorem sobolevC2Rep_deriv_props (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) :
    let ev := morreyCubeEval d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
    (∀ j : Fin d, HasWeakLineDerivOn volume (cubeOpen d R) (sobolevC2Rep d R hR p hp u)
      (ev (sobolevD1 d R p hp u j)) (EuclideanSpace.single j 1)) ∧
    (∀ j i : Fin d, HasWeakLineDerivOn volume (cubeOpen d R) (ev (sobolevD1 d R p hp u j))
      (ev (sobolevD2 d R p hp u i j)) (EuclideanSpace.single i 1)) ∧
    (∀ x ∈ cubeClosed d R, fderivWithin ℝ (sobolevC2Rep d R hR p hp u) (cubeClosed d R) x =
      ∑ j : Fin d, ev (sobolevD1 d R p hp u j) x • EuclideanSpace.proj j) := by
  intro ev
  have hu₀_eq : wkpCastLe p (p - 2) (by omega) u.toWkp = TauCeti.Wkp.lowerOrder (p - 2)
      (TauCeti.Wkp.lowerOrder (p - 2 + 1) (wkpAsTwoAbove hp u)) := by
    apply TauCeti.Wkp.ext (p - 2)
    rw [value_wkpCastLe, ← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ]
    exact (wkp_value_cast (hp_eq_sub_two_add_one_add_one hp) u.toWkp).symm
  obtain ⟨hev_cont, hev_ae, _⟩ := morreyCubeEval_spec d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
  have hrep_eq : sobolevC2Rep d R hR p hp u = ev (TauCeti.Wkp.lowerOrder (p - 2)
      (TauCeti.Wkp.lowerOrder (p - 2 + 1) (wkpAsTwoAbove hp u))) := by
    change ev (wkpCastLe p (p - 2) (by omega) u.toWkp) = _; rw [hu₀_eq]
  have hd₁ : ∀ j : Fin d, HasWeakLineDerivOn volume (cubeOpen d R) (sobolevC2Rep d R hR p hp u)
      (ev (sobolevD1 d R p hp u j)) (EuclideanSpace.single j 1) := fun j ↦ by
    rw [hrep_eq]
    have hw := hasWeakLineDerivOn_wkpLineDerivL d R (p - 2) j
      (TauCeti.Wkp.lowerOrder (p - 2 + 1) (wkpAsTwoAbove hp u))
    rw [TauCeti.Wkp.value_succ] at hw
    exact (hw.congr_ae (hev_ae _).symm).congr_ae_deriv (hev_ae _).symm
  have hd₂ : ∀ j i : Fin d, HasWeakLineDerivOn volume (cubeOpen d R)
      (ev (sobolevD1 d R p hp u j)) (ev (sobolevD2 d R p hp u i j))
      (EuclideanSpace.single i 1) := fun j i ↦ by
    have hw := hasWeakLineDerivOn_wkpLineDerivL d R (p - 2) i
      (wkpLineDerivL d R (p - 2 + 1) j (wkpAsTwoAbove hp u))
    have hval1 : TauCeti.Wkp.value (p - 2 + 1)
        (wkpLineDerivL d R (p - 2 + 1) j (wkpAsTwoAbove hp u)) =
        TauCeti.Wkp.value (p - 2) (sobolevD1 d R p hp u j) := by
      apply Lp.ext
      have hw' := hasWeakLineDerivOn_wkpLineDerivL d R (p - 2 + 1) j (wkpAsTwoAbove hp u)
      have hw'' := hasWeakLineDerivOn_wkpLineDerivL d R (p - 2) j
        (TauCeti.Wkp.lowerOrder (p - 2 + 1) (wkpAsTwoAbove hp u))
      rw [TauCeti.Wkp.value_succ] at hw'; exact hw'.ae_eq hw''
    rw [hval1] at hw
    exact (hw.congr_ae (hev_ae _).symm).congr_ae_deriv (hev_ae _).symm
  refine ⟨hd₁, hd₂, fun x hx ↦ ?_⟩
  have hcont0 : ContinuousOn (sobolevC2Rep d R hR p hp u) (cubeClosed d R) := by
    rw [hrep_eq]; exact hev_cont _
  exact ((hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn hR hcont0
    (fun j ↦ hev_cont _) hd₁).1 x hx).fderivWithin (uniqueDiffOn_cubeClosed d hR x hx)

/-- For $p > \lceil d/2 \rceil + 2$, `sobolevC2Rep d R hR p hp u` belongs to
$C^2(\overline{\Omega})$. -/
theorem contDiffOn_sobolevC2Rep (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) :
    ContDiffOn ℝ 2 (sobolevC2Rep d R hR p hp u) (cubeClosed d R) := by
  let ev := morreyCubeEval d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
  obtain ⟨hev_cont, _, _⟩ := morreyCubeEval_spec d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
  obtain ⟨hd₁, hd₂, hfderiv0⟩ := sobolevC2Rep_deriv_props d R hR p hp u
  have hcontDiff1 : ∀ j : Fin d, ContDiffOn ℝ 1 (ev (sobolevD1 d R p hp u j)) (cubeClosed d R) :=
    fun j ↦ by
      obtain ⟨hstep1, _⟩ := hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn hR
        (hev_cont _) (fun i ↦ hev_cont _) (hd₂ j)
      rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_cubeClosed d hR)]
      refine ⟨fun x hx ↦ (hstep1 x hx).differentiableWithinAt, by simp, ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      refine (continuousOn_sum_univ fun i ↦ (hev_cont (sobolevD2 d R p hp u i j)).smul
        (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
          (cubeClosed d R))).congr fun x hx ↦ ?_
      rw [(hstep1 x hx).fderivWithin (uniqueDiffOn_cubeClosed d hR x hx)]; simp
  have hcont0 : ContinuousOn (sobolevC2Rep d R hR p hp u) (cubeClosed d R) := by
    change ContinuousOn (ev (wkpCastLe p (p - 2) (by omega) u.toWkp)) _; exact hev_cont _
  obtain ⟨hstep0, _⟩ := hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn hR hcont0
    (fun j ↦ hev_cont _) hd₁
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_cubeClosed d hR)]
  refine ⟨fun x hx ↦ (hstep0 x hx).differentiableWithinAt, by simp, ?_⟩
  exact (ContDiffOn.sum fun j _ ↦ (hcontDiff1 j).smul contDiffOn_const).congr
    fun x hx ↦ hfderiv0 x hx

/-- `sobolevC2Rep d R hR p hp u` agrees almost everywhere on $\Omega$ with `Wkp.value p u.toWkp`. -/
theorem sobolevC2Rep_ae_eq_value (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) :
    sobolevC2Rep d R hR p hp u =ᵐ[volume.restrict (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.Wkp.value p u.toWkp := by
  obtain ⟨_, hev_ae, _⟩ := morreyCubeEval_spec d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
  refine (hev_ae (wkpCastLe p (p - 2) (by omega) u.toWkp)).trans ?_; rw [value_wkpCastLe]

/-- The classical gradient of `sobolevC2Rep d R hR p hp u` agrees almost everywhere on $\Omega$
with the weak gradient `W1p.gradient (toH1L d R p _ u)`. -/
theorem gradient_sobolevC2Rep_ae_eq (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) :
    gradient (sobolevC2Rep d R hR p hp u) =ᵐ[volume.restrict
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))]
      TauCeti.W1p.gradient (toH1L d R p (by omega) u) := by
  have hc1 : ContDiffOn ℝ 1 (sobolevC2Rep d R hR p hp u) (cubeOpen d R) :=
    ((contDiffOn_sobolevC2Rep d R hR p hp u).mono (cubeOpen_subset_cubeClosed d R)).of_le
      (by norm_num)
  have hval1 : (TauCeti.Wkp.value 1 (toH1L d R p (by omega) u) : _ → ℝ) =ᵐ[volume.restrict
      (cubeOpen d R : Set _)] sobolevC2Rep d R hR p hp u := by
    rw [value_toH1L]; exact (sobolevC2Rep_ae_eq_value d R hR p hp u).symm
  have hgrad := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (toH1L d R p (by omega) u)
    hc1 hval1
  rw [TauCeti.Wkp.iteratedGradient_zero, TauCeti.iteratedGradientChain_zero] at hgrad
  exact hgrad.symm

/-- The classical Laplacian of `sobolevC2Rep d R hR p hp u` agrees almost everywhere on $\Omega$
with the trace of the weak Hessian `Wkp.iteratedGradient 1 (toH2L d R p _ u)`. -/
theorem laplacian_sobolevC2Rep_ae_eq (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (u : HpSpace d R p) :
    laplacian (sobolevC2Rep d R hR p hp u) =ᵐ[volume.restrict
      (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (TauCeti.Wkp.iteratedGradient 1 (toH2L d R p (by omega) u) x) := by
  have hc2 : ContDiffOn ℝ 2 (sobolevC2Rep d R hR p hp u) (cubeOpen d R) :=
    (contDiffOn_sobolevC2Rep d R hR p hp u).mono (cubeOpen_subset_cubeClosed d R)
  have hval2 : (TauCeti.Wkp.value 2 (toH2L d R p (by omega) u) : _ → ℝ) =ᵐ[volume.restrict
      (cubeOpen d R : Set _)] sobolevC2Rep d R hR p hp u := by
    rw [value_toH2L]; exact (sobolevC2Rep_ae_eq_value d R hR p hp u).symm
  have hhess := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (toH2L d R p (by omega) u)
    hc2 hval2
  filter_upwards [hhess] with x hx
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, hx]

private theorem gradWithin_sobolevC2Rep_bound (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ C₁ > 0,
      (∀ (u : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)), x ∈ cubeClosed d R →
        ‖gradWithin d R (sobolevC2Rep d R hR p hp u) x‖ ≤ C₁ * ‖u‖) ∧
      (∀ (u : HpSpace d R p) (z : EuclideanSpace ℝ (Fin d)), z ∈ cubeClosed d R →
        ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          HasFDerivWithinAt (fun y ↦ fderivWithin ℝ (sobolevC2Rep d R hR p hp u) (cubeClosed d R) y)
            L (cubeClosed d R) z ∧ ‖L‖ ≤ C₁ * ‖u‖) := by
  classical
  have hk := dim_lt_two_mul_sub_two hp; let k := p - 2
  have hk2 : p = k + 1 + 1 := hp_eq_sub_two_add_one_add_one hp
  obtain ⟨hev_cont, _, C₀, hC₀, hev_bdd⟩ := morreyCubeEval_spec d R hR k hk
  let S₁ : ℝ := ∑ j : Fin d, ‖wkpLineDerivL d R k j‖
  let S₂ : ℝ := ∑ j : Fin d, ∑ i : Fin d, ‖wkpLineDerivL d R k i‖ * ‖wkpLineDerivL d R (k + 1) j‖
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hproj : ∀ j : Fin d, ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 :=
    fun j ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa using PiLp.norm_apply_le w j
  have hu₂ : ∀ u : HpSpace d R p, ‖wkpAsTwoAbove hp u‖ ≤ ‖u‖ :=
    fun u ↦ (wkp_norm_cast hk2 u.toWkp).trans_le u.norm_toWkp_le
  have hb_proj (j : Fin d) (c : ℝ) :
      ‖c • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ |c| := by
    rw [norm_smul, Real.norm_eq_abs]; simpa using mul_le_mul_of_nonneg_left (hproj j) (abs_nonneg _)
  refine ⟨C₀ * (S₁ + S₂) + 1, by positivity, fun u x hx ↦ ?_, fun u z hz ↦ ?_⟩
  · obtain ⟨_, _, hfderiv0⟩ := sobolevC2Rep_deriv_props d R hR p hp u
    rw [gradWithin_def, LinearIsometryEquiv.norm_map, hfderiv0 x hx]
    have hb : ‖∑ j : Fin d, morreyCubeEval d R hR k hk (sobolevD1 d R p hp u j) x •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ (C₀ * S₁) * ‖u‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (hb_proj j _).trans
        ((hev_bdd (sobolevD1 d R p hp u j) x hx).trans (mul_le_mul_of_nonneg_left
          ((wkpLineDerivL d R k j).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
            ((TauCeti.Wkp.norm_lowerOrder_le (k + 1) (wkpAsTwoAbove hp u)).trans (hu₂ u))
            (norm_nonneg _))) hC₀.le))).trans_eq
        (by simp only [S₁, Finset.mul_sum, Finset.sum_mul, mul_assoc]))
    exact hb.trans (by nlinarith [norm_nonneg u, mul_nonneg hC₀.le hS₂])
  · obtain ⟨_, hd₂, hfderiv0⟩ := sobolevC2Rep_deriv_props d R hR p hp u
    let U₁ : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun j ↦ ∑ i : Fin d,
      morreyCubeEval d R hR k hk (sobolevD2 d R p hp u i j) z • EuclideanSpace.proj i
    have hstep1 : ∀ j : Fin d,
        HasFDerivWithinAt (fun y ↦ morreyCubeEval d R hR k hk (sobolevD1 d R p hp u j) y)
          (U₁ j) (cubeClosed d R) z ∧
        ‖U₁ j‖ ≤ ∑ i : Fin d, |morreyCubeEval d R hR k hk (sobolevD2 d R p hp u i j) z| :=
      fun j ↦ ⟨(hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn hR (hev_cont _)
        (fun i ↦ hev_cont _) (hd₂ j)).1 z hz, (hasFDerivWithinAt_cubeClosed_of_hasWeakLineDerivOn hR
          (hev_cont _) (fun i ↦ hev_cont _) (hd₂ j)).2 z hz⟩
    refine ⟨∑ j : Fin d, (U₁ j).smulRight
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ?_, ?_⟩
    · have hcongr : (fun y ↦ fderivWithin ℝ (sobolevC2Rep d R hR p hp u) (cubeClosed d R) y) =ᶠ[
          𝓝[cubeClosed d R] z] ∑ j : Fin d, fun y ↦
            morreyCubeEval d R hR k hk (sobolevD1 d R p hp u j) y •
              (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ by
          simpa only [Finset.sum_apply] using hfderiv0 y hy
      have hfz : fderivWithin ℝ (sobolevC2Rep d R hR p hp u) (cubeClosed d R) z =
          (∑ j : Fin d, fun y ↦ morreyCubeEval d R hR k hk (sobolevD1 d R p hp u j) y •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) z := by
        simpa only [Finset.sum_apply] using hfderiv0 z hz
      exact (HasFDerivWithinAt.sum fun j _ ↦
        (hstep1 j).1.smul_const (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
        |>.congr_of_eventuallyEq hcongr hfz
    have hsum : ‖∑ j : Fin d, (U₁ j).smulRight
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤
        ∑ j : Fin d, ‖(U₁ j).smulRight
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ :=
      norm_sum_le Finset.univ fun j ↦ (U₁ j).smulRight
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    have hsm : ∀ j : Fin d, ‖(U₁ j).smulRight
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ ‖U₁ j‖ := fun j ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul ((U₁ j).le_opNorm v) (hproj j) (norm_nonneg _)
          (by positivity)).trans_eq (mul_one _)
    have hub : ∀ j : Fin d, ‖U₁ j‖ ≤ C₀ * (∑ i : Fin d,
        ‖wkpLineDerivL d R k i‖ * ‖wkpLineDerivL d R (k + 1) j‖) * ‖u‖ := fun j ↦
      (hstep1 j).2.trans ((Finset.sum_le_sum fun i _ ↦
        (hev_bdd (sobolevD2 d R p hp u i j) z hz).trans (mul_le_mul_of_nonneg_left
          ((wkpLineDerivL d R k i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
            ((wkpLineDerivL d R (k + 1) j).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_left (hu₂ u) (norm_nonneg _))) (norm_nonneg _)))
          hC₀.le)).trans_eq (by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]))
    have hb : ‖∑ j : Fin d, (U₁ j).smulRight
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ (C₀ * S₂) * ‖u‖ :=
      hsum.trans ((Finset.sum_le_sum fun j _ ↦ (hsm j).trans (hub j)).trans_eq
        (by simp only [S₂, Finset.mul_sum, Finset.sum_mul]))
    exact hb.trans (by nlinarith [norm_nonneg u, mul_nonneg hC₀.le hS₁])

private theorem iteratedFDeriv2_sobolevC2Rep_bound (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R)
    (p : ℕ) (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ C₂ > 0, ∀ (u : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)), x ∈ cubeClosed d R →
      ‖iteratedFDeriv ℝ 2 (sobolevC2Rep d R hR p hp u) x‖ ≤ C₂ * ‖u‖ := by
  classical
  obtain ⟨C₁, hC₁, _, hU0_diff⟩ := gradWithin_sobolevC2Rep_bound d R hR p hp
  refine ⟨C₁, hC₁, fun u x hx ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  let D := fderiv ℝ (sobolevC2Rep d R hR p hp u)
  have hev_open : ∀ z ∈ (cubeOpen d R : Set _),
      D =ᶠ[𝓝 z] fun y ↦ fderivWithin ℝ (sobolevC2Rep d R hR p hp u) (cubeClosed d R) y :=
    fun z hz ↦ Filter.eventually_of_mem ((cubeOpen d R).isOpen.mem_nhds hz) fun q hq ↦
      (fderivWithin_of_mem_nhds (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hq)
        (cubeOpen_subset_cubeClosed d R))).symm
  by_cases hx_open : x ∈ (cubeOpen d R : Set _)
  · obtain ⟨L, hL, hLb⟩ := hU0_diff u x hx
    have hL_at := hL.hasFDerivAt (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx_open)
      (cubeOpen_subset_cubeClosed d R))
    rwa [(hL_at.congr_of_eventuallyEq (hev_open x hx_open)).fderiv]
  · by_cases hdiff : DifferentiableAt ℝ D x
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      obtain ⟨c, hc_pos, hc_bound⟩ : ∃ c : ℝ, 0 < c ∧ ‖c • v‖ ≤ R / 2 := by
        refine ⟨(R / 2) / (‖v‖ + 1), by positivity, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      let w : EuclideanSpace ℝ (Fin d) := c • v
      suffices hw : ‖fderiv ℝ D x w‖ ≤ C₁ * ‖u‖ * ‖w‖ by
        rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le] at hw
        exact le_of_mul_le_mul_left (by linarith) hc_pos
      let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have ht_pos : ∀ n, 0 < t n := fun _ ↦ by positivity
      have ht_lt : ∀ n, t n < 1 := fun _ ↦ (div_lt_one (by positivity)).2 (by linarith)
      have ht0 : Tendsto t atTop (𝓝 0) := by
        convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1) using 1
        ext n; simp [t]; ring
      let xn : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (1 - t n) • x
      let yn : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (1 - t n) • x + t n • w
      have hxn_open : ∀ n, xn n ∈ (cubeOpen d R : Set _) := fun n i ↦ by
        have hxi := hx i; have h1 := ht_pos n; have h2 := ht_lt n
        simp only [xn, PiLp.smul_apply, smul_eq_mul, mem_Ioo]
        constructor <;> nlinarith [hR, hxi.1, hxi.2]
      have hyn_open : ∀ n, yn n ∈ (cubeOpen d R : Set _) := fun n i ↦ by
        have hxi := hx i; have hwi : |w i| ≤ R / 2 := (PiLp.norm_apply_le w i).trans hc_bound
        rw [abs_le] at hwi; have h1 := ht_pos n; have h2 := ht_lt n
        simp only [yn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo]
        constructor <;> nlinarith [hR, hxi.1, hxi.2, hwi.1, hwi.2]
      have hmv_n : ∀ n, ‖(t n)⁻¹ • (D (yn n) - D (xn n))‖ ≤ (C₁ * ‖u‖) * ‖w‖ := fun n ↦ by
        have hseg : segment ℝ (xn n) (yn n) ⊆ (cubeOpen d R : Set _) :=
          (convex_cubeOpen d R).segment_subset (hxn_open n) (hyn_open n)
        have hder : ∀ z ∈ segment ℝ (xn n) (yn n),
            ∃ Lz : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
              HasFDerivWithinAt D Lz (segment ℝ (xn n) (yn n)) z ∧ ‖Lz‖ ≤ C₁ * ‖u‖ := fun z hz ↦ by
          obtain ⟨Lz, hLz, hLz_b⟩ := hU0_diff u z (cubeOpen_subset_cubeClosed d R (hseg hz))
          have hLz_at := hLz.hasFDerivAt (Filter.mem_of_superset
            ((cubeOpen d R).isOpen.mem_nhds (hseg hz)) (cubeOpen_subset_cubeClosed d R))
          exact ⟨Lz, (hLz_at.congr_of_eventuallyEq (hev_open z (hseg hz))).hasFDerivWithinAt, hLz_b⟩
        let Lz' := fun z ↦ if hz : z ∈ segment ℝ (xn n) (yn n) then
          Classical.choose (hder z hz) else 0
        have hmv := (convex_segment (xn n) (yn n)).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f' := Lz') (fun z hz ↦ by
            simpa only [Lz', hz, ↓reduceDIte] using (Classical.choose_spec (hder z hz)).1)
          (fun z hz ↦ by
            simpa only [Lz', hz, ↓reduceDIte] using (Classical.choose_spec (hder z hz)).2)
          (left_mem_segment ℝ (xn n) (yn n)) (right_mem_segment ℝ (xn n) (yn n))
        have hdiff_yn : yn n - xn n = t n • w := by simp [xn, yn]
        rw [hdiff_yn, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hmv
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos n).le)]
        exact (mul_le_mul_of_nonneg_left hmv (inv_nonneg.2 (ht_pos n).le)).trans_eq
          (by field_simp [(ht_pos n).ne'])
      let D2 := fderiv ℝ D x
      have hrem : ∀ (zn : ℕ → EuclideanSpace ℝ (Fin d)) (dir : EuclideanSpace ℝ (Fin d)),
          (∀ n, zn n - x = t n • dir) →
          Tendsto (fun n ↦ (t n)⁻¹ • (D (zn n) - D x - D2 (zn n - x))) atTop (𝓝 0) := by
        intro zn dir hdir; rw [Metric.tendsto_nhds]; intro ε hε
        let c0 : ℝ := ε / (‖dir‖ + 1); have hc0 : 0 < c0 := by positivity
        have hzn0 : Tendsto zn atTop (𝓝 x) := by
          have h1 : Tendsto (fun n ↦ x + t n • dir) atTop (𝓝 (x + (0 : ℝ) • dir)) :=
            tendsto_const_nhds.add (ht0.smul (tendsto_const_nhds (x := dir)))
          rw [zero_smul, add_zero] at h1
          rwa [show zn = fun n ↦ x + t n • dir from
            funext fun n ↦ eq_add_of_sub_eq' (by simpa [add_comm] using hdir n)]
        filter_upwards [hzn0.eventually
            (Asymptotics.isLittleO_iff.1 hdiff.hasFDerivAt.isLittleO hc0)] with n hn
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos n).le)]
        have hzn_norm : ‖zn n - x‖ = t n * ‖dir‖ := by
          rw [hdir n, norm_smul, Real.norm_of_nonneg (ht_pos n).le]
        have h1 : (t n)⁻¹ * ‖D (zn n) - D x - D2 (zn n - x)‖ ≤ c0 * ‖dir‖ :=
          (mul_le_mul_of_nonneg_left hn (inv_nonneg.2 (ht_pos n).le)).trans_eq
            (by rw [hzn_norm]; field_simp [(ht_pos n).ne'])
        exact h1.trans_lt (by dsimp only [c0]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                              nlinarith [norm_nonneg dir])
      have hlim_diff : Tendsto (fun n ↦ (t n)⁻¹ • (D (yn n) - D (xn n))) atTop (𝓝 (D2 w)) := by
        have hsub := ((hrem yn (w - x) (fun n ↦ by ext i; simp [yn]; ring)).sub
          (hrem xn (-x) (fun n ↦ by ext i; simp [xn]; ring))).add_const (D2 w)
        rw [sub_self, zero_add] at hsub; convert hsub using 1; ext n z
        have h1 : yn n - x = t n • (w - x) := by ext i; simp [yn]; ring
        have h2 : xn n - x = t n • (-x) := by ext i; simp [xn]; ring
        rw [h1, h2, map_smul, map_smul, map_sub, map_neg]
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply]
        have htn : t n ≠ 0 := (ht_pos n).ne'; field_simp [htn]; ring
      exact le_of_tendsto hlim_diff.norm (Eventually.of_forall hmv_n)
    · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp only [norm_zero]; positivity

/-- Uniform $C^2(\overline{\Omega})$ Sobolev embedding bound: there exists $C_{\mathrm{emb}} > 0$
such that for all $u \in H^p(\Omega)$ and $\mathbf{x} \in \overline{\Omega}$, $|u(\mathbf{x})|$,
$\|\nabla u(\mathbf{x})\|$, and $\|D^2 u(\mathbf{x})\|$ are bounded by
$C_{\mathrm{emb}} \|u\|_{H^p(\Omega)}$. -/
theorem exists_c2_bound_sobolevC2Rep (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    ∃ C_emb > 0, ∀ (u : HpSpace d R p) (x : EuclideanSpace ℝ (Fin d)), x ∈ cubeClosed d R →
      |sobolevC2Rep d R hR p hp u x| ≤ C_emb * ‖u‖ ∧
      ‖gradWithin d R (sobolevC2Rep d R hR p hp u) x‖ ≤ C_emb * ‖u‖ ∧
      ‖iteratedFDeriv ℝ 2 (sobolevC2Rep d R hR p hp u) x‖ ≤ C_emb * ‖u‖ := by
  obtain ⟨_, _, C₀, hC₀, hev_bdd⟩ := morreyCubeEval_spec d R hR (p - 2) (dim_lt_two_mul_sub_two hp)
  obtain ⟨C₁, hC₁, hgrad_bdd, _⟩ := gradWithin_sobolevC2Rep_bound d R hR p hp
  obtain ⟨C₂, hC₂, hhess_bdd⟩ := iteratedFDeriv2_sobolevC2Rep_bound d R hR p hp
  refine ⟨C₀ + C₁ + C₂, by positivity, fun u x hx ↦ ?_⟩
  have hb0 : |sobolevC2Rep d R hR p hp u x| ≤ C₀ * ‖u‖ := (hev_bdd _ x hx).trans
    (mul_le_mul_of_nonneg_left ((norm_wkpCastLe_le p (p - 2) (by omega) u.toWkp).trans
      u.norm_toWkp_le) hC₀.le)
  exact ⟨hb0.trans (by nlinarith [norm_nonneg u]), (hgrad_bdd u x hx).trans
    (by nlinarith [norm_nonneg u]), (hhess_bdd u x hx).trans (by nlinarith [norm_nonneg u])⟩

section PartialZHelpers
variable {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ} {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p}
private theorem partialZWithin_sobolevC2Rep_zero {x : EuclideanSpace ℝ (Fin d)} :
    partialZWithin d R (sobolevC2Rep d R hR p hp 0) x = 0 := by
  have h0 : (sobolevC2Rep d R hR p hp 0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 := by
    ext _; simp [map_zero]
  simp [partialZWithin_def, h0]
private theorem partialZWithin_sobolevC2Rep_add {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cubeClosed d R) (u v : HpSpace d R p) :
    partialZWithin d R (sobolevC2Rep d R hR p hp (u + v)) x =
      partialZWithin d R (sobolevC2Rep d R hR p hp u) x +
        partialZWithin d R (sobolevC2Rep d R hR p hp v) x := by
  have hd (w : HpSpace d R p) :=
    ((contDiffOn_sobolevC2Rep d R hR p hp w).differentiableOn (by norm_num)) x hx
  simp only [partialZWithin_def, map_add,
    fderivWithin_add (uniqueDiffOn_cubeClosed d hR x hx) (hd u) (hd v), add_apply]
private theorem partialZWithin_sobolevC2Rep_smul {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cubeClosed d R) (c : ℝ) (u : HpSpace d R p) :
    partialZWithin d R (sobolevC2Rep d R hR p hp (c • u)) x =
      c * partialZWithin d R (sobolevC2Rep d R hR p hp u) x := by
  have hd := ((contDiffOn_sobolevC2Rep d R hR p hp u).differentiableOn (by norm_num)) x hx
  simp only [partialZWithin_def, map_smul,
    fderivWithin_const_smul (uniqueDiffOn_cubeClosed d hR x hx) hd, smul_apply, smul_eq_mul]
private theorem partialZWithin_sobolevC2Rep_sub {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cubeClosed d R) (u v : HpSpace d R p) :
    partialZWithin d R (sobolevC2Rep d R hR p hp (u - v)) x =
      partialZWithin d R (sobolevC2Rep d R hR p hp u) x -
        partialZWithin d R (sobolevC2Rep d R hR p hp v) x := by
  have hd (w : HpSpace d R p) :=
    ((contDiffOn_sobolevC2Rep d R hR p hp w).differentiableOn (by norm_num)) x hx
  simp only [partialZWithin_def, map_sub,
    fderivWithin_sub (uniqueDiffOn_cubeClosed d hR x hx) (hd u) (hd v), sub_apply]
end PartialZHelpers

/-- Continuous point-evaluation functional `u ↦ sobolevC2Rep d R hR p hp u x` for
`x ∈ cubeClosed d R`. -/
theorem continuous_eval_sobolevC2Rep (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ cubeClosed d R) :
    Continuous fun u : HpSpace d R p ↦ sobolevC2Rep d R hR p hp u x := by
  obtain ⟨C, hC, hbdd⟩ := exists_c2_bound_sobolevC2Rep d R hR p hp
  rw [Metric.continuous_iff]; intro u ε hε; refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
  rw [Real.dist_eq, ← Pi.sub_apply, ← map_sub]
  refine (hbdd (v - u) x hx).1.trans_lt ?_
  calc C * ‖v - u‖ < C * (ε / C) :=
        mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hv) hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-- Continuous boundary normal-derivative functional `u ↦ partialZWithin d R (sobolevC2Rep ... u) x`
for `x ∈ cubeClosed d R`. -/
theorem continuous_partialZ_sobolevC2Rep (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ cubeClosed d R) :
    Continuous fun u : HpSpace d R p ↦ partialZWithin d R (sobolevC2Rep d R hR p hp u) x := by
  obtain ⟨C, hC, hbdd⟩ := exists_c2_bound_sobolevC2Rep d R hR p hp
  rw [Metric.continuous_iff]; intro u ε hε; refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
  rw [Real.dist_eq, ← partialZWithin_sobolevC2Rep_sub hx v u, partialZWithin_eq_inner_gradWithin]
  have h1 : |⟪gradWithin d R (sobolevC2Rep d R hR p hp (v - u)) x,
      EuclideanSpace.single (zIdx d) (1 : ℝ)⟫_ℝ| ≤ C * ‖v - u‖ :=
    ((abs_real_inner_le_norm _ _).trans (by simp)).trans (hbdd (v - u) x hx).2.1
  exact h1.trans_lt ((mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hv) hC).trans_eq
    (mul_div_cancel₀ _ hC.ne'))

end SobolevEmbedding

/-! ### Section 4.3: Admissible Set $H$ and Closed Test Subspace $H_0$ -/

section AdmissibleAndTestSpaces

/-- The admissible affine subset $H = \{u \in H^p(\Omega) : u|_{\partial\Omega} = f,\;
u_z|_{\Gamma^+} = g\}$ of Section 4 (`\label{Jdef}`). -/
def admissibleSet (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (HpSpace d R p) :=
  {u | (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          sobolevC2Rep d R hR p hp u x = f x) ∧
       (∀ x ∈ gammaPlus d R, partialZWithin d R (sobolevC2Rep d R hR p hp u) x = g x)}

/-- Membership characterization for `admissibleSet`. -/
@[simp]
theorem mem_admissibleSet_iff {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : HpSpace d R p} :
    u ∈ admissibleSet d R hR p hp f g ↔
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          sobolevC2Rep d R hR p hp u x = f x) ∧
        (∀ x ∈ gammaPlus d R, partialZWithin d R (sobolevC2Rep d R hR p hp u) x = g x) := by rfl

/-- The closed Hilbert subspace of test functions
$H_0 = \{u \in H^p(\Omega) : u|_{\partial\Omega} = 0,\; u_z|_{\Gamma^+} = 0\}$ of Section 4. -/
def testSubspace (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : Submodule ℝ (HpSpace d R p) where
  carrier := admissibleSet d R hR p hp 0 0
  zero_mem' := ⟨fun x _ ↦ by simp [map_zero], fun _ _ ↦ partialZWithin_sobolevC2Rep_zero⟩
  add_mem' {u v} hu hv := ⟨fun x hx ↦ by simp [map_add, hu.1 x hx, hv.1 x hx],
    fun x hx ↦ by rw [partialZWithin_sobolevC2Rep_add hx.1, hu.2 x hx, hv.2 x hx]; simp⟩
  smul_mem' c {u} hu := ⟨fun x hx ↦ by simp [map_smul, hu.1 x hx],
    fun x hx ↦ by rw [partialZWithin_sobolevC2Rep_smul hx.1, hu.2 x hx]; simp⟩

/-- Membership characterization for `testSubspace`. -/
@[simp]
theorem mem_testSubspace_iff {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} {u : HpSpace d R p} :
    u ∈ testSubspace d R hR p hp ↔
      (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
          sobolevC2Rep d R hR p hp u x = 0) ∧
        (∀ x ∈ gammaPlus d R, partialZWithin d R (sobolevC2Rep d R hR p hp u) x = 0) := by
  change u ∈ admissibleSet d R hR p hp 0 0 ↔ _; simp

/-- `admissibleSet d R hR p hp f g` is closed in $H^p(\Omega)$. -/
theorem isClosed_admissibleSet (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClosed (admissibleSet d R hR p hp f g) := by
  have heq : admissibleSet d R hR p hp f g =
      (⋂ x : frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        {u : HpSpace d R p | sobolevC2Rep d R hR p hp u x.1 = f x.1}) ∩
      (⋂ x : gammaPlus d R,
        {u : HpSpace d R p | partialZWithin d R (sobolevC2Rep d R hR p hp u) x.1 = g x.1}) := by
    ext u; simp [admissibleSet]
  rw [heq]; refine IsClosed.inter (isClosed_iInter fun x ↦ ?_) (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_eq (continuous_eval_sobolevC2Rep d R hR p hp x.1
      ((Eq.mp (congrArg (fun s ↦ x.1 ∈ s) (frontier_cubeOpen_eq d hR)) x.2).1)) continuous_const
  · exact isClosed_eq (continuous_partialZ_sobolevC2Rep d R hR p hp x.1 x.2.1) continuous_const

/-- The test subspace $H_0$ is closed in $H^p(\Omega)$ (hence a complete Hilbert space). -/
theorem isClosed_testSubspace (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) :
    IsClosed (testSubspace d R hR p hp : Set (HpSpace d R p)) :=
  isClosed_admissibleSet d R hR p hp 0 0

instance instCompleteSpaceTestSubspace (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) : CompleteSpace (testSubspace d R hR p hp) :=
  (isClosed_testSubspace d R hR p hp).completeSpace_coe

/-- `admissibleSet d R hR p hp f g` is convex in $H^p(\Omega)$. -/
theorem convex_admissibleSet (d : ℕ) [NeZero d] (R : ℝ) (hR : 0 < R) (p : ℕ)
    (hp : Nat.ceil ((d : ℝ) / 2) + 2 < p) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Convex ℝ (admissibleSet d R hR p hp f g) := fun u hu v hv a b _ _ hab ↦
  ⟨fun x hx ↦ by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu.1 x hx, hv.1 x hx]
    linear_combination f x * hab,
   fun x hx ↦ by
    rw [partialZWithin_sobolevC2Rep_add hx.1, partialZWithin_sobolevC2Rep_smul hx.1,
      partialZWithin_sobolevC2Rep_smul hx.1, hu.2 x hx, hv.2 x hx]
    linear_combination g x * hab⟩

/-- The difference of two functions in `admissibleSet` lies in `testSubspace`. -/
theorem sub_mem_testSubspace {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : HpSpace d R p} (hu : u ∈ admissibleSet d R hR p hp f g)
    (hv : v ∈ admissibleSet d R hR p hp f g) : u - v ∈ testSubspace d R hR p hp :=
  ⟨fun x hx ↦ by simp [map_sub, hu.1 x hx, hv.1 x hx],
   fun x hx ↦ by rw [partialZWithin_sobolevC2Rep_sub hx.1 u v, hu.2 x hx, hv.2 x hx, sub_self]; rfl⟩

/-- Translating an admissible function in $H$ by a test function in $H_0$ stays in $H$. -/
theorem add_mem_admissibleSet {d : ℕ} [NeZero d] {R : ℝ} {hR : 0 < R} {p : ℕ}
    {hp : Nat.ceil ((d : ℝ) / 2) + 2 < p} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u h : HpSpace d R p} (hu : u ∈ admissibleSet d R hR p hp f g)
    (hh : h ∈ testSubspace d R hR p hp) : u + h ∈ admissibleSet d R hR p hp f g :=
  ⟨fun x hx ↦ by simp [map_add, hu.1 x hx, hh.1 x hx],
   fun x hx ↦ by rw [partialZWithin_sobolevC2Rep_add hx.1, hu.2 x hx, hh.2 x hx]; simp⟩

end AdmissibleAndTestSpaces
end Papers.arxiv_2104_05870
