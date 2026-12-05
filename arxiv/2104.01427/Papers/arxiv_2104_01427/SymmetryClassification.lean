module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01427.JetCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lie Point Symmetry Completeness Classification for the NLGK Equation

This module establishes the completeness classification (`Eq. (2.12)`) of infinitesimal Lie point
symmetries of the nonlinear Gardner–Kawahara (NLGK) equation in Section 2 of Swain, Sahoo, and
Singh (`arXiv:2104.01427`). When $\alpha \mu \beta \neq 0$, every smooth point vector field
$V = \xi \partial_x + \eta \partial_t + \phi \partial_u$ (`PointVectorField2D`, representing
$(\xi^1, \xi^2, \eta)$) satisfying `IsNlgkJetSymmetry` ($\mathrm{Pr}^{(5)} V(\Delta_1) = 0$ on
the NLGK jet locus) is a constant linear combination of time and space translations:
$V = c_1 \partial_t + c_2 \partial_x$.

## Main declarations

- `Papers.arxiv_2104_01427.nlgkSymmetry_classify`

## Source correspondence

Cites `mat-template.tex`:
- Section 2:
  `Papers.arxiv_2104_01427.nlgkSymmetry_classify`.

## Source notes

None. (See `Symmetry.lean` for Section 2 notes on literal Eqs. `(2.11)` and `(2.15)`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01427

open EvolutionSymmetry Finset Set
open scoped Topology

/-! ### Smoothness, polynomial probe, and slice jet-vanishing helpers -/

private lemma contDiff_partialX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialX f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_partialX (n := ⊤) (hf.contDiffAt.of_le le_top)

private lemma contDiff_partialT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialT f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_partialT (n := ⊤) (hf.contDiffAt.of_le le_top)

private lemma contDiff_partialU {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialU f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    contDiffAt_partialU (n := ⊤) (hf.contDiffAt.of_le le_top)

private lemma hasDerivAt_comp_sliceX {g : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {x t : ℝ}
    (hg : DifferentiableAt ℝ g (x, t, u x)) (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun y : ℝ ↦ g (y, t, u y))
      (partialX g (x, t, u x) + deriv u x * partialU g (x, t, u x)) x := by
  have hc : HasDerivAt (fun y : ℝ ↦ (y, t, u y)) (1, 0, deriv u x) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk hu.hasDerivAt)
  refine (hg.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  rw [fderiv_base_eq_coord_sum hg]; ring

private lemma contDiff_iteratedDeriv_1d {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simp [hf]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right le_top).clm_apply contDiff_const

private lemma contDiff_deriv_1d {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (deriv f) := by
  simpa using contDiff_iteratedDeriv_1d hf 1

private lemma iteratedDeriv_sub_pow_self (n m : ℕ) (x₀ : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ (x - x₀) ^ m) x₀ =
      if n = m then (m.factorial : ℝ) else 0 := by
  have h : iteratedDeriv n (fun x : ℝ ↦ (x - x₀) ^ m) x₀ =
      iteratedDeriv n (fun x : ℝ ↦ x ^ m) (x₀ - x₀) :=
    congrFun (iteratedDeriv_comp_sub_const n (fun x : ℝ ↦ x ^ m) x₀) x₀
  rw [h, sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma hasDerivAt_affine_plus_pow (x₀ u₀ u₁ c : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    HasDerivAt (fun x : ℝ ↦ u₀ + u₁ * (x - x₀) + c * (x - x₀) ^ m) u₁ x₀ := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have h1 := ((hasDerivAt_id x₀).sub_const x₀).const_mul u₁
  have h2 := (((hasDerivAt_id x₀).sub_const x₀).pow (r + 2)).const_mul c
  simpa using ((hasDerivAt_const x₀ u₀).fun_add h1 |>.fun_add h2).congr_deriv (by simp)

private lemma iteratedDeriv_affine_plus_pow (x₀ u₀ u₁ c : ℝ) (m k : ℕ) (hk : 2 ≤ k) :
    iteratedDeriv k (fun x : ℝ ↦ u₀ + u₁ * (x - x₀) + c * (x - x₀) ^ m) x₀ =
      if k = m then c * (m.factorial : ℝ) else 0 := by
  rw [(rfl : (fun x : ℝ ↦ u₀ + u₁ * (x - x₀) + c * (x - x₀) ^ m) =
    fun x ↦ (u₀ + u₁ * (x - x₀)) + c * (x - x₀) ^ m),
    iteratedDeriv_fun_add ((by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ ↦ u₀ + u₁ * (x - x₀)))
      |>.contDiffAt.of_le le_top) ((by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ ↦ c *
      (x - x₀) ^ m)).contDiffAt.of_le le_top)]
  have hlin0 : iteratedDeriv k (fun x : ℝ ↦ u₀ + u₁ * (x - x₀)) x₀ = 0 := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hd1 : deriv (fun x : ℝ ↦ u₀ + u₁ * (x - x₀)) = fun _ ↦ u₁ := funext fun x ↦ by
      have := (hasDerivAt_const x u₀).fun_add (((hasDerivAt_id x).sub_const x₀).const_mul u₁)
      simp
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]; simp
  rw [hlin0, zero_add, iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_self]
  split_ifs <;> simp

private def polySliceOp (a lam al mu be : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * deriv f x + lam * f x * deriv f x - al * f x ^ 2 * deriv f x +
    mu * iteratedDeriv 3 f x + be * iteratedDeriv 5 f x

private def polySliceSol (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f p.1 - (p.2 - t₀) * polySliceOp a lam al mu be f p.1

private lemma contDiff_polySliceOp {a lam al mu be : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (polySliceOp a lam al mu be f) :=
  (((((contDiff_const.mul (contDiff_deriv_1d hf)).add
    ((contDiff_const.mul hf).mul (contDiff_deriv_1d hf))).sub
    ((contDiff_const.mul (hf.pow 2)).mul (contDiff_deriv_1d hf))).add
    (contDiff_const.mul (contDiff_iteratedDeriv_1d hf 3))).add
    (contDiff_const.mul (contDiff_iteratedDeriv_1d hf 5)))

private lemma contDiff_polySliceSol (a lam al mu be t₀ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (polySliceSol a lam al mu be t₀ f) :=
  (hf.comp contDiff_fst).sub
    ((contDiff_snd.sub contDiff_const).mul ((contDiff_polySliceOp hf).comp contDiff_fst))

private lemma contDiffAt_of_contDiff_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ⊤ f) {n : WithTop ℕ∞}
    {x : E} : ContDiffAt ℝ n f x := hf.contDiffAt.of_le le_top

attribute [local fun_prop] contDiff_partialX contDiff_partialT contDiff_partialU
  contDiff_iteratedDeriv_1d contDiff_deriv_1d contDiff_polySliceOp contDiff_polySliceSol
  contDiffAt_of_contDiff_top

private lemma polySliceSol_slice (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    polySliceSol a lam al mu be t₀ f (x, t₀) = f x := by simp [polySliceSol]

private lemma dxIter_polySliceSol_slice (k : ℕ) (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dxIter k (polySliceSol a lam al mu be t₀ f) (x, t₀) = iteratedDeriv k f x := by
  simp [dxIter_apply, polySliceSol]

private lemma dxtIter0_polySliceSol_slice (k : ℕ) (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dxtIter k 0 (polySliceSol a lam al mu be t₀ f) (x, t₀) = iteratedDeriv k f x := by
  rw [dxtIter_zero_right, dxIter_polySliceSol_slice]

private lemma dt_polySliceSol (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    dt (polySliceSol a lam al mu be t₀ f) p = -polySliceOp a lam al mu be f p.1 := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s - t₀) * polySliceOp a lam al mu be f p.1)
      (polySliceOp a lam al mu be f p.1) p.2 := by
    simpa using ((hasDerivAt_id p.2).sub_const t₀).mul_const (polySliceOp a lam al mu be f p.1)
  have hd : HasDerivAt (fun s : ℝ ↦ f p.1 - (s - t₀) * polySliceOp a lam al mu be f p.1)
      (-polySliceOp a lam al mu be f p.1) p.2 := by
    simpa using (hasDerivAt_const p.2 (f p.1)).fun_sub hd1
  rw [dt_apply]; exact hd.deriv

private lemma dxtIter_one_polySliceSol (k : ℕ) (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    dxtIter k 1 (polySliceSol a lam al mu be t₀ f) p =
      -iteratedDeriv k (polySliceOp a lam al mu be f) p.1 := by
  simp [dxtIter_apply, (funext fun y ↦ dt_polySliceSol a lam al mu be t₀ f (y, p.2) :
    (fun y : ℝ ↦ deriv (fun s ↦ polySliceSol a lam al mu be t₀ f (y, s)) p.2) = _),
    iteratedDeriv_fun_neg]

private lemma nlgkResidual_polySliceSol_slice (a lam al mu be t₀ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nlgkResidual a lam al mu be (polySliceSol a lam al mu be t₀ f) (x, t₀) = 0 := by
  rw [nlgkResidual_apply, dt_polySliceSol, polySliceSol_slice, dxIter_polySliceSol_slice,
    dxIter_polySliceSol_slice, dxIter_polySliceSol_slice, iteratedDeriv_one, polySliceOp]; ring

private lemma nlgkProlongT_eval {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u) :
    nlgkProlongT V u p =
      partialT V.phi (p.1, p.2, u p) + dt u p * partialU V.phi (p.1, p.2, u p) -
        (partialT V.xi (p.1, p.2, u p) + dt u p * partialU V.xi (p.1, p.2, u p)) *
          dxtIter 1 0 u p -
        (partialT V.eta (p.1, p.2, u p) + dt u p * partialU V.eta (p.1, p.2, u p)) *
          dxtIter 0 1 u p := by
  rcases p with ⟨x, t⟩
  rw [nlgkProlongT_eq_prolongT (hxi.contDiffAt.of_le le_top) (heta.contDiffAt.of_le le_top)
      (hphi.contDiffAt.of_le le_top) (hu.contDiffAt.of_le le_top),
    PointVectorField2D.prolongT_def,
    totalDerivBaseT_eq_coord_sum (by rw [jet1Ext2D_fst]; exact hphi.differentiable (by simp) _),
    totalDerivBaseT_eq_coord_sum (by rw [jet1Ext2D_fst]; exact hxi.differentiable (by simp) _),
    totalDerivBaseT_eq_coord_sum (by rw [jet1Ext2D_fst]; exact heta.differentiable (by simp) _)]
  simp only [jet1Ext2D_fst, jet1Ext2D_snd_fst, jet1Ext2D_snd_snd]
  have hut : deriv (fun τ ↦ u (x, τ)) t = dt u (x, t) := rfl
  have hut' : dxtIter 0 1 u (x, t) = dt u (x, t) := dxtIter_zero_one u (x, t)
  have hux : deriv (fun τ ↦ u (τ, t)) x = dxtIter 1 0 u (x, t) := by simp [dxtIter_apply]
  rw [hut, hut', hux]; ring

private lemma nlgkProlongT_eq_of_jet_eq {V : PointVectorField2D} {u1 u0 : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu1 : ContDiff ℝ ⊤ u1) (hu0 : ContDiff ℝ ⊤ u0)
    (hu : u1 p = u0 p) (hux : dxtIter 1 0 u1 p = dxtIter 1 0 u0 p)
    (hut : dt u1 p = dt u0 p) : nlgkProlongT V u1 p = nlgkProlongT V u0 p := by
  rw [nlgkProlongT_eval hxi heta hphi hu1, nlgkProlongT_eval hxi heta hphi hu0, hu, hux, hut]
  simp only [dxtIter_zero_one, hut]

private lemma nlgkProlongT_sub_of_jet_eq {V : PointVectorField2D} {u1 u0 : ℝ × ℝ → ℝ}
    {x₀ t₀ u₀ u₁ : ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu1 : ContDiff ℝ ⊤ u1) (hu0 : ContDiff ℝ ⊤ u0)
    (hu1_at : u1 (x₀, t₀) = u₀) (hu0_at : u0 (x₀, t₀) = u₀)
    (hux1 : dxtIter 1 0 u1 (x₀, t₀) = u₁) (hux0 : dxtIter 1 0 u0 (x₀, t₀) = u₁) :
    nlgkProlongT V u1 (x₀, t₀) - nlgkProlongT V u0 (x₀, t₀) =
      (dt u1 (x₀, t₀) - dt u0 (x₀, t₀)) *
        (partialU V.phi (x₀, t₀, u₀) - u₁ * partialU V.xi (x₀, t₀, u₀) -
          partialT V.eta (x₀, t₀, u₀) -
          (dt u1 (x₀, t₀) + dt u0 (x₀, t₀)) * partialU V.eta (x₀, t₀, u₀)) := by
  rw [nlgkProlongT_eval hxi heta hphi hu1, nlgkProlongT_eval hxi heta hphi hu0,
    hu1_at, hu0_at, hux1, hux0]
  simp only [dxtIter_zero_one]; ring

private def VanishesTo (N : ℕ) (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ m < N, iteratedDeriv m f x₀ = 0

private lemma vanishesTo_zero (f : ℝ → ℝ) (x₀ : ℝ) : VanishesTo 0 f x₀ :=
  fun _ hm ↦ absurd hm (Nat.not_lt_zero _)

private lemma vanishesTo_of_le {M N : ℕ} (hMN : M ≤ N) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : VanishesTo N f x₀) : VanishesTo M f x₀ := fun m hm ↦ hf m (lt_of_lt_of_le hm hMN)

private lemma vanishesTo_add {N : ℕ} {f g : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (hf0 : VanishesTo N f x₀) (hg0 : VanishesTo N g x₀) :
    VanishesTo N (fun y ↦ f y + g y) x₀ := fun m hm ↦ by
  rw [iteratedDeriv_fun_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top),
    hf0 m hm, hg0 m hm, add_zero]

private lemma vanishesTo_sub {N : ℕ} {f g : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (hf0 : VanishesTo N f x₀) (hg0 : VanishesTo N g x₀) :
    VanishesTo N (fun y ↦ f y - g y) x₀ := fun m hm ↦ by
  rw [iteratedDeriv_fun_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top),
    hf0 m hm, hg0 m hm, sub_zero]

private lemma vanishesTo_mul {N : ℕ} {f g : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (hf0 : VanishesTo N f x₀) : VanishesTo N (fun y ↦ f y * g y) x₀ := by
  intro m hm; rw [iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [hf0 i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm)]; ring

private lemma vanishesTo_deriv {N : ℕ} {f : ℝ → ℝ} {x₀ : ℝ} (hf : VanishesTo (N + 1) f x₀) :
    VanishesTo N (deriv f) x₀ := fun m hm ↦ by
  rw [← iteratedDeriv_succ']; exact hf (m + 1) (Nat.succ_lt_succ hm)

private lemma vanishesTo_sub_pow (N : ℕ) (x₀ : ℝ) :
    VanishesTo N (fun y : ℝ ↦ (y - x₀) ^ N) x₀ := fun m hm ↦ by
  rw [iteratedDeriv_sub_pow_self, ite_eq_right_iff]; exact fun h ↦ absurd h (Nat.ne_of_lt hm)

private lemma vanishesTo_comp_slice {N : ℕ} {g : ℝ × ℝ × ℝ → ℝ} {uA uB : ℝ → ℝ} {x₀ t₀ : ℝ}
    (hg : ContDiff ℝ ⊤ g) (huA : ContDiff ℝ ⊤ uA) (huB : ContDiff ℝ ⊤ uB)
    (hdiff : VanishesTo N (fun y ↦ uA y - uB y) x₀) :
    VanishesTo N (fun y ↦ g (y, t₀, uA y) - g (y, t₀, uB y)) x₀ := by
  induction N generalizing g with
  | zero => exact vanishesTo_zero _ _
  | succ N ih =>
    intro m hm
    cases m with
    | zero =>
      have hu0 : uA x₀ - uB x₀ = 0 := by simpa using hdiff 0 (Nat.zero_lt_succ N)
      have heq : uA x₀ = uB x₀ := sub_eq_zero.mp hu0
      simp [heq]
    | succ m =>
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun y ↦ g (y, t₀, uA y) - g (y, t₀, uB y)) =
          fun y ↦ (partialX g (y, t₀, uA y) - partialX g (y, t₀, uB y)) +
            ((partialU g (y, t₀, uA y) - partialU g (y, t₀, uB y)) * deriv uA y +
              (deriv uA y - deriv uB y) * partialU g (y, t₀, uB y)) := by
        ext y
        have h1 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, uA y))
          (huA.differentiable (by simp) y)
        have h2 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, uB y))
          (huB.differentiable (by simp) y)
        rw [(h1.fun_sub h2).deriv]; ring
      rw [hderiv]
      have hdpx := contDiff_partialX hg; have hdpu := contDiff_partialU hg
      have hsubN : VanishesTo N (fun y ↦ uA y - uB y) x₀ := vanishesTo_of_le (Nat.le_succ N) hdiff
      have hduN : VanishesTo N (fun y ↦ deriv uA y - deriv uB y) x₀ := by
        have h1 : (fun y ↦ deriv uA y - deriv uB y) = deriv (fun y ↦ uA y - uB y) := by
          ext y; exact (deriv_sub (huA.differentiable (by simp) y)
            (huB.differentiable (by simp) y)).symm
        rw [h1]; exact vanishesTo_deriv hdiff
      have hc_px : ContDiff ℝ ⊤ (fun y ↦ partialX g (y, t₀, uA y) - partialX g (y, t₀, uB y)) := by
        fun_prop
      have hc_pu : ContDiff ℝ ⊤ (fun y ↦ partialU g (y, t₀, uA y) - partialU g (y, t₀, uB y)) := by
        fun_prop
      have hc_du : ContDiff ℝ ⊤ (fun y ↦ deriv uA y - deriv uB y) := by fun_prop
      have hc_puB : ContDiff ℝ ⊤ (fun y ↦ partialU g (y, t₀, uB y)) := by fun_prop
      exact vanishesTo_add hc_px ((hc_pu.mul (contDiff_deriv_1d huA)).add (hc_du.mul hc_puB))
        (ih hdpx hsubN)
        (vanishesTo_add (hc_pu.mul (contDiff_deriv_1d huA)) (hc_du.mul hc_puB)
          (vanishesTo_mul hc_pu (contDiff_deriv_1d huA) (ih hdpu hsubN))
          (vanishesTo_mul hc_du hc_puB hduN))
        m (Nat.lt_of_succ_lt_succ hm)

private lemma dxIter_comp_slice_eq_of_vanishesTo {N : ℕ} {g : ℝ × ℝ × ℝ → ℝ}
    {u1 u0 : ℝ × ℝ → ℝ} {x₀ t₀ : ℝ}
    (hg : ContDiff ℝ ⊤ g) (hu1 : ContDiff ℝ ⊤ u1) (hu0 : ContDiff ℝ ⊤ u0)
    (hdiff : VanishesTo N (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) x₀)
    {k : ℕ} (hk : k < N) :
    dxIter k (fun q ↦ g (q.1, q.2, u1 q)) (x₀, t₀) =
      dxIter k (fun q ↦ g (q.1, q.2, u0 q)) (x₀, t₀) := by
  have hu1s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u1 (y, t₀)) := hu1.comp (contDiff_id.prodMk contDiff_const)
  have hu0s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u0 (y, t₀)) := hu0.comp (contDiff_id.prodMk contDiff_const)
  simp only [dxIter_apply]
  exact sub_eq_zero.mp (by
    rw [← iteratedDeriv_fun_sub
      (f := fun y ↦ g (y, t₀, u1 (y, t₀))) (g := fun y ↦ g (y, t₀, u0 (y, t₀)))
      (by fun_prop) (by fun_prop)]
    exact vanishesTo_comp_slice hg hu1s hu0s hdiff k hk)

private lemma deriv_sub_pow_eq {uA uB : ℝ → ℝ} {x₀ c : ℝ} {m : ℕ}
    (huA : ContDiff ℝ ⊤ uA) (huB : ContDiff ℝ ⊤ uB)
    (hdiff : ∀ y, uA y - uB y = c * (y - x₀) ^ m) (y : ℝ) :
    deriv uA y - deriv uB y = c * (m : ℝ) * (y - x₀) ^ (m - 1) := by
  have hd : HasDerivAt (fun z : ℝ ↦ c * (z - x₀) ^ m) (c * (m : ℝ) * (y - x₀) ^ (m - 1)) y := by
    simpa [mul_assoc] using ((((hasDerivAt_id y).sub_const x₀).pow m).const_mul c).congr_deriv
      (by simp only [id_eq]; ring)
  rw [← deriv_sub (huA.differentiable (by simp) y) (huB.differentiable (by simp) y),
    (funext hdiff : uA - uB = _), hd.deriv]

private lemma iteratedDeriv4_comp_slice_sub_of_quartic {g : ℝ × ℝ × ℝ → ℝ}
    {uA uB : ℝ → ℝ} {x₀ t₀ : ℝ}
    (hg : ContDiff ℝ ⊤ g) (huA : ContDiff ℝ ⊤ uA) (huB : ContDiff ℝ ⊤ uB)
    (hdiff : ∀ y, uA y - uB y = (1 / 24 : ℝ) * (y - x₀) ^ 4) :
    iteratedDeriv 4 (fun y ↦ g (y, t₀, uA y) - g (y, t₀, uB y)) x₀ =
      partialU g (x₀, t₀, uB x₀) := by
  have hv4 : VanishesTo 4 (fun y ↦ uA y - uB y) x₀ := by
    have heq : (fun y ↦ uA y - uB y) = fun y ↦ (y - x₀) ^ 4 * (1 / 24 : ℝ) := by
      ext y; rw [hdiff]; ring
    rw [heq]; exact vanishesTo_mul (by fun_prop) contDiff_const (vanishesTo_sub_pow 4 x₀)
  rw [iteratedDeriv_succ']
  have hder : deriv (fun y ↦ g (y, t₀, uA y) - g (y, t₀, uB y)) =
      fun y ↦ (partialX g (y, t₀, uA y) - partialX g (y, t₀, uB y)) +
        (partialU g (y, t₀, uA y) - partialU g (y, t₀, uB y)) * deriv uA y +
        (y - x₀) ^ 3 * ((1 / 6 : ℝ) * partialU g (y, t₀, uB y)) := by
    ext y
    have h1 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, uA y))
      (huA.differentiable (by simp) y)
    have h2 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, uB y))
      (huB.differentiable (by simp) y)
    have hdu := deriv_sub_pow_eq huA huB hdiff y
    rw [(h1.fun_sub h2).deriv]; linear_combination partialU g (y, t₀, uB y) * hdu
  rw [hder, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    vanishesTo_comp_slice (contDiff_partialX hg) huA huB hv4 3 (by omega),
    vanishesTo_mul (by fun_prop) (by fun_prop)
      (vanishesTo_comp_slice (contDiff_partialU hg) huA huB hv4) 3 (by omega),
    zero_add, zero_add,
    iteratedDeriv_fun_mul (n := 3) (by fun_prop) (by fun_prop),
    Finset.sum_eq_single 3]
  · simp only [iteratedDeriv_sub_pow_self, ↓reduceIte]; norm_num [Nat.factorial]; ring
  · intro b _ hb; simp [iteratedDeriv_sub_pow_self, hb]
  · intro h3; exact absurd (Finset.mem_range.mpr (by omega)) h3

private lemma nlgkProlongX_succ_slice {k : ℕ} {V : PointVectorField2D} {u : ℝ × ℝ → ℝ}
    {y t₀ : ℝ} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hu : ContDiff ℝ ⊤ u) :
    nlgkProlongX (k + 1) V u (y, t₀) =
      deriv (fun z ↦ nlgkProlongX k V u (z, t₀)) y -
        dxtIter (k + 1) 0 u (y, t₀) *
          (partialX V.xi (y, t₀, u (y, t₀)) +
            deriv (fun z ↦ u (z, t₀)) y * partialU V.xi (y, t₀, u (y, t₀))) -
        dxtIter k 1 u (y, t₀) *
          (partialX V.eta (y, t₀, u (y, t₀)) +
            deriv (fun z ↦ u (z, t₀)) y * partialU V.eta (y, t₀, u (y, t₀))) := by
  rw [nlgkProlongX_apply, V.prolongSpatialIter_succ (hxi.contDiffAt.of_le le_top)
    (heta.contDiffAt.of_le le_top) (hphi.contDiffAt.of_le le_top) (hu.contDiffAt.of_le le_top)]
  have hu_y : DifferentiableAt ℝ (fun z : ℝ ↦ u (z, t₀)) y :=
    (hu.differentiable (by simp) (y, t₀)).comp y
      (differentiableAt_id.prodMk (differentiableAt_const t₀))
  have h1 := hasDerivAt_comp_sliceX (hxi.differentiable (by simp) (y, t₀, u (y, t₀))) hu_y
  have h2 := hasDerivAt_comp_sliceX (heta.differentiable (by simp) (y, t₀, u (y, t₀))) hu_y
  simp only [nlgkProlongX_apply, h1.deriv, h2.deriv]; rfl

private lemma contDiff_dt_slice {u : ℝ × ℝ → ℝ} (t₀ : ℝ) (hu : ContDiff ℝ ⊤ u) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ dt u (y, t₀)) := by
  have heq : dt u = fun p : ℝ × ℝ ↦ fderiv ℝ u p (0, 1) := funext fun p ↦ by
    rw [dt_apply]
    exact ((hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [heq]; exact ((hu.fderiv_right le_top).clm_apply contDiff_const).comp
    (contDiff_id.prodMk contDiff_const)

private lemma contDiff_dxtIter0_slice {u : ℝ × ℝ → ℝ} (t₀ : ℝ) (hu : ContDiff ℝ ⊤ u) (k : ℕ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ dxtIter k 0 u (y, t₀)) := by
  rw [(funext fun y ↦ by simp [dxtIter_apply] :
    (fun y : ℝ ↦ dxtIter k 0 u (y, t₀)) = iteratedDeriv k (fun y : ℝ ↦ u (y, t₀)))]
  exact contDiff_iteratedDeriv_1d (hu.comp (contDiff_id.prodMk contDiff_const)) k

private lemma contDiff_dxtIter1_slice {u : ℝ × ℝ → ℝ} (t₀ : ℝ) (hu : ContDiff ℝ ⊤ u) (k : ℕ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ dxtIter k 1 u (y, t₀)) := by
  rw [(funext fun y ↦ by simp [dxtIter_apply, dt_apply] :
    (fun y : ℝ ↦ dxtIter k 1 u (y, t₀)) = iteratedDeriv k (fun y : ℝ ↦ dt u (y, t₀)))]
  exact contDiff_iteratedDeriv_1d (contDiff_dt_slice t₀ hu) k

private lemma contDiff_nlgkProlongX_slice {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} (t₀ : ℝ)
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u) (k : ℕ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ nlgkProlongX k V u (y, t₀)) := by
  have hus : ContDiff ℝ ⊤ (fun y : ℝ ↦ u (y, t₀)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hV1 := hxi.comp (contDiff_id.prodMk ((contDiff_const (c := t₀)).prodMk hus))
  have hV2 := heta.comp (contDiff_id.prodMk ((contDiff_const (c := t₀)).prodMk hus))
  have hV3 := hphi.comp (contDiff_id.prodMk ((contDiff_const (c := t₀)).prodMk hus))
  have hQ : ContDiff ℝ ⊤ (fun y : ℝ ↦ V.characteristic (jet1Ext2D u y t₀)) := by
    have heq : (fun y : ℝ ↦ V.characteristic (jet1Ext2D u y t₀)) =
        fun y ↦ V.phi (y, t₀, u (y, t₀)) -
          V.xi (y, t₀, u (y, t₀)) * deriv (fun z : ℝ ↦ u (z, t₀)) y -
          V.eta (y, t₀, u (y, t₀)) * dt u (y, t₀) := funext fun y ↦ by
      simp only [PointVectorField2D.characteristic_def, jet1Ext2D_fst, jet1Ext2D_snd_fst,
        jet1Ext2D_snd_snd, dt_apply]
    rw [heq]
    exact hV3.sub (hV1.mul (contDiff_deriv_1d hus)) |>.sub (hV2.mul (contDiff_dt_slice t₀ hu))
  have hdxkQ : ContDiff ℝ ⊤ (fun y : ℝ ↦ partialXT k 0
      (fun q ↦ V.characteristic (jet1Ext2D u q.1 q.2)) y t₀) := by
    rw [(funext fun y ↦ by simp [partialXT_def] :
      (fun y : ℝ ↦ partialXT k 0 (fun q ↦ V.characteristic (jet1Ext2D u q.1 q.2)) y t₀) =
        iteratedDeriv k (fun y : ℝ ↦ V.characteristic (jet1Ext2D u y t₀)))]
    exact contDiff_iteratedDeriv_1d hQ k
  have heq_px : (fun y : ℝ ↦ nlgkProlongX k V u (y, t₀)) =
      fun y ↦ partialXT k 0 (fun q ↦ V.characteristic (jet1Ext2D u q.1 q.2)) y t₀ +
        V.xi (y, t₀, u (y, t₀)) * dxtIter (k + 1) 0 u (y, t₀) +
        V.eta (y, t₀, u (y, t₀)) * dxtIter k 1 u (y, t₀) := funext fun y ↦ by
    simp only [nlgkProlongX_apply, PointVectorField2D.prolongSpatialIter_def,
      PointVectorField2D.prolongMixedEvolution_def]
    rfl
  rw [heq_px]
  exact hdxkQ.add (hV1.mul (contDiff_dxtIter0_slice t₀ hu (k + 1))) |>.add
    (hV2.mul (contDiff_dxtIter1_slice t₀ hu k))

attribute [local fun_prop] contDiff_nlgkProlongX_slice

private lemma iteratedDeriv_iteratedDeriv_eq (m n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, Nat.add_right_comm m 1 n, iteratedDeriv_succ]

private def polyProbe (x₀ u₀ u₁ c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  u₀ + u₁ * (x - x₀) + c * (x - x₀) ^ m

private lemma contDiff_polyProbe (x₀ u₀ u₁ c : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (polyProbe x₀ u₀ u₁ c m) := by
  unfold polyProbe; fun_prop

private lemma polyProbe_deriv_at (x₀ u₀ u₁ c : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    deriv (polyProbe x₀ u₀ u₁ c m) x₀ = u₁ :=
  (hasDerivAt_affine_plus_pow x₀ u₀ u₁ c m hm).deriv

private lemma polyProbe_iteratedDeriv (x₀ u₀ u₁ c : ℝ) (m k : ℕ) (hk : 2 ≤ k) :
    iteratedDeriv k (polyProbe x₀ u₀ u₁ c m) x₀ =
      if k = m then c * (m.factorial : ℝ) else 0 :=
  iteratedDeriv_affine_plus_pow x₀ u₀ u₁ c m k hk

private lemma polyProbe_sub (x₀ u₀ u₁ c : ℝ) (m : ℕ) (x : ℝ) :
    polyProbe x₀ u₀ u₁ c m x - polyProbe x₀ u₀ u₁ 0 m x = c * (x - x₀) ^ m := by
  simp only [polyProbe]; ring

private lemma polyProbe_slice_data (a lam al mu be x₀ t₀ u₀ u₁ c : ℝ) (m : ℕ) (hm : 2 ≤ m)
    {V : PointVectorField2D}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hsym : IsNlgkJetSymmetry a lam al mu be V) :
    let u := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ c m)
    ContDiff ℝ ⊤ u ∧
      prolong5Nlgk V a lam al mu be u (x₀, t₀) = 0 ∧
      u (x₀, t₀) = u₀ ∧
      dxtIter 1 0 u (x₀, t₀) = u₁ ∧
      ∀ k, 2 ≤ k → dxtIter k 0 u (x₀, t₀) = if k = m then c * (m.factorial : ℝ) else 0 := by
  intro u
  have hf := contDiff_polyProbe x₀ u₀ u₁ c m
  have hu := contDiff_polySliceSol a lam al mu be t₀ hf
  refine ⟨hu, prolong5Nlgk_eq_zero_of_isNlgkJetSymmetry hsym
      (hxi.contDiffAt.of_le le_top) (heta.contDiffAt.of_le le_top) (hphi.contDiffAt.of_le le_top)
      (hu.contDiffAt.of_le le_top) (nlgkResidual_polySliceSol_slice a lam al mu be t₀ _ x₀),
    ?_, ?_, fun k hk ↦ ?_⟩
  · simp [u, polySliceSol_slice, polyProbe, zero_pow (by omega : m ≠ 0)]
  · rw [dxtIter0_polySliceSol_slice, iteratedDeriv_one, polyProbe_deriv_at x₀ u₀ u₁ c m hm]
  · rw [dxtIter0_polySliceSol_slice, polyProbe_iteratedDeriv x₀ u₀ u₁ c m k hk]

/-! #### Step 1: Vanishing of $\partial_x \eta$ and $\partial_u \eta$ -/

private lemma polySliceOp_polyProbe9_vanishesTo (a lam al mu be x₀ u₀ u₁ : ℝ) :
    VanishesTo 5 (fun x ↦
      polySliceOp a lam al mu be (polyProbe x₀ u₀ u₁ (1 / 362880) 9) x -
      polySliceOp a lam al mu be (polyProbe x₀ u₀ u₁ 0 9) x -
      (be / 24 : ℝ) * (x - x₀) ^ 4) x₀ := by
  let f1 := polyProbe x₀ u₀ u₁ (1 / 362880) 9
  let f0 := polyProbe x₀ u₀ u₁ 0 9
  have h1 := contDiff_polyProbe x₀ u₀ u₁ (1 / 362880) 9
  have h0 := contDiff_polyProbe x₀ u₀ u₁ 0 9
  have hd1 := contDiff_deriv_1d h1
  have hsub_eq : (fun y ↦ f1 y - f0 y) = fun y ↦ (1 / 362880 : ℝ) * (y - x₀) ^ 9 :=
    funext (polyProbe_sub x₀ u₀ u₁ (1 / 362880) 9)
  have hd1_sub : ∀ x, deriv f1 x - deriv f0 x = (1 / 40320 : ℝ) * (x - x₀) ^ 8 := fun x ↦ by
    rw [deriv_sub_pow_eq h1 h0 (polyProbe_sub x₀ u₀ u₁ (1 / 362880) 9) x]; norm_num
  have hdn (n : ℕ) (x : ℝ) : iteratedDeriv n f1 x - iteratedDeriv n f0 x =
      (1 / 362880 : ℝ) * (Nat.descFactorial 9 n : ℝ) * (x - x₀) ^ (9 - n) := by
    rw [← iteratedDeriv_fun_sub (h1.contDiffAt.of_le le_top) (h0.contDiffAt.of_le le_top),
      hsub_eq, iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ y ^ 9) x₀) x, iteratedDeriv_pow]; ring
  have hv9 : VanishesTo 9 (fun y ↦ f1 y - f0 y) x₀ := by
    rw [(funext fun y ↦ by rw [polyProbe_sub]; ring :
      (fun y ↦ f1 y - f0 y) = fun y ↦ (y - x₀) ^ 9 * (1 / 362880))]
    exact vanishesTo_mul (by fun_prop) contDiff_const (vanishesTo_sub_pow 9 x₀)
  have hdv8 : VanishesTo 8 (fun y ↦ deriv f1 y - deriv f0 y) x₀ := by
    rw [(funext fun y ↦ (deriv_sub (h1.differentiable (by simp) y)
      (h0.differentiable (by simp) y)).symm :
      (fun y ↦ deriv f1 y - deriv f0 y) = _)]
    exact vanishesTo_deriv hv9
  have hv8_9 := vanishesTo_of_le (by omega : 8 ≤ 9) hv9
  have hv_pow (p : ℕ) : VanishesTo 8 (fun y ↦ f1 y ^ p * deriv f1 y -
      f0 y ^ p * deriv f0 y) x₀ := by
    have hpow : VanishesTo 8 (fun y ↦ f1 y ^ p - f0 y ^ p) x₀ := by
      induction p with
      | zero => simp [VanishesTo]
      | succ p ih =>
        rw [(funext fun y ↦ by ring : (fun y ↦ f1 y ^ (p + 1) - f0 y ^ (p + 1)) =
          fun y ↦ (f1 y - f0 y) * f1 y ^ p + (f1 y ^ p - f0 y ^ p) * f0 y)]
        exact vanishesTo_add (by fun_prop) (by fun_prop)
          (vanishesTo_mul (by fun_prop) (by fun_prop) hv8_9)
          (vanishesTo_mul (by fun_prop) (by fun_prop) ih)
    rw [(funext fun y ↦ by ring : (fun y ↦ f1 y ^ p * deriv f1 y - f0 y ^ p * deriv f0 y) =
      fun y ↦ (f1 y ^ p - f0 y ^ p) * deriv f1 y + (deriv f1 y - deriv f0 y) * f0 y ^ p)]
    exact vanishesTo_add (by fun_prop) (by fun_prop)
      (vanishesTo_mul (by fun_prop) hd1 hpow) (vanishesTo_mul (by fun_prop) (by fun_prop) hdv8)
  have heq_rem : (fun x ↦ polySliceOp a lam al mu be f1 x -
      polySliceOp a lam al mu be f0 x - (be / 24 : ℝ) * (x - x₀) ^ 4) =
      fun x ↦ (x - x₀) ^ 8 * (a / 40320 : ℝ) +
        ((f1 x ^ 1 * deriv f1 x - f0 x ^ 1 * deriv f0 x) * lam -
        (f1 x ^ 2 * deriv f1 x - f0 x ^ 2 * deriv f0 x) * al) +
        (x - x₀) ^ 6 * (mu / 720 : ℝ) := funext fun x ↦ by
    have h1x := hd1_sub x; have h3x := hdn 3 x; have h5x := hdn 5 x
    norm_num [Nat.descFactorial] at h3x h5x
    simp only [polySliceOp, pow_one]; linear_combination a * h1x + mu * h3x + be * h5x
  rw [heq_rem]
  refine vanishesTo_add (by fun_prop) (by fun_prop)
    (vanishesTo_add (by fun_prop) (by fun_prop)
      (vanishesTo_of_le (by omega) (vanishesTo_mul (by fun_prop) contDiff_const
        (vanishesTo_sub_pow 8 x₀)))
      (vanishesTo_sub (by fun_prop) (by fun_prop)
        (vanishesTo_of_le (by omega) (vanishesTo_mul (by fun_prop) contDiff_const (hv_pow 1)))
        (vanishesTo_of_le (by omega) (vanishesTo_mul (by fun_prop) contDiff_const (hv_pow 2)))))
    (vanishesTo_of_le (by omega) (vanishesTo_mul (by fun_prop) contDiff_const
      (vanishesTo_sub_pow 6 x₀)))

private lemma vanishesTo_H_slice {u1 u0 : ℝ × ℝ → ℝ} {x₀ t₀ : ℝ}
    (hu1 : ContDiff ℝ ⊤ u1) (hu0 : ContDiff ℝ ⊤ u0)
    (hv9 : VanishesTo 9 (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) x₀)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    VanishesTo 8 (fun y ↦ (partialX g (y, t₀, u1 (y, t₀)) +
      deriv (fun z ↦ u1 (z, t₀)) y * partialU g (y, t₀, u1 (y, t₀))) -
      (partialX g (y, t₀, u0 (y, t₀)) +
      deriv (fun z ↦ u0 (z, t₀)) y * partialU g (y, t₀, u0 (y, t₀)))) x₀ := by
  have hu1s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u1 (y, t₀)) := hu1.comp (contDiff_id.prodMk contDiff_const)
  have hu0s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u0 (y, t₀)) := hu0.comp (contDiff_id.prodMk contDiff_const)
  have hdv8 : VanishesTo 8 (fun y ↦ deriv (fun z ↦ u1 (z, t₀)) y -
      deriv (fun z ↦ u0 (z, t₀)) y) x₀ := by
    rw [(funext fun y ↦ (deriv_sub (hu1s.differentiable (by simp) y)
      (hu0s.differentiable (by simp) y)).symm :
      (fun y ↦ deriv (fun z ↦ u1 (z, t₀)) y - deriv (fun z ↦ u0 (z, t₀)) y) = _)]
    exact vanishesTo_deriv hv9
  rw [(funext fun y ↦ by ring : (fun y ↦ (partialX g (y, t₀, u1 (y, t₀)) +
    deriv (fun z ↦ u1 (z, t₀)) y * partialU g (y, t₀, u1 (y, t₀))) -
    (partialX g (y, t₀, u0 (y, t₀)) + deriv (fun z ↦ u0 (z, t₀)) y *
      partialU g (y, t₀, u0 (y, t₀)))) =
    fun y ↦ (partialX g (y, t₀, u1 (y, t₀)) - partialX g (y, t₀, u0 (y, t₀))) +
      ((partialU g (y, t₀, u1 (y, t₀)) - partialU g (y, t₀, u0 (y, t₀))) *
        deriv (fun z ↦ u1 (z, t₀)) y +
        (deriv (fun z ↦ u1 (z, t₀)) y - deriv (fun z ↦ u0 (z, t₀)) y) *
          partialU g (y, t₀, u0 (y, t₀))))]
  exact vanishesTo_add (by fun_prop) (by fun_prop)
    (vanishesTo_of_le (by omega) (vanishesTo_comp_slice (contDiff_partialX hg) hu1s hu0s hv9))
    (vanishesTo_add (by fun_prop) (by fun_prop)
      (vanishesTo_mul (by fun_prop) (by fun_prop)
        (vanishesTo_of_le (by omega) (vanishesTo_comp_slice (contDiff_partialU hg) hu1s hu0s hv9)))
      (vanishesTo_mul (by fun_prop) (by fun_prop) hdv8))

private lemma partialX_partialU_eta_eq_zero {a lam al mu be : ℝ} (hbe : be ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hsym : IsNlgkJetSymmetry a lam al mu be V) :
    (∀ q : ℝ × ℝ × ℝ, partialX V.eta q = 0) ∧ (∀ q : ℝ × ℝ × ℝ, partialU V.eta q = 0) := by
  have hlin : ∀ (x₀ t₀ u₀ u₁ : ℝ),
      partialX V.eta (x₀, t₀, u₀) + u₁ * partialU V.eta (x₀, t₀, u₀) = 0 := by
    intro x₀ t₀ u₀ u₁
    let f1 := polyProbe x₀ u₀ u₁ (1 / 362880) 9
    let f0 := polyProbe x₀ u₀ u₁ 0 9
    let u1 := polySliceSol a lam al mu be t₀ f1
    let u0 := polySliceSol a lam al mu be t₀ f0
    obtain ⟨hu1, hpro1, hu1_at, hux1_at, _⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ (1 / 362880) 9 (by omega) hxi heta hphi hsym
    obtain ⟨hu0, hpro0, hu0_at, hux0_at, _⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ 0 9 (by omega) hxi heta hphi hsym
    have hrem := polySliceOp_polyProbe9_vanishesTo a lam al mu be x₀ u₀ u₁
    have hdt_eq : dt u1 (x₀, t₀) = dt u0 (x₀, t₀) := by
      rw [dt_polySliceSol, dt_polySliceSol]
      have h0 := hrem 0 (by omega)
      simp only [iteratedDeriv_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero] at h0
      linarith
    have hetat : nlgkProlongT V u1 (x₀, t₀) = nlgkProlongT V u0 (x₀, t₀) :=
      nlgkProlongT_eq_of_jet_eq hxi heta hphi hu1 hu0
        (hu1_at.trans hu0_at.symm) (hux1_at.trans hux0_at.symm) hdt_eq
    have hv9_u : VanishesTo 9 (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) x₀ := by
      have heq : (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) = fun y ↦ (y - x₀) ^ 9 * (1 / 362880 : ℝ) := by
        ext y; simp only [u1, u0, polySliceSol_slice]; rw [polyProbe_sub]; ring
      rw [heq]; exact vanishesTo_mul (by fun_prop) contDiff_const (vanishesTo_sub_pow 9 x₀)
    have hu1s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u1 (y, t₀)) :=
      hu1.comp (contDiff_id.prodMk contDiff_const)
    have hu0s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u0 (y, t₀)) :=
      hu0.comp (contDiff_id.prodMk contDiff_const)
    let A1 (w : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := partialX V.xi (y, t₀, w (y, t₀)) +
      deriv (fun z ↦ w (z, t₀)) y * partialU V.xi (y, t₀, w (y, t₀))
    let A2 (y : ℝ) : ℝ := partialX V.eta (y, t₀, u1 (y, t₀)) +
      deriv (fun z ↦ u1 (z, t₀)) y * partialU V.eta (y, t₀, u1 (y, t₀))
    let D2 (y : ℝ) : ℝ := partialX V.eta (y, t₀, u0 (y, t₀)) +
      deriv (fun z ↦ u0 (z, t₀)) y * partialU V.eta (y, t₀, u0 (y, t₀))
    have hcD2 : ContDiff ℝ ⊤ D2 := by dsimp only [D2]; fun_prop
    have hD2_x₀ : D2 x₀ = partialX V.eta (x₀, t₀, u₀) + u₁ * partialU V.eta (x₀, t₀, u₀) := by
      have hu0_val : u0 (x₀, t₀) = u₀ := hu0_at
      have hdu0_at : deriv (fun z ↦ u0 (z, t₀)) x₀ = u₁ := by
        simpa [dxtIter_zero_right, dxIter_one] using hux0_at
      simp only [D2, hu0_val, hdu0_at]
    let P (j : ℕ) (y : ℝ) : ℝ := (be / 24 : ℝ) * iteratedDeriv j (fun z : ℝ ↦ (z - x₀) ^ 4) y
    let E (k : ℕ) (y : ℝ) : ℝ := nlgkProlongX k V u1 (y, t₀) - nlgkProlongX k V u0 (y, t₀)
    let R (k : ℕ) (y : ℝ) : ℝ := E k y - (k : ℝ) * P (k - 1) y * D2 y
    have hH1 := vanishesTo_of_le (by omega : 5 ≤ 8) (vanishesTo_H_slice hu1 hu0 hv9_u hxi)
    have hH2 := vanishesTo_of_le (by omega : 5 ≤ 8) (vanishesTo_H_slice hu1 hu0 hv9_u heta)
    have hR1 : VanishesTo 5 (R 1) x₀ := by
      rw [(funext fun y ↦ by
        dsimp only [R, E, P]
        rw [nlgkProlongX_succ_slice hxi heta hphi hu1, nlgkProlongX_succ_slice hxi heta hphi hu0]
        simp only [nlgkProlongX_zero, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul,
          zero_add]
        have hd_e1 : DifferentiableAt ℝ (fun z : ℝ ↦ V.phi (z, t₀, u1 (z, t₀))) y :=
          (by fun_prop : ContDiff ℝ ⊤ (fun z : ℝ ↦ V.phi (z, t₀, u1 (z, t₀)))).differentiable
            (by simp) y
        have hd_e0 : DifferentiableAt ℝ (fun z : ℝ ↦ V.phi (z, t₀, u0 (z, t₀))) y :=
          (by fun_prop : ContDiff ℝ ⊤ (fun z : ℝ ↦ V.phi (z, t₀, u0 (z, t₀)))).differentiable
            (by simp) y
        dsimp only [A1, A2, D2, u1, u0] at hd_e1 hd_e0 ⊢
        rw [deriv_fun_sub hd_e1 hd_e0]; ring : R 1 = fun y ↦
          deriv (fun z ↦ V.phi (z, t₀, u1 (z, t₀)) - V.phi (z, t₀, u0 (z, t₀))) y -
          ((dxtIter 1 0 u1 (y, t₀) - dxtIter 1 0 u0 (y, t₀)) * A1 u1 y +
            (A1 u1 y - A1 u0 y) * dxtIter 1 0 u0 (y, t₀)) -
          ((A2 y - D2 y) * (dxtIter 0 1 u1 (y, t₀) - dxtIter 0 1 u0 (y, t₀)) +
            (dxtIter 0 1 u1 (y, t₀) - dxtIter 0 1 u0 (y, t₀) + (be / 24 : ℝ) * (y - x₀) ^ 4) *
              D2 y + (A2 y - D2 y) * dxtIter 0 1 u0 (y, t₀)))]
      have hv_eta : VanishesTo 5
          (deriv (fun y ↦ V.phi (y, t₀, u1 (y, t₀)) - V.phi (y, t₀, u0 (y, t₀)))) x₀ :=
        vanishesTo_of_le (by omega : 5 ≤ 8)
          (vanishesTo_deriv (vanishesTo_comp_slice (t₀ := t₀) hphi hu1s hu0s hv9_u))
      have hux1_diff :
          VanishesTo 5 (fun y ↦ dxtIter 1 0 u1 (y, t₀) - dxtIter 1 0 u0 (y, t₀)) x₀ := by
        rw [(funext fun y ↦ by
          simp only [dxtIter_zero_right, dxIter_one]
          exact (deriv_sub (hu1s.differentiable (by simp) y)
            (hu0s.differentiable (by simp) y)).symm :
          (fun y ↦ dxtIter 1 0 u1 (y, t₀) - dxtIter 1 0 u0 (y, t₀)) =
            deriv (fun y ↦ u1 (y, t₀) - u0 (y, t₀)))]
        exact vanishesTo_of_le (by omega) (vanishesTo_deriv hv9_u)
      have hdt0_rem : VanishesTo 5 (fun y ↦ dxtIter 0 1 u1 (y, t₀) - dxtIter 0 1 u0 (y, t₀) +
          (be / 24 : ℝ) * (y - x₀) ^ 4) x₀ := by
        rw [(funext fun y ↦ by simp only [dxtIter_zero_one, u1, u0, dt_polySliceSol]; ring :
          (fun y ↦ dxtIter 0 1 u1 (y, t₀) - dxtIter 0 1 u0 (y, t₀) + (be / 24 : ℝ) * (y - x₀) ^ 4) =
          fun y ↦ -(polySliceOp a lam al mu be f1 y - polySliceOp a lam al mu be f0 y -
            (be / 24 : ℝ) * (y - x₀) ^ 4))]
        intro k hk; rw [iteratedDeriv_fun_neg, hrem k hk, neg_zero]
      have hc_eta_d : ContDiff ℝ ⊤
          (deriv (fun y ↦ V.phi (y, t₀, u1 (y, t₀)) - V.phi (y, t₀, u0 (y, t₀)))) :=
        contDiff_deriv_1d (by fun_prop)
      have hc1 := (contDiff_dxtIter0_slice t₀ hu1 1).sub (contDiff_dxtIter0_slice t₀ hu0 1)
      have hc2 := (by dsimp only [A1]; fun_prop : ContDiff ℝ ⊤ (A1 u1)).sub
        (by dsimp only [A1]; fun_prop : ContDiff ℝ ⊤ (A1 u0))
      have hc3 := (by dsimp only [A2]; fun_prop : ContDiff ℝ ⊤ A2).sub hcD2
      have hc4 := (contDiff_dxtIter1_slice t₀ hu1 0).sub (contDiff_dxtIter1_slice t₀ hu0 0)
      have hc5 : ContDiff ℝ ⊤
          (fun y ↦ dxtIter 0 1 u1 (y, t₀) - dxtIter 0 1 u0 (y, t₀) +
            (be / 24 : ℝ) * (y - x₀) ^ 4) :=
        hc4.add (by fun_prop)
      have hcA1 : ContDiff ℝ ⊤ (A1 u1) := by dsimp only [A1]; fun_prop
      have hcux10 := contDiff_dxtIter0_slice t₀ hu0 1
      have hcdt0 := contDiff_dxtIter1_slice t₀ hu0 0
      exact vanishesTo_sub
        (hc_eta_d.sub ((hc1.mul hcA1).add (hc2.mul hcux10)))
        (((hc3.mul hc4).add (hc5.mul hcD2)).add (hc3.mul hcdt0))
        (vanishesTo_sub hc_eta_d ((hc1.mul hcA1).add (hc2.mul hcux10)) hv_eta
          (vanishesTo_add (hc1.mul hcA1) (hc2.mul hcux10)
            (vanishesTo_mul hc1 hcA1 hux1_diff)
            (vanishesTo_mul hc2 hcux10 hH1)))
        (vanishesTo_add ((hc3.mul hc4).add (hc5.mul hcD2)) (hc3.mul hcdt0)
          (vanishesTo_add (hc3.mul hc4) (hc5.mul hcD2)
            (vanishesTo_mul hc3 hc4 hH2) (vanishesTo_mul hc5 hcD2 hdt0_rem))
          (vanishesTo_mul hc3 hcdt0 hH2))
    have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → VanishesTo (6 - k) (R k) x₀ →
        VanishesTo (6 - (k + 1)) (R (k + 1)) x₀ := by
      intro k hk1 hk4 hRk
      have hE_step : VanishesTo (5 - k)
          (fun y ↦ E (k + 1) y - (deriv (E k) y + P k y * D2 y)) x₀ := by
        rw [(funext fun y ↦ by
          dsimp only [E, P, u1, u0, f1, f0]
          have hd1 := (contDiff_nlgkProlongX_slice t₀ hxi heta hphi hu1 k).differentiable
            (by simp) y
          have hd0 := (contDiff_nlgkProlongX_slice t₀ hxi heta hphi hu0 k).differentiable
            (by simp) y
          rw [nlgkProlongX_succ_slice hxi heta hphi hu1, nlgkProlongX_succ_slice hxi heta hphi hu0,
            deriv_fun_sub hd1 hd0]
          dsimp only [A1, A2, D2]; ring :
          (fun y ↦ E (k + 1) y - (deriv (E k) y + P k y * D2 y)) =
          fun y ↦ -((dxtIter (k + 1) 0 u1 (y, t₀) - dxtIter (k + 1) 0 u0 (y, t₀)) * A1 u1 y +
            (A1 u1 y - A1 u0 y) * dxtIter (k + 1) 0 u0 (y, t₀)) -
            ((A2 y - D2 y) * (dxtIter k 1 u1 (y, t₀) - dxtIter k 1 u0 (y, t₀)) +
              (dxtIter k 1 u1 (y, t₀) - dxtIter k 1 u0 (y, t₀) + P k y) * D2 y +
              (A2 y - D2 y) * dxtIter k 1 u0 (y, t₀)))]
        have hc_ux1 := contDiff_dxtIter0_slice t₀ hu1 (k + 1)
        have hc_ux0 := contDiff_dxtIter0_slice t₀ hu0 (k + 1)
        have hc_dt1 := contDiff_dxtIter1_slice t₀ hu1 k
        have hc_dt0 := contDiff_dxtIter1_slice t₀ hu0 k
        have hcA1 : ContDiff ℝ ⊤ (A1 u1) := by dsimp only [A1]; fun_prop
        have hcA10 : ContDiff ℝ ⊤ (A1 u0) := by dsimp only [A1]; fun_prop
        have hcA2 : ContDiff ℝ ⊤ A2 := by dsimp only [A2]; fun_prop
        have hcP : ContDiff ℝ ⊤ (P k) := by dsimp only [P]; fun_prop
        have huxk1_diff : VanishesTo (5 - k)
            (fun y ↦ dxtIter (k + 1) 0 u1 (y, t₀) - dxtIter (k + 1) 0 u0 (y, t₀)) x₀ :=
          fun j hj ↦ by
          rw [(funext fun y ↦ by
            simp only [dxtIter_zero_right, dxIter_apply]
            exact (iteratedDeriv_fun_sub (hu1s.contDiffAt.of_le le_top)
              (hu0s.contDiffAt.of_le le_top)).symm :
            (fun y ↦ dxtIter (k + 1) 0 u1 (y, t₀) - dxtIter (k + 1) 0 u0 (y, t₀)) =
              iteratedDeriv (k + 1) (fun y ↦ u1 (y, t₀) - u0 (y, t₀))),
            congrFun (iteratedDeriv_iteratedDeriv_eq j (k + 1) _) x₀]
          exact hv9_u (j + (k + 1)) (by omega)
        have hdtk_rem : VanishesTo (5 - k)
            (fun y ↦ dxtIter k 1 u1 (y, t₀) - dxtIter k 1 u0 (y, t₀) + P k y) x₀ := fun j hj ↦ by
          rw [(funext fun y ↦ by
            dsimp only [P]; simp only [u1, u0, dxtIter_one_polySliceSol]
            have hf1c := contDiff_polySliceOp (a := a) (lam := lam) (al := al) (mu := mu)
              (be := be) (contDiff_polyProbe x₀ u₀ u₁ (1 / 362880) 9)
            have hf0c := contDiff_polySliceOp (a := a) (lam := lam) (al := al) (mu := mu)
              (be := be) (contDiff_polyProbe x₀ u₀ u₁ 0 9)
            rw [iteratedDeriv_fun_sub
              ((hf1c.sub hf0c).contDiffAt.of_le le_top)
              (by fun_prop),
              iteratedDeriv_fun_sub (hf1c.contDiffAt.of_le le_top) (hf0c.contDiffAt.of_le le_top),
              iteratedDeriv_const_mul_field]
            ring : (fun y ↦ dxtIter k 1 u1 (y, t₀) - dxtIter k 1 u0 (y, t₀) + P k y) =
            fun y ↦ -iteratedDeriv k (fun z ↦ polySliceOp a lam al mu be f1 z -
              polySliceOp a lam al mu be f0 z - (be / 24 : ℝ) * (z - x₀) ^ 4) y),
            iteratedDeriv_fun_neg, congrFun (iteratedDeriv_iteratedDeriv_eq j k _) x₀,
            hrem (j + k) (by omega), neg_zero]
        have hterm1 := vanishesTo_add ((hc_ux1.sub hc_ux0).mul hcA1) ((hcA1.sub hcA10).mul hc_ux0)
          (vanishesTo_mul (hc_ux1.sub hc_ux0) hcA1 huxk1_diff)
          (vanishesTo_mul (hcA1.sub hcA10) hc_ux0 (vanishesTo_of_le (by omega) hH1))
        have hterm2 := vanishesTo_add
          (((hcA2.sub hcD2).mul (hc_dt1.sub hc_dt0)).add (((hc_dt1.sub hc_dt0).add hcP).mul hcD2))
          ((hcA2.sub hcD2).mul hc_dt0)
          (vanishesTo_add ((hcA2.sub hcD2).mul (hc_dt1.sub hc_dt0))
            (((hc_dt1.sub hc_dt0).add hcP).mul hcD2)
            (vanishesTo_mul (hcA2.sub hcD2) (hc_dt1.sub hc_dt0) (vanishesTo_of_le (by omega) hH2))
            (vanishesTo_mul ((hc_dt1.sub hc_dt0).add hcP) hcD2 hdtk_rem))
          (vanishesTo_mul (hcA2.sub hcD2) hc_dt0 (vanishesTo_of_le (by omega) hH2))
        exact vanishesTo_sub
          (((hc_ux1.sub hc_ux0).mul hcA1).add ((hcA1.sub hcA10).mul hc_ux0)).neg
          ((((hcA2.sub hcD2).mul (hc_dt1.sub hc_dt0)).add
            (((hc_dt1.sub hc_dt0).add hcP).mul hcD2)).add ((hcA2.sub hcD2).mul hc_dt0))
          (fun j hj ↦ by rw [iteratedDeriv_fun_neg, hterm1 j hj, neg_zero]) hterm2
      have hP_van : VanishesTo (5 - k) (P (k - 1)) x₀ := fun j hj ↦ by
        dsimp only [P]
        rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_iteratedDeriv_eq j (k - 1) _) x₀,
          iteratedDeriv_sub_pow_self, ite_eq_right_iff.mpr (by omega), mul_zero]
      have hRk_der : VanishesTo (5 - k) (deriv (R k)) x₀ :=
        vanishesTo_deriv ((by omega : 6 - k = (5 - k) + 1) ▸ hRk)
      have hR_eq : R (k + 1) = fun y ↦ (E (k + 1) y - (deriv (E k) y + P k y * D2 y)) +
          deriv (R k) y + P (k - 1) y * ((k : ℝ) * deriv D2 y) := funext fun y ↦ by
        have hd_Rk : deriv (R k) y = deriv (E k) y -
            ((k : ℝ) * P k y * D2 y + (k : ℝ) * P (k - 1) y * deriv D2 y) := by
          have hd_P : HasDerivAt (P (k - 1)) (P k y) y := by
            have h : DifferentiableAt ℝ (P (k - 1)) y :=
              ((contDiff_const.mul (contDiff_iteratedDeriv_1d
                (by fun_prop : ContDiff ℝ ⊤ (fun z : ℝ ↦ (z - x₀) ^ 4))
                (k - 1))).differentiable (by simp) y)
            have heq_d : deriv (P (k - 1)) y = P k y := by
              dsimp only [P]
              rw [deriv_const_mul _ ((contDiff_iteratedDeriv_1d
                (by fun_prop : ContDiff ℝ ⊤ (fun z : ℝ ↦ (z - x₀) ^ 4))
                (k - 1)).differentiable (by simp) y), ← iteratedDeriv_succ,
                (by omega : k - 1 + 1 = k)]
            exact heq_d ▸ h.hasDerivAt
          have hd_prod :=
            (hd_P.const_mul (k : ℝ)).fun_mul (hcD2.differentiable (by simp) y).hasDerivAt
          have hd_E := ((contDiff_nlgkProlongX_slice t₀ hxi heta hphi hu1 k).sub
            (contDiff_nlgkProlongX_slice t₀ hxi heta hphi hu0 k)).differentiable
            (by simp) y |>.hasDerivAt
          exact (hd_E.fun_sub hd_prod).deriv
        dsimp only [R]; rw [Nat.add_sub_cancel, hd_Rk]; push_cast; ring
      rw [(by omega : 6 - (k + 1) = 5 - k), hR_eq]
      exact vanishesTo_add (by fun_prop) (by fun_prop)
        (vanishesTo_add (by fun_prop) (by fun_prop) hE_step hRk_der)
        (vanishesTo_mul (by fun_prop) (by fun_prop) hP_van)
    have hR2 := hstep 1 (by omega) (by omega) hR1
    have hR3 := hstep 2 (by omega) (by omega) hR2
    have hR4 := hstep 3 (by omega) (by omega) hR3
    have hR5' : R 5 x₀ = 0 := by
      simpa [iteratedDeriv_zero] using hstep 4 (by omega) (by omega) hR4 0 (by omega)
    have hR1_0 := hR1 0 (by omega)
    have hR3_0 := hR3 0 (by omega)
    simp only [iteratedDeriv_zero] at hR1_0 hR3_0
    have hP0 : P 0 x₀ = 0 := by simp [P]
    have hP2 : P 2 x₀ = 0 := by dsimp only [P]; rw [iteratedDeriv_sub_pow_self]; simp
    have hP4 : P 4 x₀ = be := by
      dsimp only [P]; rw [iteratedDeriv_sub_pow_self]; norm_num [Nat.factorial]
    have he1_0 : nlgkProlongX 1 V u1 (x₀, t₀) = nlgkProlongX 1 V u0 (x₀, t₀) := by
      dsimp only [R, E] at hR1_0; rw [hP0] at hR1_0; linarith
    have he3_0 : nlgkProlongX 3 V u1 (x₀, t₀) = nlgkProlongX 3 V u0 (x₀, t₀) := by
      dsimp only [R, E] at hR3_0; rw [hP2] at hR3_0; linarith
    have he5_sub : nlgkProlongX 5 V u1 (x₀, t₀) - nlgkProlongX 5 V u0 (x₀, t₀) =
        5 * be * D2 x₀ := by
      have hE5 : E 5 x₀ = 5 * P 4 x₀ * D2 x₀ := by
        have := sub_eq_zero.mp hR5'; norm_num at this; exact this
      dsimp only [E] at hE5; rw [hP4] at hE5; linarith
    have hdiff_pro : prolong5Nlgk V a lam al mu be u1 (x₀, t₀) -
        prolong5Nlgk V a lam al mu be u0 (x₀, t₀) = 0 := by rw [hpro1, hpro0, sub_self]
    rw [prolong5Nlgk_apply, prolong5Nlgk_apply, hetat, he1_0, he3_0,
      ← dxtIter_zero_right 1 u1, ← dxtIter_zero_right 1 u0] at hdiff_pro
    dsimp only [u1, u0, f1, f0] at hdiff_pro
    rw [hu1_at, hu0_at, hux1_at, hux0_at] at hdiff_pro
    have hmul : 5 * be ^ 2 * D2 x₀ = 0 := by linear_combination hdiff_pro - be * he5_sub
    rw [hD2_x₀] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hbe))
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases q with ⟨x₀, t₀, u₀⟩; simpa using hlin x₀ t₀ u₀ 0
  · rcases q with ⟨x₀, t₀, u₀⟩
    have h0 := hlin x₀ t₀ u₀ 0; have h1 := hlin x₀ t₀ u₀ 1
    simp only [zero_mul, add_zero, one_mul] at h0 h1; linarith

/-! #### Step 2: Simplified prolongation when $\partial_x \eta = \partial_u \eta = 0$ -/

private lemma nlgkProlongX_succ_eq_of_eta_const_xu {k : ℕ} {V : PointVectorField2D}
    {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0) :
    nlgkProlongX (k + 1) V u p =
      dxIter 1 (nlgkProlongX k V u) p -
        dxtIter (k + 1) 0 u p * dxIter 1 (fun q ↦ V.xi (q.1, q.2, u q)) p := by
  rcases p with ⟨x, t⟩
  rw [nlgkProlongX_succ_slice hxi heta hphi hu, dxIter_one, dxIter_one]
  have hu_y : DifferentiableAt ℝ (fun z : ℝ ↦ u (z, t)) x :=
    (hu.differentiable (by simp) (x, t)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have h1 := hasDerivAt_comp_sliceX (hxi.differentiable (by simp) (x, t, u (x, t))) hu_y
  simp only [h1.deriv, hx_eta, hu_eta]; ring

private lemma nlgkProlongX_one_eq_of_eta_const_xu {V : PointVectorField2D} {u : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0) :
    nlgkProlongX 1 V u p =
      dxIter 1 (fun q ↦ V.phi (q.1, q.2, u q)) p -
        dxtIter 1 0 u p * dxIter 1 (fun q ↦ V.xi (q.1, q.2, u q)) p := by
  rw [nlgkProlongX_succ_eq_of_eta_const_xu (k := 0) hxi heta hphi hu hx_eta hu_eta,
    (funext (nlgkProlongX_zero V u) : nlgkProlongX 0 V u = fun q ↦ V.phi (q.1, q.2, u q))]

private lemma hasDerivAt_dxIter_slice {g : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiff ℝ ⊤ (fun y ↦ g (y, t₀))) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (fun y ↦ dxIter k g (y, t₀)) (dxIter (k + 1) g (x₀, t₀)) x₀ := by
  simpa [dxIter_apply, iteratedDeriv_succ] using
    ((contDiff_iteratedDeriv_1d hg k).differentiable (by simp) x₀).hasDerivAt

private lemma hasDerivAt_dxtIter0_slice {u : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiff ℝ ⊤ (fun y ↦ u (y, t₀))) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (fun y ↦ dxtIter k 0 u (y, t₀)) (dxtIter (k + 1) 0 u (x₀, t₀)) x₀ := by
  simpa [dxtIter_zero_right] using hasDerivAt_dxIter_slice hu k x₀

private lemma nlgkProlongX_three_eq_of_eta_const_xu {V : PointVectorField2D} {u : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0) :
    nlgkProlongX 3 V u p =
      dxIter 3 (fun q ↦ V.phi (q.1, q.2, u q)) p -
        3 * dxtIter 3 0 u p * dxIter 1 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        3 * dxtIter 2 0 u p * dxIter 2 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        dxtIter 1 0 u p * dxIter 3 (fun q ↦ V.xi (q.1, q.2, u q)) p := by
  have h2 (q : ℝ × ℝ) : nlgkProlongX 2 V u q =
      dxIter 2 (fun r ↦ V.phi (r.1, r.2, u r)) q -
        2 * dxtIter 2 0 u q * dxIter 1 (fun r ↦ V.xi (r.1, r.2, u r)) q -
        dxtIter 1 0 u q * dxIter 2 (fun r ↦ V.xi (r.1, r.2, u r)) q := by
    rw [nlgkProlongX_succ_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta, dxIter_one,
      (funext fun y ↦ nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta :
        (fun y : ℝ ↦ nlgkProlongX 1 V u (y, q.2)) = _),
      ((hasDerivAt_dxIter_slice (by fun_prop) 1 q.1).fun_sub
        ((hasDerivAt_dxtIter0_slice (by fun_prop) 1 q.1).fun_mul
          (hasDerivAt_dxIter_slice (by fun_prop) 1 q.1))).deriv]; ring
  rw [nlgkProlongX_succ_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta, dxIter_one,
    (funext fun y ↦ h2 (y, p.2) : (fun y : ℝ ↦ nlgkProlongX 2 V u (y, p.2)) = _),
    ((hasDerivAt_dxIter_slice (by fun_prop) 2 p.1).fun_sub
      (((hasDerivAt_dxtIter0_slice (by fun_prop) 2 p.1).const_mul 2).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 1 p.1)) |>.fun_sub
      ((hasDerivAt_dxtIter0_slice (by fun_prop) 1 p.1).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 2 p.1))).deriv]; ring

private lemma nlgkProlongX_five_eq_of_eta_const_xu {V : PointVectorField2D} {u : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ}
    (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta) (hphi : ContDiff ℝ ⊤ V.phi)
    (hu : ContDiff ℝ ⊤ u)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0) :
    nlgkProlongX 5 V u p =
      dxIter 5 (fun q ↦ V.phi (q.1, q.2, u q)) p -
        5 * dxtIter 5 0 u p * dxIter 1 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        10 * dxtIter 4 0 u p * dxIter 2 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        10 * dxtIter 3 0 u p * dxIter 3 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        5 * dxtIter 2 0 u p * dxIter 4 (fun q ↦ V.xi (q.1, q.2, u q)) p -
        dxtIter 1 0 u p * dxIter 5 (fun q ↦ V.xi (q.1, q.2, u q)) p := by
  have h4 (q : ℝ × ℝ) : nlgkProlongX 4 V u q =
      dxIter 4 (fun r ↦ V.phi (r.1, r.2, u r)) q -
        4 * dxtIter 4 0 u q * dxIter 1 (fun r ↦ V.xi (r.1, r.2, u r)) q -
        6 * dxtIter 3 0 u q * dxIter 2 (fun r ↦ V.xi (r.1, r.2, u r)) q -
        4 * dxtIter 2 0 u q * dxIter 3 (fun r ↦ V.xi (r.1, r.2, u r)) q -
        dxtIter 1 0 u q * dxIter 4 (fun r ↦ V.xi (r.1, r.2, u r)) q := by
    rw [nlgkProlongX_succ_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta, dxIter_one,
      (funext fun y ↦ nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta :
        (fun y : ℝ ↦ nlgkProlongX 3 V u (y, q.2)) = _),
      ((hasDerivAt_dxIter_slice (by fun_prop) 3 q.1).fun_sub
        (((hasDerivAt_dxtIter0_slice (by fun_prop) 3 q.1).const_mul 3).fun_mul
          (hasDerivAt_dxIter_slice (by fun_prop) 1 q.1)) |>.fun_sub
        (((hasDerivAt_dxtIter0_slice (by fun_prop) 2 q.1).const_mul 3).fun_mul
          (hasDerivAt_dxIter_slice (by fun_prop) 2 q.1)) |>.fun_sub
        ((hasDerivAt_dxtIter0_slice (by fun_prop) 1 q.1).fun_mul
          (hasDerivAt_dxIter_slice (by fun_prop) 3 q.1))).deriv]; ring
  rw [nlgkProlongX_succ_eq_of_eta_const_xu hxi heta hphi hu hx_eta hu_eta, dxIter_one,
    (funext fun y ↦ h4 (y, p.2) : (fun y : ℝ ↦ nlgkProlongX 4 V u (y, p.2)) = _),
    ((hasDerivAt_dxIter_slice (by fun_prop) 4 p.1).fun_sub
      (((hasDerivAt_dxtIter0_slice (by fun_prop) 4 p.1).const_mul 4).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 1 p.1)) |>.fun_sub
      (((hasDerivAt_dxtIter0_slice (by fun_prop) 3 p.1).const_mul 6).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 2 p.1)) |>.fun_sub
      (((hasDerivAt_dxtIter0_slice (by fun_prop) 2 p.1).const_mul 4).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 3 p.1)) |>.fun_sub
      ((hasDerivAt_dxtIter0_slice (by fun_prop) 1 p.1).fun_mul
        (hasDerivAt_dxIter_slice (by fun_prop) 4 p.1))).deriv]; ring

/-! #### Step 3: Probes for $\partial_u \xi = 0$, $\partial_t \eta = 5 \partial_x \xi$,
$\partial_x \partial_u \phi = 2 \partial_x^2 \xi$, and $\partial_u^2 \phi = 0$ -/


private lemma partialU_xi_and_partialT_eta_eq {a lam al mu be : ℝ} (hbe : be ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hsym : IsNlgkJetSymmetry a lam al mu be V)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0) :
    (∀ q : ℝ × ℝ × ℝ, partialU V.xi q = 0) ∧
      (∀ q : ℝ × ℝ × ℝ, partialT V.eta q = 5 * partialX V.xi q) := by
  have hlin : ∀ (x₀ t₀ u₀ u₁ : ℝ),
      partialT V.eta (x₀, t₀, u₀) - 5 * partialX V.xi (x₀, t₀, u₀) -
        5 * u₁ * partialU V.xi (x₀, t₀, u₀) = 0 := by
    intro x₀ t₀ u₀ u₁
    let u1 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ (1 / 120) 5)
    let u0 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ 0 5)
    obtain ⟨hu1, hpro1, hu1_at, hux1_1, huxk_1⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ (1 / 120) 5 (by omega) hxi heta hphi hsym
    obtain ⟨hu0, hpro0, hu0_at, hux1_0, huxk_0⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ 0 5 (by omega) hxi heta hphi hsym
    have hdt_diff : dt u1 (x₀, t₀) - dt u0 (x₀, t₀) = -be := by
      rw [dt_polySliceSol, dt_polySliceSol]
      simp only [polySliceOp, polyProbe_deriv_at _ _ _ _ 5 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 5 3 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 5 5 (by omega), polyProbe, sub_self, mul_zero,
        zero_pow (by omega : 5 ≠ 0), add_zero]
      norm_num [Nat.factorial]
    have hetat_diff : nlgkProlongT V u1 (x₀, t₀) - nlgkProlongT V u0 (x₀, t₀) =
        -be * (partialU V.phi (x₀, t₀, u₀) - u₁ * partialU V.xi (x₀, t₀, u₀) -
          partialT V.eta (x₀, t₀, u₀)) := by
      rw [nlgkProlongT_sub_of_jet_eq hxi heta hphi hu1 hu0 hu1_at hu0_at hux1_1 hux1_0, hu_eta]
      linear_combination (partialU V.phi (x₀, t₀, u₀) - u₁ * partialU V.xi (x₀, t₀, u₀) -
        partialT V.eta (x₀, t₀, u₀)) * hdt_diff
    have hv5_u : VanishesTo 5 (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) x₀ := by
      rw [(funext fun y ↦ by simp only [u1, u0, polySliceSol_slice, polyProbe]; ring :
        (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) = fun y ↦ (y - x₀) ^ 5 * (1 / 120 : ℝ))]
      exact vanishesTo_mul (by fun_prop) contDiff_const (vanishesTo_sub_pow 5 x₀)
    have hu1s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u1 (y, t₀)) :=
      hu1.comp (contDiff_id.prodMk contDiff_const)
    have hu0s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u0 (y, t₀)) :=
      hu0.comp (contDiff_id.prodMk contDiff_const)
    have hg_5 (g : ℝ × ℝ × ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) :
        dxIter 5 (fun q ↦ g (q.1, q.2, u1 q)) (x₀, t₀) -
          dxIter 5 (fun q ↦ g (q.1, q.2, u0 q)) (x₀, t₀) = partialU g (x₀, t₀, u₀) := by
      simp only [dxIter_apply]
      rw [← iteratedDeriv_fun_sub
        (f := fun y ↦ g (y, t₀, u1 (y, t₀))) (g := fun y ↦ g (y, t₀, u0 (y, t₀)))
        (by fun_prop) (by fun_prop), iteratedDeriv_succ']
      have hderiv : deriv (fun y ↦ g (y, t₀, u1 (y, t₀)) - g (y, t₀, u0 (y, t₀))) =
          fun y ↦ (partialX g (y, t₀, u1 (y, t₀)) - partialX g (y, t₀, u0 (y, t₀))) +
            (partialU g (y, t₀, u1 (y, t₀)) - partialU g (y, t₀, u0 (y, t₀))) *
              deriv (fun z ↦ u1 (z, t₀)) y +
            (y - x₀) ^ 4 * ((1 / 24 : ℝ) * partialU g (y, t₀, u0 (y, t₀))) := funext fun y ↦ by
        have h1 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, u1 (y, t₀)))
          (hu1s.differentiable (by simp) y)
        have h2 := hasDerivAt_comp_sliceX (hg.differentiable (by simp) (y, t₀, u0 (y, t₀)))
          (hu0s.differentiable (by simp) y)
        have hdu := deriv_sub_pow_eq (x₀ := x₀) (c := 1 / 120) (m := 5) hu1s hu0s
          (fun z ↦ by simp only [u1, u0, polySliceSol_slice, polyProbe]; ring) y
        rw [(h1.fun_sub h2).deriv]; linear_combination partialU g (y, t₀, u0 (y, t₀)) * hdu
      rw [hderiv, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        vanishesTo_comp_slice (contDiff_partialX hg) hu1s hu0s hv5_u 4 (by omega),
        vanishesTo_mul (by fun_prop) (by fun_prop)
          (vanishesTo_comp_slice (contDiff_partialU hg) hu1s hu0s hv5_u) 4 (by omega),
        zero_add, zero_add, iteratedDeriv_fun_mul (n := 4) (by fun_prop) (by fun_prop),
        Finset.sum_eq_single 4]
      · have h4f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
          iteratedDeriv_sub_pow_self, ↓reduceIte, iteratedDeriv_const_mul_field]
        dsimp only [u0]; rw [hu0_at, h4f]; ring
      · intro b _ hb; simp [iteratedDeriv_sub_pow_self, hb]
      · intro h4; exact absurd (Finset.mem_range.mpr (by omega)) h4
    have hg1_1_val : dxIter 1 (fun q ↦ V.xi (q.1, q.2, u1 q)) (x₀, t₀) =
        partialX V.xi (x₀, t₀, u₀) + u₁ * partialU V.xi (x₀, t₀, u₀) := by
      have h := hasDerivAt_comp_sliceX
        (hxi.differentiable (by simp) (x₀, t₀, u1 (x₀, t₀)))
        (hu1s.differentiable (by simp) x₀)
      have hdu : deriv (fun z ↦ u1 (z, t₀)) x₀ = u₁ := by
        dsimp only [u1]; simpa [dxtIter_zero_right, dxIter_one] using hux1_1
      dsimp only [u1] at h; rw [dxIter_one, h.deriv, hu1_at, hdu]
    rw [dxIter_comp_slice_eq_of_vanishesTo hxi hu1 hu0 hv5_u (by omega : 1 < 5)] at hg1_1_val
    have hg0_5 := hg_5 V.phi hphi
    have hg1_5 := hg_5 V.xi hxi
    have h5f : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    have hdiff_pro : prolong5Nlgk V a lam al mu be u1 (x₀, t₀) -
        prolong5Nlgk V a lam al mu be u0 (x₀, t₀) = 0 := by rw [hpro1, hpro0, sub_self]
    rw [prolong5Nlgk_apply, prolong5Nlgk_apply,
      ← dxtIter_zero_right 1 u1, ← dxtIter_zero_right 1 u0,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hu1 hx_eta hu_eta,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hu0 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hu1 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hu0 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hu1 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hu0 hx_eta hu_eta] at hdiff_pro
    dsimp only [u1, u0] at hdiff_pro hg0_5 hg1_5 hg1_1_val
    rw [hu1_at, hu0_at, hux1_1, hux1_0,
      huxk_1 2 (by omega), huxk_0 2 (by omega), huxk_1 3 (by omega), huxk_0 3 (by omega),
      huxk_1 4 (by omega), huxk_0 4 (by omega), huxk_1 5 (by omega), huxk_0 5 (by omega), h5f,
      dxIter_comp_slice_eq_of_vanishesTo hphi hu1 hu0 hv5_u (by omega : 1 < 5),
      dxIter_comp_slice_eq_of_vanishesTo hphi hu1 hu0 hv5_u (by omega : 3 < 5),
      dxIter_comp_slice_eq_of_vanishesTo hxi hu1 hu0 hv5_u (by omega : 1 < 5),
      dxIter_comp_slice_eq_of_vanishesTo hxi hu1 hu0 hv5_u (by omega : 2 < 5),
      dxIter_comp_slice_eq_of_vanishesTo hxi hu1 hu0 hv5_u (by omega : 3 < 5),
      dxIter_comp_slice_eq_of_vanishesTo hxi hu1 hu0 hv5_u (by omega : 4 < 5)] at hdiff_pro
    split_ifs at hdiff_pro <;> try omega
    have hmul : be * (partialT V.eta (x₀, t₀, u₀) - 5 * partialX V.xi (x₀, t₀, u₀) -
        5 * u₁ * partialU V.xi (x₀, t₀, u₀)) = 0 := by
      linear_combination hdiff_pro - hetat_diff - be * hg0_5 + 5 * be * hg1_1_val + be * u₁ * hg1_5
    exact (mul_eq_zero.mp hmul).resolve_left hbe
  exact ⟨fun ⟨x₀, t₀, u₀⟩ ↦ by have h0 := hlin x₀ t₀ u₀ 0; have h1 := hlin x₀ t₀ u₀ 1; linarith,
    fun ⟨x₀, t₀, u₀⟩ ↦ by have h0 := hlin x₀ t₀ u₀ 0; linarith⟩

private lemma partialX_partialU_phi_eq_and_partialU2_phi_zero {a lam al mu be : ℝ} (hbe : be ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hsym : IsNlgkJetSymmetry a lam al mu be V)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0)
    (hu_xi : ∀ q, partialU V.xi q = 0) :
    (∀ q : ℝ × ℝ × ℝ, partialX (partialU V.phi) q = 2 * partialX (partialX V.xi) q) ∧
      (∀ q : ℝ × ℝ × ℝ, partialU (partialU V.phi) q = 0) := by
  have hlin : ∀ (x₀ t₀ u₀ u₁ : ℝ),
      partialX (partialU V.phi) (x₀, t₀, u₀) + u₁ * partialU (partialU V.phi) (x₀, t₀, u₀) -
        2 * partialX (partialX V.xi) (x₀, t₀, u₀) = 0 := by
    intro x₀ t₀ u₀ u₁
    let u1 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ (1 / 24) 4)
    let u0 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ 0 4)
    obtain ⟨hc_u1, hpro1, hu1_at, hux1_1, huxk_1⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ (1 / 24) 4 (by omega) hxi heta hphi hsym
    obtain ⟨hc_u0, hpro0, hu0_at, hux1_0, huxk_0⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ 0 4 (by omega) hxi heta hphi hsym
    have hdt_eq : dt u1 (x₀, t₀) = dt u0 (x₀, t₀) := by
      rw [dt_polySliceSol, dt_polySliceSol]
      simp only [polySliceOp, polyProbe_deriv_at _ _ _ _ 4 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 4 3 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 4 5 (by omega), polyProbe, sub_self, mul_zero,
        zero_pow (by omega : 4 ≠ 0), add_zero]
      norm_num
    have hetat_eq : nlgkProlongT V u1 (x₀, t₀) = nlgkProlongT V u0 (x₀, t₀) :=
      nlgkProlongT_eq_of_jet_eq hxi heta hphi hc_u1 hc_u0
        (hu1_at.trans hu0_at.symm) (hux1_1.trans hux1_0.symm) hdt_eq
    have hg1_indep : ∀ (w : ℝ × ℝ → ℝ) (k : ℕ),
        dxIter k (fun q ↦ V.xi (q.1, q.2, w q)) (x₀, t₀) =
          iteratedDeriv k (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ := fun w k ↦ by
      rw [dxIter_apply,
        (funext fun y ↦ eq_of_partialU_eq_zero (hxi.differentiable (by simp))
          hu_xi y t₀ (w (y, t₀)) : (fun y : ℝ ↦ V.xi (y, t₀, w (y, t₀))) = _)]
    have hg1_2_val : iteratedDeriv 2 (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ =
        partialX (partialX V.xi) (x₀, t₀, u₀) := by
      have hd1 : deriv (fun y : ℝ ↦ V.xi (y, t₀, 0)) = fun y ↦ partialX V.xi (y, t₀, 0) :=
        funext fun y ↦ (hasDerivAt_sliceX (hxi.differentiable (by simp) (y, t₀, 0))).deriv
      have hd2 : deriv (fun y ↦ partialX V.xi (y, t₀, 0)) x₀ =
          partialX (partialX V.xi) (x₀, t₀, 0) :=
        (hasDerivAt_sliceX
          ((contDiff_partialX hxi).differentiable (by simp) (x₀, t₀, 0))).deriv
      rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2]
      have hcomm1 : partialU V.xi = fun _ ↦ 0 := funext hu_xi
      have hcomm2 : partialU (partialX V.xi) = fun _ ↦ 0 := funext fun r ↦ by
        rw [← partialX_partialU_eq (hxi.contDiffAt.of_le le_top), hcomm1, partialX_const]
      exact eq_of_partialU_eq_zero
        ((contDiff_partialX (contDiff_partialX hxi)).differentiable (by simp))
        (fun q ↦ by
          rw [← partialX_partialU_eq ((contDiff_partialX hxi).contDiffAt.of_le le_top),
            hcomm2, partialX_const]) x₀ t₀ u₀ |>.symm
    have hv4_u : VanishesTo 4 (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) x₀ := by
      rw [(funext fun y ↦ by simp only [u1, u0, polySliceSol_slice, polyProbe]; ring :
        (fun y ↦ u1 (y, t₀) - u0 (y, t₀)) = fun y ↦ (y - x₀) ^ 4 * (1 / 24 : ℝ))]
      exact vanishesTo_mul (by fun_prop) contDiff_const (vanishesTo_sub_pow 4 x₀)
    have hu1s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u1 (y, t₀)) :=
      hc_u1.comp (contDiff_id.prodMk contDiff_const)
    have hu0s : ContDiff ℝ ⊤ (fun y : ℝ ↦ u0 (y, t₀)) :=
      hc_u0.comp (contDiff_id.prodMk contDiff_const)
    have hquartic : ∀ y, u1 (y, t₀) - u0 (y, t₀) = (1 / 24 : ℝ) * (y - x₀) ^ 4 := fun y ↦ by
      simp only [u1, u0, polySliceSol_slice, polyProbe]; ring
    have hg0_5 : dxIter 5 (fun q ↦ V.phi (q.1, q.2, u1 q)) (x₀, t₀) -
        dxIter 5 (fun q ↦ V.phi (q.1, q.2, u0 q)) (x₀, t₀) =
        5 * (partialX (partialU V.phi) (x₀, t₀, u₀) +
          u₁ * partialU (partialU V.phi) (x₀, t₀, u₀)) := by
      simp only [dxIter_apply]
      rw [← iteratedDeriv_fun_sub
        (f := fun y ↦ V.phi (y, t₀, u1 (y, t₀))) (g := fun y ↦ V.phi (y, t₀, u0 (y, t₀)))
        (by fun_prop) (by fun_prop), iteratedDeriv_succ']
      have hderiv : deriv (fun y ↦ V.phi (y, t₀, u1 (y, t₀)) - V.phi (y, t₀, u0 (y, t₀))) =
          fun y ↦ (partialX V.phi (y, t₀, u1 (y, t₀)) - partialX V.phi (y, t₀, u0 (y, t₀))) +
            (partialU V.phi (y, t₀, u1 (y, t₀)) - partialU V.phi (y, t₀, u0 (y, t₀))) *
              deriv (fun z ↦ u1 (z, t₀)) y +
            (y - x₀) ^ 3 * ((1 / 6 : ℝ) * partialU V.phi (y, t₀, u0 (y, t₀))) := funext fun y ↦ by
        have h1 := hasDerivAt_comp_sliceX (hphi.differentiable (by simp) (y, t₀, u1 (y, t₀)))
          (hu1s.differentiable (by simp) y)
        have h2 := hasDerivAt_comp_sliceX (hphi.differentiable (by simp) (y, t₀, u0 (y, t₀)))
          (hu0s.differentiable (by simp) y)
        have hdu := deriv_sub_pow_eq hu1s hu0s hquartic y
        rw [(h1.fun_sub h2).deriv]; linear_combination partialU V.phi (y, t₀, u0 (y, t₀)) * hdu
      rw [hderiv, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
      have ht1 := iteratedDeriv4_comp_slice_sub_of_quartic (t₀ := t₀)
        (contDiff_partialX hphi) hu1s hu0s hquartic
      have ht2 : iteratedDeriv 4 (fun y ↦ (partialU V.phi (y, t₀, u1 (y, t₀)) -
          partialU V.phi (y, t₀, u0 (y, t₀))) * deriv (fun z ↦ u1 (z, t₀)) y) x₀ =
          u₁ * partialU (partialU V.phi) (x₀, t₀, u₀) := by
        rw [iteratedDeriv_fun_mul (n := 4) (by fun_prop) (by fun_prop), Finset.sum_eq_single 4]
        · have hdu_at : deriv (fun z ↦ u1 (z, t₀)) x₀ = u₁ := by
            dsimp only [u1]; simpa [dxtIter_zero_right, dxIter_one] using hux1_1
          have h4_eq := iteratedDeriv4_comp_slice_sub_of_quartic (t₀ := t₀)
            (contDiff_partialU hphi) hu1s hu0s hquartic
          simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
          dsimp only [u0] at h4_eq; rw [h4_eq, hdu_at, hu0_at]; ring
        · intro b hb hb4
          have hbm : b ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [vanishesTo_comp_slice (contDiff_partialU hphi) hu1s hu0s hv4_u b (by omega)]
          ring
        · intro h4; exact absurd (Finset.mem_range.mpr (by omega)) h4
      have ht3 : iteratedDeriv 4 (fun y ↦ (y - x₀) ^ 3 *
          ((1 / 6 : ℝ) * partialU V.phi (y, t₀, u0 (y, t₀)))) x₀ =
          4 * (partialX (partialU V.phi) (x₀, t₀, u₀) +
            u₁ * partialU (partialU V.phi) (x₀, t₀, u₀)) := by
        rw [iteratedDeriv_fun_mul (n := 4) (by fun_prop) (by fun_prop), Finset.sum_eq_single 3]
        · have hdu_at : deriv (fun z ↦ u0 (z, t₀)) x₀ = u₁ := by
            dsimp only [u0]; simpa [dxtIter_zero_right, dxIter_one] using hux1_0
          have hd1_dpu : deriv (fun y ↦ partialU V.phi (y, t₀, u0 (y, t₀))) x₀ =
              partialX (partialU V.phi) (x₀, t₀, u₀) +
                u₁ * partialU (partialU V.phi) (x₀, t₀, u₀) := by
            have h := hasDerivAt_comp_sliceX
              ((contDiff_partialU hphi).differentiable (by simp) (x₀, t₀, u0 (x₀, t₀)))
              (hu0s.differentiable (by simp) x₀)
            dsimp only [u0] at h; rw [h.deriv, hu0_at, hdu_at]
          have hsub : (4 : ℕ) - 3 = 1 := rfl
          simp only [iteratedDeriv_sub_pow_self, ↓reduceIte, hsub,
            iteratedDeriv_one, iteratedDeriv_const_mul_field]
          rw [hd1_dpu]; norm_num [Nat.factorial]; ring
        · intro b _ hb; simp [iteratedDeriv_sub_pow_self, hb]
        · intro h3; exact absurd (Finset.mem_range.mpr (by omega)) h3
      dsimp only [u0] at ht1
      rw [ht1, ht2, ht3, hu0_at, partialX_partialU_eq (hphi.contDiffAt.of_le le_top)]; ring
    have h4f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    have hdiff_pro : prolong5Nlgk V a lam al mu be u1 (x₀, t₀) -
        prolong5Nlgk V a lam al mu be u0 (x₀, t₀) = 0 := by rw [hpro1, hpro0, sub_self]
    rw [prolong5Nlgk_apply, prolong5Nlgk_apply,
      ← dxtIter_zero_right 1 u1, ← dxtIter_zero_right 1 u0,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      hetat_eq] at hdiff_pro
    dsimp only [u1, u0] at hdiff_pro hg0_5
    rw [hu1_at, hu0_at, hux1_1, hux1_0,
      huxk_1 2 (by omega), huxk_0 2 (by omega), huxk_1 3 (by omega), huxk_0 3 (by omega),
      huxk_1 4 (by omega), huxk_0 4 (by omega), huxk_1 5 (by omega), huxk_0 5 (by omega), h4f,
      dxIter_comp_slice_eq_of_vanishesTo hphi hc_u1 hc_u0 hv4_u (by omega : 1 < 4),
      dxIter_comp_slice_eq_of_vanishesTo hphi hc_u1 hc_u0 hv4_u (by omega : 3 < 4),
      hg1_indep u1 1, hg1_indep u0 1, hg1_indep u1 2, hg1_indep u0 2, hg1_2_val,
      hg1_indep u1 3, hg1_indep u0 3, hg1_indep u1 4, hg1_indep u0 4,
      hg1_indep u1 5, hg1_indep u0 5] at hdiff_pro
    split_ifs at hdiff_pro <;> try omega
    have hmul : 5 * be * (partialX (partialU V.phi) (x₀, t₀, u₀) +
        u₁ * partialU (partialU V.phi) (x₀, t₀, u₀) -
          2 * partialX (partialX V.xi) (x₀, t₀, u₀)) = 0 := by
      linear_combination hdiff_pro - be * hg0_5
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hbe)
  exact ⟨fun ⟨x₀, t₀, u₀⟩ ↦ by have h0 := hlin x₀ t₀ u₀ 0; linarith,
    fun ⟨x₀, t₀, u₀⟩ ↦ by have h0 := hlin x₀ t₀ u₀ 0; have h1 := hlin x₀ t₀ u₀ 1; linarith⟩

/-! #### Step 4: Final extraction via `al ≠ 0` and `mu ≠ 0` -/

private lemma phi_affine_u {V : PointVectorField2D} (hphi : ContDiff ℝ ⊤ V.phi)
    (huu : ∀ q, partialU (partialU V.phi) q = 0) (x t u : ℝ) :
    V.phi (x, t, u) = V.phi (x, t, 0) + u * partialU V.phi (x, t, 0) := by
  have hdpu_const : ∀ w : ℝ, partialU V.phi (x, t, w) = partialU V.phi (x, t, 0) := fun w ↦
    eq_of_partialU_eq_zero ((contDiff_partialU hphi).differentiable (by simp)) huu x t w
  let h (w : ℝ) : ℝ := V.phi (x, t, w) - V.phi (x, t, 0) - w * partialU V.phi (x, t, 0)
  have hh_diff : Differentiable ℝ h := fun w ↦ by
    have h1 := (hphi.differentiable (by simp) (x, t, w)).comp w
      ((differentiableAt_const (𝕜 := ℝ) (x := w) (c := x)).prodMk
        ((differentiableAt_const (𝕜 := ℝ) (x := w) (c := t)).prodMk (differentiableAt_id (x := w))))
    exact (h1.sub (differentiableAt_const (c := V.phi (x, t, 0)))).sub
      ((differentiableAt_id (x := w)).mul_const _)
  have hh0 : h u = h 0 := by
    refine is_const_of_deriv_eq_zero hh_diff (fun w ↦ ?_) u 0
    have h1 := hasDerivAt_sliceU (hphi.differentiable (by simp) (x, t, w))
    have h2 : HasDerivAt h (partialU V.phi (x, t, w) - partialU V.phi (x, t, 0)) w := by
      dsimp only [h]
      simpa using (h1.fun_sub (hasDerivAt_const w (V.phi (x, t, 0)))).fun_sub
        ((hasDerivAt_id w).mul_const (partialU V.phi (x, t, 0)))
    rw [h2.deriv, hdpu_const w, sub_self]
  simp only [h, zero_mul, sub_self] at hh0; linarith

private lemma partialX_xi_eq_zero_and_phi_eq_zero {a lam al mu be : ℝ}
    (hal : al ≠ 0) (hmu : mu ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hsym : IsNlgkJetSymmetry a lam al mu be V)
    (hx_eta : ∀ q, partialX V.eta q = 0) (hu_eta : ∀ q, partialU V.eta q = 0)
    (hu_xi : ∀ q, partialU V.xi q = 0)
    (ht_eta : ∀ q, partialT V.eta q = 5 * partialX V.xi q)
    (hxu_phi : ∀ q, partialX (partialU V.phi) q = 2 * partialX (partialX V.xi) q)
    (huu_phi : ∀ q, partialU (partialU V.phi) q = 0) :
    (∀ q : ℝ × ℝ × ℝ, partialX V.xi q = 0) ∧
      (∀ q : ℝ × ℝ × ℝ, partialT V.xi q = 0) ∧
      (∀ q : ℝ × ℝ × ℝ, V.phi q = 0) := by
  have hxx1 : ∀ q : ℝ × ℝ × ℝ, partialX (partialX V.xi) q = 0 := fun q ↦ by
    have h1 : partialX (partialT V.eta) q = 5 * partialX (partialX V.xi) q := by
      rw [(funext ht_eta : partialT V.eta = _), partialX_smul]
    have h2 : partialX (partialT V.eta) q = 0 := by
      rw [partialX_partialT_eq (heta.contDiffAt.of_le le_top),
        (funext hx_eta : partialX V.eta = _)]; simp
    linarith
  have hxu0 : ∀ q : ℝ × ℝ × ℝ, partialX (partialU V.phi) q = 0 := fun q ↦ by
    rw [hxu_phi q, hxx1 q, mul_zero]
  have hd_B_zero : ∀ (t₀ : ℝ) (k : ℕ), 1 ≤ k →
      iteratedDeriv k (fun y : ℝ ↦ partialU V.phi (y, t₀, 0)) = fun _ ↦ 0 := by
    intro t₀ k hk; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hd1 : deriv (fun y : ℝ ↦ partialU V.phi (y, t₀, 0)) = fun _ ↦ 0 := funext fun y ↦ by
      rw [(hasDerivAt_sliceX ((contDiff_partialU hphi).differentiable (by simp)
        (y, t₀, 0))).deriv, hxu0]
    ext x; rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]; simp
  have hg0_affine : ∀ (t₀ x₀ : ℝ) (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) (k : ℕ), 1 ≤ k →
      dxIter k (fun q ↦ V.phi (q.1, q.2, w q)) (x₀, t₀) =
        iteratedDeriv k (fun y : ℝ ↦ V.phi (y, t₀, 0)) x₀ +
          iteratedDeriv k (fun y : ℝ ↦ w (y, t₀)) x₀ * partialU V.phi (x₀, t₀, 0) := by
    intro t₀ x₀ w hw k hk
    have heq : (fun y : ℝ ↦ V.phi (y, t₀, w (y, t₀))) =
        fun y ↦ V.phi (y, t₀, 0) + w (y, t₀) * partialU V.phi (y, t₀, 0) :=
      funext fun y ↦ phi_affine_u hphi huu_phi y t₀ (w (y, t₀))
    have hws : ContDiff ℝ ⊤ (fun y : ℝ ↦ w (y, t₀)) := hw.comp (contDiff_id.prodMk contDiff_const)
    simp only [dxIter_apply, heq]
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_mul (n := k) (by fun_prop) (by fun_prop), Finset.sum_eq_single k]
    · simp
    · intro b hb hbk
      have hbm : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [hd_B_zero t₀ (k - b) (by omega)]; simp
    · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkmem
  have hg1_const_u : ∀ (t₀ x₀ : ℝ) (w : ℝ × ℝ → ℝ) (k : ℕ),
      dxIter k (fun q ↦ V.xi (q.1, q.2, w q)) (x₀, t₀) =
        iteratedDeriv k (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ := fun t₀ x₀ w k ↦ by
    have heq : (fun y : ℝ ↦ V.xi (y, t₀, w (y, t₀))) = fun y ↦ V.xi (y, t₀, 0) :=
      funext fun y ↦ eq_of_partialU_eq_zero (hxi.differentiable (by simp))
        hu_xi y t₀ (w (y, t₀))
    simp only [dxIter_apply, heq]
  have hd_u (t₀ x₀ : ℝ) (w : ℝ × ℝ → ℝ) (k : ℕ) :
      iteratedDeriv k (fun y : ℝ ↦ w (y, t₀)) x₀ = dxtIter k 0 w (x₀, t₀) := by simp [dxtIter_apply]
  have hg1_3_zero : ∀ (t₀ x₀ : ℝ), iteratedDeriv 3 (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ = 0 := by
    intro t₀ x₀
    have hd1 : deriv (fun y : ℝ ↦ V.xi (y, t₀, 0)) = fun y ↦ partialX V.xi (y, t₀, 0) :=
      funext fun y ↦ (hasDerivAt_sliceX (hxi.differentiable (by simp) (y, t₀, 0))).deriv
    have hd2 : deriv (fun y : ℝ ↦ partialX V.xi (y, t₀, 0)) = fun _ ↦ 0 := funext fun y ↦ by
      rw [(hasDerivAt_sliceX ((contDiff_partialX hxi).differentiable (by simp) (y, t₀, 0))).deriv,
        hxx1]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, iteratedDeriv_const]; simp
  have hx1 : ∀ (x₀ t₀ u₀ : ℝ), partialX V.xi (x₀, t₀, u₀) = 0 := by
    intro x₀ t₀ u₀
    let u1 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ 0 (1 / 6) 3)
    let u0 := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ 0 0 3)
    obtain ⟨hc_u1, hpro1, hu1_at, hux1_1, huxk_1⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ 0 (1 / 6) 3 (by omega) hxi heta hphi hsym
    obtain ⟨hc_u0, hpro0, hu0_at, hux1_0, huxk_0⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ 0 0 3 (by omega) hxi heta hphi hsym
    have hdt_diff : dt u1 (x₀, t₀) - dt u0 (x₀, t₀) = -mu := by
      rw [dt_polySliceSol, dt_polySliceSol]
      simp only [polySliceOp, polyProbe_deriv_at _ _ _ _ 3 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 3 3 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 3 5 (by omega), polyProbe, sub_self, mul_zero,
        zero_pow (by omega : 3 ≠ 0), add_zero]
      norm_num [Nat.factorial]
    have hetat_diff : nlgkProlongT V u1 (x₀, t₀) - nlgkProlongT V u0 (x₀, t₀) =
        -mu * (partialU V.phi (x₀, t₀, u₀) - 5 * partialX V.xi (x₀, t₀, u₀)) := by
      rw [nlgkProlongT_sub_of_jet_eq hxi heta hphi hc_u1 hc_u0 hu1_at hu0_at hux1_1 hux1_0,
        hu_eta, ht_eta]
      linear_combination (partialU V.phi (x₀, t₀, u₀) - 5 * partialX V.xi (x₀, t₀, u₀)) * hdt_diff
    have hg1_1_at : iteratedDeriv 1 (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ =
        partialX V.xi (x₀, t₀, u₀) := by
      rw [iteratedDeriv_one,
        (hasDerivAt_sliceX (hxi.differentiable (by simp) (x₀, t₀, 0))).deriv]
      exact eq_of_partialU_eq_zero ((contDiff_partialX hxi).differentiable (by simp))
        (fun q ↦ by
          rw [← partialX_partialU_eq (hxi.contDiffAt.of_le le_top),
            (funext hu_xi : partialU V.xi = _), partialX_const]) x₀ t₀ u₀ |>.symm
    have hdpu_phi_u0 : partialU V.phi (x₀, t₀, 0) = partialU V.phi (x₀, t₀, u₀) :=
      (eq_of_partialU_eq_zero ((contDiff_partialU hphi).differentiable (by simp))
        huu_phi x₀ t₀ u₀).symm
    have hdiff_pro : prolong5Nlgk V a lam al mu be u1 (x₀, t₀) -
        prolong5Nlgk V a lam al mu be u0 (x₀, t₀) = 0 := by rw [hpro1, hpro0, sub_self]
    rw [prolong5Nlgk_apply, prolong5Nlgk_apply,
      ← dxtIter_zero_right 1 u1, ← dxtIter_zero_right 1 u0,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hc_u1 hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hc_u0 hx_eta hu_eta,
      hg0_affine t₀ x₀ u1 hc_u1 1 (by omega), hg0_affine t₀ x₀ u0 hc_u0 1 (by omega),
      hg0_affine t₀ x₀ u1 hc_u1 3 (by omega), hg0_affine t₀ x₀ u0 hc_u0 3 (by omega),
      hg0_affine t₀ x₀ u1 hc_u1 5 (by omega), hg0_affine t₀ x₀ u0 hc_u0 5 (by omega),
      hd_u t₀ x₀ u1 1, hd_u t₀ x₀ u0 1, hd_u t₀ x₀ u1 3, hd_u t₀ x₀ u0 3,
      hd_u t₀ x₀ u1 5, hd_u t₀ x₀ u0 5] at hdiff_pro
    dsimp only [u1, u0] at hdiff_pro
    rw [hu1_at, hu0_at, hux1_1, hux1_0,
      huxk_1 2 (by omega), huxk_0 2 (by omega), huxk_1 3 (by omega), huxk_0 3 (by omega),
      huxk_1 4 (by omega), huxk_0 4 (by omega), huxk_1 5 (by omega), huxk_0 5 (by omega),
      hg1_const_u t₀ x₀ u1 1, hg1_const_u t₀ x₀ u0 1, hg1_const_u t₀ x₀ u1 3,
      hg1_3_zero t₀ x₀, hg1_1_at, hdpu_phi_u0] at hdiff_pro
    split_ifs at hdiff_pro <;> try omega
    have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3f] at hdiff_pro
    have hmul : 2 * mu * partialX V.xi (x₀, t₀, u₀) = 0 := by
      linear_combination hdiff_pro - hetat_diff
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hmu)
  have hlin_probe : ∀ (x₀ t₀ u₀ u₁ : ℝ),
      partialT V.phi (x₀, t₀, u₀) +
        (a + lam * u₀ - al * u₀ ^ 2) * iteratedDeriv 1 (fun y : ℝ ↦ V.phi (y, t₀, 0)) x₀ +
        mu * iteratedDeriv 3 (fun y : ℝ ↦ V.phi (y, t₀, 0)) x₀ +
        be * iteratedDeriv 5 (fun y : ℝ ↦ V.phi (y, t₀, 0)) x₀ +
        u₁ * (-partialT V.xi (x₀, t₀, u₀) +
          (lam - 2 * al * u₀) * (V.phi (x₀, t₀, 0) + u₀ * partialU V.phi (x₀, t₀, 0))) = 0 := by
    intro x₀ t₀ u₀ u₁
    let u := polySliceSol a lam al mu be t₀ (polyProbe x₀ u₀ u₁ 0 2)
    obtain ⟨hc_u, hpro, hu_at, hux1_at, huxk_at⟩ :=
      polyProbe_slice_data a lam al mu be x₀ t₀ u₀ u₁ 0 2 (by omega) hxi heta hphi hsym
    have hdt_at : dt u (x₀, t₀) = -(a + lam * u₀ - al * u₀ ^ 2) * u₁ := by
      rw [dt_polySliceSol]
      simp only [polySliceOp, polyProbe_deriv_at _ _ _ _ 2 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 2 3 (by omega),
        polyProbe_iteratedDeriv _ _ _ _ 2 5 (by omega), polyProbe, sub_self, mul_zero,
        zero_pow (by omega : 2 ≠ 0), add_zero]
      split_ifs <;> try omega
      ring
    have hdpt_eta : partialT V.eta (x₀, t₀, u₀) = 0 := by rw [ht_eta, hx1, mul_zero]
    have hetat_at : nlgkProlongT V u (x₀, t₀) =
        partialT V.phi (x₀, t₀, u₀) -
          (a + lam * u₀ - al * u₀ ^ 2) * u₁ * partialU V.phi (x₀, t₀, 0) -
          partialT V.xi (x₀, t₀, u₀) * u₁ := by
      rw [nlgkProlongT_eval hxi heta hphi hc_u]; dsimp only [u] at hu_at hux1_at hdt_at
      rw [hu_at, hux1_at, hdt_at]; simp only [dxtIter_zero_one, hu_xi, hu_eta, hdpt_eta]
      rw [eq_of_partialU_eq_zero ((contDiff_partialU hphi).differentiable (by simp))
        huu_phi x₀ t₀ u₀]; ring
    have hg1_k_zero : ∀ k, 1 ≤ k → iteratedDeriv k (fun y : ℝ ↦ V.xi (y, t₀, 0)) x₀ = 0 := by
      intro k hk; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hd1 : deriv (fun y : ℝ ↦ V.xi (y, t₀, 0)) = fun _ ↦ 0 := funext fun y ↦ by
        rw [(hasDerivAt_sliceX (hxi.differentiable (by simp) (y, t₀, 0))).deriv, hx1]
      rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]; simp
    rw [prolong5Nlgk_apply, ← dxtIter_zero_right 1 u,
      nlgkProlongX_one_eq_of_eta_const_xu hxi heta hphi hc_u hx_eta hu_eta,
      nlgkProlongX_three_eq_of_eta_const_xu hxi heta hphi hc_u hx_eta hu_eta,
      nlgkProlongX_five_eq_of_eta_const_xu hxi heta hphi hc_u hx_eta hu_eta,
      hg0_affine t₀ x₀ u hc_u 1 (by omega), hg0_affine t₀ x₀ u hc_u 3 (by omega),
      hg0_affine t₀ x₀ u hc_u 5 (by omega), hd_u t₀ x₀ u 1, hd_u t₀ x₀ u 3, hd_u t₀ x₀ u 5,
      hetat_at, hu_at, hux1_at, huxk_at 2 (by omega), huxk_at 3 (by omega),
      huxk_at 4 (by omega), huxk_at 5 (by omega),
      hg1_const_u t₀ x₀ u 1, hg1_const_u t₀ x₀ u 3, hg1_const_u t₀ x₀ u 5,
      hg1_k_zero 1 (by omega), hg1_k_zero 3 (by omega), hg1_k_zero 5 (by omega),
      phi_affine_u hphi huu_phi x₀ t₀ u₀] at hpro
    split_ifs at hpro <;> try omega
    simp only [mul_zero, sub_zero] at hpro
    linear_combination hpro
  have hquad : ∀ (x₀ t₀ u₀ : ℝ),
      (lam - 2 * al * u₀) * (V.phi (x₀, t₀, 0) + u₀ * partialU V.phi (x₀, t₀, 0)) =
        partialT V.xi (x₀, t₀, u₀) := fun x₀ t₀ u₀ ↦ by
    have h0 := hlin_probe x₀ t₀ u₀ 0; have h1 := hlin_probe x₀ t₀ u₀ 1; linarith
  have hdpt_xi_indep : ∀ (x₀ t₀ u₀ : ℝ),
      partialT V.xi (x₀, t₀, u₀) = partialT V.xi (x₀, t₀, 0) := fun x₀ t₀ u₀ ↦
    eq_of_partialU_eq_zero ((contDiff_partialT hxi).differentiable (by simp))
      (fun q ↦ by
        rw [← partialT_partialU_eq (hxi.contDiffAt.of_le le_top),
          (funext hu_xi : partialU V.xi = fun _ ↦ 0), partialT_const]) x₀ t₀ u₀
  have hAB : ∀ (x₀ t₀ : ℝ),
      V.phi (x₀, t₀, 0) = 0 ∧ partialU V.phi (x₀, t₀, 0) = 0 ∧ partialT V.xi (x₀, t₀, 0) = 0 := by
    intro x₀ t₀
    have h0 := hquad x₀ t₀ 0; have h1 := hquad x₀ t₀ 1; have hm1 := hquad x₀ t₀ (-1)
    rw [hdpt_xi_indep x₀ t₀ 1] at h1; rw [hdpt_xi_indep x₀ t₀ (-1)] at hm1
    have hB0 : partialU V.phi (x₀, t₀, 0) = 0 :=
      (mul_eq_zero.mp (by linarith : 4 * al * partialU V.phi (x₀, t₀, 0) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hal)
    rw [hB0] at h0 h1
    have hA0 : V.phi (x₀, t₀, 0) = 0 :=
      (mul_eq_zero.mp (by linarith : 2 * al * V.phi (x₀, t₀, 0) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hal)
    rw [hA0] at h0
    exact ⟨hA0, hB0, by linarith⟩
  exact ⟨fun ⟨x₀, t₀, u₀⟩ ↦ hx1 x₀ t₀ u₀,
    fun ⟨x₀, t₀, u₀⟩ ↦ by rw [hdpt_xi_indep x₀ t₀ u₀, (hAB x₀ t₀).2.2],
    fun ⟨x₀, t₀, u₀⟩ ↦ by
      rw [phi_affine_u hphi huu_phi x₀ t₀ u₀, (hAB x₀ t₀).1, (hAB x₀ t₀).2.1, mul_zero, add_zero]⟩

/-! ### Completeness classification theorem (`Eq. (2.12)`) -/

/-- Completeness classification of Lie point symmetries of the nonlinear Gardner–Kawahara
equation (`Eq. (2.12)`): when $\alpha \mu \beta \neq 0$, every smooth infinitesimal point
symmetry `V : PointVectorField2D` equals $c_1 \partial_t + c_2 \partial_x$, i.e.,
`c₁ • PointVectorField2D.transT + c₂ • PointVectorField2D.transX`, for constants
$c_1, c_2 \in \mathbb{R}$. -/
theorem nlgkSymmetry_classify {a lam al mu be : ℝ}
    (hal : al ≠ 0) (hmu : mu ≠ 0) (hbe : be ≠ 0)
    {V : PointVectorField2D} (hxi : ContDiff ℝ ⊤ V.xi) (heta : ContDiff ℝ ⊤ V.eta)
    (hphi : ContDiff ℝ ⊤ V.phi) (hsym : IsNlgkJetSymmetry a lam al mu be V) :
    ∃ c₁ c₂ : ℝ, V = c₁ • PointVectorField2D.transT + c₂ • PointVectorField2D.transX := by
  obtain ⟨hx_eta, hu_eta⟩ := partialX_partialU_eta_eq_zero hbe hxi heta hphi hsym
  obtain ⟨hu_xi, ht_eta⟩ := partialU_xi_and_partialT_eta_eq hbe hxi heta hphi hsym hx_eta hu_eta
  obtain ⟨hxu_phi, huu_phi⟩ :=
    partialX_partialU_phi_eq_and_partialU2_phi_zero hbe hxi heta hphi hsym hx_eta hu_eta hu_xi
  obtain ⟨hx_xi, ht_xi, hphi_zero⟩ :=
    partialX_xi_eq_zero_and_phi_eq_zero hal hmu hxi heta hphi hsym hx_eta hu_eta hu_xi ht_eta
      hxu_phi huu_phi
  obtain ⟨c₂, hc₂⟩ := eq_const_of_partial_eq_zero (hxi.differentiable (by simp)) hx_xi ht_xi hu_xi
  obtain ⟨c₁, hc₁⟩ := eq_const_of_partial_eq_zero (heta.differentiable (by simp)) hx_eta
    (fun q ↦ by rw [ht_eta q, hx_xi q, mul_zero]) hu_eta
  refine ⟨c₁, c₂, ?_⟩
  ext p
  · simp [hc₂]
  · simp [hc₁]
  · simp [hphi_zero]

end Papers.arxiv_2104_01427

end
