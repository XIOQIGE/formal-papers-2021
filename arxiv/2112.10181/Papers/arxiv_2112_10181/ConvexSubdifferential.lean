module

/-
Source paper attribution (adapted work):
  Author: Zsolt Páles.
  Title: "A maximum theorem for generalized convex functions",
  arXiv:2112.10181 (arXiv:2112.10181v1, 2021-12-19), https://arxiv.org/abs/2112.10181v1.
  Copyright © 2021 Zsolt Páles; source licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
  Provided without warranties per Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0.
  Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  of the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.Convex.MaxAffineEnvelope

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Dubovitskii–Milyutin Maximum Theorem and Subdifferential of Pointwise Maxima

This module formalizes Section 1 (Introduction, convex case) of Zsolt Páles,
*"A maximum theorem for generalized convex functions"* (`arXiv:2112.10181v1`).

Given convex functions $f_1, \dots, f_n : D \to \mathbb{R}$ on a convex subset $D$ of a real vector
space $X$ whose pointwise maximum is nonnegative on $D$, the Dubovitskii–Milyutin Maximum Theorem
produces standard-simplex weights $\lambda_1, \dots, \lambda_n \ge 0$ summing to $1$ such that the
convex combination $\sum_{i=1}^n \lambda_i f_i$ is nonnegative throughout $D$. On an arbitrary real
topological vector space $X$ (without local convexity or finite-dimensionality assumptions),
combining the Maximum Theorem applied to directional-derivative differences
$h \mapsto f'_i(p, h) - \varphi(h)$ with the Moreau–Rockafellar subdifferential sum rule yields the
Dubovitskii–Milyutin subdifferential formula
$$\partial (\max(f_1, \dots, f_n))(p) = \mathrm{conv}\bigl(\partial f_1(p) \cup \dots \cup
  \partial f_n(p)\bigr)$$
for continuous convex functions on an open convex set $D \subseteq X$ agreeing at $p \in D$.

## Main declarations

* `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_convexOn`,
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max`, and
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max_weights`: the Dubovitskii–Milyutin
  Maximum Theorem for finite families of convex functions on a convex subset of a real vector
  space, indexed by a general nonempty `[Fintype ι]` and by `Fin n` (`1 ≤ n`).
* `Papers.«arxiv_2112_10181».domainExt` and `Papers.«arxiv_2112_10181».subdifferentialOn`:
  extended-real domain indicator extension (`(g x : EReal)` on `D`, `⊤` off `D`) and
  continuous-dual subdifferential of `g : X → ℝ` relative to `D : Set X`, together with membership,
  convexity, nonemptiness, positive-scaling, and open-set Moreau–Rockafellar sum rules
  (`Papers.«arxiv_2112_10181».subdifferentialOn_smul_of_pos`,
  `Papers.«arxiv_2112_10181».subdifferentialOn_add`).
* `Papers.«arxiv_2112_10181».tendsto_finsetSupFun_slope_nhdsWithin_Ioi`,
  `Papers.«arxiv_2112_10181».rightDirDerivOn_finsetSupFun_eq`, and
  `Papers.«arxiv_2112_10181».subdifferentialOn_sum_stdSimplex_subset_convexHull`: right-hand
  difference-quotient limit, directional derivative of a finite pointwise maximum of convex
  functions agreeing at `p`, and convex-hull inclusion for standard-simplex combinations of
  subdifferentials.
* `Papers.«arxiv_2112_10181».subdifferentialOn_finsetSupFun_eq_convexHull`,
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_subdifferential_max`, and
  `Papers.«arxiv_2112_10181».subdifferential_finsetSupFun_univ_eq_convexHull`: Dubovitskii–Milyutin
  subdifferential theorem for finite pointwise maxima on an open convex set in a real topological
  vector space and its global `Set.univ` specialization.
* `Papers.«arxiv_2112_10181».exists_unique_stdSimplex_abs_witness` and
  `Papers.«arxiv_2112_10181».image_eval_one_subdifferentialOn_max_abs_Ioo`: concrete non-vacuity
  witnesses on `ℝ` evaluating simplex multipliers and the subdifferential interval `[-1, 1]` of
  `max(x, -x)` on `(-1, 1)` at `0`.

## Source correspondence

Read against `main.tex` (`arXiv:2112.10181v1`, Section 1,
lines 63–125):

* Theorem 1 (lines 69–77): `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_convexOn`,
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max`,
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max_weights`.
* Theorem 2 and proof (lines 81–124): `Papers.«arxiv_2112_10181».domainExt`,
  `Papers.«arxiv_2112_10181».subdifferentialOn`,
  `Papers.«arxiv_2112_10181».mem_subdifferentialOn_iff_forall_le_rightDirDerivOn`,
  `Papers.«arxiv_2112_10181».subdifferentialOn_smul_of_pos`,
  `Papers.«arxiv_2112_10181».subdifferentialOn_add`,
  `Papers.«arxiv_2112_10181».tendsto_finsetSupFun_slope_nhdsWithin_Ioi`,
  `Papers.«arxiv_2112_10181».rightDirDerivOn_finsetSupFun_eq`,
  `Papers.«arxiv_2112_10181».subdifferentialOn_sum_stdSimplex_subset_convexHull`,
  `Papers.«arxiv_2112_10181».subdifferentialOn_finsetSupFun_eq_convexHull`,
  `Papers.«arxiv_2112_10181».dubovitskii_milyutin_subdifferential_max`,
  `Papers.«arxiv_2112_10181».subdifferential_finsetSupFun_univ_eq_convexHull`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Pointwise

namespace Papers.«arxiv_2112_10181»

/-! ### Dubovitskii–Milyutin Maximum Theorem for convex functions -/

section MaximumTheorem

/-- **Dubovitskii–Milyutin Maximum Theorem for convex functions (finite index form).**
Let `X` be a real vector space, `D ⊆ X` be a convex set, and `f : ι → X → ℝ` be a nonempty finite
family of functions convex on `D` whose pointwise maximum is nonnegative at every `x ∈ D`. Then
there exists a standard-simplex weight `w : Convexity.StdSimplex ℝ ι` such that
`0 ≤ ∑ i, w.weights i * f i x` for all `x ∈ D`. -/
theorem exists_stdSimplex_nonneg_sum_of_convexOn {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [Nonempty ι] {D : Set X} {f : ι → X → ℝ} (hf : ∀ i, ConvexOn ℝ D (f i))
    (hmax : ∀ x ∈ D, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x) :
    ∃ w : Convexity.StdSimplex ℝ ι, ∀ x ∈ D, 0 ≤ ∑ i, w.weights i * f i x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Convexity.StdSimplex.single i₀, fun x hx ↦ False.elim (notMem_empty x hx)⟩
  · classical
    let C : Set (ι → ℝ) := ⋃ x ∈ D, Set.pi Set.univ fun i ↦ Set.Ioi (f i x)
    have hmem_C (v : ι → ℝ) : v ∈ C ↔ ∃ x ∈ D, ∀ i, f i x < v i := by
      simp [C]
    have hC_conv : Convex ℝ C := by
      intro u hu v hv a b ha hb hab
      obtain ⟨x, hx, hxu⟩ := (hmem_C u).1 hu
      obtain ⟨y, hy, hyv⟩ := (hmem_C v).1 hv
      refine (hmem_C (a • u + b • v)).2 ⟨a • x + b • y, (hf i₀).1 hx hy ha hb hab, fun i ↦ ?_⟩
      have hconv := (hf i).2 hx hy ha hb hab
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hconv ⊢
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        linarith [hyv i]
      · nlinarith [mul_lt_mul_of_pos_left (hxu i) ha_pos,
          mul_le_mul_of_nonneg_left (hyv i).le hb]
    have hC_open : IsOpen C :=
      isOpen_biUnion fun x _ ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi
    have h0_notMem : (0 : ι → ℝ) ∉ C := by
      intro h0
      obtain ⟨x, hx, hx_neg⟩ := (hmem_C 0).1 h0
      obtain ⟨j, -, hj_eq⟩ := TauCeti.exists_mem_finsetSupFun_eq Finset.univ_nonempty f x
      have hxj : f j x < 0 := by simpa using hx_neg j
      linarith [hj_eq ▸ hmax x hx]
    obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hC_conv hC_open h0_notMem
    have hL_pos : ∀ v ∈ C, 0 < L v := fun v hv ↦ by simpa using hL v hv
    let μ : ι → ℝ := fun i ↦ L (Pi.single i 1)
    have hLv (v : ι → ℝ) : L v = ∑ i, μ i * v i := by
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
      simp [map_sum, map_smul, μ, mul_comm]
    have hμ_nonneg (i : ι) : 0 ≤ μ i := by
      by_contra! hμ_neg
      let v₀ : ι → ℝ := fun j ↦ f j x₀ + 1
      let t : ℝ := (|L v₀| + 1) / (-μ i)
      have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.2 hμ_neg)
      have hvt_mem : v₀ + t • Pi.single i (1 : ℝ) ∈ C := by
        refine (hmem_C _).2 ⟨x₀, hx₀, fun j ↦ ?_⟩
        simp only [v₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j = i
        · subst hj; simp; linarith
        · simp [Pi.single_eq_of_ne hj]
      have hpos := hL_pos _ hvt_mem
      rw [map_add, map_smul, smul_eq_mul] at hpos
      have hprod : t * μ i = -(|L v₀| + 1) := by
        simp only [t]
        field_simp [hμ_neg.ne]
      linarith [le_abs_self (L v₀)]
    let M : ℝ := TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x₀ + 1
    have hM_pos : 0 < M := by linarith [hmax x₀ hx₀]
    have hconst_mem : (fun _ : ι ↦ M) ∈ C :=
      (hmem_C _).2 ⟨x₀, hx₀, fun i ↦
        (TauCeti.le_finsetSupFun Finset.univ_nonempty f (Finset.mem_univ i) x₀).trans_lt
          (lt_add_one _)⟩
    have hsum_mul_pos : 0 < (∑ i, μ i) * M := by
      have hpos := hL_pos _ hconst_mem
      rwa [hLv, ← Finset.sum_mul] at hpos
    have hS_pos : 0 < ∑ i, μ i := pos_of_mul_pos_left hsum_mul_pos hM_pos.le
    set S : ℝ := ∑ i, μ i
    let w : Convexity.StdSimplex ℝ ι :=
      { weights := Finsupp.equivFunOnFinite.symm fun i ↦ μ i / S
        nonneg := fun i ↦ by simpa using div_nonneg (hμ_nonneg i) hS_pos.le
        total := by
          suffices (∑ i, μ i) / S = 1 by simpa [Finsupp.sum_fintype, ← Finset.sum_div]
          exact div_self hS_pos.ne' }
    refine ⟨w, fun x hx ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ i, μ i * f i x := by
      by_contra! hlt
      let ε : ℝ := -(∑ i, μ i * f i x) / (2 * S)
      have hε_pos : 0 < ε := div_pos (neg_pos.2 hlt) (by positivity)
      have hvε_mem : (fun i ↦ f i x + ε) ∈ C :=
        (hmem_C _).2 ⟨x, hx, fun i ↦ by linarith⟩
      have hpos := hL_pos _ hvε_mem
      rw [hLv] at hpos
      have hsplit : ∑ i, μ i * (f i x + ε) = (∑ i, μ i * f i x) + S * ε := by
        simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, S]
      have hSε : S * ε = -(∑ i, μ i * f i x) / 2 := by
        simp only [ε]
        field_simp [hS_pos.ne']
      linarith
    have hw_eq : ∑ i, w.weights i * f i x = (∑ i, μ i * f i x) / S := by
      simp [w, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hw_eq]
    exact div_nonneg hsum_nonneg hS_pos.le

/-- **Dubovitskii–Milyutin Maximum Theorem for `n` convex functions (`1 ≤ n`).**
For convex functions `f₁, ..., fₙ` on a convex subset `D` of a real vector space `X` satisfying
`0 ≤ max(f₁ x, ..., fₙ x)` on `D`, there exists `w : Convexity.StdSimplex ℝ (Fin n)` with
`0 ≤ ∑ i, w.weights i * f i x` for all `x ∈ D`. -/
theorem dubovitskii_milyutin_convex_max {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (hn : 1 ≤ n) {D : Set X} {f : Fin n → X → ℝ} (hf : ∀ i, ConvexOn ℝ D (f i))
    (hmax : ∀ x ∈ D,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Convexity.StdSimplex ℝ (Fin n), ∀ x ∈ D, 0 ≤ ∑ i, w.weights i * f i x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_stdSimplex_nonneg_sum_of_convexOn hf hmax

/-- **Dubovitskii–Milyutin Maximum Theorem for `n` convex functions (`1 ≤ n`, coordinate form).**
For convex functions `f₁, ..., fₙ` on a convex subset `D` of a real vector space `X` satisfying
`0 ≤ max(f₁ x, ..., fₙ x)` on `D`, there exist nonnegative weights `w : Fin n → ℝ` with
`∑ i, w i = 1` and `0 ≤ ∑ i, w i * f i x` for all `x ∈ D`. -/
theorem dubovitskii_milyutin_convex_max_weights {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (hn : 1 ≤ n) {D : Set X} {f : Fin n → X → ℝ} (hf : ∀ i, ConvexOn ℝ D (f i))
    (hmax : ∀ x ∈ D,
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f x) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x ∈ D, 0 ≤ ∑ i, w i * f i x := by
  obtain ⟨w, hw⟩ := dubovitskii_milyutin_convex_max hn hf hmax
  exact ⟨⇑w.weights, w.weights_nonneg, w.total_of_fintype, hw⟩

end MaximumTheorem

/-! ### Extended-real domain restriction and domain-restricted convex subdifferential -/

section DomainExt

/-- Extended-real extension of `g : X → ℝ` outside `D : Set X` by `⊤`, taking `(g x : EReal)` for
`x ∈ D` and `⊤` for `x ∉ D`. -/
def domainExt {X : Type*} (D : Set X) (g : X → ℝ) (x : X) : EReal := by
  classical exact if x ∈ D then (g x : EReal) else ⊤

/-- Explicit piecewise formula for `domainExt`. -/
theorem domainExt_def {X : Type*} (D : Set X) (g : X → ℝ) (x : X) :
    domainExt D g x = @ite EReal (x ∈ D) (Classical.propDecidable _) (g x : EReal) ⊤ := (rfl)

@[simp, grind =]
theorem domainExt_of_mem {X : Type*} {D : Set X} (g : X → ℝ) {x : X} (hx : x ∈ D) :
    domainExt D g x = (g x : EReal) := by
  rw [domainExt_def, ite_eq_left hx]

@[simp, grind =]
theorem domainExt_of_notMem {X : Type*} {D : Set X} (g : X → ℝ) {x : X} (hx : x ∉ D) :
    domainExt D g x = ⊤ := by
  rw [domainExt_def, ite_eq_right hx]

@[simp, grind =]
theorem domainExt_univ {X : Type*} (g : X → ℝ) :
    domainExt (Set.univ : Set X) g = fun x ↦ (g x : EReal) := by
  ext x
  exact domainExt_of_mem g (mem_univ x)

@[simp]
theorem domainExt_ne_bot {X : Type*} (D : Set X) (g : X → ℝ) (x : X) :
    domainExt D g x ≠ ⊥ := by
  by_cases hx : x ∈ D <;> simp [hx]

/-- Pointwise addition on `D` corresponds to pointwise `EReal` addition of `domainExt`. -/
theorem domainExt_add {X : Type*} (D : Set X) (g₁ g₂ : X → ℝ) :
    domainExt D (fun x ↦ g₁ x + g₂ x) = domainExt D g₁ + domainExt D g₂ := by
  ext x
  by_cases hx : x ∈ D <;> simp [hx, EReal.coe_add]

/-- Scaling `g` by `c > 0` scales `domainExt D g` by `(c : EReal)`. -/
theorem domainExt_pos_smul {X : Type*} (D : Set X) (g : X → ℝ) {c : ℝ} (hc : 0 < c) (x : X) :
    domainExt D (fun z ↦ c * g z) x = (c : EReal) * domainExt D g x := by
  by_cases hx : x ∈ D
  · simp [hx, EReal.coe_mul]
  · simp [hx, EReal.coe_mul_top_of_pos hc]

/-- The real epigraph of `domainExt D g` is convex if and only if `g` is convex on `D`. -/
theorem convex_epigraph_domainExt_iff {X : Type*} [AddCommMonoid X] [SMul ℝ X] {D : Set X}
    {g : X → ℝ} :
    Convex ℝ {q : X × ℝ | domainExt D g q.1 ≤ q.2} ↔ ConvexOn ℝ D g := by
  classical
  simpa [domainExt_def] using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := D) (u := g)).symm

end DomainExt

section SubdifferentialOn

variable {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]

/-- Continuous-dual subdifferential `∂g(p) ⊆ StrongDual ℝ X` of `g : X → ℝ` relative to `D : Set X`
at `p : X`, defined as the subdifferential of `domainExt D g` with respect to
`(topDualPairing ℝ X).flip`. -/
def subdifferentialOn (D : Set X) (g : X → ℝ) (p : X) : Set (StrongDual ℝ X) :=
  TauCeti.subdifferential (topDualPairing ℝ X).flip (domainExt D g) p

/-- Explicit unfolding of `subdifferentialOn` in terms of `TauCeti.subdifferential`. -/
theorem subdifferentialOn_def (D : Set X) (g : X → ℝ) (p : X) :
    subdifferentialOn D g p =
      TauCeti.subdifferential (topDualPairing ℝ X).flip (domainExt D g) p := (rfl)

@[simp, grind =]
theorem mem_subdifferentialOn_iff {D : Set X} {g : X → ℝ} {p : X} (hp : p ∈ D)
    {φ : StrongDual ℝ X} :
    φ ∈ subdifferentialOn D g p ↔ ∀ x ∈ D, g p + φ (x - p) ≤ g x := by
  classical
  simpa [subdifferentialOn_def, domainExt_def] using
    TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ X).flip (Ω := D) (u := g) hp (y := φ)

@[simp, grind =]
theorem subdifferentialOn_eq_empty_of_notMem {D : Set X} (g : X → ℝ) {p : X} (hp : p ∉ D) :
    subdifferentialOn D g p = ∅ := by
  rw [subdifferentialOn_def]
  exact TauCeti.subdifferential_eq_empty_of_eq_top (topDualPairing ℝ X).flip
    (domainExt_of_notMem g hp)

@[simp, grind =]
theorem subdifferentialOn_univ (g : X → ℝ) (p : X) :
    subdifferentialOn Set.univ g p =
      TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (g x : EReal)) p := by
  rw [subdifferentialOn_def, domainExt_univ]

/-- The domain-restricted subdifferential `subdifferentialOn D g p` is a convex subset of
`StrongDual ℝ X`. -/
theorem convex_subdifferentialOn (D : Set X) (g : X → ℝ) (p : X) :
    Convex ℝ (subdifferentialOn D g p) := by
  rw [subdifferentialOn_def]
  exact TauCeti.convex_subdifferential (topDualPairing ℝ X).flip (domainExt D g) p

/-- Positive homogeneity of `subdifferentialOn`: for `0 < c`,
`subdifferentialOn D (fun x ↦ c * g x) p = c • subdifferentialOn D g p`. -/
theorem subdifferentialOn_smul_of_pos (D : Set X) (g : X → ℝ) (p : X) {c : ℝ} (hc : 0 < c) :
    subdifferentialOn D (fun x ↦ c * g x) p = c • subdifferentialOn D g p := by
  by_cases hp : p ∈ D
  · refine Subset.antisymm (fun ψ hψ ↦ ?_) ?_
    · refine ⟨c⁻¹ • ψ, (mem_subdifferentialOn_iff hp).2 fun x hx ↦ ?_, smul_inv_smul₀ hc.ne' ψ⟩
      have hineq := (mem_subdifferentialOn_iff hp).1 hψ x hx
      have hmul := mul_le_mul_of_nonneg_left hineq (inv_pos.2 hc).le
      simp only [smul_apply, smul_eq_mul]
      have h1 : c⁻¹ * (c * g p + ψ (x - p)) = g p + c⁻¹ * ψ (x - p) := by
        field_simp [hc.ne']
      have h2 : c⁻¹ * (c * g x) = g x := inv_mul_cancel_left₀ hc.ne' (g x)
      linarith
    · rintro _ ⟨φ, hφ, rfl⟩
      refine (mem_subdifferentialOn_iff hp).2 fun x hx ↦ ?_
      have hineq := (mem_subdifferentialOn_iff hp).1 hφ x hx
      simp only [smul_apply, smul_eq_mul]
      nlinarith
  · simp [subdifferentialOn_eq_empty_of_notMem _ hp]

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- At an interior point `p ∈ interior D` of a convex domain `D`, a continuous linear functional
`φ : StrongDual ℝ X` belongs to `subdifferentialOn D g p` if and only if `φ` is dominated by the
right directional derivative `TauCeti.rightDirDerivOn g D p` in every direction. -/
theorem mem_subdifferentialOn_iff_forall_le_rightDirDerivOn {D : Set X} {g : X → ℝ}
    (hg : ConvexOn ℝ D g) {p : X} (hp : p ∈ interior D) {φ : StrongDual ℝ X} :
    φ ∈ subdifferentialOn D g p ↔ ∀ h : X, φ h ≤ TauCeti.rightDirDerivOn g D p h := by
  classical
  rw [subdifferentialOn_def, show domainExt D g = fun z ↦ if z ∈ D then (g z : EReal) else ⊤ from
    funext (domainExt_def D g)]
  exact TauCeti.mem_subdifferential_ite_iff_forall_le_rightDirDerivOn hg hp (ℓ := φ)

/-- At an interior continuity point `p ∈ interior D` of a convex function `g` on `D`,
`subdifferentialOn D g p` is nonempty. -/
theorem nonempty_subdifferentialOn {D : Set X} {g : X → ℝ} (hg : ConvexOn ℝ D g) {p : X}
    (hp : p ∈ interior D) (hcont : ContinuousAt g p) :
    (subdifferentialOn D g p).Nonempty := by
  classical
  rw [subdifferentialOn_def, show domainExt D g = fun z ↦ if z ∈ D then (g z : EReal) else ⊤ from
    funext (domainExt_def D g)]
  exact TauCeti.nonempty_subdifferential_ite hg hp hcont

/-- **Domain-restricted Moreau–Rockafellar sum rule on an open convex set.**
In any real topological vector space `X`, if `D ⊆ X` is open, `p ∈ D`, `g₁, g₂ : X → ℝ` are convex
on `D`, and `g₂` is continuous on `D`, then `subdifferentialOn D (fun x ↦ g₁ x + g₂ x) p` equals
`subdifferentialOn D g₁ p + subdifferentialOn D g₂ p`. -/
theorem subdifferentialOn_add {D : Set X} (hD_open : IsOpen D) {p : X} (hp : p ∈ D)
    {g₁ g₂ : X → ℝ} (hg₁ : ConvexOn ℝ D g₁) (hg₂ : ConvexOn ℝ D g₂)
    (hcont₂ : ContinuousOn g₂ D) :
    subdifferentialOn D (fun x ↦ g₁ x + g₂ x) p =
      subdifferentialOn D g₁ p + subdifferentialOn D g₂ p := by
  have hqual : ∃ x₀ : X, domainExt D g₁ x₀ ≠ ⊤ ∧ domainExt D g₂ x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, domainExt D g₂ w ≤ M := by
    refine ⟨p, by simp [hp], by simp [hp], g₂ p + 1, ?_⟩
    have hcont_at : ContinuousAt g₂ p := hcont₂.continuousAt (hD_open.mem_nhds hp)
    filter_upwards [hD_open.mem_nhds hp,
      hcont_at.eventually (isOpen_Iio.mem_nhds (lt_add_one (g₂ p)))] with w hwD hw_lt
    rw [domainExt_of_mem g₂ hwD, EReal.coe_le_coe_iff]
    exact hw_lt.le
  rw [subdifferentialOn_def, subdifferentialOn_def, subdifferentialOn_def, domainExt_add]
  exact TauCeti.subdifferential_add_eq (convex_epigraph_domainExt_iff.2 hg₁)
    (convex_epigraph_domainExt_iff.2 hg₂) (domainExt_ne_bot D g₁) (domainExt_ne_bot D g₂) hqual p

end SubdifferentialOn

/-! ### Directional derivative and subdifferential of finite pointwise maxima -/

section SubdifferentialMax

private lemma tendsto_finset_sup' {ι α : Type*} {l : Filter α} {s : Finset ι} (hne : s.Nonempty)
    {g : ι → α → ℝ} {b : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ s.sup' hne fun i ↦ g i a) l (𝓝 (s.sup' hne b)) := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using hg i (Finset.mem_singleton_self i)
  | cons i t hit ht ih =>
    simp only [Finset.sup'_cons ht]
    exact (hg i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι) {g : ι → α → ℝ}
    {b : ι → ℝ} (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | cons i t hit ih =>
    simp only [Finset.sum_cons]
    exact (hg i (Finset.mem_cons_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma continuousOn_finset_sum' {X ι : Type*} [TopologicalSpace X] {D : Set X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) D := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | cons i t hit ih =>
    simp only [Finset.sum_cons]
    exact (hg i (Finset.mem_cons_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma convexOn_finset_sum {X ι : Type*} [AddCommMonoid X] [Module ℝ X] {D : Set X}
    (hD : Convex ℝ D) (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ D (g i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact convexOn_const (0 : ℝ) hD
  | cons i t hit ih =>
    simp only [Finset.sum_cons]
    exact (hg i (Finset.mem_cons_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

variable {X ι : Type*} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℝ X] [ContinuousSMul ℝ X]

private lemma exists_symm_ray_mem_of_isOpen {D : Set X} (hD_open : IsOpen D) {p : X} (hp : p ∈ D)
    (h : X) : ∃ δ : ℝ, 0 < δ ∧ p - δ • h ∈ D ∧ p + δ • h ∈ D := by
  have hp_int : p ∈ interior D := hD_open.interior_eq.symm ▸ hp
  obtain ⟨δ, hδ, hray⟩ := TauCeti.radially_internal_of_mem_interior hp_int h
  refine ⟨δ, hδ, ?_, hray δ (by rw [abs_of_pos hδ])⟩
  simpa [sub_eq_add_neg, neg_smul] using hray (-δ) (by rw [abs_neg, abs_of_pos hδ])

/-- For a nonempty finite family of convex functions on an open set `D` and `p ∈ D`, the forward
difference quotients of `TauCeti.finsetSupFun s hne f` at `p` along `h` converge as `t → 0⁺` to
`TauCeti.rightDirDerivOn (TauCeti.finsetSupFun s hne f) D p h`. -/
theorem tendsto_finsetSupFun_slope_nhdsWithin_Ioi {D : Set X} (hD_open : IsOpen D) {p : X}
    (hp : p ∈ D) {s : Finset ι} (hne : s.Nonempty) {f : ι → X → ℝ}
    (hf_conv : ∀ i ∈ s, ConvexOn ℝ D (f i)) (h : X) :
    Tendsto
      (fun t : ℝ ↦
        (TauCeti.finsetSupFun s hne f (p + t • h) - TauCeti.finsetSupFun s hne f p) / t)
      (𝓝[>] 0) (𝓝 (TauCeti.rightDirDerivOn (TauCeti.finsetSupFun s hne f) D p h)) :=
  TauCeti.tendsto_rightDirDerivOn (TauCeti.convexOn_finsetSupFun hne hf_conv) hp
    (exists_symm_ray_mem_of_isOpen hD_open hp h)

/-- **Right directional derivative of a finite pointwise maximum at a point of common value.**
If `D ⊆ X` is open, `p ∈ D`, and `f i` (`i ∈ s`, `s.Nonempty`) are convex on `D` and agree at `p`,
then the right directional derivative of `TauCeti.finsetSupFun s hne f` at `p` in direction `h`
equals the finite maximum of `TauCeti.rightDirDerivOn (f i) D p h` over `i ∈ s`. -/
theorem rightDirDerivOn_finsetSupFun_eq {D : Set X} (hD_open : IsOpen D) {p : X} (hp : p ∈ D)
    {s : Finset ι} (hne : s.Nonempty) {f : ι → X → ℝ} (hf_conv : ∀ i ∈ s, ConvexOn ℝ D (f i))
    (hf_eq : ∀ i ∈ s, ∀ j ∈ s, f i p = f j p) (h : X) :
    TauCeti.rightDirDerivOn (TauCeti.finsetSupFun s hne f) D p h =
      s.sup' hne (fun i ↦ TauCeti.rightDirDerivOn (f i) D p h) := by
  have hval_p (i : ι) (hi : i ∈ s) : TauCeti.finsetSupFun s hne f p = f i p :=
    le_antisymm ((TauCeti.finsetSupFun_le_iff hne f).2 fun j hj ↦ (hf_eq j hj i hi).le)
      (TauCeti.le_finsetSupFun hne f hi p)
  have hlim_sup : Tendsto
      (fun t : ℝ ↦ s.sup' hne fun i ↦ (f i (p + t • h) - f i p) / t)
      (𝓝[>] 0) (𝓝 (s.sup' hne fun i ↦ TauCeti.rightDirDerivOn (f i) D p h)) :=
    tendsto_finset_sup' hne fun i hi ↦
      TauCeti.tendsto_rightDirDerivOn (hf_conv i hi) hp
        (exists_symm_ray_mem_of_isOpen hD_open hp h)
  have hcongr :
      (fun t : ℝ ↦
        (TauCeti.finsetSupFun s hne f (p + t • h) - TauCeti.finsetSupFun s hne f p) / t)
        =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ s.sup' hne fun i ↦ (f i (p + t • h) - f i p) / t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hjs, hj_eq⟩ := TauCeti.exists_mem_finsetSupFun_eq hne f (p + t • h)
      rw [← hj_eq, hval_p j hjs]
      exact Finset.le_sup' (fun i ↦ (f i (p + t • h) - f i p) / t) hjs
    · refine (Finset.sup'_le_iff hne _).2 fun i hi ↦ ?_
      rw [hval_p i hi]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (TauCeti.le_finsetSupFun hne f hi (p + t • h)) (f i p)) ht.le
  exact tendsto_nhds_unique (tendsto_finsetSupFun_slope_nhdsWithin_Ioi hD_open hp hne hf_conv h)
    (hlim_sup.congr' hcongr.symm)

private lemma rightDirDerivOn_sum_stdSimplex_eq [Fintype ι] {D : Set X} (hD_open : IsOpen D)
    {p : X} (hp : p ∈ D) {f : ι → X → ℝ} (hf_conv : ∀ i, ConvexOn ℝ D (f i))
    (w : Convexity.StdSimplex ℝ ι) (h : X) :
    TauCeti.rightDirDerivOn (fun x ↦ ∑ i, w.weights i * f i x) D p h =
      ∑ i, w.weights i * TauCeti.rightDirDerivOn (f i) D p h := by
  obtain ⟨i₀⟩ := w.nonempty
  have hsum_conv : ConvexOn ℝ D (fun x ↦ ∑ i, w.weights i * f i x) :=
    convexOn_finset_sum (hf_conv i₀).1 Finset.univ fun i _ ↦
      (hf_conv i).smul (w.weights_nonneg i)
  have hseg := exists_symm_ray_mem_of_isOpen hD_open hp h
  have hlim1 := TauCeti.tendsto_rightDirDerivOn hsum_conv hp hseg
  have hlim2 : Tendsto (fun t : ℝ ↦ ∑ i, w.weights i * ((f i (p + t • h) - f i p) / t))
      (𝓝[>] 0) (𝓝 (∑ i, w.weights i * TauCeti.rightDirDerivOn (f i) D p h)) :=
    tendsto_finset_sum' Finset.univ fun i _ ↦
      (TauCeti.tendsto_rightDirDerivOn (hf_conv i) hp hseg).const_mul (w.weights i)
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma exists_decomp_of_mem_subdifferentialOn_sum {D : Set X} (hD_open : IsOpen D) {p : X}
    (hp : p ∈ D) {f : ι → X → ℝ} (hf_conv : ∀ i, ConvexOn ℝ D (f i))
    (hf_cont : ∀ i, ContinuousOn (f i) D) {s : Finset ι} (hs : s.Nonempty) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) {φ : StrongDual ℝ X}
    (hφ : φ ∈ subdifferentialOn D (fun x ↦ ∑ i ∈ s, c i * f i x) p) :
    ∃ ψ : ι → StrongDual ℝ X, (∀ i ∈ s, ψ i ∈ subdifferentialOn D (f i) p) ∧
      φ = ∑ i ∈ s, c i • ψ i := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing φ with
  | singleton j =>
    simp only [Finset.sum_singleton] at hφ
    rw [subdifferentialOn_smul_of_pos D (f j) p (hc j (Finset.mem_singleton_self j))] at hφ
    obtain ⟨ψ₀, hψ₀, rfl⟩ := hφ
    exact ⟨fun _ ↦ ψ₀, fun i hi ↦ by simpa [Finset.mem_singleton.1 hi] using hψ₀, by simp⟩
  | cons j t hjt ht ih =>
    have hsum_eq : (fun x ↦ ∑ i ∈ t.cons j hjt, c i * f i x) =
        fun x ↦ c j * f j x + ∑ i ∈ t, c i * f i x :=
      funext fun x ↦ Finset.sum_cons hjt
    rw [hsum_eq] at hφ
    have hcj : 0 < c j := hc j (Finset.mem_cons_self j t)
    have hcj_conv : ConvexOn ℝ D (fun x ↦ c j * f j x) := (hf_conv j).smul hcj.le
    have ht_conv : ConvexOn ℝ D (fun x ↦ ∑ i ∈ t, c i * f i x) :=
      convexOn_finset_sum (hf_conv j).1 t fun i hi ↦
        (hf_conv i).smul (hc i (Finset.mem_cons_of_mem hi)).le
    have ht_cont : ContinuousOn (fun x ↦ ∑ i ∈ t, c i * f i x) D :=
      continuousOn_finset_sum' t fun i _ ↦ continuousOn_const.mul (hf_cont i)
    rw [subdifferentialOn_add hD_open hp hcj_conv ht_conv ht_cont] at hφ
    obtain ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩ := hφ
    rw [subdifferentialOn_smul_of_pos D (f j) p hcj] at hφ₁
    obtain ⟨ψ₀, hψ₀, rfl⟩ := hφ₁
    obtain ⟨ψ_t, hψ_t, rfl⟩ := ih (fun i hi ↦ hc i (Finset.mem_cons_of_mem hi)) hφ₂
    refine ⟨fun i ↦ if i = j then ψ₀ else ψ_t i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.1 hi with rfl | hit
      · simpa using hψ₀
      · have hne : i ≠ j := fun heq ↦ hjt (heq ▸ hit)
        simpa [hne] using hψ_t i hit
    · rw [Finset.sum_cons]
      simp only [ite_true]
      congr 1
      refine Finset.sum_congr rfl fun i hit ↦ ?_
      have hne : i ≠ j := fun heq ↦ hjt (heq ▸ hit)
      simp [hne]

/-- **Subdifferential of a standard-simplex convex combination lies in the convex hull.**
For continuous convex functions `f i` on an open convex set `D ⊆ X`, `p ∈ D`, and any standard
simplex weight `w : Convexity.StdSimplex ℝ ι`, every subgradient of `x ↦ ∑ i, w.weights i * f i x`
at `p` belongs to `convexHull ℝ (⋃ i, subdifferentialOn D (f i) p)`. -/
theorem subdifferentialOn_sum_stdSimplex_subset_convexHull [Fintype ι] {D : Set X}
    (hD_open : IsOpen D) {p : X} (hp : p ∈ D) {f : ι → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ D (f i)) (hf_cont : ∀ i, ContinuousOn (f i) D)
    (w : Convexity.StdSimplex ℝ ι) :
    subdifferentialOn D (fun x ↦ ∑ i, w.weights i * f i x) p ⊆
      convexHull ℝ (⋃ i, subdifferentialOn D (f i) p) := by
  intro φ hφ
  let S : Finset ι := w.weights.support
  have hS_ne : S.Nonempty := w.support_weights_nonempty
  have hw_pos : ∀ i ∈ S, 0 < w.weights i := fun i hi ↦
    lt_of_le_of_ne (w.weights_nonneg i) (Finsupp.mem_support_iff.1 hi).symm
  have hfun_eq : (fun x ↦ ∑ i, w.weights i * f i x) = fun x ↦ ∑ i ∈ S, w.weights i * f i x := by
    ext x
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.1 hi, zero_mul]).symm
  rw [hfun_eq] at hφ
  obtain ⟨ψ, hψ, rfl⟩ :=
    exists_decomp_of_mem_subdifferentialOn_sum hD_open hp hf_conv hf_cont hS_ne hw_pos hφ
  have htotal : ∑ i ∈ S, w.weights i = 1 := w.total
  exact (convex_convexHull ℝ (⋃ i, subdifferentialOn D (f i) p)).sum_mem
    (fun i _ ↦ w.weights_nonneg i) htotal fun i hi ↦
    subset_convexHull ℝ _ (mem_iUnion.2 ⟨i, hψ i hi⟩)

/-- **Dubovitskii–Milyutin subdifferential formula for finite pointwise maxima (general index).**
Let `X` be a real topological vector space, `D ⊆ X` be an open set, `p ∈ D`, and `f : ι → X → ℝ`
be a nonempty finite family of functions convex and continuous on `D` that agree at `p`. Then the
domain-restricted subdifferential of `TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f` at
`p` equals the convex hull of `⋃ i, subdifferentialOn D (f i) p`. -/
theorem subdifferentialOn_finsetSupFun_eq_convexHull [Fintype ι] [Nonempty ι] {D : Set X}
    (hD_open : IsOpen D) {p : X} (hp : p ∈ D) {f : ι → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ D (f i)) (hf_cont : ∀ i, ContinuousOn (f i) D)
    (hf_eq : ∀ i j, f i p = f j p) :
    subdifferentialOn D (TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f) p =
      convexHull ℝ (⋃ i, subdifferentialOn D (f i) p) := by
  have hp_int : p ∈ interior D := hD_open.interior_eq.symm ▸ hp
  have hrad := TauCeti.radially_internal_of_mem_interior hp_int
  refine Subset.antisymm (fun φ hφ ↦ ?_) ?_
  · have hle_max : ∀ h : X,
        φ h ≤ TauCeti.rightDirDerivOn
          (TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f) D p h :=
      (mem_subdifferentialOn_iff_forall_le_rightDirDerivOn
        (TauCeti.convexOn_finsetSupFun Finset.univ_nonempty fun i _ ↦ hf_conv i) hp_int).1 hφ
    let g : ι → X → ℝ := fun i h ↦ TauCeti.rightDirDerivOn (f i) D p h - φ h
    have hg_conv (i : ι) : ConvexOn ℝ Set.univ (g i) := by
      have hg_eq : g i = TauCeti.rightDirDerivOn (f i) D p + ⇑(-φ.toLinearMap) := by
        ext h; simp [g, sub_eq_add_neg]
      rw [hg_eq]
      exact (TauCeti.convexOn_rightDirDerivOn (hf_conv i) hrad).add
        ((-φ.toLinearMap).convexOn convex_univ)
    have hg_max : ∀ h ∈ (Set.univ : Set X),
        0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty g h := by
      intro h _
      have hdir := rightDirDerivOn_finsetSupFun_eq hD_open hp Finset.univ_nonempty
        (fun i _ ↦ hf_conv i) (fun i _ j _ ↦ hf_eq i j) h
      obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun i ↦ TauCeti.rightDirDerivOn (f i) D p h
      have hφ_le_j : φ h ≤ TauCeti.rightDirDerivOn (f j) D p h := by
        linarith [hle_max h, hdir, hj_eq]
      have hj_le_sup : g j h ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty g h :=
        TauCeti.le_finsetSupFun Finset.univ_nonempty g (Finset.mem_univ j) h
      dsimp only [g] at hj_le_sup
      linarith
    obtain ⟨w, hw⟩ := exists_stdSimplex_nonneg_sum_of_convexOn hg_conv hg_max
    have hsum_conv : ConvexOn ℝ D (fun x ↦ ∑ i, w.weights i * f i x) :=
      convexOn_finset_sum (hf_conv (Classical.arbitrary ι)).1 Finset.univ fun i _ ↦
        (hf_conv i).smul (w.weights_nonneg i)
    have hφ_mem_sum : φ ∈ subdifferentialOn D (fun x ↦ ∑ i, w.weights i * f i x) p := by
      refine (mem_subdifferentialOn_iff_forall_le_rightDirDerivOn hsum_conv hp_int).2 fun h ↦ ?_
      rw [rightDirDerivOn_sum_stdSimplex_eq hD_open hp hf_conv w h]
      have hw_h := hw h (mem_univ h)
      have hrewrite : ∑ i, w.weights i * g i h =
          (∑ i, w.weights i * TauCeti.rightDirDerivOn (f i) D p h) - φ h := by
        simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total_of_fintype,
          one_mul]
      linarith
    exact subdifferentialOn_sum_stdSimplex_subset_convexHull hD_open hp hf_conv hf_cont w
      hφ_mem_sum
  · refine convexHull_min (iUnion_subset fun i φ hφ ↦ ?_)
      (convex_subdifferentialOn D (TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f) p)
    refine (mem_subdifferentialOn_iff hp).2 fun x hx ↦ ?_
    have hval_p : TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f p = f i p :=
      le_antisymm ((TauCeti.finsetSupFun_le_iff Finset.univ_nonempty f).2 fun j _ ↦
        (hf_eq j i).le) (TauCeti.le_finsetSupFun Finset.univ_nonempty f (Finset.mem_univ i) p)
    rw [hval_p]
    exact ((mem_subdifferentialOn_iff hp).1 hφ x hx).trans
      (TauCeti.le_finsetSupFun Finset.univ_nonempty f (Finset.mem_univ i) x)

/-- **Dubovitskii–Milyutin subdifferential formula for `n` convex functions (`1 ≤ n`).**
For continuous convex functions `f₁, ..., fₙ` on an open convex subset `D` of a real topological
vector space `X` satisfying `f₁ p = ⋯ = fₙ p` at `p ∈ D`, the domain-restricted subdifferential of
`max(f₁, ..., fₙ)` at `p` equals the convex hull of `⋃ i, subdifferentialOn D (f i) p`. -/
theorem dubovitskii_milyutin_subdifferential_max {n : ℕ} (hn : 1 ≤ n) {D : Set X}
    (hD_open : IsOpen D) {p : X} (hp : p ∈ D) {f : Fin n → X → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ D (f i)) (hf_cont : ∀ i, ContinuousOn (f i) D)
    (hf_eq : ∀ i j, f i p = f j p) :
    subdifferentialOn D
        (TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) f) p =
      convexHull ℝ (⋃ i, subdifferentialOn D (f i) p) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact subdifferentialOn_finsetSupFun_eq_convexHull hD_open hp hf_conv hf_cont hf_eq

/-- **Global `Set.univ` specialization of the Dubovitskii–Milyutin subdifferential formula.**
For continuous functions `f : ι → X → ℝ` convex on `Set.univ` agreeing at `p : X`, the continuous
dual subdifferential of their finite pointwise maximum at `p` equals the convex hull of the union
of their individual subdifferentials at `p`. -/
theorem subdifferential_finsetSupFun_univ_eq_convexHull [Fintype ι] [Nonempty ι] (p : X)
    {f : ι → X → ℝ} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_cont : ∀ i, Continuous (f i)) (hf_eq : ∀ i j, f i p = f j p) :
    TauCeti.subdifferential (topDualPairing ℝ X).flip
        (fun x ↦ ((TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty f x : ℝ) : EReal)) p =
      convexHull ℝ (⋃ i,
        TauCeti.subdifferential (topDualPairing ℝ X).flip (fun x ↦ (f i x : EReal)) p) := by
  have h := subdifferentialOn_finsetSupFun_eq_convexHull isOpen_univ (mem_univ p) hf_conv
    (fun i ↦ (hf_cont i).continuousOn) hf_eq
  simpa only [subdifferentialOn_univ] using h

end SubdifferentialMax

/-! ### Concrete intended-domain non-vacuity witnesses on `ℝ` -/

section Witnesses

/-- Concrete non-vacuity witness for `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max`:
applying the Maximum Theorem to `f = ![id, neg]` on `ℝ` yields a standard-simplex weight forced to
be the symmetric midpoint `(1 / 2, 1 / 2)`. -/
theorem exists_unique_stdSimplex_abs_witness :
    ∃ w : Convexity.StdSimplex ℝ (Fin 2),
      (∀ x ∈ (Set.univ : Set ℝ),
        0 ≤ ∑ i : Fin 2, w.weights i * (![fun y : ℝ ↦ y, fun y : ℝ ↦ -y] i) x) ∧
      w.weights 0 = 1 / 2 ∧ w.weights 1 = 1 / 2 := by
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ (Set.univ : Set ℝ)
      (![fun y : ℝ ↦ y, fun y : ℝ ↦ -y] i) :=
    Fin.forall_fin_two.2
      ⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ,
       (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ⟩
  have hmax : ∀ x ∈ (Set.univ : Set ℝ),
      0 ≤ TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
        ![fun y : ℝ ↦ y, fun y : ℝ ↦ -y] x := by
    intro x _
    rcases le_total 0 x with hx | hx
    · exact hx.trans (TauCeti.le_finsetSupFun _ ![fun y : ℝ ↦ y, fun y : ℝ ↦ -y]
        (Finset.mem_univ (0 : Fin 2)) x)
    · have hneg : 0 ≤ -x := neg_nonneg.2 hx
      exact hneg.trans (TauCeti.le_finsetSupFun _ ![fun y : ℝ ↦ y, fun y : ℝ ↦ -y]
        (Finset.mem_univ (1 : Fin 2)) x)
  obtain ⟨w, hw⟩ := dubovitskii_milyutin_convex_max (by omega) hf_conv hmax
  have h1 := hw 1 (mem_univ 1)
  have hm1 := hw (-1) (mem_univ (-1))
  rw [Fin.sum_univ_two] at h1 hm1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 hm1
  have htot : w.weights 0 + w.weights 1 = 1 := w.total_fin_two
  exact ⟨w, hw, by linarith, by linarith⟩

private lemma subdifferentialOn_Ioo_linear_zero (s : ℝ) (hs : s = 1 ∨ s = -1) :
    subdifferentialOn (Set.Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ s * x) 0 =
      {s • ContinuousLinearMap.id ℝ ℝ} := by
  ext φ
  rw [mem_subdifferentialOn_iff (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1), mem_singleton_iff]
  constructor
  · intro hφ
    have hpos := hφ (1 / 2) (by norm_num)
    have hneg := hφ (-1 / 2) (by norm_num)
    have hφ_half : φ (1 / 2) = (1 / 2) * φ 1 := by
      conv_lhs => rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ) • (1 : ℝ) by norm_num, map_smul, smul_eq_mul]
    have hφ_nhalf : φ (-1 / 2) = (-1 / 2) * φ 1 := by
      conv_lhs =>
        rw [show (-1 / 2 : ℝ) = (-1 / 2 : ℝ) • (1 : ℝ) by norm_num, map_smul, smul_eq_mul]
    simp only [mul_zero, zero_add, sub_zero, hφ_half, hφ_nhalf] at hpos hneg
    have hφ1 : φ 1 = s := by
      rcases hs with rfl | rfl <;> linarith
    apply ContinuousLinearMap.ext
    intro x
    conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul, hφ1, mul_comm]
    simp
  · rintro rfl x _
    simp

/-- Concrete non-vacuity witness for
`Papers.«arxiv_2112_10181».dubovitskii_milyutin_subdifferential_max`: on the open interval
`D = (-1, 1) ⊆ ℝ` at `p = 0`, the branches `f₀(x) = x` and `f₁(x) = -x` satisfy all hypotheses of
the theorem and the evaluation image `(φ ↦ φ 1)` of the subdifferential of `max(x, -x)` equals
`[-1, 1]`. -/
theorem image_eval_one_subdifferentialOn_max_abs_Ioo :
    (fun φ : StrongDual ℝ ℝ ↦ φ 1) ''
      subdifferentialOn (Set.Ioo (-1 : ℝ) 1)
        (TauCeti.finsetSupFun Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
          ![fun x : ℝ ↦ x, fun x : ℝ ↦ -x]) 0 =
      Set.Icc (-1 : ℝ) 1 := by
  have hD_open : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hp : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (![fun x : ℝ ↦ x, fun x : ℝ ↦ -x] i) :=
    Fin.forall_fin_two.2
      ⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Ioo (-1) 1),
       (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Ioo (-1) 1)⟩
  have hf_cont : ∀ i : Fin 2, ContinuousOn (![fun x : ℝ ↦ x, fun x : ℝ ↦ -x] i)
      (Set.Ioo (-1 : ℝ) 1) :=
    Fin.forall_fin_two.2 ⟨continuousOn_id, continuousOn_id.neg⟩
  have hf_eq : ∀ i j : Fin 2,
      (![fun x : ℝ ↦ x, fun x : ℝ ↦ -x] i) 0 = (![fun x : ℝ ↦ x, fun x : ℝ ↦ -x] j) 0 :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨by simp, by simp⟩,
      Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩
  rw [dubovitskii_milyutin_subdifferential_max (by omega) hD_open hp hf_conv hf_cont hf_eq]
  have hsub0 : subdifferentialOn (Set.Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ x) 0 =
      {ContinuousLinearMap.id ℝ ℝ} := by
    simpa using subdifferentialOn_Ioo_linear_zero 1 (Or.inl rfl)
  have hsub1 : subdifferentialOn (Set.Ioo (-1 : ℝ) 1) (fun x : ℝ ↦ -x) 0 =
      {-ContinuousLinearMap.id ℝ ℝ} := by
    simpa using subdifferentialOn_Ioo_linear_zero (-1) (Or.inr rfl)
  have hiUnion : (⋃ i : Fin 2, subdifferentialOn (Set.Ioo (-1 : ℝ) 1)
      (![fun x : ℝ ↦ x, fun x : ℝ ↦ -x] i) 0) =
      {-ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ} := by
    ext φ
    rw [mem_iUnion, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsub0, hsub1, mem_singleton_iff,
      mem_insert_iff, or_comm]
  let evalOne : StrongDual ℝ ℝ →ₗ[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have himg : (fun φ : StrongDual ℝ ℝ ↦ φ 1) = ⇑evalOne := rfl
  rw [hiUnion, himg, evalOne.image_convexHull]
  have hpair : (⇑evalOne) '' {-ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ} =
      {(-1 : ℝ), 1} := by
    ext r
    simp [evalOne]
  rw [hpair, convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

end Witnesses

end Papers.«arxiv_2112_10181»

end

end
