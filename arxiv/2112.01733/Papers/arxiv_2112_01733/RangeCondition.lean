/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01733.FiniteSolvability

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Papers.arxiv_2112_01733.ComparisonAndExhaustion

/-!
# Range Condition on Connected Graphs (Theorem 1, Steps 0–IV)

Formalizes Section 4.1 Steps 0, II-1, II-2, III, IV-H1, IV-H2, and IV-H3 (`lines 1208–1664`) of
Davide Bianchi, Alberto G. Setti, and Radosław K. Wojciechowski, *The generalized porous medium
equation on graphs: existence and uniqueness of solutions with $\ell^1$ data*
(`arXiv:2112.01733v2`). Step V (connected-component decomposition) and Section 1 Theorem 1
(`\label{thm:main1}`) follow in `ComponentDomain.lean`.

To ensure the approximating domain $\Omega$ depends only on the underlying graph $G$ (and not on
the right-hand side $g$ or step $\lambda$ when extracting diagonal limits in Step II-2), we pair
connected infinite components with a fixed ultrafilter `gpmeUltrafilter` finer than
`Filter.atTop`. Signed solutions (`Step II-1`, `Step III`) still converge along `Filter.atTop` in
the sequential domain `gpmeOmega` directly and hence also lie in `gpmeOmegaFilter`.

## Main declarations

- **Ultrafilter domain extension (`Step II-2`, `Step 0`)**: `GPME.gpmeUltrafilter`,
  `GPME.gpmeOmegaFilter`, `GPME.closure_gpmeOmegaFilter_eq_univ`,
  `GPME.isAccretive_gpmePartialOp_omegaFilter`.
- **Automatic countability and exhaustion of connected graphs**: `GPME.countable_of_connected`,
  `GPME.exists_isFiniteExhaustion_of_connected`.
- **Signed exhaustion convergence (`Step II-1`, `Step III`)**:
  `GPME.existsUnique_gpmeOmega_solve_nonneg`, `GPME.existsUnique_gpmeOmega_solve_nonpos`,
  `GPME.existsUnique_gpmeOmegaFilter_solve_signed`.
- **Sign-changing surjectivity (`Step II-2`, `Step IV-H1`, `Step IV-H2`, `Step IV-H3`)**:
  `GPME.existsUnique_gpmeOmegaFilter_solve_of_locallyFinite`,
  `GPME.existsUnique_gpmeOmegaFilter_solve_of_measureLowerBound`,
  `GPME.existsUnique_gpmeOmegaFilter_solve_of_bddDeg_nemytskii`.

## Source correspondence

- `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
  - Section 4.1 Steps 0, II-1 & III (`lines 1208–1465`, `1536–1580`):
    `GPME.isAccretive_gpmePartialOp_omegaFilter`, `GPME.existsUnique_gpmeOmega_solve_nonneg`,
    `GPME.existsUnique_gpmeOmega_solve_nonpos`.
  - Section 4.1 Steps II-2 & IV (`lines 1468–1532`, `1583–1663`):
    `GPME.existsUnique_gpmeOmegaFilter_solve_of_locallyFinite`,
    `GPME.existsUnique_gpmeOmegaFilter_solve_of_measureLowerBound`,
    `GPME.existsUnique_gpmeOmegaFilter_solve_of_bddDeg_nemytskii`.

## References

- D. Bianchi, A. G. Setti, and R. K. Wojciechowski, *The generalized porous medium equation on
  graphs: existence and uniqueness of solutions with $\ell^1$ data*, Calc. Var. Partial
  Differential Equations 61 (2022), Art. 171, `arXiv:2112.01733v2`.
-/

@[expose] public section

open WeightedGraph SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2112_01733.GPME

/-! ### Filter-Parameterized Domain $\Omega_{\mathcal{F}}$ and Ultrafilter Extension -/

section OmegaFilter

variable {X : Type*}

/-- Canonical nonprincipal ultrafilter on $\mathbb{N}$ refining `Filter.atTop`, ensuring bounded
sequences converge pointwise without passing to $(g, \lambda)$-dependent subsequences. -/
noncomputable def gpmeUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of Filter.atTop

lemma gpmeUltrafilter_le_atTop : (gpmeUltrafilter : Filter ℕ) ≤ Filter.atTop :=
  Ultrafilter.of_le Filter.atTop

/-- Filter-generalized approximating domain $\Omega_l \subseteq \mathrm{dom}(\mathcal{L})$:
all $u \in \mathrm{dom}(\mathcal{L})$ approximated along `l : Filter ℕ` by `uSeq n` supported in
`Xseq n` with $\mathcal{L}_n u_n \to \mathcal{L} u$ in $\ell^1(X, \mu)$ when `X` is infinite. -/
def gpmeOmegaFilter (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (l : Filter ℕ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    Set (WeightedLp μ hμ 1) :=
  {u | InGpmeDomain w κ μ hμ φ u ∧
    (Infinite X →
      ∃ uSeq : ℕ → WeightedLp μ hμ 1,
        (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
        Filter.Tendsto uSeq l (nhds u) ∧
        Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
          l (nhds (gpmeOp w κ μ hμ φ u)))}

lemma gpmeOmegaFilter_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (l : Filter ℕ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin =
      {u | InGpmeDomain w κ μ hμ φ u ∧
        (Infinite X →
          ∃ uSeq : ℕ → WeightedLp μ hμ 1,
            (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
            Filter.Tendsto uSeq l (nhds u) ∧
            Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
              l (nhds (gpmeOp w κ μ hμ φ u)))} := rfl

@[simp, grind =]
lemma mem_gpmeOmegaFilter_iff {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {l : Filter ℕ} {Xseq : ℕ → Set X} {hXfin : ∀ n, (Xseq n).Finite}
    {u : WeightedLp μ hμ 1} :
    u ∈ gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin ↔
      InGpmeDomain w κ μ hμ φ u ∧
        (Infinite X →
          ∃ uSeq : ℕ → WeightedLp μ hμ 1,
            (∀ n, ∀ x ∉ Xseq n, uSeq n x = 0) ∧
            Filter.Tendsto uSeq l (nhds u) ∧
            Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n))
              l (nhds (gpmeOp w κ μ hμ φ u))) := Iff.rfl

lemma gpmeOmegaFilter_atTop (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmegaFilter w κ μ hμ φ Filter.atTop Xseq hXfin =
      gpmeOmega w κ μ hμ φ Xseq hXfin := by
  ext u
  rw [mem_gpmeOmegaFilter_iff, mem_gpmeOmega_iff]

lemma gpmeOmegaFilter_eq_of_finite [Finite X] (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) (l : Filter ℕ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin = {u | InGpmeDomain w κ μ hμ φ u} := by
  ext u
  simp [not_infinite_iff_finite.mpr ‹Finite X›]

theorem gpmeOmega_subset_gpmeOmegaFilter {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {l : Filter ℕ} (hl : l ≤ Filter.atTop) (Xseq : ℕ → Set X)
    (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmega w κ μ hμ φ Xseq hXfin ⊆ gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin := by
  intro u hu
  rw [mem_gpmeOmega_iff] at hu
  rw [mem_gpmeOmegaFilter_iff]
  refine ⟨hu.1, fun hinf ↦ ?_⟩
  obtain ⟨uSeq, hsupp, hconv_u, hconv_L⟩ := hu.2 hinf
  exact ⟨uSeq, hsupp, hconv_u.mono_left hl, hconv_L.mono_left hl⟩

theorem gpmeOmegaFilter_subset_inGpmeDomain (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x)
    (φ : ℝ → ℝ) (l : Filter ℕ) (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin ⊆ {u | InGpmeDomain w κ μ hμ φ u} :=
  fun _ hu ↦ hu.1

theorem ofFinsupp_mem_gpmeOmegaFilter {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) {l : Filter ℕ}
    (hl : l ≤ Filter.atTop) {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) (ψ : X →₀ ℝ) :
    WeightedLp.ofFinsupp μ hμ 1 ψ ∈ gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1 :=
  gpmeOmega_subset_gpmeOmegaFilter hl Xseq hX.1
    (ofFinsupp_mem_gpmeOmega hw κ hμ hφ0 hX ψ)

/-- Density of `gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1` in $\ell^1(X, \mu)$ when
$l \le \mathrm{atTop}$ and $\phi(0) = 0$. -/
theorem closure_gpmeOmegaFilter_eq_univ {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) {l : Filter ℕ}
    (hl : l ≤ Filter.atTop) {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) :
    closure (gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← closure_gpmeOmega_eq_univ hw κ hμ hφ0 hX]
  exact closure_mono (gpmeOmega_subset_gpmeOmegaFilter hl Xseq hX.1)

/-- Accretivity of $\mathcal{L}|_{\Omega_l}$ for any nontrivial filter
$l : \mathrm{Filter}\ \mathbb{N}$ and any finite sets `Xseq n`. -/
theorem isAccretive_gpmePartialOp_omegaFilter {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {l : Filter ℕ} [l.NeBot] (Xseq : ℕ → Set X) (hXfin : ∀ n, (Xseq n).Finite) :
    AccretiveOperator.IsAccretive
      (gpmePartialOp w κ μ hμ φ (gpmeOmegaFilter w κ μ hμ φ l Xseq hXfin)) := by
  by_cases hfin : Finite X
  · have hacc := isAccretive_gpmeOp_finite hw hκ hμ hφ
    refine hacc.mono fun u z hz ↦ ?_
    rw [mem_gpmePartialOp_iff] at hz
    rw [AccretiveOperator.mem_ofFun_iff]
    exact hz.2
  · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
    refine AccretiveOperator.isAccretive_of_approx (l := l)
      (Aseq := fun n ↦ AccretiveOperator.ofFun (approxGpmeOp w κ μ hμ φ (hXfin n)))
      (fun n ↦ isAccretive_approxGpmeOp hw hκ hμ hφ (hXfin n)) ?_
    intro u z hz
    rw [mem_gpmePartialOp_iff] at hz
    obtain ⟨uSeq, _, hconv_u, hconv_L⟩ := (mem_gpmeOmegaFilter_iff.mp hz.1).2 hinf
    refine ⟨uSeq, fun n ↦ approxGpmeOp w κ μ hμ φ (hXfin n) (uSeq n), fun _ ↦ rfl, hconv_u, ?_⟩
    simpa [hz.2] using hconv_L

end OmegaFilter

/-! ### Automatic Countability and Exhaustions of Connected Graphs -/

section ConnectedCountable

/-- Every connected weighted graph $(X, w)$ with $\sum_y w(x, y) < \infty$ at each vertex has a
countable vertex set (because each vertex has countably many neighbors, and BFS layers from any
root cover $X$). -/
theorem countable_of_connected {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) : Countable X := by
  classical
  obtain ⟨x₀⟩ := hconn.nonempty
  let S : ℕ → Set X := Nat.rec {x₀} fun _ A ↦ A ∪ ⋃ x ∈ A, {y | w x y ≠ 0}
  have hS_cnt : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton x₀
    | succ n ih =>
      refine ih.union (ih.biUnion fun x _ ↦ ?_)
      simpa [Function.support] using (hw.summable x).countable_support
  have walk_mem : ∀ {u v : X} (p : (supportGraph w hw).Walk u v) (n : ℕ),
      u ∈ S n → v ∈ S (n + p.length) := by
    intro u v p
    induction p with
    | nil => intro n hu; simpa using hu
    | @cons a b c hab rest ih =>
      intro n ha
      have hne : w a b ≠ 0 := by
        rw [supportGraph_adj] at hab
        exact hab.ne'
      have hb : b ∈ S (n + 1) := Or.inr (Set.mem_biUnion ha hne)
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (n + 1) hb
  have huniv : (Set.univ : Set X) ⊆ ⋃ n, S n := fun z _ ↦ by
    obtain ⟨p⟩ := hconn x₀ z
    exact Set.mem_iUnion.mpr ⟨p.length, by simpa using walk_mem p 0 (Set.mem_singleton x₀)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hS_cnt).mono huniv)

/-- Every connected weighted graph $(X, w)$ (whether finite or infinite) admits a finite exhaustion
$(X_n)_{n \in \mathbb{N}}$. -/
theorem exists_isFiniteExhaustion_of_connected {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hconn : (supportGraph w hw).Connected) :
    ∃ Xseq : ℕ → Set X, IsFiniteExhaustion Xseq := by
  by_cases hfin : Finite X
  · exact ⟨fun _ ↦ Set.univ, fun _ ↦ Set.finite_univ, fun _ _ _ _ h ↦ h, Set.iUnion_const _⟩
  · have : Infinite X := not_finite_iff_infinite.mp hfin
    have : Countable X := countable_of_connected hw hconn
    obtain ⟨Xseq, hX, _⟩ := exists_connected_finite_exhaustion hw hconn
    exact ⟨Xseq, hX⟩

end ConnectedCountable

/-! ### Finite Dirichlet Approximations (Steps II-1, II-2, III, IV) -/

section ConnectedSteps

variable {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ} {φ : ℝ → ℝ}

private lemma dirichletApprox_exists (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) (g : WeightedLp μ hμ 1) :
    ∃ u : WeightedLp μ hμ 1,
      (∀ x ∉ A, u x = 0) ∧
      (∀ x ∈ A, (u + lam • approxGpmeOp w κ μ hμ φ hA u) x = g x) ∧
      ‖u‖ ≤ ‖g‖ ∧
      (∃ v : A → ℝ, (∀ x : A, u x = hφ.inv (v x)) ∧
        ∀ x : A, hφ.inv (v x) + lam * dirichletSchrodinger w κ μ A v x = g x) := by
  obtain ⟨v, ⟨hv_sol, hv_norm, _⟩, _⟩ :=
    existsUnique_dirichlet_solve_finite hw hκ hμ hφ hA hlam (restrictToSet A g)
  let u : WeightedLp μ hμ 1 := extendByZeroWeightedLp hμ 1 hA (fun x : A ↦ hφ.inv (v x))
  have hu_mem : ∀ x : A, u x = hφ.inv (v x) := fun x ↦ by
    dsimp [u]
    rw [coe_extendByZeroWeightedLp, extendByZero_coe]
  have hnem_eq : nemytskii φ (restrictToSet A ⇑u) = v := by
    ext x
    rw [nemytskii_apply, restrictToSet_apply, hu_mem x]
    exact hφ.self_apply_inv (v x)
  have hu_sol : ∀ x ∈ A, (u + lam • approxGpmeOp w κ μ hμ φ hA u) x = g x := fun x hx ↦ by
    rw [WeightedLp.add_apply, WeightedLp.smul_apply, approxGpmeOp_apply,
      approxGpmeRaw_of_mem w κ μ φ _ hx, hnem_eq, hu_mem ⟨x, hx⟩]
    exact hv_sol ⟨x, hx⟩
  have hu_norm : ‖u‖ ≤ ‖g‖ := by
    rw [u.norm_one_eq_tsum, g.norm_one_eq_tsum]
    have hs1 : (∑' x : X, |u x| * μ x) = ∑' x : A, |hφ.inv (v x)| * μ x := by
      rw [← u.summable_abs_mul.tsum_subtype_add_tsum_subtype_compl (s := A)]
      have hc : (∑' x : ↑Aᶜ, |u x| * μ x) = 0 :=
        (tsum_congr fun x ↦ by
          dsimp [u]
          rw [coe_extendByZeroWeightedLp, extendByZero_of_notMem _ x.2, abs_zero, zero_mul]).trans
          tsum_zero
      rw [hc, add_zero]
      exact tsum_congr fun x ↦ by rw [hu_mem x]
    have hs2 : (∑' x : A, |restrictToSet A g x| * μ x) ≤ ∑' x : X, |g x| * μ x := by
      have hsub := Summable.tsum_subtype_le _ A
        (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) g.summable_abs_mul
      exact hsub.trans_eq' (tsum_congr fun x ↦ by simp [restrictToSet_apply])
    exact (hs1.le.trans hv_norm).trans hs2
  exact ⟨u, fun x hx ↦ by dsimp [u]; rw [coe_extendByZeroWeightedLp, extendByZero_of_notMem _ hx],
    hu_sol, hu_norm, v, hu_mem, fun x ↦ by simpa [restrictToSet_apply] using hv_sol x⟩

private noncomputable def dirichletApprox (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) (g : WeightedLp μ hμ 1) : WeightedLp μ hμ 1 :=
  Classical.choose (dirichletApprox_exists hw hκ hμ hφ hlam hA g)

private lemma dirichletApprox_spec (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) (g : WeightedLp μ hμ 1) :
    let u := dirichletApprox hw hκ hμ hφ hlam hA g
    (∀ x ∉ A, u x = 0) ∧
    (∀ x ∈ A, (u + lam • approxGpmeOp w κ μ hμ φ hA u) x = g x) ∧
    ‖u‖ ≤ ‖g‖ ∧
    (∃ v : A → ℝ, (∀ x : A, u x = hφ.inv (v x)) ∧
      ∀ x : A, hφ.inv (v x) + lam * dirichletSchrodinger w κ μ A v x = g x) :=
  Classical.choose_spec (dirichletApprox_exists hw hκ hμ hφ hlam hA g)

private lemma dirichletApprox_mono_right (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) {g₁ g₂ : WeightedLp μ hμ 1}
    (hg : ∀ x ∈ A, g₁ x ≤ g₂ x) :
    ∀ x, dirichletApprox hw hκ hμ hφ hlam hA g₁ x ≤
      dirichletApprox hw hκ hμ hφ hlam hA g₂ x := by
  obtain ⟨hnot₁, _, _, v₁, hv₁_u, hv₁_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hA g₁
  obtain ⟨hnot₂, _, _, v₂, hv₂_u, hv₂_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hA g₂
  have hcomp : ∀ x : A, v₁ x ≤ v₂ x :=
    comparison_dirichlet_finite hw hκ hμ hA hφ.isFiltrationMap_inv.strictMono
      hφ.isFiltrationMap_inv.map_zero hlam (fun x ↦ by
        rw [hv₁_eq x, hv₂_eq x]
        exact hg x.1 x.2)
  intro x
  by_cases hx : x ∈ A
  · rw [hv₁_u ⟨x, hx⟩, hv₂_u ⟨x, hx⟩]
    exact hφ.isFiltrationMap_inv.monotone (hcomp ⟨x, hx⟩)
  · rw [hnot₁ x hx, hnot₂ x hx]

private lemma dirichletApprox_zero (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) :
    dirichletApprox hw hκ hμ hφ hlam hA 0 = 0 := by
  apply WeightedLp.ext
  intro x
  have hnorm : ‖dirichletApprox hw hκ hμ hφ hlam hA 0‖ ≤ ‖(0 : WeightedLp μ hμ 1)‖ :=
    (dirichletApprox_spec hw hκ hμ hφ hlam hA 0).2.2.1
  rw [norm_zero, norm_le_zero_iff] at hnorm
  simp [hnorm]

private lemma dirichletApprox_nonneg (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) {g : WeightedLp μ hμ 1} (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ dirichletApprox hw hκ hμ hφ hlam hA g x := by
  intro x
  have hmono := dirichletApprox_mono_right hw hκ hμ hφ hlam hA
    (g₁ := 0) (g₂ := g) (fun y _ ↦ by simpa using hg y) x
  simpa [dirichletApprox_zero hw hκ hμ hφ hlam hA] using hmono

private lemma dirichletApprox_nonpos (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A : Set X} (hA : A.Finite) {g : WeightedLp μ hμ 1} (hg : ∀ x, g x ≤ 0) :
    ∀ x, dirichletApprox hw hκ hμ hφ hlam hA g x ≤ 0 := by
  intro x
  have hmono := dirichletApprox_mono_right hw hκ hμ hφ hlam hA
    (g₁ := g) (g₂ := 0) (fun y _ ↦ by simpa using hg y) x
  simpa [dirichletApprox_zero hw hκ hμ hφ hlam hA] using hmono

private lemma dirichletApprox_schrodinger_eq (hw : IsGraphWeight w) {hμ : ∀ x, 0 < μ x}
    (hφ : IsFiltrationMap φ) (lam : ℝ)
    {A B : Set X} (hA : A.Finite) (hAB : A ⊆ B) (g : WeightedLp μ hμ 1)
    {vA : A → ℝ}
    (hvA_eq : ∀ x : A, hφ.inv (vA x) + lam * dirichletSchrodinger w κ μ A vA x = g x) :
    let vExt : B → ℝ := restrictToSet B (extendByZero A vA)
    (∀ x : B, x.1 ∈ A →
      hφ.inv (vExt x) + lam * dirichletSchrodinger w κ μ B vExt x = g x.1) ∧
    (∀ x : B, x.1 ∉ A →
      hφ.inv (vExt x) + lam * dirichletSchrodinger w κ μ B vExt x =
        -(lam / μ x.1) * ∑' y : X, w x.1 y * extendByZero A vA y) := by
  intro vExt
  have : Finite A := hA.to_subtype
  have hv_fin : InFormalDomain (fun a b : A ↦ w a b) vA :=
    inFormalDomain_of_finite (fun a b : A ↦ w a b) vA
  have hB_eq : extendByZero B vExt = extendByZero A vA := by
    ext y
    by_cases hyB : y ∈ B
    · rw [extendByZero_of_mem _ hyB]; rfl
    · rw [extendByZero_of_notMem _ hyB, extendByZero_of_notMem _ fun hyA ↦ hyB (hAB hyA)]
  have hsum_v : InFormalDomain w (extendByZero A vA) := fun x ↦ by
    classical
    refine summable_of_ne_finset_zero (s := hA.toFinset) fun y hy ↦ ?_
    have hyA : y ∉ A := by simpa using hy
    rw [extendByZero_of_notMem _ hyA, abs_zero, mul_zero]
  have hv_B_fin : InFormalDomain (fun a b : B ↦ w a b) vExt :=
    inFormalDomain_restrictToSet (inRestrictedDomain_of_inFormalDomain hsum_v
      fun x hxB ↦ extendByZero_of_notMem _ fun hxA ↦ hxB (hAB hxA))
  refine ⟨fun x hxA ↦ ?_, fun x hxA ↦ ?_⟩
  · have hx_eq : vExt x = vA ⟨x.1, hxA⟩ := by
      change extendByZero A vA x.1 = vA ⟨x.1, hxA⟩
      rw [extendByZero_of_mem _ hxA]
    have hdir1 := dirichletSchrodinger_extendByZero_eq (κ := κ) (μ := μ) hw hv_fin ⟨x.1, hxA⟩
    have hdir2 := dirichletSchrodinger_extendByZero_eq (κ := κ) (μ := μ) hw hv_B_fin x
    rw [hB_eq] at hdir2
    rw [hx_eq, hdir2, ← hdir1]
    exact hvA_eq ⟨x.1, hxA⟩
  · have hdir2 := dirichletSchrodinger_extendByZero_eq (κ := κ) (μ := μ) hw hv_B_fin x
    rw [hB_eq] at hdir2
    have hvx0 : vExt x = 0 := by
      change extendByZero A vA x.1 = 0
      rw [extendByZero_of_notMem _ hxA]
    have hvext0 : extendByZero A vA x.1 = 0 := extendByZero_of_notMem _ hxA
    have hlap : weightedSchrodinger w κ μ (extendByZero A vA) x.1 =
        -(∑' y : X, w x.1 y * extendByZero A vA y) / μ x.1 := by
      rw [weightedSchrodinger_def, formalSchrodinger_def,
        formalLaplacian_eq_deg_mul_sub hw hsum_v x.1, hvext0, mul_zero, mul_zero,
        zero_sub, add_zero]
    rw [hvx0, hφ.isFiltrationMap_inv.map_zero, zero_add, hdir2, hlap]
    ring

private lemma dirichletApprox_mono_subset_of_nonneg (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A B : Set X} (hA : A.Finite) (hB : B.Finite) (hAB : A ⊆ B)
    {g : WeightedLp μ hμ 1} (hg : ∀ x, 0 ≤ g x) :
    ∀ x, dirichletApprox hw hκ hμ hφ hlam hA g x ≤
      dirichletApprox hw hκ hμ hφ hlam hB g x := by
  obtain ⟨hnotA, _, _, vA, hvA_u, hvA_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hA g
  obtain ⟨hnotB, _, _, vB, hvB_u, hvB_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hB g
  have hvA_nn : ∀ a : A, 0 ≤ vA a := fun a ↦ by
    have hu := dirichletApprox_nonneg hw hκ hμ hφ hlam hA hg a.1
    rw [hvA_u a] at hu
    exact hφ.isFiltrationMap_inv.apply_nonneg_iff.mp hu
  let vExt : B → ℝ := restrictToSet B (extendByZero A vA)
  obtain ⟨hin, hout⟩ := dirichletApprox_schrodinger_eq hw hφ lam hA hAB g hvA_eq
  have hcomp : ∀ x : B, vExt x ≤ vB x :=
    comparison_dirichlet_finite hw hκ hμ hB hφ.isFiltrationMap_inv.strictMono
      hφ.isFiltrationMap_inv.map_zero hlam (fun x ↦ by
        rw [hvB_eq x]
        by_cases hxA : x.1 ∈ A
        · rw [hin x hxA]
        · rw [hout x hxA]
          have htsum : 0 ≤ ∑' y : X, w x.1 y * extendByZero A vA y := by
            refine tsum_nonneg fun y ↦ mul_nonneg (hw.nonneg x.1 y) ?_
            by_cases hyA : y ∈ A
            · rw [extendByZero_of_mem _ hyA]; exact hvA_nn ⟨y, hyA⟩
            · rw [extendByZero_of_notMem _ hyA]
          have hneg : -(lam / μ x.1) * ∑' y : X, w x.1 y * extendByZero A vA y ≤ 0 := by
            have hd : 0 ≤ lam / μ x.1 := div_nonneg hlam.le (hμ x.1).le
            nlinarith
          exact hneg.trans (hg x.1))
  intro x
  by_cases hxB : x ∈ B
  · have hux := hφ.isFiltrationMap_inv.monotone (hcomp ⟨x, hxB⟩)
    rw [← hvB_u ⟨x, hxB⟩] at hux
    by_cases hxA : x ∈ A
    · have heq : vExt ⟨x, hxB⟩ = vA ⟨x, hxA⟩ := by
        change extendByZero A vA x = vA ⟨x, hxA⟩
        rw [extendByZero_of_mem _ hxA]
      rw [heq, ← hvA_u ⟨x, hxA⟩] at hux
      exact hux
    · have heq : vExt ⟨x, hxB⟩ = 0 := by
        change extendByZero A vA x = 0
        rw [extendByZero_of_notMem _ hxA]
      rw [heq, hφ.isFiltrationMap_inv.map_zero, ← hnotA x hxA] at hux
      exact hux
  · have hxA : x ∉ A := fun h ↦ hxB (hAB h)
    rw [hnotA x hxA, hnotB x hxB]

private lemma dirichletApprox_antitone_subset_of_nonpos (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {A B : Set X} (hA : A.Finite) (hB : B.Finite) (hAB : A ⊆ B)
    {g : WeightedLp μ hμ 1} (hg : ∀ x, g x ≤ 0) :
    ∀ x, dirichletApprox hw hκ hμ hφ hlam hB g x ≤
      dirichletApprox hw hκ hμ hφ hlam hA g x := by
  obtain ⟨hnotA, _, _, vA, hvA_u, hvA_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hA g
  obtain ⟨hnotB, _, _, vB, hvB_u, hvB_eq⟩ := dirichletApprox_spec hw hκ hμ hφ hlam hB g
  have hvA_np : ∀ a : A, vA a ≤ 0 := fun a ↦ by
    have hu := dirichletApprox_nonpos hw hκ hμ hφ hlam hA hg a.1
    rw [hvA_u a] at hu
    exact hφ.isFiltrationMap_inv.apply_nonpos_iff.mp hu
  let vExt : B → ℝ := restrictToSet B (extendByZero A vA)
  obtain ⟨hin, hout⟩ := dirichletApprox_schrodinger_eq hw hφ lam hA hAB g hvA_eq
  have hcomp : ∀ x : B, vB x ≤ vExt x :=
    comparison_dirichlet_finite hw hκ hμ hB hφ.isFiltrationMap_inv.strictMono
      hφ.isFiltrationMap_inv.map_zero hlam (fun x ↦ by
        rw [hvB_eq x]
        by_cases hxA : x.1 ∈ A
        · rw [hin x hxA]
        · rw [hout x hxA]
          have htsum : ∑' y : X, w x.1 y * extendByZero A vA y ≤ 0 := by
            refine tsum_nonpos fun y ↦ mul_nonpos_of_nonneg_of_nonpos (hw.nonneg x.1 y) ?_
            by_cases hyA : y ∈ A
            · rw [extendByZero_of_mem _ hyA]; exact hvA_np ⟨y, hyA⟩
            · rw [extendByZero_of_notMem _ hyA]
          have hpos : 0 ≤ -(lam / μ x.1) * ∑' y : X, w x.1 y * extendByZero A vA y := by
            have hd : 0 ≤ lam / μ x.1 := div_nonneg hlam.le (hμ x.1).le
            nlinarith
          exact (hg x.1).trans hpos)
  intro x
  by_cases hxB : x ∈ B
  · have hux := hφ.isFiltrationMap_inv.monotone (hcomp ⟨x, hxB⟩)
    rw [← hvB_u ⟨x, hxB⟩] at hux
    by_cases hxA : x ∈ A
    · have heq : vExt ⟨x, hxB⟩ = vA ⟨x, hxA⟩ := by
        change extendByZero A vA x = vA ⟨x, hxA⟩
        rw [extendByZero_of_mem _ hxA]
      rw [heq, ← hvA_u ⟨x, hxA⟩] at hux
      exact hux
    · have heq : vExt ⟨x, hxB⟩ = 0 := by
        change extendByZero A vA x = 0
        rw [extendByZero_of_notMem _ hxA]
      rw [heq, hφ.isFiltrationMap_inv.map_zero, ← hnotA x hxA] at hux
      exact hux
  · have hxA : x ∉ A := fun h ↦ hxB (hAB h)
    rw [hnotA x hxA, hnotB x hxB]

private lemma dirichletApprox_tendsto_resolvent (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) (g : WeightedLp μ hμ 1) :
    let uSeq : ℕ → WeightedLp μ hμ 1 :=
      fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
    Filter.Tendsto (fun n ↦ uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n))
      Filter.atTop (nhds g) := by
  intro uSeq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpt : ∀ x : X, Filter.Tendsto (fun n ↦
      |(uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n) - g) x| * μ x)
      Filter.atTop (nhds 0) := fun x ↦ by
    have hx_ex : x ∈ ⋃ n, Xseq n := by rw [hX.2.2]; trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hx_ex
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hxn : x ∈ Xseq n := hX.2.1 hn hN
    have hsol := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.1 x hxn
    dsimp only
    rw [WeightedLp.sub_apply, hsol, sub_self, abs_zero, zero_mul]
  have hbd : ∀ n x, ‖|(uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n) - g) x| * μ x‖ ≤
      |g x| * μ x := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hμ x)]
    refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
    rw [WeightedLp.sub_apply]
    by_cases hx : x ∈ Xseq n
    · rw [(dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.1 x hx, sub_self, abs_zero]
      exact abs_nonneg _
    · have h1 := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).1 x hx
      rw [WeightedLp.add_apply, WeightedLp.smul_apply, h1, approxGpmeOp_apply,
        approxGpmeRaw_of_notMem w κ μ φ _ hx, mul_zero, add_zero, zero_sub, abs_neg]
  have hlim := tendsto_tsum_of_dominated_convergence g.summable_abs_mul hpt
    (Filter.Eventually.of_forall hbd)
  rw [tsum_zero] at hlim
  exact hlim.congr fun n ↦
    (uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n) - g).norm_one_eq_tsum.symm

private lemma stepII_signed_limit_aux (hμ : ∀ x, 0 < μ x) {uSeq : ℕ → WeightedLp μ hμ 1}
    {C : ℝ} (hC : ∀ n, ‖uSeq n‖ ≤ C)
    (hsgn : (∀ n x, 0 ≤ uSeq n x) ∧ (∀ x, Monotone fun n ↦ uSeq n x) ∨
      (∀ n x, uSeq n x ≤ 0) ∧ (∀ x, Antitone fun n ↦ uSeq n x)) :
    ∃ u : WeightedLp μ hμ 1,
      ‖u‖ ≤ C ∧
      (∀ x, Filter.Tendsto (fun n ↦ uSeq n x) Filter.atTop (nhds (u x))) ∧
      Filter.Tendsto uSeq Filter.atTop (nhds u) ∧
      (∀ n x, |uSeq n x| ≤ |u x|) := by
  have hpoint : ∀ x, ∃ y : ℝ, Filter.Tendsto (fun n ↦ uSeq n x) Filter.atTop (nhds y) ∧
      ∀ n, |uSeq n x| ≤ |y| := by
    intro x
    have hnorm_bd : ∀ n, |uSeq n x| * μ x ≤ C := fun n ↦
      (uSeq n).abs_apply_mul_le_norm x |>.trans (hC n)
    have hdiv_bd : ∀ n, |uSeq n x| ≤ C / μ x := fun n ↦ (le_div_iff₀ (hμ x)).mpr (hnorm_bd n)
    rcases hsgn with ⟨hnn, hmono⟩ | ⟨hnp, hanti⟩
    · refine ⟨⨆ n, uSeq n x, tendsto_atTop_ciSup (hmono x) ⟨C / μ x, ?_⟩, fun n ↦ ?_⟩
      · rintro _ ⟨m, hm⟩; exact hm ▸ (le_abs_self _).trans (hdiv_bd m)
      · have hle : uSeq n x ≤ ⨆ m, uSeq m x := le_ciSup ⟨C / μ x, fun _ ⟨m, hm⟩ ↦
          hm ▸ (le_abs_self _).trans (hdiv_bd m)⟩ n
        rw [abs_of_nonneg (hnn n x), abs_of_nonneg ((hnn n x).trans hle)]
        exact hle
    · refine ⟨⨅ n, uSeq n x, tendsto_atTop_ciInf (hanti x) ⟨-(C / μ x), ?_⟩, fun n ↦ ?_⟩
      · rintro _ ⟨m, hm⟩; rw [← hm]; linarith [neg_abs_le (uSeq m x), hdiv_bd m]
      · have hle : ⨅ m, uSeq m x ≤ uSeq n x := ciInf_le ⟨-(C / μ x), fun _ ⟨m, hm⟩ ↦ by
          rw [← hm]; linarith [neg_abs_le (uSeq m x), hdiv_bd m]⟩ n
        rw [abs_of_nonpos (hnp n x), abs_of_nonpos (hle.trans (hnp n x))]
        linarith
  choose uRaw huRaw_lim huRaw_abs using hpoint
  have hfin_bd : ∀ S : Finset X, ∑ x ∈ S, |uRaw x| * μ x ≤ C := fun S ↦ by
    have hlim : Filter.Tendsto (fun n ↦ ∑ x ∈ S, |uSeq n x| * μ x) Filter.atTop
        (nhds (∑ x ∈ S, |uRaw x| * μ x)) :=
      tendsto_finsetSum S fun x _ ↦ ((huRaw_lim x).abs).mul_const (μ x)
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hs := (uSeq n).summable_abs_mul.sum_le_tsum S fun x _ ↦
      mul_nonneg (abs_nonneg _) (hμ x).le
    rw [← (uSeq n).norm_one_eq_tsum] at hs
    exact hs.trans (hC n)
  have hmem : MemWeightedLp μ 1 uRaw := (memWeightedLp_one_iff hμ uRaw).mpr
    (summable_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd)
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uRaw hmem
  have hu_norm : ‖u‖ ≤ C := by
    rw [u.norm_one_eq_tsum]
    have heq : (∑' x : X, |u x| * μ x) = ∑' x : X, |uRaw x| * μ x :=
      tsum_congr fun x ↦ by rw [WeightedLp.coe_ofMem]
    rw [heq]
    exact Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd
  have hu_lim : Filter.Tendsto uSeq Filter.atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpt : ∀ x, Filter.Tendsto (fun n ↦ |(uSeq n - u) x| * μ x) Filter.atTop (nhds 0) :=
      fun x ↦ by
      have h1 : Filter.Tendsto (fun n ↦ |uSeq n x - uRaw x| * μ x) Filter.atTop (nhds 0) := by
        simpa using ((huRaw_lim x).sub_const (uRaw x)).abs.mul_const (μ x)
      exact h1.congr fun n ↦ by rw [WeightedLp.sub_apply, WeightedLp.coe_ofMem]
    have hbd : ∀ n x, ‖|(uSeq n - u) x| * μ x‖ ≤ 2 * (|u x| * μ x) := fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hμ x)]
      have htri : |(uSeq n - u) x| ≤ |uSeq n x| + |u x| := by
        rw [WeightedLp.sub_apply]; exact abs_sub _ _
      have hle : |uSeq n x| ≤ |u x| := by
        rw [WeightedLp.coe_ofMem]; exact huRaw_abs x n
      nlinarith [hμ x]
    have hts := tendsto_tsum_of_dominated_convergence (u.summable_abs_mul.mul_left 2) hpt
      (Filter.Eventually.of_forall hbd)
    rw [tsum_zero] at hts
    exact hts.congr fun n ↦ (uSeq n - u).norm_one_eq_tsum.symm
  refine ⟨u, hu_norm, fun x ↦ ?_, hu_lim, fun n x ↦ ?_⟩
  · dsimp only [u]
    rw [WeightedLp.coe_ofMem]
    exact huRaw_lim x
  · dsimp only [u]
    rw [WeightedLp.coe_ofMem]
    exact huRaw_abs x n

private lemma stepIII_iv_finish_of_tendsto_tsum (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) (g : WeightedLp μ hμ 1)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ Filter.atTop) {u : WeightedLp μ hμ 1}
    (hu_lim : Filter.Tendsto (fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g) l (nhds u))
    (hv_dom : InFormalDomain w (nemytskii φ u))
    (hv_tsum : ∀ x : X, Filter.Tendsto
      (fun n ↦ ∑' y : X, w x y * nemytskii φ (dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g) y)
      l (nhds (∑' y : X, w x y * nemytskii φ u y))) :
    u ∈ gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1 ∧ u + lam • gpmeOp w κ μ hμ φ u = g := by
  let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
  let vSeq : ℕ → X → ℝ := fun n ↦ nemytskii φ (uSeq n)
  let v : X → ℝ := nemytskii φ u
  have hu_pt : ∀ x, Filter.Tendsto (fun n ↦ uSeq n x) l (nhds (u x)) := fun x ↦
    ((WeightedLp.continuous_apply (μ := μ) (hμ := hμ) (p := 1) x).continuousAt.tendsto).comp hu_lim
  have hv_pt : ∀ x, Filter.Tendsto (fun n ↦ vSeq n x) l (nhds (v x)) := fun x ↦
    (hφ.continuous.continuousAt.tendsto).comp (hu_pt x)
  have hvSeq_dom : ∀ n, InFormalDomain w (vSeq n) := fun n y ↦ by
    classical
    refine summable_of_ne_finset_zero (s := (hX.1 n).toFinset) fun z hz ↦ ?_
    have hz_not : z ∉ Xseq n := by simpa using hz
    have hu0 := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).1 z hz_not
    have hv0 : vSeq n z = 0 := by dsimp only [vSeq]; rw [nemytskii_apply, hu0, hφ.map_zero]
    rw [hv0, abs_zero, mul_zero]
  have hpt_sol : ∀ x : X, u x + lam * weightedSchrodinger w κ μ v x = g x := fun x ↦ by
    have hx_ex : x ∈ ⋃ n, Xseq n := by rw [hX.2.2]; trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hx_ex
    have hev_sol : ∀ᶠ n in l,
        uSeq n x + lam * weightedSchrodinger w κ μ (vSeq n) x = g x := by
      refine hl (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hxn : x ∈ Xseq n := hX.2.1 hn hN
      have hsol := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.1 x hxn
      have hvan : ∀ y ∉ Xseq n, vSeq n y = 0 := fun y hy ↦ by
        dsimp only [vSeq]
        rw [nemytskii_apply, (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).1 y hy, hφ.map_zero]
      have hdir := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw
        (inRestrictedDomain_of_inFormalDomain (hvSeq_dom n) hvan) ⟨x, hxn⟩
      rw [WeightedLp.add_apply, WeightedLp.smul_apply, approxGpmeOp_apply,
        approxGpmeRaw_of_mem w κ μ φ _ hxn,
        show nemytskii φ (restrictToSet (Xseq n) ⇑(uSeq n)) =
          restrictToSet (Xseq n) (vSeq n) from rfl, hdir] at hsol
      exact hsol
    have hlim_sch : Filter.Tendsto (fun n ↦ uSeq n x + lam * weightedSchrodinger w κ μ (vSeq n) x)
        l (nhds (u x + lam * weightedSchrodinger w κ μ v x)) := by
      have hsch_eq : ∀ n, weightedSchrodinger w κ μ (vSeq n) x =
          ((weightedDegree w x * vSeq n x - ∑' y : X, w x y * vSeq n y) +
            κ x * vSeq n x) / μ x := fun n ↦ by
        rw [weightedSchrodinger_def, formalSchrodinger_def,
          formalLaplacian_eq_deg_mul_sub hw (hvSeq_dom n) x]
      have hsch_eq_u : weightedSchrodinger w κ μ v x =
          ((weightedDegree w x * v x - ∑' y : X, w x y * v y) + κ x * v x) / μ x := by
        rw [weightedSchrodinger_def, formalSchrodinger_def,
          formalLaplacian_eq_deg_mul_sub hw hv_dom x]
      simp_rw [hsch_eq]
      rw [hsch_eq_u]
      refine (hu_pt x).add (tendsto_const_nhds.mul ?_)
      exact ((((tendsto_const_nhds.mul (hv_pt x)).sub (hv_tsum x)).add
        (tendsto_const_nhds.mul (hv_pt x)))).div_const (μ x)
    exact tendsto_nhds_unique hlim_sch (tendsto_const_nhds.congr' (hev_sol.mono fun _ h ↦ h.symm))
  have hv_memLp : MemWeightedLp μ 1 (weightedSchrodinger w κ μ v) := by
    have heq_f : weightedSchrodinger w κ μ v = ⇑(lam⁻¹ • (g - u)) := by
      ext x
      rw [WeightedLp.smul_apply, WeightedLp.sub_apply]
      have hmul : lam * weightedSchrodinger w κ μ v x = g x - u x := by linarith [hpt_sol x]
      rw [← hmul, inv_mul_cancel_left₀ hlam.ne']
    rw [heq_f]
    exact (lam⁻¹ • (g - u)).coe_memWeightedLp
  have hu_dom : InGpmeDomain w κ μ hμ φ u := ⟨hv_dom, hv_memLp⟩
  have hu_sol : u + lam • gpmeOp w κ μ hμ φ u = g := by
    ext x
    rw [WeightedLp.add_apply, WeightedLp.smul_apply, gpmeOp_apply_of_mem hu_dom]
    exact hpt_sol x
  have hres_lim : Filter.Tendsto (fun n ↦ uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n))
      l (nhds g) :=
    (dirichletApprox_tendsto_resolvent hw hκ hμ hφ hlam hX g).mono_left hl
  have hL_lim : Filter.Tendsto (fun n ↦ approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n)) l
      (nhds (gpmeOp w κ μ hμ φ u)) := by
    have hsub_lim : Filter.Tendsto
        (fun n ↦ lam⁻¹ • ((uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n)) - uSeq n))
        l (nhds (lam⁻¹ • (g - u))) :=
      tendsto_const_nhds.smul (hres_lim.sub hu_lim)
    have heq_op : (fun n ↦ lam⁻¹ • ((uSeq n + lam • approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n)) -
        uSeq n)) = fun n ↦ approxGpmeOp w κ μ hμ φ (hX.1 n) (uSeq n) := by
      ext n x
      have hlam0 : lam ≠ 0 := hlam.ne'
      simp [inv_smul_smul₀ hlam0]
    have heq_lim : lam⁻¹ • (g - u) = gpmeOp w κ μ hμ φ u := by
      have hg' : lam • gpmeOp w κ μ hμ φ u = g - u := eq_sub_of_add_eq' hu_sol
      rw [← hg', inv_smul_smul₀ hlam.ne']
    rw [heq_op, heq_lim] at hsub_lim
    exact hsub_lim
  refine ⟨?_, hu_sol⟩
  rw [mem_gpmeOmegaFilter_iff]
  refine ⟨hu_dom, fun _ ↦ ⟨uSeq, fun n x hx ↦
    (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).1 x hx, hu_lim, hL_lim⟩⟩

private lemma stepIII_signed_connected (hw : IsGraphWeight w) (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) (hφ : IsFiltrationMap φ) {lam : ℝ} (hlam : 0 < lam)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) (g : WeightedLp μ hμ 1)
    (hsgn_g : (∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) :
    ∃ u : WeightedLp μ hμ 1,
      u ∈ gpmeOmega w κ μ hμ φ Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ((∀ x, 0 ≤ g x) → ∀ x, 0 ≤ u x) ∧
      ((∀ x, g x ≤ 0) → ∀ x, u x ≤ 0) := by
  let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
  have hu_norm : ∀ n, ‖uSeq n‖ ≤ ‖g‖ := fun n ↦
    (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.2.1
  have hsgn_seq : (∀ n x, 0 ≤ uSeq n x) ∧ (∀ x, Monotone fun n ↦ uSeq n x) ∨
      (∀ n x, uSeq n x ≤ 0) ∧ (∀ x, Antitone fun n ↦ uSeq n x) := by
    rcases hsgn_g with hg | hg
    · refine Or.inl ⟨fun n x ↦ dirichletApprox_nonneg hw hκ hμ hφ hlam (hX.1 n) hg x, fun x ↦ ?_⟩
      exact monotone_nat_of_le_succ fun n ↦
        dirichletApprox_mono_subset_of_nonneg hw hκ hμ hφ hlam (hX.1 n) (hX.1 (n + 1))
          (hX.2.1 (Nat.le_succ n)) hg x
    · refine Or.inr ⟨fun n x ↦ dirichletApprox_nonpos hw hκ hμ hφ hlam (hX.1 n) hg x, fun x ↦ ?_⟩
      exact antitone_nat_of_succ_le fun n ↦
        dirichletApprox_antitone_subset_of_nonpos hw hκ hμ hφ hlam (hX.1 n) (hX.1 (n + 1))
          (hX.2.1 (Nat.le_succ n)) hg x
  obtain ⟨u, hu_bd, hu_pt, hu_lim, hu_abs⟩ := stepII_signed_limit_aux hμ hu_norm hsgn_seq
  let vSeq : ℕ → X → ℝ := fun n ↦ nemytskii φ (uSeq n)
  let v : X → ℝ := nemytskii φ u
  have hv_pt : ∀ y, Filter.Tendsto (fun n ↦ vSeq n y) Filter.atTop (nhds (v y)) := fun y ↦
    (hφ.continuous.continuousAt.tendsto).comp (hu_pt y)
  have hvSeq_abs : ∀ n y, |vSeq n y| ≤ |v y| := fun n y ↦ by
    rcases hsgn_seq with ⟨hnn, _⟩ | ⟨hnp, _⟩
    · have hun := hnn n y
      have hu_nn : 0 ≤ u y := ge_of_tendsto (hu_pt y) (Filter.Eventually.of_forall fun m ↦ hnn m y)
      have hu_n_le : uSeq n y ≤ u y := by
        have h1 := hu_abs n y
        rwa [abs_of_nonneg hun, abs_of_nonneg hu_nn] at h1
      have hv_nn : 0 ≤ vSeq n y := hφ.apply_nonneg_iff.mpr hun
      have hvu_nn : 0 ≤ v y := hφ.apply_nonneg_iff.mpr hu_nn
      rw [abs_of_nonneg hv_nn, abs_of_nonneg hvu_nn]
      exact hφ.monotone hu_n_le
    · have hun := hnp n y
      have hu_np : u y ≤ 0 := le_of_tendsto (hu_pt y) (Filter.Eventually.of_forall fun m ↦ hnp m y)
      have hu_le_n : u y ≤ uSeq n y := by
        have h1 := hu_abs n y
        rwa [abs_of_nonpos hun, abs_of_nonpos hu_np, neg_le_neg_iff] at h1
      have hv_np : vSeq n y ≤ 0 := hφ.apply_nonpos_iff.mpr hun
      have hvu_np : v y ≤ 0 := hφ.apply_nonpos_iff.mpr hu_np
      rw [abs_of_nonpos hv_np, abs_of_nonpos hvu_np]
      dsimp only [v, vSeq]
      rw [nemytskii_apply, nemytskii_apply]
      linarith [hφ.monotone hu_le_n]
  have hv_dom : InFormalDomain w v := fun x ↦ by
    have hx_ex : x ∈ ⋃ n, Xseq n := by rw [hX.2.2]; trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hx_ex
    let M : ℝ := (|u x| + |g x|) * μ x / lam + (weightedDegree w x + κ x) * |v x| + 1
    have hfin_bd : ∀ S : Finset X, ∑ y ∈ S, w x y * |v y| ≤ M := fun S ↦ by
      have hlim_S : Filter.Tendsto (fun n ↦ ∑ y ∈ S, w x y * |vSeq n y|) Filter.atTop
          (nhds (∑ y ∈ S, w x y * |v y|)) :=
        tendsto_finsetSum S fun y _ ↦ tendsto_const_nhds.mul (hv_pt y).abs
      refine le_of_tendsto hlim_S (Filter.eventually_atTop.mpr ⟨N, fun n hxn ↦ ?_⟩)
      have hxmem : x ∈ Xseq n := hX.2.1 hxn hN
      have hsol := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.1 x hxmem
      have hvan : ∀ y ∉ Xseq n, vSeq n y = 0 := fun y hy ↦ by
        dsimp only [vSeq]
        rw [nemytskii_apply, (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).1 y hy, hφ.map_zero]
      have hv_n_dom : InFormalDomain w (vSeq n) := fun z ↦ by
        classical
        refine summable_of_ne_finset_zero (s := (hX.1 n).toFinset) fun y hy ↦ ?_
        have hy_not : y ∉ Xseq n := by simpa using hy
        rw [hvan y hy_not, abs_zero, mul_zero]
      have hdir := dirichletSchrodinger_restrictToSet_eq (κ := κ) (μ := μ) hw
        (inRestrictedDomain_of_inFormalDomain hv_n_dom hvan) ⟨x, hxmem⟩
      rw [WeightedLp.add_apply, WeightedLp.smul_apply, approxGpmeOp_apply,
        approxGpmeRaw_of_mem w κ μ φ _ hxmem,
        show nemytskii φ (restrictToSet (Xseq n) ⇑(uSeq n)) =
          restrictToSet (Xseq n) (vSeq n) from rfl, hdir] at hsol
      rw [weightedSchrodinger_def, formalSchrodinger_def,
        formalLaplacian_eq_deg_mul_sub hw hv_n_dom x] at hsol
      have hsum_eq_abs : |∑' y : X, w x y * vSeq n y| = ∑' y : X, w x y * |vSeq n y| := by
        rcases hsgn_seq with ⟨hnn, _⟩ | ⟨hnp, _⟩
        · have hterm : ∀ y, 0 ≤ w x y * vSeq n y := fun y ↦
            mul_nonneg (hw.nonneg x y) (hφ.apply_nonneg_iff.mpr (hnn n y))
          rw [abs_of_nonneg (tsum_nonneg hterm)]
          exact tsum_congr fun y ↦ by
            have hy_nn : 0 ≤ vSeq n y := hφ.apply_nonneg_iff.mpr (hnn n y)
            rw [abs_of_nonneg hy_nn]
        · have hterm : ∀ y, w x y * vSeq n y ≤ 0 := fun y ↦
            mul_nonpos_of_nonneg_of_nonpos (hw.nonneg x y) (hφ.apply_nonpos_iff.mpr (hnp n y))
          rw [abs_of_nonpos (tsum_nonpos hterm), ← tsum_neg]
          exact tsum_congr fun y ↦ by
            have hy_np : vSeq n y ≤ 0 := hφ.apply_nonpos_iff.mpr (hnp n y)
            rw [abs_of_nonpos hy_np, mul_neg]
      have hS_le : ∑ y ∈ S, w x y * |vSeq n y| ≤ ∑' y : X, w x y * |vSeq n y| :=
        (hv_n_dom x).sum_le_tsum S fun y _ ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _)
      have htsum_eq : ∑' y : X, w x y * vSeq n y =
          (weightedDegree w x + κ x) * vSeq n x - (g x - uSeq n x) * μ x / lam := by
        have hμ0 : μ x ≠ 0 := (hμ x).ne'
        have hlam0 : lam ≠ 0 := hlam.ne'
        field_simp [hμ0, hlam0] at hsol ⊢
        linarith
      have htsum_bd : |∑' y : X, w x y * vSeq n y| ≤
          (|uSeq n x| + |g x|) * μ x / lam + (weightedDegree w x + κ x) * |vSeq n x| := by
        rw [htsum_eq]
        have h_sub_le : |g x - uSeq n x| * μ x / lam ≤
            (|g x| + |uSeq n x|) * μ x / lam :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_sub _ _) (hμ x).le) hlam.le
        calc |(weightedDegree w x + κ x) * vSeq n x - (g x - uSeq n x) * μ x / lam|
            ≤ |(weightedDegree w x + κ x) * vSeq n x| + |(g x - uSeq n x) * μ x / lam| :=
              abs_sub _ _
          _ = (weightedDegree w x + κ x) * |vSeq n x| + |g x - uSeq n x| * μ x / lam := by
              rw [abs_mul, abs_div, abs_mul, abs_of_pos (hμ x), abs_of_pos hlam,
                abs_of_nonneg (add_nonneg (weightedDegree_nonneg hw x) (hκ x))]
          _ ≤ (weightedDegree w x + κ x) * |vSeq n x| + (|g x| + |uSeq n x|) * μ x / lam := by
              linarith
          _ = (|uSeq n x| + |g x|) * μ x / lam + (weightedDegree w x + κ x) * |vSeq n x| := by
              ring
      have hle_M : (|uSeq n x| + |g x|) * μ x / lam + (weightedDegree w x + κ x) * |vSeq n x| ≤
          M := by
        have h1 : |uSeq n x| ≤ |u x| := hu_abs n x
        have h2 : |vSeq n x| ≤ |v x| := hvSeq_abs n x
        have h3 : (weightedDegree w x + κ x) * |vSeq n x| ≤
            (weightedDegree w x + κ x) * |v x| :=
          mul_le_mul_of_nonneg_left h2 (add_nonneg (weightedDegree_nonneg hw x) (hκ x))
        have h4 : (|uSeq n x| + |g x|) * μ x / lam ≤ (|u x| + |g x|) * μ x / lam :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (hμ x).le) hlam.le
        dsimp [M]
        linarith
      exact (hS_le.trans_eq hsum_eq_abs.symm).trans (htsum_bd.trans hle_M)
    exact summable_of_sum_le (fun y ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _)) hfin_bd
  have hv_tsum : ∀ x : X, Filter.Tendsto (fun n ↦ ∑' y : X, w x y * vSeq n y) Filter.atTop
      (nhds (∑' y : X, w x y * v y)) := fun x ↦
    tendsto_tsum_of_dominated_convergence (hv_dom x) (fun y ↦ tendsto_const_nhds.mul (hv_pt y))
      (Filter.Eventually.of_forall fun n y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x y)]
        exact mul_le_mul_of_nonneg_left (hvSeq_abs n y) (hw.nonneg x y))
  obtain ⟨hu_om, hu_sol⟩ := stepIII_iv_finish_of_tendsto_tsum hw hκ hμ hφ hlam hX g le_rfl
    hu_lim hv_dom hv_tsum
  rw [gpmeOmegaFilter_atTop] at hu_om
  refine ⟨u, hu_om, hu_sol, hu_bd, fun hg x ↦ ?_, fun hg x ↦ ?_⟩
  · exact ge_of_tendsto (hu_pt x)
      (Filter.Eventually.of_forall fun n ↦ dirichletApprox_nonneg hw hκ hμ hφ hlam (hX.1 n) hg x)
  · exact le_of_tendsto (hu_pt x)
      (Filter.Eventually.of_forall fun n ↦ dirichletApprox_nonpos hw hκ hμ hφ hlam (hX.1 n) hg x)

end ConnectedSteps

/-! ### Step III: Signed Range Condition on $\ell^{1,\pm}(X, \mu)$ -/

section SignedRange

variable {X : Type*}

/-- **Step III of Theorem 1 (nonnegative cone)** (`lines 1536–1580`): for any graph admitting a
finite exhaustion `Xseq`, $\lambda > 0$, and $g \in \ell^{1,+}(X, \mu)$, there exists a unique
$u \in \ell^{1,+}(X, \mu) \cap \Omega$ satisfying $(\mathrm{id} + \lambda \mathcal{L}) u = g$
and $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmega_solve_nonneg {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam)
    (g : WeightedLp μ hμ 1) (hg : ∀ x, 0 ≤ g x) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmega w κ μ hμ φ Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ∀ x, 0 ≤ u x := by
  obtain ⟨u, hu_om, hu_sol, hu_bd, hu_nn, _⟩ :=
    stepIII_signed_connected hw hκ hμ hφ hlam hX g (Or.inl hg)
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_nn hg⟩, ?_⟩
  rintro u' ⟨hu'_om, hu'_sol, _⟩
  have hacc := isAccretive_gpmePartialOp_omega hw hκ hμ hφ.strictMono Xseq hX.1
  exact hacc.resolvent_unique hlam.le
    ((mem_gpmePartialOp_iff).mpr ⟨hu'_om, rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩)
    hu'_sol hu_sol

/-- **Step III of Theorem 1 (nonpositive cone)** (`lines 1536–1580`): for any graph admitting a
finite exhaustion `Xseq`, $\lambda > 0$, and $g \in \ell^{1,-}(X, \mu)$, there exists a unique
$u \in \ell^{1,-}(X, \mu) \cap \Omega$ satisfying $(\mathrm{id} + \lambda \mathcal{L}) u = g$
and $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmega_solve_nonpos {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam)
    (g : WeightedLp μ hμ 1) (hg : ∀ x, g x ≤ 0) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmega w κ μ hμ φ Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ∀ x, u x ≤ 0 := by
  obtain ⟨u, hu_om, hu_sol, hu_bd, _, hu_np⟩ :=
    stepIII_signed_connected hw hκ hμ hφ hlam hX g (Or.inr hg)
  refine ⟨u, ⟨hu_om, hu_sol, hu_bd, hu_np hg⟩, ?_⟩
  rintro u' ⟨hu'_om, hu'_sol, _⟩
  have hacc := isAccretive_gpmePartialOp_omega hw hκ hμ hφ.strictMono Xseq hX.1
  exact hacc.resolvent_unique hlam.le
    ((mem_gpmePartialOp_iff).mpr ⟨hu'_om, rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩)
    hu'_sol hu_sol

/-- **Step III (ultrafilter domain)**: for any nontrivial filter `l ≤ Filter.atTop` and signed
datum $g \in \ell^{1,\pm}(X, \mu)$, $(\mathrm{id} + \lambda \mathcal{L}|_{\Omega_l}) u = g$
has a unique solution $u \in \Omega_l$ preserving sign and satisfying $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmegaFilter_solve_signed {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ Filter.atTop) {Xseq : ℕ → Set X}
    (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1)
    (hsgn : (∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ ∧
      ((∀ x, 0 ≤ g x) → ∀ x, 0 ≤ u x) ∧
      ((∀ x, g x ≤ 0) → ∀ x, u x ≤ 0) := by
  obtain ⟨u, hu_om, hu_sol, hu_bd, hu_nn, hu_np⟩ :=
    stepIII_signed_connected hw hκ hμ hφ hlam hX g hsgn
  have hu_flt : u ∈ gpmeOmegaFilter w κ μ hμ φ l Xseq hX.1 :=
    gpmeOmega_subset_gpmeOmegaFilter hl Xseq hX.1 hu_om
  refine ⟨u, ⟨hu_flt, hu_sol, hu_bd, hu_nn, hu_np⟩, ?_⟩
  rintro u' ⟨hu'_flt, hu'_sol, _⟩
  have hacc := isAccretive_gpmePartialOp_omegaFilter (l := l) hw hκ hμ hφ.strictMono Xseq hX.1
  exact hacc.resolvent_unique hlam.le
    ((mem_gpmePartialOp_iff).mpr ⟨hu'_flt, rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hu_flt, rfl⟩)
    hu'_sol hu_sol

end SignedRange

/-! ### Step II-2 & Step IV: Sign-Changing Surjectivity under `(H1)`, `(H2)`, `(H3)` -/

section SignChangingRange

variable {X : Type*}

private lemma stepII_general_limit_aux {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {lam : ℝ} (hlam : 0 < lam) {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq)
    (g : WeightedLp μ hμ 1) :
    let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
    ∃ u uMinus uPlus : WeightedLp μ hμ 1,
      ‖u‖ ≤ ‖g‖ ∧
      ‖uMinus‖ ≤ ‖g‖ ∧
      ‖uPlus‖ ≤ ‖g‖ ∧
      (∀ x, Filter.Tendsto (fun n ↦ uSeq n x) (gpmeUltrafilter : Filter ℕ) (nhds (u x))) ∧
      Filter.Tendsto uSeq (gpmeUltrafilter : Filter ℕ) (nhds u) ∧
      (∀ n x, uMinus x ≤ uSeq n x ∧ uSeq n x ≤ uPlus x) ∧
      (∀ x, uMinus x ≤ u x ∧ u x ≤ uPlus x) := by
  intro uSeq
  let gPlus : WeightedLp μ hμ 1 := g.posPart
  let gNeg : WeightedLp μ hμ 1 := -g.negPart
  let uPlusSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) gPlus
  let uNegSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) gNeg
  have hgPlus_nn : ∀ x, 0 ≤ gPlus x := fun x ↦ by
    dsimp only [gPlus]; rw [WeightedLp.posPart_apply]; exact le_max_right _ _
  have hgNeg_np : ∀ x, gNeg x ≤ 0 := fun x ↦ by
    dsimp only [gNeg]; rw [WeightedLp.neg_apply, WeightedLp.negPart_apply]
    linarith [le_max_right (-g x) 0]
  have hgPlus_norm : ∀ n, ‖uPlusSeq n‖ ≤ ‖g‖ := fun n ↦
    ((dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) gPlus).2.2.1).trans
      (WeightedLp.norm_posPart_le one_ne_zero g)
  have hgNeg_norm : ∀ n, ‖uNegSeq n‖ ≤ ‖g‖ := fun n ↦ by
    have h1 := (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) gNeg).2.2.1
    have h2 : ‖gNeg‖ ≤ ‖g‖ := by
      dsimp only [gNeg]; rw [norm_neg]; exact WeightedLp.norm_negPart_le one_ne_zero g
    exact h1.trans h2
  have hsgn_plus : (∀ n x, 0 ≤ uPlusSeq n x) ∧ (∀ x, Monotone fun n ↦ uPlusSeq n x) := by
    refine ⟨fun n x ↦ dirichletApprox_nonneg hw hκ hμ hφ hlam (hX.1 n) hgPlus_nn x, fun x ↦ ?_⟩
    exact monotone_nat_of_le_succ fun n ↦
      dirichletApprox_mono_subset_of_nonneg hw hκ hμ hφ hlam (hX.1 n) (hX.1 (n + 1))
        (hX.2.1 (Nat.le_succ n)) hgPlus_nn x
  have hsgn_neg : (∀ n x, uNegSeq n x ≤ 0) ∧ (∀ x, Antitone fun n ↦ uNegSeq n x) := by
    refine ⟨fun n x ↦ dirichletApprox_nonpos hw hκ hμ hφ hlam (hX.1 n) hgNeg_np x, fun x ↦ ?_⟩
    exact antitone_nat_of_succ_le fun n ↦
      dirichletApprox_antitone_subset_of_nonpos hw hκ hμ hφ hlam (hX.1 n) (hX.1 (n + 1))
        (hX.2.1 (Nat.le_succ n)) hgNeg_np x
  obtain ⟨uPlus, huPlus_norm, huPlus_pt, _, huPlus_abs⟩ :=
    stepII_signed_limit_aux hμ hgPlus_norm (Or.inl hsgn_plus)
  obtain ⟨uMinus, huMinus_norm, huMinus_pt, _, huMinus_abs⟩ :=
    stepII_signed_limit_aux hμ hgNeg_norm (Or.inr hsgn_neg)
  have hu_between : ∀ n x, uMinus x ≤ uSeq n x ∧ uSeq n x ≤ uPlus x := fun n x ↦ by
    have hle1 : uNegSeq n x ≤ uSeq n x :=
      dirichletApprox_mono_right hw hκ hμ hφ hlam (hX.1 n) (fun y _ ↦ by
        dsimp only [gNeg]; rw [WeightedLp.neg_apply, WeightedLp.negPart_apply]
        linarith [le_max_left (-g y) 0]) x
    have hle2 : uSeq n x ≤ uPlusSeq n x :=
      dirichletApprox_mono_right hw hκ hμ hφ hlam (hX.1 n) (fun y _ ↦ by
        dsimp only [gPlus]; rw [WeightedLp.posPart_apply]; exact le_max_left _ _) x
    have huPlus_nn : 0 ≤ uPlus x :=
      ge_of_tendsto (huPlus_pt x) (Filter.Eventually.of_forall fun m ↦ hsgn_plus.1 m x)
    have huMinus_np : uMinus x ≤ 0 :=
      le_of_tendsto (huMinus_pt x) (Filter.Eventually.of_forall fun m ↦ hsgn_neg.1 m x)
    have hplus_le : uPlusSeq n x ≤ uPlus x := by
      have h1 := huPlus_abs n x
      rwa [abs_of_nonneg (hsgn_plus.1 n x), abs_of_nonneg huPlus_nn] at h1
    have hminus_le : uMinus x ≤ uNegSeq n x := by
      have h1 := huMinus_abs n x
      rwa [abs_of_nonpos (hsgn_neg.1 n x), abs_of_nonpos huMinus_np, neg_le_neg_iff] at h1
    exact ⟨hminus_le.trans hle1, hle2.trans hplus_le⟩
  have hpoint : ∀ x : X, ∃ y ∈ Set.Icc (uMinus x) (uPlus x),
      Filter.Tendsto (fun n ↦ uSeq n x) (gpmeUltrafilter : Filter ℕ) (nhds y) := fun x ↦ by
    have hmem : Set.Icc (uMinus x) (uPlus x) ∈
        (gpmeUltrafilter.map (fun n ↦ uSeq n x) : Filter ℝ) := by
      rw [Ultrafilter.coe_map, Filter.mem_map]
      exact Filter.Eventually.of_forall fun n ↦ hu_between n x
    exact isCompact_Icc.ultrafilter_le_nhds' (gpmeUltrafilter.map (fun n ↦ uSeq n x)) hmem
  choose uRaw huRaw_mem huRaw_lim using hpoint
  have hfin_bd : ∀ S : Finset X, ∑ x ∈ S, |uRaw x| * μ x ≤ ‖g‖ := fun S ↦ by
    have hlim : Filter.Tendsto (fun n ↦ ∑ x ∈ S, |uSeq n x| * μ x)
        (gpmeUltrafilter : Filter ℕ) (nhds (∑ x ∈ S, |uRaw x| * μ x)) :=
      tendsto_finsetSum S fun x _ ↦ ((huRaw_lim x).abs).mul_const (μ x)
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hs := (uSeq n).summable_abs_mul.sum_le_tsum S fun x _ ↦
      mul_nonneg (abs_nonneg _) (hμ x).le
    rw [← (uSeq n).norm_one_eq_tsum] at hs
    exact hs.trans (dirichletApprox_spec hw hκ hμ hφ hlam (hX.1 n) g).2.2.1
  have hmem : MemWeightedLp μ 1 uRaw := (memWeightedLp_one_iff hμ uRaw).mpr
    (summable_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd)
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uRaw hmem
  have hu_norm : ‖u‖ ≤ ‖g‖ := by
    rw [u.norm_one_eq_tsum]
    have heq : (∑' x : X, |u x| * μ x) = ∑' x : X, |uRaw x| * μ x :=
      tsum_congr fun x ↦ by rw [WeightedLp.coe_ofMem]
    rw [heq]
    exact Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) hfin_bd
  have hu_lim : Filter.Tendsto uSeq (gpmeUltrafilter : Filter ℕ) (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpt : ∀ x, Filter.Tendsto (fun n ↦ |(uSeq n - u) x| * μ x)
        (gpmeUltrafilter : Filter ℕ) (nhds 0) := fun x ↦ by
      have h1 : Filter.Tendsto (fun n ↦ |uSeq n x - uRaw x| * μ x)
          (gpmeUltrafilter : Filter ℕ) (nhds 0) := by
        simpa using ((huRaw_lim x).sub_const (uRaw x)).abs.mul_const (μ x)
      exact h1.congr fun n ↦ by rw [WeightedLp.sub_apply, WeightedLp.coe_ofMem]
    have hdom_sum : Summable (fun x ↦ (|uMinus x| + |uPlus x| + |u x|) * μ x) := by
      have h1 := (uMinus.summable_abs_mul.add uPlus.summable_abs_mul).add u.summable_abs_mul
      exact h1.congr fun x ↦ by ring
    have hbd : ∀ n x, ‖|(uSeq n - u) x| * μ x‖ ≤ (|uMinus x| + |uPlus x| + |u x|) * μ x :=
      fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hμ x)]
      refine mul_le_mul_of_nonneg_right ?_ (hμ x).le
      have hbtw := hu_between n x
      have habs_n : |uSeq n x| ≤ |uMinus x| + |uPlus x| := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (uMinus x), le_abs_self (uPlus x),
          abs_nonneg (uMinus x), abs_nonneg (uPlus x)]
      rw [WeightedLp.sub_apply]
      exact (abs_sub _ _).trans (by linarith)
    have hts := tendsto_tsum_of_dominated_convergence hdom_sum hpt (Filter.Eventually.of_forall hbd)
    rw [tsum_zero] at hts
    exact hts.congr fun n ↦ (uSeq n - u).norm_one_eq_tsum.symm
  refine ⟨u, uMinus, uPlus, hu_norm, huMinus_norm, huPlus_norm, fun x ↦ ?_, hu_lim,
    hu_between, fun x ↦ ?_⟩
  · dsimp only [u]; rw [WeightedLp.coe_ofMem]; exact huRaw_lim x
  · dsimp only [u]; rw [WeightedLp.coe_ofMem]; exact huRaw_mem x

private lemma stepIII_iv_finish_existsUnique {X : Type*} {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam)
    (g u : WeightedLp μ hμ 1) (hu_norm : ‖u‖ ≤ ‖g‖)
    (hu_lim : Filter.Tendsto (fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g)
      (gpmeUltrafilter : Filter ℕ) (nhds u))
    (hv_dom : InFormalDomain w (nemytskii φ u))
    (hv_tsum : ∀ x : X, Filter.Tendsto
      (fun n ↦ ∑' y : X, w x y * nemytskii φ (dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g) y)
      (gpmeUltrafilter : Filter ℕ) (nhds (∑' y : X, w x y * nemytskii φ u y))) :
    ∃! u' : WeightedLp μ hμ 1,
      u' ∈ gpmeOmegaFilter w κ μ hμ φ (gpmeUltrafilter : Filter ℕ) Xseq hX.1 ∧
      u' + lam • gpmeOp w κ μ hμ φ u' = g ∧
      ‖u'‖ ≤ ‖g‖ := by
  obtain ⟨hu_flt, hu_sol⟩ := stepIII_iv_finish_of_tendsto_tsum hw hκ hμ hφ hlam hX g
    gpmeUltrafilter_le_atTop hu_lim hv_dom hv_tsum
  refine ⟨u, ⟨hu_flt, hu_sol, hu_norm⟩, ?_⟩
  rintro u' ⟨hu'_flt, hu'_sol, _⟩
  have hacc := isAccretive_gpmePartialOp_omegaFilter (l := (gpmeUltrafilter : Filter ℕ))
    hw hκ hμ hφ.strictMono Xseq hX.1
  exact hacc.resolvent_unique hlam.le
    ((mem_gpmePartialOp_iff).mpr ⟨hu'_flt, rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hu_flt, rfl⟩)
    hu'_sol hu_sol

/-- **Step IV-H1 of Theorem 1** (`lines 1589–1617`): if `(supportGraph w hw)` is locally
finite and `Xseq` is any finite exhaustion of $X$, then for every $\lambda > 0$ and
$g \in \ell^1(X, \mu)$ there exists a unique $u \in \Omega_{\mathcal{U}}$ solving
$(\mathrm{id} + \lambda \mathcal{L}) u = g$ with $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmegaFilter_solve_of_locallyFinite {w : X → X → ℝ} (hw : IsGraphWeight w)
    (hloc : (supportGraph w hw).LocallyFinite) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) {Xseq : ℕ → Set X}
    (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam) (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmegaFilter w κ μ hμ φ (gpmeUltrafilter : Filter ℕ) Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  classical
  let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
  obtain ⟨u, _, _, hu_norm, _, _, hu_pt, hu_lim, _, _⟩ :=
    stepII_general_limit_aux hw hκ hμ hφ hlam hX g
  let vSeq : ℕ → X → ℝ := fun n ↦ nemytskii φ (uSeq n)
  let v : X → ℝ := nemytskii φ u
  have hv_pt : ∀ y, Filter.Tendsto (fun n ↦ vSeq n y) (gpmeUltrafilter : Filter ℕ) (nhds (v y)) :=
    fun y ↦ (hφ.continuous.continuousAt.tendsto).comp (hu_pt y)
  have hfin_supp : ∀ x : X, ({y : X | w x y ≠ 0} : Set X).Finite := fun x ↦ by
    have heq : {y : X | w x y ≠ 0} = (supportGraph w hw).neighborSet x := by
      ext y
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, supportGraph_adj]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hw.nonneg x y) (Ne.symm hne), ne_of_gt⟩
    rw [heq]
    have : Fintype ((supportGraph w hw).neighborSet x) := hloc x
    exact Set.toFinite _
  have hv_dom : InFormalDomain w v := inFormalDomain_of_locallyFinite hfin_supp v
  have hv_tsum : ∀ x : X, Filter.Tendsto (fun n ↦ ∑' y : X, w x y * vSeq n y)
      (gpmeUltrafilter : Filter ℕ) (nhds (∑' y : X, w x y * v y)) := fun x ↦ by
    let F : Finset X := (hfin_supp x).toFinset
    have hsum_eq : ∀ f : X → ℝ, (∑' y : X, w x y * f y) = ∑ y ∈ F, w x y * f y := fun f ↦
      tsum_eq_sum fun y hy ↦ by
        have hzero : w x y = 0 := by
          by_contra hne
          exact hy ((hfin_supp x).mem_toFinset.mpr hne)
        rw [hzero, zero_mul]
    simp_rw [hsum_eq]
    exact tendsto_finsetSum F fun y _ ↦ tendsto_const_nhds.mul (hv_pt y)
  exact stepIII_iv_finish_existsUnique hw hκ hμ hφ hX hlam g u hu_norm hu_lim hv_dom hv_tsum

/-- **Step IV-H2 of Theorem 1** (`lines 1650–1655`): if $\inf_{x \in X} \mu(x) \ge c > 0$
(so $\ell^1(X, \mu) \hookrightarrow \ell^\infty(X, \mu)$) and `Xseq` is any finite exhaustion,
then for every $\lambda > 0$ and $g \in \ell^1(X, \mu)$ there exists a unique
$u \in \Omega_{\mathcal{U}}$ solving $(\mathrm{id} + \lambda \mathcal{L}) u = g$ with
$\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmegaFilter_solve_of_measureLowerBound {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hμ_lb : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam)
    (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmegaFilter w κ μ hμ φ (gpmeUltrafilter : Filter ℕ) Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
  obtain ⟨u, uMinus, uPlus, hu_norm, _, _, hu_pt, hu_lim, hu_btw, hu_btw_u⟩ :=
    stepII_general_limit_aux hw hκ hμ hφ hlam hX g
  obtain ⟨c, hc, hμ_ge⟩ := hμ_lb
  let Mu : ℝ := max (‖uMinus‖ / c) (‖uPlus‖ / c)
  have huMinus_bd : ∀ y, -Mu ≤ uMinus y := fun y ↦ by
    have h1 := WeightedLp.abs_apply_le_div_of_lowerBound hc hμ_ge uMinus y
    have h2 : ‖uMinus‖ / c ≤ Mu := le_max_left _ _
    linarith [neg_abs_le (uMinus y)]
  have huPlus_bd : ∀ y, uPlus y ≤ Mu := fun y ↦ by
    have h1 := WeightedLp.abs_apply_le_div_of_lowerBound hc hμ_ge uPlus y
    have h2 : ‖uPlus‖ / c ≤ Mu := le_max_right _ _
    linarith [le_abs_self (uPlus y)]
  let Mv : ℝ := max (|φ (-Mu)|) (|φ Mu|)
  let vSeq : ℕ → X → ℝ := fun n ↦ nemytskii φ (uSeq n)
  let v : X → ℝ := nemytskii φ u
  have hv_pt : ∀ y, Filter.Tendsto (fun n ↦ vSeq n y) (gpmeUltrafilter : Filter ℕ) (nhds (v y)) :=
    fun y ↦ (hφ.continuous.continuousAt.tendsto).comp (hu_pt y)
  have hv_bd_of_btw : ∀ t : ℝ, ∀ y : X, uMinus y ≤ t → t ≤ uPlus y → |φ t| ≤ Mv :=
    fun t y h1 h2 ↦ by
    have hlo : φ (-Mu) ≤ φ t := hφ.monotone ((huMinus_bd y).trans h1)
    have hhi : φ t ≤ φ Mu := hφ.monotone (h2.trans (huPlus_bd y))
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (φ (-Mu)), le_max_left (|φ (-Mu)|) (|φ Mu|)],
      by linarith [le_abs_self (φ Mu), le_max_right (|φ (-Mu)|) (|φ Mu|)]⟩
  have hv_dom : InFormalDomain w v := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _))
      (fun y ↦ by
        have h1 := hv_bd_of_btw (u y) y (hu_btw_u y).1 (hu_btw_u y).2
        calc w x y * |v y| ≤ w x y * Mv := mul_le_mul_of_nonneg_left h1 (hw.nonneg x y)
          _ = Mv * w x y := mul_comm _ _)
      ((hw.summable x).mul_left Mv)
  have hv_tsum : ∀ x : X, Filter.Tendsto (fun n ↦ ∑' y : X, w x y * vSeq n y)
      (gpmeUltrafilter : Filter ℕ) (nhds (∑' y : X, w x y * v y)) := fun x ↦
    tendsto_tsum_of_dominated_convergence ((hw.summable x).mul_left Mv)
      (fun y ↦ tendsto_const_nhds.mul (hv_pt y))
      (Filter.Eventually.of_forall fun n y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x y)]
        have h1 := hv_bd_of_btw (uSeq n y) y (hu_btw n y).1 (hu_btw n y).2
        calc w x y * |vSeq n y| ≤ w x y * Mv := mul_le_mul_of_nonneg_left h1 (hw.nonneg x y)
          _ = Mv * w x y := mul_comm _ _)
  exact stepIII_iv_finish_existsUnique hw hκ hμ hφ hX hlam g u hu_norm hu_lim hv_dom hv_tsum

/-- **Step IV-H3 of Theorem 1** (`lines 1658–1663`): if
$\sup_{x \in X} \frac{\sum_y w(x, y)}{\mu(x)} < \infty$, $\Phi(\ell^1(X, \mu)) \subseteq
\ell^1(X, \mu)$, and `Xseq` is any finite exhaustion, then for every $\lambda > 0$ and
$g \in \ell^1(X, \mu)$ there exists a unique $u \in \Omega_{\mathcal{U}}$ solving
$(\mathrm{id} + \lambda \mathcal{L}) u = g$ with $\|u\|_1 \le \|g\|_1$. -/
theorem existsUnique_gpmeOmegaFilter_solve_of_bddDeg_nemytskii {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hbdd : BddAbove (Set.range fun x ↦ weightedDegree w x / μ x))
    {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    {Xseq : ℕ → Set X} (hX : IsFiniteExhaustion Xseq) {lam : ℝ} (hlam : 0 < lam)
    (g : WeightedLp μ hμ 1) :
    ∃! u : WeightedLp μ hμ 1,
      u ∈ gpmeOmegaFilter w κ μ hμ φ (gpmeUltrafilter : Filter ℕ) Xseq hX.1 ∧
      u + lam • gpmeOp w κ μ hμ φ u = g ∧
      ‖u‖ ≤ ‖g‖ := by
  let uSeq : ℕ → WeightedLp μ hμ 1 := fun n ↦ dirichletApprox hw hκ hμ hφ hlam (hX.1 n) g
  obtain ⟨u, uMinus, uPlus, hu_norm, _, _, hu_pt, hu_lim, hu_btw, hu_btw_u⟩ :=
    stepII_general_limit_aux hw hκ hμ hφ hlam hX g
  obtain ⟨c₀, hc₀⟩ := hbdd
  let c : ℝ := max c₀ 0
  have hc_nn : 0 ≤ c := le_max_right _ _
  have hw_le : ∀ x y : X, w x y ≤ c * μ y := fun x y ↦ by
    have hwy : w x y = w y x := hw.symm x y
    have hle_deg : w y x ≤ weightedDegree w y := by
      rw [weightedDegree_def]
      exact (hw.summable y).le_tsum x fun z _ ↦ hw.nonneg y z
    have hdiv_le : weightedDegree w y / μ y ≤ c :=
      (hc₀ ⟨y, rfl⟩).trans (le_max_left c₀ 0)
    have hdeg_le : weightedDegree w y ≤ c * μ y := (div_le_iff₀ (hμ y)).mp hdiv_le
    exact hwy.le.trans (hle_deg.trans hdeg_le)
  let vMinus : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ (nemytskii φ uMinus) (hPhi uMinus)
  let vPlus : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ (nemytskii φ uPlus) (hPhi uPlus)
  let vSeq : ℕ → X → ℝ := fun n ↦ nemytskii φ (uSeq n)
  let v : X → ℝ := nemytskii φ u
  have hv_pt : ∀ y, Filter.Tendsto (fun n ↦ vSeq n y) (gpmeUltrafilter : Filter ℕ) (nhds (v y)) :=
    fun y ↦ (hφ.continuous.continuousAt.tendsto).comp (hu_pt y)
  have hdom_sum : Summable (fun y ↦ c * ((|vMinus y| + |vPlus y|) * μ y)) := by
    have h1 := (vMinus.summable_abs_mul.add vPlus.summable_abs_mul).mul_left c
    exact h1.congr fun y ↦ by ring
  have hv_bd_of_btw : ∀ t : ℝ, ∀ y : X, uMinus y ≤ t → t ≤ uPlus y →
      |φ t| ≤ |vMinus y| + |vPlus y| := fun t y h1 h2 ↦ by
    have hlo : vMinus y ≤ φ t := by
      dsimp only [vMinus]; rw [WeightedLp.coe_ofMem, nemytskii_apply]; exact hφ.monotone h1
    have hhi : φ t ≤ vPlus y := by
      dsimp only [vPlus]; rw [WeightedLp.coe_ofMem, nemytskii_apply]; exact hφ.monotone h2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (vMinus y), abs_nonneg (vPlus y)],
      by linarith [le_abs_self (vPlus y), abs_nonneg (vMinus y)]⟩
  have hv_dom : InFormalDomain w v := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (abs_nonneg _))
      (fun y ↦ by
        have h1 := hv_bd_of_btw (u y) y (hu_btw_u y).1 (hu_btw_u y).2
        have h2 : w x y * |v y| ≤ (c * μ y) * (|vMinus y| + |vPlus y|) :=
          mul_le_mul (hw_le x y) h1 (abs_nonneg _) (mul_nonneg hc_nn (hμ y).le)
        exact h2.trans_eq (by ring))
      hdom_sum
  have hv_tsum : ∀ x : X, Filter.Tendsto (fun n ↦ ∑' y : X, w x y * vSeq n y)
      (gpmeUltrafilter : Filter ℕ) (nhds (∑' y : X, w x y * v y)) := fun x ↦
    tendsto_tsum_of_dominated_convergence hdom_sum (fun y ↦ tendsto_const_nhds.mul (hv_pt y))
      (Filter.Eventually.of_forall fun n y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg x y)]
        have h1 := hv_bd_of_btw (uSeq n y) y (hu_btw n y).1 (hu_btw n y).2
        have h2 : w x y * |vSeq n y| ≤ (c * μ y) * (|vMinus y| + |vPlus y|) :=
          mul_le_mul (hw_le x y) h1 (abs_nonneg _) (mul_nonneg hc_nn (hμ y).le)
        exact h2.trans_eq (by ring))
  exact stepIII_iv_finish_existsUnique hw hκ hμ hφ hX hlam g u hu_norm hu_lim hv_dom hv_tsum

end SignChangingRange

end Papers.arxiv_2112_01733.GPME
