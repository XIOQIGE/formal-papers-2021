module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.OnePointAxes
import PaperLib.Dynamics.Amenable.SturmianSubshift
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Discontinuity of Directional Mean Dimension on the Circle

Proves the main discontinuity theorem (Theorem 1.1 / Theorem 3.3) of Donoso–Jin–Maass–Qiao
(`arXiv:2108.06308v2`), establishing that for every $\rho \in [0, +\infty]$ there exists a
continuous $\mathbb{Z}^2$-action on a compact metric space $X$ whose directional mean dimension
$\vec{v} \mapsto \mathrm{mdim}(X, T, \langle \vec{v} \rangle^\perp)$ equals $\rho$ at
$\vec{v} \in \{(-1, 0), (1, 0)\}$ and $0$ at every
$\vec{v} \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$, and hence is discontinuous on $\mathbb{S}$
whenever $\rho > 0$. Also formalizes the literal formula `(3.3)` on
`OnePoint (Z × ℤ)` and proves that without transposing its $\mathbb{Z}^2$-coordinates it swaps the
values at $(1, 0)$ and $(0, 1)$.

## Main declarations

- `Papers.arxiv_2108_06308.thm_discontinuity`: constructive realization of arbitrary prescribed
  directional mean dimension $\rho \in [0, +\infty]$ along $\langle (\pm 1, 0) \rangle^\perp$ and
  $0$ along all $\vec{v} \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$.
- `Papers.arxiv_2108_06308.not_continuous_directionalMeanDim_of_spike`: general discontinuity
  criterion on $\mathbb{S}$ for spike profiles.
- `Papers.arxiv_2108_06308.not_continuous_directionalMeanDim_sphere`: existence of a continuous
  $\mathbb{Z}^2$-action on a compact metric space realizing $\rho > 0$ at $\pm(1, 0)$, $0$
  elsewhere on $\mathbb{S}$, and discontinuous directional mean dimension on $\mathbb{S}$.
- `Papers.arxiv_2108_06308.discontinuity_witness_one`,
  `Papers.arxiv_2108_06308.discontinuity_witness_top`: concrete intended-domain witnesses at
  $\rho = 1$ and $\rho = \top$.
- `Papers.arxiv_2108_06308.onePointLiteralAction`,
  `Papers.arxiv_2108_06308.onePointLiteralAction_swaps_axes_counterexample`: literal formula
  `(3.3)` $(m, n)(x, i) = (\sigma^m x, n + i)$ on `OnePoint ((Multiplicative ℤ → I) × ℤ)` and
  verification that it gives $0$ at $(1, 0)$ and $1$ at $(0, 1)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Sections 1 & 3,
lines 128–135 and 225–293):
- Theorem 1.1 / Theorem 3.3 (lines 129–135, 227–293): `thm_discontinuity`,
  `not_continuous_directionalMeanDim_sphere`.

## Formalization notes

In the proof of Theorem 3.3, Equation `(3.3)` (line 236)
defines $(m, n)(x, i) = (\sigma^m x, n + i)$, for which $\langle (1, 0) \rangle^\perp =
\{0\} \times \mathbb{R}$ shifts $i$ (giving directional mean dimension $0$) and
$\langle (0, 1) \rangle^\perp = \mathbb{R} \times \{0\}$ shifts $x$ (giving directional mean
dimension $1$); see `onePointLiteralAction_swaps_axes_counterexample` and
`README.md#formalization-notes`. Transposing the $\mathbb{Z}^2$ coordinates to
$(m, n)(z, i) = (\sigma^n z, m + i)$ (`onePointProdAction`) establishes Theorem 1.1 / Theorem 3.3
verbatim.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise unitInterval

namespace Papers.arxiv_2108_06308

section MainTheorems

private lemma thm_discontinuity_of_mulAction (Z : Type) [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [SecondCountableTopology Z] [Nonempty Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : AddAction (Fin 2 → ℤ) X) (_ : ContinuousConstVAdd (Fin 2 → ℤ) X),
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ =
            MulAction.meanDim (Multiplicative ℤ) Z) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
            ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
              Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = 0) := by
  have := secondCountable_onePoint_prod_int Z
  let mX : MetricSpace (OnePoint (Z × ℤ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Z × ℤ))
  have hccX := continuousConstVAdd_onePointProdAction Z
  exact ⟨OnePoint (Z × ℤ), mX, inferInstance, onePointProdAction Z, hccX,
    fun _ hv ↦ directionalMeanDim_onePoint_eq_mulAction_meanDim mX rfl hccX hv,
    fun _ hv ↦ directionalMeanDim_onePoint_eq_zero_of_ne mX rfl hccX hv⟩

/-- **Discontinuity theorem for directional mean dimension**: for every $\rho \in [0, +\infty]$,
there exists a continuous $\mathbb{Z}^2$-action on a compact metric space $X$ whose directional mean
dimension along $\langle \vec{v} \rangle^\perp$ equals $\rho$ at $\vec{v} \in \{(-1, 0), (1, 0)\}$
and vanishes at all $\vec{v} \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$. -/
theorem thm_discontinuity (ρ : ℝ≥0∞) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : AddAction (Fin 2 → ℤ) X) (_ : ContinuousConstVAdd (Fin 2 → ℤ) X),
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = ρ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
            ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
              Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = 0) := by
  have hcount : Countable (Multiplicative ℤ) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  by_cases htop : ρ = ⊤
  · subst htop
    let Z : Type := Multiplicative ℤ → ℕ → I
    let _ : MulAction (Multiplicative ℤ) Z := Dynamics.shiftMulAction (Multiplicative ℤ) (ℕ → I)
    have hcc := Dynamics.continuousConstSMul_shiftMulAction (Multiplicative ℤ) (ℕ → I)
    obtain ⟨X, hM, hC, hA, hCV, hspike, hoff⟩ := thm_discontinuity_of_mulAction Z
    exact ⟨X, hM, hC, hA, hCV,
      fun v hv ↦ by rw [hspike v hv, MulAction.meanDim_shift_int_hilbertCube], hoff⟩
  · let d : ℕ := Nat.ceil ρ.toReal + 1
    let α : ℝ := ρ.toReal / (d : ℝ)
    let Z : Type := Dynamics.sturmianCubeSubshift d α
    have hd_pos : (0 : ℝ) < d := by dsimp [d]; positivity
    have h0 : 0 ≤ α := div_nonneg ENNReal.toReal_nonneg hd_pos.le
    have h1 : α ≤ 1 :=
      (div_le_one hd_pos).mpr ((Nat.le_ceil ρ.toReal).trans (by dsimp [d]; norm_num))
    have hZ_comp : CompactSpace Z :=
      isCompact_iff_compactSpace.mp (Dynamics.isClosed_sturmianCubeSubshift d α).isCompact
    have hZ_ne : Nonempty Z := ⟨⟨0, Dynamics.beattySeq α,
      subset_closure ⟨1, by
        let _ : MulAction (Multiplicative ℤ) (Multiplicative ℤ → Bool) :=
          Dynamics.shiftMulAction (Multiplicative ℤ) Bool
        exact one_smul (Multiplicative ℤ) (Dynamics.beattySeq α)⟩, fun _ _ ↦ rfl⟩⟩
    let _ : MulAction (Multiplicative ℤ) Z := MulAction.sturmianCubeAction d α
    have hcc := MulAction.continuousConstSMul_sturmianCubeAction d α
    obtain ⟨X, hM, hC, hA, hCV, hspike, hoff⟩ := thm_discontinuity_of_mulAction Z
    refine ⟨X, hM, hC, hA, hCV, fun v hv ↦ ?_, hoff⟩
    rw [hspike v hv, MulAction.meanDim_sturmianCubeSubshift d h0 h1]
    dsimp [α]; rw [mul_div_cancel₀ _ hd_pos.ne', ENNReal.ofReal_toReal htop]

/-- Any continuous $\mathbb{Z}^2$-action whose directional mean dimension along
$\langle \vec{v} \rangle^\perp$ takes a strictly positive value $\rho > 0$ at $(1, 0)$ while
vanishing on $\mathbb{S} \setminus \{(-1, 0), (1, 0)\}$ is discontinuous on $\mathbb{S}$. -/
theorem not_continuous_directionalMeanDim_of_spike
    (X : Type*) [MetricSpace X] [AddAction (Fin 2 → ℤ) X]
    [ContinuousConstVAdd (Fin 2 → ℤ) X] {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hspike : directionalMeanDim 2 X
      (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]})ᗮ = ρ)
    (hoff : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
          ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2))) →
        directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = 0) :
    ¬ Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      directionalMeanDim 2 X (Submodule.span ℝ {v.1})ᗮ) := by
  intro hcont
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ WithLp.toLp 2 ![(1 : ℝ), 1 / ((n : ℝ) + 1)]
  have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [u] at this
  let seq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun n ↦ ⟨‖u n‖⁻¹ • u n, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne n))]⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  let v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨e₀, by rw [Metric.mem_sphere, dist_zero_right]; exact he₀_norm⟩
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 e₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (u n) e₀ = 1 / ((n : ℝ) + 1) := by
      have hsq : dist (u n) e₀ ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [u, e₀]
      have h1 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith [dist_nonneg (x := u n) (y := e₀)]
    rw [hdist]
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn :
      (N : ℝ) + 1 ≤ (n : ℝ) + 1)).trans_lt (by simpa using hN)
  have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 v₀) := by
    rw [tendsto_subtype_rng]
    have hinv_tend : Filter.Tendsto (fun n : ℕ ↦ ‖u n‖⁻¹) Filter.atTop (𝓝 1) := by
      rw [← inv_one, ← he₀_norm]; exact hu_tend.norm.inv₀ (by rw [he₀_norm]; exact one_ne_zero)
    simpa [seq, v₀] using hinv_tend.smul hu_tend
  have hf_seq : ∀ n : ℕ, directionalMeanDim 2 X (Submodule.span ℝ {(seq n).1})ᗮ = 0 := fun n ↦ by
    refine hoff (seq n).1 ⟨(seq n).2, fun hmem ↦ ?_⟩
    have hpos : 0 < (seq n).1 1 := by
      rw [show (seq n).1 1 = ‖u n‖⁻¹ * (1 / ((n : ℝ) + 1)) by simp [seq, u]]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hu_ne n))) (by positivity)
    rcases hmem with h1 | h1 <;>
      · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h1; simp at h0; linarith
  have hconst_lim : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) Filter.atTop (𝓝 ρ) := by
    have hlim := (hcont.tendsto v₀).comp hseq_tend
    change Filter.Tendsto (fun n : ℕ ↦ directionalMeanDim 2 X (Submodule.span ℝ {(seq n).1})ᗮ)
      Filter.atTop (𝓝 (directionalMeanDim 2 X (Submodule.span ℝ {e₀})ᗮ)) at hlim
    simpa [hf_seq, e₀, hspike] using hlim
  exact hρ.ne (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- **Discontinuity on the circle for $\rho > 0$**: for every $0 < \rho \le +\infty$, there
exists a continuous $\mathbb{Z}^2$-action on a compact metric space $X$ realizing $\rho$ at
$\pm (1, 0)$ and $0$ elsewhere on $\mathbb{S}$, whose directional mean dimension function is not
continuous on $\mathbb{S}$. -/
theorem not_continuous_directionalMeanDim_sphere {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : AddAction (Fin 2 → ℤ) X) (_ : ContinuousConstVAdd (Fin 2 → ℤ) X),
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = ρ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
            ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
              Set (EuclideanSpace ℝ (Fin 2))) →
          directionalMeanDim 2 X (Submodule.span ℝ {v})ᗮ = 0) ∧
      ¬ Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        directionalMeanDim 2 X (Submodule.span ℝ {v.1})ᗮ) := by
  obtain ⟨X, hM, hC, hA, hCV, hspike, hoff⟩ := thm_discontinuity ρ
  exact ⟨X, hM, hC, hA, hCV, hspike, hoff,
    not_continuous_directionalMeanDim_of_spike X hρ (hspike _ (Or.inr rfl)) hoff⟩

private lemma e1_mem_sphere_diff : WithLp.toLp 2 ![(0 : ℝ), 1] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1])]
  · rcases h with h | h <;>
      · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp at h0

/-- Concrete non-vacuity witness at $\rho = 1$: there exists a continuous $\mathbb{Z}^2$-action
on a compact metric space $X$ with directional mean dimension $1$ along $\langle (1, 0)
\rangle^\perp$ and $\langle (-1, 0) \rangle^\perp$, $0$ along $\langle (0, 1) \rangle^\perp$, and
discontinuous directional mean dimension on $\mathbb{S}$. -/
theorem discontinuity_witness_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : AddAction (Fin 2 → ℤ) X) (_ : ContinuousConstVAdd (Fin 2 → ℤ) X),
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]})ᗮ = 1 ∧
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(-1 : ℝ), 0]})ᗮ = 1 ∧
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]})ᗮ = 0 ∧
      ¬ Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        directionalMeanDim 2 X (Submodule.span ℝ {v.1})ᗮ) :=
  let ⟨X, hM, hC, hA, hCV, hspike, hoff, hnc⟩ :=
    not_continuous_directionalMeanDim_sphere (ρ := 1) one_pos
  ⟨X, hM, hC, hA, hCV, hspike _ (Or.inr rfl), hspike _ (Or.inl rfl), hoff _ e1_mem_sphere_diff, hnc⟩

/-- Concrete non-vacuity witness at $\rho = \top$: there exists a continuous $\mathbb{Z}^2$-action
on a compact metric space $X$ with directional mean dimension $\top$ along $\langle (1, 0)
\rangle^\perp$ and $\langle (-1, 0) \rangle^\perp$, $0$ along $\langle (0, 1) \rangle^\perp$, and
discontinuous directional mean dimension on $\mathbb{S}$. -/
theorem discontinuity_witness_top :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : AddAction (Fin 2 → ℤ) X) (_ : ContinuousConstVAdd (Fin 2 → ℤ) X),
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]})ᗮ = ⊤ ∧
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(-1 : ℝ), 0]})ᗮ = ⊤ ∧
      directionalMeanDim 2 X (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]})ᗮ = 0 ∧
      ¬ Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        directionalMeanDim 2 X (Submodule.span ℝ {v.1})ᗮ) :=
  let ⟨X, hM, hC, hA, hCV, hspike, hoff, hnc⟩ :=
    not_continuous_directionalMeanDim_sphere (ρ := ⊤) (by simp)
  ⟨X, hM, hC, hA, hCV, hspike _ (Or.inr rfl), hspike _ (Or.inl rfl), hoff _ e1_mem_sphere_diff, hnc⟩

end MainTheorems

section SourceErrataCounterexample

/-- Additive automorphism of `Fin 2 → ℤ` swapping the two coordinates `(m, n) ↦ (n, m)`. -/
def swapFinTwoIntHom : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun p j := p (Equiv.swap (0 : Fin 2) 1 j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate evaluation of `swapFinTwoIntHom`. -/
@[simp]
theorem swapFinTwoIntHom_apply (p : Fin 2 → ℤ) (j : Fin 2) :
    swapFinTwoIntHom p j = p (Equiv.swap (0 : Fin 2) 1 j) := rfl

/-- The literal $\mathbb{Z}^2$-action of Equation `(3.3)` on
`OnePoint (Z × ℤ)` sending $(m, n) +_v (z, i) = (\sigma^m z, n + i)$ and fixing $\infty$. -/
@[instance_reducible]
def onePointLiteralAction (Z : Type*) [MulAction (Multiplicative ℤ) Z] :
    AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) :=
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  AddAction.compHom (OnePoint (Z × ℤ)) swapFinTwoIntHom

/-- Action of `onePointLiteralAction Z` on finite points `OnePoint.some (z, i)` matches Equation
`(3.3)` verbatim: `(m, n) +ᵥ (z, i) = (σ^m z, n + i)`. -/
@[simp]
theorem onePointLiteralAction_some {Z : Type*} [MulAction (Multiplicative ℤ) Z]
    (p : Fin 2 → ℤ) (z : Z) (i : ℤ) :
    @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointLiteralAction Z).toVAdd p
        (OnePoint.some (z, i)) = OnePoint.some (Multiplicative.ofAdd (p 0) • z, p 1 + i) := rfl

/-- `onePointLiteralAction Z` fixes $\infty$. -/
@[simp]
theorem onePointLiteralAction_infty {Z : Type*} [MulAction (Multiplicative ℤ) Z] (p : Fin 2 → ℤ) :
    @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointLiteralAction Z).toVAdd p OnePoint.infty =
      OnePoint.infty := rfl

/-- Continuity of `onePointLiteralAction Z` on `OnePoint (Z × ℤ)`. -/
theorem continuousConstVAdd_onePointLiteralAction (Z : Type*) [TopologicalSpace Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @ContinuousConstVAdd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) _ (onePointLiteralAction Z).toVAdd :=
  @ContinuousConstVAdd.mk (Fin 2 → ℤ) (OnePoint (Z × ℤ)) _ (onePointLiteralAction Z).toVAdd
    fun p ↦ @continuous_const_vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) _
      (onePointProdAction Z).toVAdd (continuousConstVAdd_onePointProdAction Z)
      (swapFinTwoIntHom p)

private lemma swapFinTwoIntHom_comp_coordHyperplaneIncl_zero (n : Fin 1 → ℤ) :
    swapFinTwoIntHom (coordHyperplaneIncl (0 : Fin 2) n) = coordHyperplaneIncl (1 : Fin 2) n := by
  ext j
  fin_cases j
  · change coordHyperplaneIncl (0 : Fin 2) n 1 = coordHyperplaneIncl (1 : Fin 2) n 0
    have h0 : coordHyperplaneIncl (0 : Fin 2) n 1 = n 0 := by
      simpa using coordHyperplaneIncl_apply_succAbove (0 : Fin 2) n 0
    have h1 : coordHyperplaneIncl (1 : Fin 2) n 0 = n 0 := by
      simpa using coordHyperplaneIncl_apply_succAbove (1 : Fin 2) n 0
    rw [h0, h1]
  · change coordHyperplaneIncl (0 : Fin 2) n 0 = coordHyperplaneIncl (1 : Fin 2) n 1
    rw [coordHyperplaneIncl_apply_self, coordHyperplaneIncl_apply_self]

private lemma swapFinTwoIntHom_comp_coordHyperplaneIncl_one (n : Fin 1 → ℤ) :
    swapFinTwoIntHom (coordHyperplaneIncl (1 : Fin 2) n) = coordHyperplaneIncl (0 : Fin 2) n := by
  ext j
  fin_cases j
  · change coordHyperplaneIncl (1 : Fin 2) n 1 = coordHyperplaneIncl (0 : Fin 2) n 0
    rw [coordHyperplaneIncl_apply_self, coordHyperplaneIncl_apply_self]
  · change coordHyperplaneIncl (1 : Fin 2) n 0 = coordHyperplaneIncl (0 : Fin 2) n 1
    have h0 : coordHyperplaneIncl (0 : Fin 2) n 1 = n 0 := by
      simpa using coordHyperplaneIncl_apply_succAbove (0 : Fin 2) n 0
    have h1 : coordHyperplaneIncl (1 : Fin 2) n 0 = n 0 := by
      simpa using coordHyperplaneIncl_apply_succAbove (1 : Fin 2) n 0
    rw [h0, h1]

private lemma meanDim_restrict_zero_literal_eq (Z : Type*) [TopologicalSpace Z]
    [MulAction (Multiplicative ℤ) Z] :
    @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointLiteralAction Z) 0) =
      @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 1) :=
  @meanDim_congr_equivariant 1 (OnePoint (Z × ℤ)) (OnePoint (Z × ℤ)) _ _
    (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointLiteralAction Z) 0)
    (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 1)
    (Homeomorph.refl _) fun n x ↦ by
      change @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd
          (swapFinTwoIntHom (coordHyperplaneIncl (0 : Fin 2) n)) x =
        @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd
          (coordHyperplaneIncl (1 : Fin 2) n) x
      rw [swapFinTwoIntHom_comp_coordHyperplaneIncl_zero]

private lemma meanDim_restrict_one_literal_eq (Z : Type*) [TopologicalSpace Z]
    [MulAction (Multiplicative ℤ) Z] :
    @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointLiteralAction Z) 1) =
      @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0) :=
  @meanDim_congr_equivariant 1 (OnePoint (Z × ℤ)) (OnePoint (Z × ℤ)) _ _
    (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointLiteralAction Z) 1)
    (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0)
    (Homeomorph.refl _) fun n x ↦ by
      change @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd
          (swapFinTwoIntHom (coordHyperplaneIncl (1 : Fin 2) n)) x =
        @VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd
          (coordHyperplaneIncl (0 : Fin 2) n) x
      rw [swapFinTwoIntHom_comp_coordHyperplaneIncl_one]

/-- **Counterexample to the literal coordinate convention of Equation `(3.3)`**: on the compact
metric space `X = OnePoint (((Multiplicative ℤ → Fin 1 → I) × ℤ))` with the full shift on
`Z = Multiplicative ℤ → Fin 1 → I` ($[0, 1]^\mathbb{Z}$), the literal action
$(m, n) +_v (x, i) = (\sigma^m x, n + i)$ of `main.tex:236` has directional mean dimension $0$
along $\langle (1, 0) \rangle^\perp$ (rather than $1$) and $1$ along
$\langle (0, 1) \rangle^\perp$ with $(0, 1) \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$ (rather
than $0$). -/
theorem onePointLiteralAction_swaps_axes_counterexample :
    let Z := Multiplicative ℤ → Fin 1 → I
    let _ : MulAction (Multiplicative ℤ) Z := Dynamics.shiftMulAction (Multiplicative ℤ) (Fin 1 → I)
    ∃ (mX : MetricSpace (OnePoint (Z × ℤ)))
      (_ : mX.toUniformSpace.toTopologicalSpace = OnePoint.instTopologicalSpace)
      (hcv : @ContinuousConstVAdd (Fin 2 → ℤ) (OnePoint (Z × ℤ))
        mX.toUniformSpace.toTopologicalSpace (onePointLiteralAction Z).toVAdd),
      @CompactSpace (OnePoint (Z × ℤ)) mX.toUniformSpace.toTopologicalSpace ∧
      @directionalMeanDim 2 (OnePoint (Z × ℤ)) mX (onePointLiteralAction Z) hcv
        (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]})ᗮ = 0 ∧
      WithLp.toLp 2 ![(0 : ℝ), 1] ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
          ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
            Set (EuclideanSpace ℝ (Fin 2))) ∧
      @directionalMeanDim 2 (OnePoint (Z × ℤ)) mX (onePointLiteralAction Z) hcv
        (Submodule.span ℝ {WithLp.toLp 2 ![(0 : ℝ), 1]})ᗮ = 1 := by
  intro Z _
  have hcount : Countable (Multiplicative ℤ) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  have hccZ := Dynamics.continuousConstSMul_shiftMulAction (Multiplicative ℤ) (Fin 1 → I)
  have := secondCountable_onePoint_prod_int Z
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let mX : MetricSpace (OnePoint (Z × ℤ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Z × ℤ))
  have hmX : mX.toUniformSpace.toTopologicalSpace = OnePoint.instTopologicalSpace := rfl
  have hC : @CompactSpace (OnePoint (Z × ℤ)) mX.toUniformSpace.toTopologicalSpace := inferInstance
  have hcvL := continuousConstVAdd_onePointLiteralAction Z
  have hcvP := continuousConstVAdd_onePointProdAction Z
  have he0 : WithLp.toLp 2 ![(1 : ℝ), 0] = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have he1 : WithLp.toLp 2 ![(0 : ℝ), 1] = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  refine ⟨mX, hmX, hcvL, hC, ?_, e1_mem_sphere_diff, ?_⟩
  · rw [he0,
      @directionalMeanDim_orth_single_eq_meanDim 2 (OnePoint (Z × ℤ)) mX hC
        (onePointLiteralAction Z) hcvL 0,
      meanDim_restrict_zero_literal_eq,
      ← @directionalMeanDim_orth_single_eq_meanDim 2 (OnePoint (Z × ℤ)) mX hC
        (onePointProdAction Z) hcvP 1,
      ← he1]
    exact directionalMeanDim_onePoint_eq_zero_of_ne mX hmX hcvP e1_mem_sphere_diff
  · rw [he1,
      @directionalMeanDim_orth_single_eq_meanDim 2 (OnePoint (Z × ℤ)) mX hC
        (onePointLiteralAction Z) hcvL 1,
      meanDim_restrict_one_literal_eq,
      meanDim_restrict_zero_onePoint,
      meanDim_one_eq_mulAction_meanDim,
      MulAction.meanDim_shift_int_cube 1]
    simp

end SourceErrataCounterexample

end Papers.arxiv_2108_06308
