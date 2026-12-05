module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Stegehuis, Lotte Weedage, "Degree
   distributions in AB random geometric graphs", arXiv:2104.03711,
   https://arxiv.org/abs/2104.03711, DOI: https://doi.org/10.1016/j.physa.2021.126460. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2104_03711.VoronoiOrder

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# One-Dimensional Poisson Voronoi Areas and Compound Poisson–Erlang Degrees

One-dimensional Poisson Voronoi area laws, compound Poisson–Erlang degree distributions, and moment
and concentration identities for $k$-nearest $AB$ random geometric graphs (canonical bi-infinite
exponential-spacing realizations and direct spatial Palm theorems on `PointConfig ℝ` are proved in
`Papers.arxiv_2104_03711.PoissonOneDimPalm`).

## Main declarations

- `ae_strictMono_of_hasLaw_expMeasure_sub`,
  `voronoiAreaOrder_ae_eq_half_increments`,
  `identDistrib_voronoiAreaOrder_half_add_exp`,
  `identDistrib_voronoiAreaOrder_one_two`,
  `hasLaw_voronoiAreaOrder_one_dim_poisson`,
  `identDistrib_voronoiAreaOrder_orders`,
  `iIndepFun_voronoiAreaOrder_Icc`,
  `hasLaw_voronoiAreaLe_one_dim_poisson`: almost-sure strict monotonicity of
  bi-infinite sequences with exponential spacings, Erlang$(2, 2\lambda_B)$ law and
  order-invariance of $X_k(i)$, mutual independence of $X_1(i), \dots, X_k(i)$, and
  Erlang$(2k, 2\lambda_B)$ law of $X_{\le k}(i)$.
- `abDegree_ae_eq_abPointCount_Ioo`,
  `hasLaw_abDegree_one_dim_poisson`,
  `prob_abDegree_one_dim_poisson_eq`,
  `hasLaw_abDegree_one_dim_poisson_randomIndex`,
  `prob_abDegree_one_dim_poisson_randomIndex_eq`: negative-binomial
  (compound Poisson–Erlang) degree distribution of `abDegree` for fixed and
  randomly chosen $B$-sites.
- `integral_abDegree_one_dim_poisson`,
  `integral_sq_abDegree_one_dim_poisson`,
  `variance_abDegree_one_dim_poisson`,
  `coeffOfVariation_abDegree_one_dim_poisson`,
  `coeffOfVariation_abDegree_one_dim_poisson_strictAnti`: mean, second raw
  moment, variance, closed-form coefficient of variation, and strict decrease in $k$.

## Source correspondence

- `main.tex` (`arXiv:2104.03711v1`,
  1-dimensional case, `main.tex:347–428`):
  - `\label{thm:1dpois}`, `\label{eq:thm1dpoisson}` (`main.tex:394–409, 413`):
    `ae_strictMono_of_hasLaw_expMeasure_sub`,
    `voronoiAreaOrder_ae_eq_half_increments`,
    `identDistrib_voronoiAreaOrder_half_add_exp`,
    `identDistrib_voronoiAreaOrder_one_two`,
    `hasLaw_voronoiAreaOrder_one_dim_poisson`,
    `identDistrib_voronoiAreaOrder_orders`,
    `iIndepFun_voronoiAreaOrder_Icc`,
    `hasLaw_voronoiAreaLe_one_dim_poisson`.
  - `\label{th:1dpoisson}`, `\label{eq:1dpoisson}`
    (`main.tex:385–391, 412–419`):
    `hasLaw_abDegree_one_dim_poisson`,
    `prob_abDegree_one_dim_poisson_eq`,
    `hasLaw_abDegree_one_dim_poisson_randomIndex`,
    `prob_abDegree_one_dim_poisson_randomIndex_eq`.
  - `\label{eq:cv2}` (`main.tex:421–428`):
    `integral_abDegree_one_dim_poisson`,
    `integral_sq_abDegree_one_dim_poisson`,
    `variance_abDegree_one_dim_poisson`,
    `coeffOfVariation_abDegree_one_dim_poisson`,
    `coeffOfVariation_abDegree_one_dim_poisson_strictAnti`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2104_03711

/-! ### 1. Bi-Infinite 1D Exponential-Spacing Sequences and Higher-Order Voronoi Area Laws -/

section BiInfiniteSpacings

variable {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B}

private lemma expMeasure_eq_gammaMeasure_one (r : ℝ) : expMeasure r = gammaMeasure 1 r := rfl

private lemma hasLaw_half_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {lam_B : ℝ} (hX : HasLaw X (expMeasure lam_B) P) :
    HasLaw (fun ω ↦ (1 / 2 : ℝ) * X ω) (gammaMeasure 1 (2 * lam_B)) P := by
  have hm : HasLaw (fun x : ℝ ↦ (1 / 2 : ℝ) * x)
      ((gammaMeasure 1 lam_B).map ((1 / 2 : ℝ) * ·)) (gammaMeasure 1 lam_B) :=
    hasLaw_map (by fun_prop)
  rw [TauCeti.Probability.gammaMeasure_map_const_mul (by positivity : (0 : ℝ) < 1 / 2),
    show lam_B / (1 / 2 : ℝ) = 2 * lam_B by ring] at hm
  exact hm.fun_comp hX

private lemma hasLaw_half_add_half_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D₁ D₂ : Ω → ℝ} {lam_B : ℝ} (hlam : 0 < lam_B) (hind : IndepFun D₁ D₂ P)
    (h₁ : HasLaw D₁ (expMeasure lam_B) P) (h₂ : HasLaw D₂ (expMeasure lam_B) P) :
    HasLaw (fun ω ↦ (1 / 2 : ℝ) * D₁ ω + (1 / 2 : ℝ) * D₂ ω)
      (gammaMeasure 2 (2 * lam_B)) P := by
  have hsum := (hind.comp (measurable_const_mul _) (measurable_const_mul _)).hasLaw_fun_add
    (hasLaw_half_mul_expMeasure h₁) (hasLaw_half_mul_expMeasure h₂)
  rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure zero_lt_one zero_lt_one (by positivity),
    show (1 : ℝ) + 1 = 2 by norm_num] at hsum
  exact hsum

/-- A bi-infinite real sequence whose consecutive increments have exponential law is almost surely
strictly monotone. -/
theorem ae_strictMono_of_hasLaw_expMeasure_sub {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B) :
    ∀ᵐ ω ∂P_B, StrictMono (fun m ↦ B m ω) := by
  have hpos_m : ∀ m : ℤ, ∀ᵐ ω ∂P_B, B (m - 1) ω < B m ω := fun m ↦ by
    have hpos : ∀ᵐ x ∂expMeasure lam_B, 0 < x := by
      rw [expMeasure_eq_gammaMeasure_one]; exact TauCeti.Probability.ae_pos_gammaMeasure 1 lam_B
    filter_upwards [((hlaw m).ae_iff (measurableSet_setOfPred.1 measurableSet_Ioi)).2 hpos]
      with ω hω; linarith
  filter_upwards [ae_all_iff.2 hpos_m] with ω hω
  exact strictMono_int_of_lt_succ fun m ↦ by simpa using hω (m + 1)

/-- Almost-sure representation of the $k$-th order 1D Voronoi cell length $X_k(i)$ as half the sum
of the two boundary exponential spacings $D_{i - k + 1}$ and $D_{i + k}$. -/
theorem voronoiAreaOrder_ae_eq_half_increments {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (fun ω ↦ voronoiAreaOrder volume (Set.range fun m ↦ B m ω) k (B i ω)) =ᵐ[P_B]
      fun ω ↦ (1 / 2 : ℝ) * (B (i - (k : ℤ) + 1) ω - B (i - (k : ℤ)) ω) +
        (1 / 2 : ℝ) * (B (i + (k : ℤ)) ω - B (i + (k : ℤ) - 1) ω) := by
  filter_upwards [ae_strictMono_of_hasLaw_expMeasure_sub hlaw] with ω hmono
  rw [voronoiAreaOrder_volume_range hmono hk i]; ring

/-- The $k$-th order 1D Poisson Voronoi area $X_k(i)$ has law $\mathrm{Erlang}(2, 2\lambda_B)$,
represented as `gammaMeasure 2 (2 * lam_B)`. -/
theorem hasLaw_voronoiAreaOrder_one_dim_poisson {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlam : 0 < lam_B)
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ voronoiAreaOrder volume (Set.range fun m ↦ B m ω) k (B i ω))
      (gammaMeasure 2 (2 * lam_B)) P_B := by
  have hind_pair := hind.indepFun (show i - (k : ℤ) + 1 ≠ i + (k : ℤ) by omega)
  have hsub_eq : (fun ω ↦ B (i - (k : ℤ) + 1) ω - B (i - (k : ℤ) + 1 - 1) ω) =
      fun ω ↦ B (i - (k : ℤ) + 1) ω - B (i - (k : ℤ)) ω := by funext ω; congr 2; ring
  rw [hsub_eq] at hind_pair
  have hlaw_left : HasLaw (fun ω ↦ B (i - (k : ℤ) + 1) ω - B (i - (k : ℤ)) ω)
      (expMeasure lam_B) P_B := hsub_eq ▸ hlaw (i - (k : ℤ) + 1)
  exact (hasLaw_half_add_half_expMeasure hlam hind_pair hlaw_left (hlaw (i + (k : ℤ)))).congr
    (voronoiAreaOrder_ae_eq_half_increments hlaw i hk)

/-- The $k$-th order 1D Poisson Voronoi area $X_k(i)$ is equal in distribution to
$\frac{1}{2} D_1 + \frac{1}{2} D_2$ for any two independent $\mathrm{Exp}(\lambda_B)$ random
variables $D_1, D_2$. -/
theorem identDistrib_voronoiAreaOrder_half_add_exp {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {B : ℤ → Ω_B → ℝ} {D₁ D₂ : Ω' → ℝ} {lam_B : ℝ}
    (hlam : 0 < lam_B)
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (hind' : IndepFun D₁ D₂ P') (hD₁ : HasLaw D₁ (expMeasure lam_B) P')
    (hD₂ : HasLaw D₂ (expMeasure lam_B) P') (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    IdentDistrib
      (fun ω ↦ voronoiAreaOrder volume (Set.range fun m ↦ B m ω) k (B i ω))
      (fun ω' ↦ (1 / 2 : ℝ) * D₁ ω' + (1 / 2 : ℝ) * D₂ ω') P_B P' :=
  (hasLaw_voronoiAreaOrder_one_dim_poisson hlam hind hlaw i hk).identDistrib
    (hasLaw_half_add_half_expMeasure hlam hind' hD₁ hD₂)

/-- Same-space distributional identity $X_k(i) \overset{d}{=} \frac{1}{2} D_1 + \frac{1}{2} D_2$
with $D_1 = B_1 - B_0$ and $D_2 = B_2 - B_1$. -/
theorem identDistrib_voronoiAreaOrder_one_two {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlam : 0 < lam_B)
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    IdentDistrib
      (fun ω ↦ voronoiAreaOrder volume (Set.range fun m ↦ B m ω) k (B i ω))
      (fun ω ↦ (1 / 2 : ℝ) * (B 1 ω - B 0 ω) + (1 / 2 : ℝ) * (B 2 ω - B 1 ω)) P_B P_B := by
  have hind12 : IndepFun (fun ω ↦ B 1 ω - B (1 - 1) ω) (fun ω ↦ B 2 ω - B (2 - 1) ω) P_B :=
    hind.indepFun (by decide : (1 : ℤ) ≠ 2)
  simpa using identDistrib_voronoiAreaOrder_half_add_exp hlam hind hlaw hind12
    (hlaw 1) (hlaw 2) i hk

/-- Equality in distribution $X_n(i) \overset{d}{=} X_m(i)$ across all positive orders
$n, m \ge 1$ in the 1-dimensional Poisson point process. -/
theorem identDistrib_voronoiAreaOrder_orders {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlam : 0 < lam_B)
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IdentDistrib
      (fun ω ↦ voronoiAreaOrder volume (Set.range fun r ↦ B r ω) n (B i ω))
      (fun ω ↦ voronoiAreaOrder volume (Set.range fun r ↦ B r ω) m (B i ω))
      P_B P_B :=
  (hasLaw_voronoiAreaOrder_one_dim_poisson hlam hind hlaw i hn).identDistrib
    (hasLaw_voronoiAreaOrder_one_dim_poisson hlam hind hlaw i hm)

private def spacingPairIndex (i : ℤ) (j : ℕ) (b : Bool) : ℤ :=
  if b then i + (j : ℤ) else i - (j : ℤ) + 1

private lemma injective_spacingPairIndex_Icc (i : ℤ) (k : ℕ) :
    Function.Injective (fun p : ↥(Finset.Icc 1 k) × Bool ↦ spacingPairIndex i p.1.1 p.2) := by
  rintro ⟨⟨j₁, hj₁⟩, b₁⟩ ⟨⟨j₂, hj₂⟩, b₂⟩ heq
  rw [Finset.mem_Icc] at hj₁ hj₂
  have hj₁1 : (1 : ℤ) ≤ (j₁ : ℤ) := by exact_mod_cast hj₁.1
  have hj₂1 : (1 : ℤ) ≤ (j₂ : ℤ) := by exact_mod_cast hj₂.1
  cases b₁ <;> cases b₂ <;> dsimp only [spacingPairIndex] at heq <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
  · have hjeq : j₁ = j₂ := by omega
    exact Prod.ext (Subtype.ext hjeq) rfl
  · omega
  · omega
  · have hjeq : j₁ = j₂ := by omega
    exact Prod.ext (Subtype.ext hjeq) rfl

/-- Mutual independence of the higher-order 1D Poisson Voronoi areas $X_1(i), \dots, X_k(i)$ over
$j \in \{1, \dots, k\}$. -/
theorem iIndepFun_voronoiAreaOrder_Icc {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) (k : ℕ) :
    iIndepFun
      (fun (j : ↥(Finset.Icc 1 k)) ω ↦
        voronoiAreaOrder volume (Set.range fun m ↦ B m ω) j.1 (B i ω)) P_B := by
  let _ : IsProbabilityMeasure P_B := hind.isProbabilityMeasure
  let dSeq : ℤ → Ω_B → ℝ := fun m ω ↦ B m ω - B (m - 1) ω
  have hd_meas : ∀ m : ℤ, Measurable (dSeq m) := fun m ↦ (hB_meas m).sub (hB_meas (m - 1))
  let pairFam : ↥(Finset.Icc 1 k) × Bool → Ω_B → ℝ :=
    fun p ω ↦ dSeq (spacingPairIndex i p.1.1 p.2) ω
  have hind_pair : iIndepFun pairFam P_B :=
    hind.precomp (injective_spacingPairIndex_Icc i k)
  have hind_rows :
      iIndepFun (fun (j : ↥(Finset.Icc 1 k)) ω (b : Bool) ↦ pairFam (j, b) ω) P_B := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun (j : ↥(Finset.Icc 1 k)) ω (b : Bool) ↦ pairFam (j, b) ω)
      (fun j ↦ measurable_pi_iff.2 fun b ↦ hd_meas (spacingPairIndex i j.1 b))]
    have hcurry : (fun ω (j : ↥(Finset.Icc 1 k)) (b : Bool) ↦ pairFam (j, b) ω) =
        MeasurableEquiv.curry (↥(Finset.Icc 1 k)) Bool ℝ ∘
          fun ω (p : ↥(Finset.Icc 1 k) × Bool) ↦ pairFam p ω := rfl
    have hmap_pair := hind_pair.map_fun_eq_infinitePi_map fun q : ↥(Finset.Icc 1 k) × Bool ↦
      hd_meas (spacingPairIndex i q.1.1 q.2)
    rw [hcurry, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable
      (measurable_pi_iff.2 fun q : ↥(Finset.Icc 1 k) × Bool ↦
        hd_meas (spacingPairIndex i q.1.1 q.2)), hmap_pair,
      Measure.infinitePi_map_curry (μ := fun j b ↦ P_B.map (pairFam (j, b)))]
    refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
    have hj_ind : iIndepFun (fun b : Bool ↦ pairFam (j, b)) P_B :=
      hind_pair.precomp fun _ _ h ↦ (Prod.mk.inj h).2
    exact (hj_ind.map_fun_eq_infinitePi_map fun b ↦ hd_meas (spacingPairIndex i j.1 b)).symm
  let halfSum : ↥(Finset.Icc 1 k) → (Bool → ℝ) → ℝ :=
    fun _ v ↦ (1 / 2 : ℝ) * v false + (1 / 2 : ℝ) * v true
  refine (hind_rows.comp halfSum fun _ ↦ ((measurable_pi_apply false).const_mul _).add
    ((measurable_pi_apply true).const_mul _)).congr fun j ↦ ?_
  filter_upwards [voronoiAreaOrder_ae_eq_half_increments hlaw i
    (Finset.mem_Icc.1 j.2).1] with ω hω
  rw [hω]
  simp only [halfSum, Function.comp_apply, pairFam, dSeq, spacingPairIndex,
    Bool.false_eq_true, ↓reduceIte]
  rw [show i - (j.1 : ℤ) + 1 - 1 = i - (j.1 : ℤ) by ring]

/-- The cumulative ($\le k$-th order) 1D Poisson Voronoi area $X_{\le k}(i)$ has law
$\mathrm{Erlang}(2k, 2\lambda_B)$, represented as `gammaMeasure (2 * (k : ℝ)) (2 * lam_B)`. -/
theorem hasLaw_voronoiAreaLe_one_dim_poisson {B : ℤ → Ω_B → ℝ} {lam_B : ℝ}
    (hlam : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ voronoiAreaLe volume (Set.range fun m ↦ B m ω) k (B i ω))
      (gammaMeasure (2 * (k : ℝ)) (2 * lam_B)) P_B := by
  have hind_Icc := iIndepFun_voronoiAreaOrder_Icc hB_meas hind hlaw i k
  have hs_ne : (Finset.univ : Finset ↥(Finset.Icc 1 k)).Nonempty :=
    ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩, Finset.mem_univ _⟩
  have hsum := hind_Icc.hasLaw_sum_gammaMeasure (r := 2 * lam_B) (a := fun _ ↦ (2 : ℝ))
    (by positivity) hs_ne (fun _ _ ↦ two_pos) fun j _ ↦
      hasLaw_voronoiAreaOrder_one_dim_poisson hlam hind hlaw i (Finset.mem_Icc.1 j.2).1
  have hshape : (∑ _j ∈ (Finset.univ : Finset ↥(Finset.Icc 1 k)), (2 : ℝ)) = 2 * (k : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_comm]
  rw [hshape] at hsum
  refine hsum.congr ?_
  filter_upwards [ae_strictMono_of_hasLaw_expMeasure_sub hlaw] with ω hmono
  rw [voronoiAreaLe_eq_sum_voronoiAreaOrder volume (Set.countable_range _) k (B i ω)]
  · exact (Finset.sum_coe_sort (Finset.Icc 1 k) fun j ↦
      voronoiAreaOrder volume (Set.range fun m ↦ B m ω) j (B i ω)).symm
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo
        ((B (i - (j : ℤ)) ω + B i ω) / 2) ((B i ω + B (i + (j : ℤ)) ω) / 2)))
      (by simp [Real.volume_Ioo]) (measure_mono ?_)
    exact (voronoiCellLe_eq_biUnion_voronoiCellOrder
      (Set.range fun m ↦ B m ω) j (B i ω) ▸
        Set.subset_biUnion_of_mem (Finset.mem_Icc.2 ⟨hj1, le_rfl⟩)).trans
      (voronoiCellLe_range_subset_Ioo hmono hj1 i)

/-! ### 2. Compound Poisson–Erlang Degree Distribution -/

/-- If the measure of $(c - 1, c + 1)$ is finite and equals the sum of the measures of
$(c - 1, c)$ and $(c, c + 1)$, then the singleton $\{c\}$ has measure zero. -/
lemma measure_singleton_zero_of_split_Ioo {μ : Measure ℝ} {c : ℝ}
    (hsplit : μ (Set.Ioo (c - 1) (c + 1)) =
      μ (Set.Ioo (c - 1) c) + μ (Set.Ioo c (c + 1)))
    (hfin : μ (Set.Ioo (c - 1) (c + 1)) ≠ ⊤) :
    μ {c} = 0 := by
  have hunion : Set.Ioo (c - 1) (c + 1) = (Set.Ioo (c - 1) c ∪ Set.Ioo c (c + 1)) ∪ {c} := by
    ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_trichotomy x c).elim (fun h ↦ Or.inl (Or.inl ⟨h1, h⟩))
      (fun h ↦ h.elim (fun rfl ↦ Or.inr rfl) fun h ↦ Or.inl (Or.inr ⟨h, h2⟩)),
      fun h ↦ h.elim (fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩)
        (fun ⟨a, b⟩ ↦ ⟨by linarith, b⟩)) (fun rfl ↦ ⟨by linarith, by linarith⟩)⟩
  have hdisj₁ : Disjoint (Set.Ioo (c - 1) c) (Set.Ioo c (c + 1)) :=
    Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hdisj₂ : Disjoint (Set.Ioo (c - 1) c ∪ Set.Ioo c (c + 1)) {c} := by
    rw [Set.disjoint_singleton_right, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h.ne rfl
  have hmeas_eq : μ (Set.Ioo (c - 1) (c + 1)) =
      (μ (Set.Ioo (c - 1) c) + μ (Set.Ioo c (c + 1))) + μ {c} := by
    conv_lhs => rw [hunion]
    rw [measure_union hdisj₂ (measurableSet_singleton c), measure_union hdisj₁ measurableSet_Ioo]
  exact (ENNReal.add_right_inj (hsplit ▸ hfin)).1 (by rw [← hmeas_eq, hsplit, add_zero])

/-- Under a homogeneous Poisson random measure on $\mathbb{R}$, every point $c \in \mathbb{R}$
almost surely splits $(c - 1, c + 1)$ into $(c - 1, c)$ and $(c, c + 1)$ with finite mass. -/
lemma ae_split_Ioo_of_isPoissonRandomMeasure {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (c : ℝ) :
    ∀ᵐ ω_A ∂P_A,
      N_A ω_A (Set.Ioo (c - 1) (c + 1)) =
        N_A ω_A (Set.Ioo (c - 1) c) + N_A ω_A (Set.Ioo c (c + 1)) ∧
        N_A ω_A (Set.Ioo (c - 1) (c + 1)) ≠ ⊤ := by
  have hfin_Ioo : (ENNReal.ofReal lam_A • (volume : Measure ℝ)) (Set.Ioo (c - 1) (c + 1)) < ⊤ := by
    rw [smul_apply, smul_eq_mul, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hzero_pt : (ENNReal.ofReal lam_A • (volume : Measure ℝ)) {c} = 0 := by simp
  have hlaw_pt := hN.hasLaw (measurableSet_singleton c) (by simp [hzero_pt])
  rw [hzero_pt, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hlaw_pt
  filter_upwards [hN.ae_lt_top measurableSet_Ioo hfin_Ioo, hlaw_pt.ae_eq_of_dirac] with ω_A hlt h0
  refine ⟨?_, hlt.ne⟩
  have hunion : Set.Ioo (c - 1) (c + 1) = (Set.Ioo (c - 1) c ∪ Set.Ioo c (c + 1)) ∪ {c} := by
    ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_trichotomy x c).elim (fun h ↦ Or.inl (Or.inl ⟨h1, h⟩))
      (fun h ↦ h.elim (fun rfl ↦ Or.inr rfl) fun h ↦ Or.inl (Or.inr ⟨h, h2⟩)),
      fun h ↦ h.elim (fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, by linarith⟩)
        (fun ⟨a, b⟩ ↦ ⟨by linarith, b⟩)) (fun rfl ↦ ⟨by linarith, by linarith⟩)⟩
  have hdisj₁ : Disjoint (Set.Ioo (c - 1) c) (Set.Ioo c (c + 1)) :=
    Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
  have hdisj₂ : Disjoint (Set.Ioo (c - 1) c ∪ Set.Ioo c (c + 1)) {c} := by
    rw [Set.disjoint_singleton_right, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h.ne rfl
  rw [hunion, measure_union hdisj₂ (measurableSet_singleton c),
    measure_union hdisj₁ measurableSet_Ioo, h0, add_zero]

private lemma prod_null_bad_midpoint {Ω_A Ω_X : Type*} [MeasurableSpace Ω_A] [MeasurableSpace Ω_X]
    {P_A : Measure Ω_A} {P_X : Measure Ω_X} [IsProbabilityMeasure P_X]
    {N_A : Ω_A → Measure ℝ} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    {c : Ω_X → ℝ} (hc : Measurable c) :
    (P_A.prod P_X)
      {p : Ω_A × Ω_X |
        ¬ (N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2 + 1)) =
            N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2)) + N_A p.1 (Set.Ioo (c p.2) (c p.2 + 1)) ∧
          N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2 + 1)) ≠ ⊤)} = 0 := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  have hm1 : Measurable fun p : Ω_A × Ω_X ↦ N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2 + 1)) :=
    measurable_measure_Ioo.comp ((hN.measurable.comp measurable_fst).prodMk
      (((hc.sub_const 1).comp measurable_snd).prodMk ((hc.add_const 1).comp measurable_snd)))
  have hm2 : Measurable fun p : Ω_A × Ω_X ↦ N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2)) :=
    measurable_measure_Ioo.comp ((hN.measurable.comp measurable_fst).prodMk
      (((hc.sub_const 1).comp measurable_snd).prodMk (hc.comp measurable_snd)))
  have hm3 : Measurable fun p : Ω_A × Ω_X ↦ N_A p.1 (Set.Ioo (c p.2) (c p.2 + 1)) :=
    measurable_measure_Ioo.comp ((hN.measurable.comp measurable_fst).prodMk
      ((hc.comp measurable_snd).prodMk ((hc.add_const 1).comp measurable_snd)))
  have hE_meas : MeasurableSet
      {p : Ω_A × Ω_X |
        ¬ (N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2 + 1)) =
            N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2)) + N_A p.1 (Set.Ioo (c p.2) (c p.2 + 1)) ∧
          N_A p.1 (Set.Ioo (c p.2 - 1) (c p.2 + 1)) ≠ ⊤)} :=
    ((measurableSet_eq_fun hm1 (hm2.add hm3)).inter
      (measurableSet_eq_fun hm1 measurable_const).compl).compl
  rw [Measure.prod_apply_symm hE_meas]
  exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω_X ↦
    ae_iff.1 (ae_split_Ioo_of_isPoissonRandomMeasure hN (c ω_X)))

/-- Almost-sure agreement on $P_A \otimes P_B$ between `abDegree` at $B_i$ and the interval count
`abPointCount N_A (Ioo ((B_{i-k} + B_i)/2) ((B_i + B_{i+k})/2))`. -/
theorem abDegree_ae_eq_abPointCount_Ioo {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} [IsProbabilityMeasure P_B]
    {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1) =ᵐ[P_A.prod P_B]
      fun p : Ω_A × Ω_B ↦
        abPointCount N_A
          (Set.Ioo ((B (i - (k : ℤ)) p.2 + B i p.2) / 2)
            ((B i p.2 + B (i + (k : ℤ)) p.2) / 2)) p.1 := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  have hae_mono : ∀ᵐ p : Ω_A × Ω_B ∂(P_A.prod P_B), StrictMono (fun m ↦ B m p.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := P_A) (ν := P_B)).ae
      (ae_strictMono_of_hasLaw_expMeasure_sub hlaw)
  have hae_mid : ∀ m ∈ Finset.Icc (i - (k : ℤ)) (i + (k : ℤ)),
      ∀ᵐ p : Ω_A × Ω_B ∂(P_A.prod P_B), N_A p.1 {(B m p.2 + B i p.2) / 2} = 0 := fun m _ ↦ by
    have hnull := prod_null_bad_midpoint (P_X := P_B) hN (((hB_meas m).add (hB_meas i)).div_const 2)
    filter_upwards [ae_iff.2 hnull] with p hp; exact measure_singleton_zero_of_split_Ioo hp.1 hp.2
  filter_upwards [hae_mono, (ae_ball_iff (Finset.countable_toSet _)).2 hae_mid] with p hmono hmid
  rw [abDegree_def, abPointCount_def, abPointCount_def]; congr 2
  have hsdiff_zero : N_A p.1
      (Set.Ioo ((B (i - (k : ℤ)) p.2 + B i p.2) / 2) ((B i p.2 + B (i + (k : ℤ)) p.2) / 2) \
        voronoiCellLe (Set.range fun m ↦ B m p.2) k (B i p.2)) = 0 := by
    refine measure_mono_null (Ioo_sdiff_voronoiCellLe_range_subset hmono hk i) ?_
    rw [Set.image_eq_iUnion]; exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 hmid
  exact le_antisymm (measure_mono (voronoiCellLe_range_subset_Ioo hmono hk i)) (by
    calc N_A p.1 (Set.Ioo ((B (i - (k : ℤ)) p.2 + B i p.2) / 2)
          ((B i p.2 + B (i + (k : ℤ)) p.2) / 2))
        ≤ N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2) k (B i p.2) ∪
            (Set.Ioo ((B (i - (k : ℤ)) p.2 + B i p.2) / 2)
              ((B i p.2 + B (i + (k : ℤ)) p.2) / 2) \
              voronoiCellLe (Set.range fun m ↦ B m p.2) k (B i p.2))) :=
          measure_mono (by intro x hx; exact (em _).imp_right fun h ↦ ⟨hx, h⟩)
      _ ≤ N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2) k (B i p.2)) + 0 :=
          (measure_union_le _ _).trans (by rw [hsdiff_zero])
      _ = N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2) k (B i p.2)) := add_zero _)

/-- Mixing `poissonMeasure` over a rescaled `gammaMeasure` yields `negativeBinomialMeasure`. -/
lemma mixedPoissonMeasure_gammaMeasure_eq_negativeBinomialMeasure
    {r c lam_A : ℝ} (hr : 0 < r) (hc : 0 < c) (hlam_A : 0 ≤ lam_A) :
    TauCeti.Probability.mixedPoissonMeasure
      ((gammaMeasure r c).map fun x ↦ Real.toNNReal (lam_A * x)) =
      TauCeti.Probability.negativeBinomialMeasure r (c / (c + lam_A)) := by
  let a : ℝ≥0 := Real.toNNReal lam_A
  have ha_coe : (a : ℝ) = lam_A := Real.coe_toNNReal lam_A hlam_A
  rw [TauCeti.Probability.mixedPoissonMeasure_def, Measure.bind_map (by fun_prop) (by fun_prop)]
  have hfn : (fun x : ℝ ↦ poissonMeasure (Real.toNNReal (lam_A * x))) =
      fun x : ℝ ↦ poissonMeasure (a * Real.toNNReal x) := by
    funext x
    rw [← ha_coe, Real.toNNReal_mul a.coe_nonneg, Real.toNNReal_coe]
  rw [hfn, TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal hr hc a, ha_coe]

/-- **Compound Poisson–Erlang 1D degree law.** For a homogeneous Poisson random measure $N_A$ of
intensity $\lambda_A \ge 0$ on $\mathbb{R}$ and an independent bi-infinite point process $B$ with
i.i.d. $\mathrm{Exp}(\lambda_B)$ spacings ($\lambda_B > 0$), the $k$-connectivity degree
`abDegree` ($k \ge 1$) of $B_i$ has law
$\mathrm{NegativeBinomial}(2k, 2\lambda_B / (2\lambda_B + \lambda_A))$. -/
theorem hasLaw_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1)
      (TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
        (2 * lam_B / (2 * lam_B + lam_A))) (P_A.prod P_B) := by
  let _ : IsProbabilityMeasure P_B := hind.isProbabilityMeasure
  let L : Ω_B → ℝ := fun ω_B ↦ (B (i - (k : ℤ)) ω_B + B i ω_B) / 2
  let R : Ω_B → ℝ := fun ω_B ↦ (B i ω_B + B (i + (k : ℤ)) ω_B) / 2
  let V : Ω_B → Set ℝ := fun ω_B ↦ Set.Ioo (L ω_B) (R ω_B)
  have hX_ae : (fun ω_B ↦ volume.real (V ω_B)) =ᵐ[P_B]
      fun ω_B ↦ voronoiAreaLe volume (Set.range fun m ↦ B m ω_B) k (B i ω_B) := by
    filter_upwards [ae_strictMono_of_hasLaw_expMeasure_sub hlaw] with ω_B hmono
    rw [voronoiAreaLe_volume_range hmono hk i]
    dsimp only [V, L, R]
    rw [Real.volume_real_Ioo_of_le
      (by linarith [hmono.monotone (by omega : i - (k : ℤ) ≤ i + (k : ℤ))])]
    ring
  have hlaw_V := (hasLaw_voronoiAreaLe_one_dim_poisson hlam_B hB_meas hind hlaw i hk).congr hX_ae
  have hD_Ioo := hasLaw_abPointCount_prod hN hlam_A (V := V)
    (fun _ ↦ ⟨measurableSet_Ioo, by simp [V, Real.volume_Ioo]⟩) hlaw_V.aemeasurable
    (measurable_abPointCount_Ioo hN.measurable (((hB_meas _).add (hB_meas _)).div_const 2)
      (((hB_meas _).add (hB_meas _)).div_const 2)) Filter.EventuallyEq.rfl
  rw [hlaw_V.map_eq, mixedPoissonMeasure_gammaMeasure_eq_negativeBinomialMeasure
    (by positivity) (by positivity) hlam_A] at hD_Ioo
  exact hD_Ioo.congr (abDegree_ae_eq_abPointCount_Ioo hN hB_meas hlaw i hk)

/-- Gamma-function identity for the compound Poisson–Erlang negative-binomial weight ($k \ge 1$). -/
lemma negativeBinomialWeightReal_erlang_eq {lam_A lam_B : ℝ}
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal (2 * (k : ℝ))
        (2 * lam_B / (2 * lam_B + lam_A)) n =
      Real.Gamma (2 * (k : ℝ) + (n : ℝ)) / ((n.factorial : ℝ) * Real.Gamma (2 * (k : ℝ))) *
        ((2 * lam_B) ^ (2 * k) * lam_A ^ n / (2 * lam_B + lam_A) ^ (2 * k + n)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hr : (0 : ℝ) < 2 * (k : ℝ) := mul_pos two_pos hk_pos
  have hden : 0 < 2 * lam_B + lam_A := by positivity
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr.ne' n]
  have hrpow : Real.rpow (2 * lam_B / (2 * lam_B + lam_A)) (2 * (k : ℝ)) =
      (2 * lam_B) ^ (2 * k) / (2 * lam_B + lam_A) ^ (2 * k) := by
    rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_eq_pow, Real.rpow_natCast, div_pow]
  have h1mp : 1 - 2 * lam_B / (2 * lam_B + lam_A) = lam_A / (2 * lam_B + lam_A) := by
    field_simp [hden.ne']; ring
  rw [hrpow, h1mp, div_pow, pow_add, show (n : ℝ) + 2 * (k : ℝ) = 2 * (k : ℝ) + (n : ℝ) by ring]
  field_simp [hden.ne']

/-- Closed-form compound Poisson–Erlang probability mass formula for the 1D degree `abDegree`:
$$\mathbb{P}(D_B = n) = \frac{\Gamma(2k + n)}{n!\,\Gamma(2k)}
  \frac{(2\lambda_B)^{2k}\lambda_A^n}{(2\lambda_B + \lambda_A)^{2k + n}}.$$ -/
theorem prob_abDegree_one_dim_poisson_eq {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (P_A.prod P_B).real {p | abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 = n} =
      Real.Gamma (2 * (k : ℝ) + (n : ℝ)) / ((n.factorial : ℝ) * Real.Gamma (2 * (k : ℝ))) *
        ((2 * lam_B) ^ (2 * k) * lam_A ^ n / (2 * lam_B + lam_A) ^ (2 * k + n)) := by
  have hlaw_deg := hasLaw_abDegree_one_dim_poisson hN hlam_A hlam_B hB_meas hind hlaw i hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [hlaw_deg.measureReal_eq (p := (· = n)) (measurableSet_singleton n),
    show {x : ℕ | x = n} = {n} by ext; simp,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (by positivity) hp hp1 n,
    negativeBinomialWeightReal_erlang_eq hlam_A hlam_B hk n]

/-- Randomly chosen $B$-site extension of the 1D compound Poisson–Erlang degree law: for any
independent measurable random index $I : \Omega_I \to \mathbb{Z}$, the degree of $B_{I(\omega_I)}$
has the same $\mathrm{NegativeBinomial}(2k, 2\lambda_B / (2\lambda_B + \lambda_A))$ law. -/
theorem hasLaw_abDegree_one_dim_poisson_randomIndex {Ω_A Ω_I : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_I]
    {P_A : Measure Ω_A} {P_I : Measure Ω_I} [IsProbabilityMeasure P_I]
    {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {I : Ω_I → ℤ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B)
    (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (hI : Measurable I) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw
      (fun p : Ω_A × Ω_B × Ω_I ↦
        abDegree N_A (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1) p.1)
      (TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
        (2 * lam_B / (2 * lam_B + lam_A)))
      (P_A.prod (P_B.prod P_I)) := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_B := hind.isProbabilityMeasure
  let μ_nb : Measure ℕ := TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
    (2 * lam_B / (2 * lam_B + lam_A))
  let D_Ioo : Ω_A × Ω_B × Ω_I → ℕ := fun p ↦
    abPointCount N_A (Set.Ioo ((B (I p.2.2 - (k : ℤ)) p.2.1 + B (I p.2.2) p.2.1) / 2)
      ((B (I p.2.2) p.2.1 + B (I p.2.2 + (k : ℤ)) p.2.1) / 2)) p.1
  have hB_eval : ∀ shift : ℤ, Measurable fun q : Ω_B × Ω_I ↦ B (I q.2 + shift) q.1 := fun s ↦ by
    have hpair : Measurable fun p : ℤ × Ω_B ↦ B p.1 p.2 :=
      measurable_from_prod_countable_right hB_meas
    exact hpair.comp (((hI.comp measurable_snd).add_const s).prodMk measurable_fst)
  have hL_meas : Measurable fun q : Ω_B × Ω_I ↦ (B (I q.2 - (k : ℤ)) q.1 + B (I q.2) q.1) / 2 := by
    have h3 : Measurable fun q : Ω_B × Ω_I ↦ (B (I q.2 + -(k : ℤ)) q.1 + B (I q.2 + 0) q.1) / 2 :=
      ((hB_eval (-(k : ℤ))).add (hB_eval 0)).div_const 2
    simpa only [sub_eq_add_neg, add_zero] using h3
  have hR_meas : Measurable fun q : Ω_B × Ω_I ↦ (B (I q.2) q.1 + B (I q.2 + (k : ℤ)) q.1) / 2 := by
    have h3 : Measurable fun q : Ω_B × Ω_I ↦ (B (I q.2 + 0) q.1 + B (I q.2 + (k : ℤ)) q.1) / 2 :=
      ((hB_eval 0).add (hB_eval (k : ℤ))).div_const 2
    simpa only [add_zero] using h3
  have hD_meas : Measurable D_Ioo := measurable_abPointCount_Ioo hN.measurable hL_meas hR_meas
  have hae_mono : ∀ᵐ p : Ω_A × Ω_B × Ω_I ∂(P_A.prod (P_B.prod P_I)),
      StrictMono (fun m ↦ B m p.2.1) :=
    (Measure.quasiMeasurePreserving_snd (μ := P_A) (ν := P_B.prod P_I)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := P_B) (ν := P_I)).ae
        (ae_strictMono_of_hasLaw_expMeasure_sub hlaw))
  have hae_mid : ∀ m : ℤ, ∀ i₀ : ℤ, ∀ᵐ p : Ω_A × Ω_B × Ω_I ∂(P_A.prod (P_B.prod P_I)),
      N_A p.1 {(B m p.2.1 + B i₀ p.2.1) / 2} = 0 := fun m i₀ ↦ by
    have hnull := prod_null_bad_midpoint (P_X := P_B.prod P_I) hN
      ((((hB_meas m).comp measurable_fst).add ((hB_meas i₀).comp measurable_fst)).div_const 2)
    filter_upwards [ae_iff.2 hnull] with p hp; exact measure_singleton_zero_of_split_Ioo hp.1 hp.2
  have hae_eq : D_Ioo =ᵐ[P_A.prod (P_B.prod P_I)]
      fun p : Ω_A × Ω_B × Ω_I ↦
        abDegree N_A (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1) p.1 := by
    filter_upwards [hae_mono, ae_all_iff.2 fun m ↦ ae_all_iff.2 (hae_mid m)] with p hmono hmid
    dsimp only [D_Ioo]; rw [abDegree_def, abPointCount_def, abPointCount_def]; congr 2
    have hsub := voronoiCellLe_range_subset_Ioo hmono hk (I p.2.2)
    have hsdiff_zero : N_A p.1 (Set.Ioo ((B (I p.2.2 - (k : ℤ)) p.2.1 + B (I p.2.2) p.2.1) / 2)
          ((B (I p.2.2) p.2.1 + B (I p.2.2 + (k : ℤ)) p.2.1) / 2) \
        voronoiCellLe (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1)) = 0 := by
      refine measure_mono_null (Ioo_sdiff_voronoiCellLe_range_subset hmono hk (I p.2.2)) ?_
      rw [Set.image_eq_iUnion]
      exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun m _ ↦ hmid m (I p.2.2)
    exact (le_antisymm (measure_mono hsub) (by
      calc N_A p.1 (Set.Ioo ((B (I p.2.2 - (k : ℤ)) p.2.1 + B (I p.2.2) p.2.1) / 2)
            ((B (I p.2.2) p.2.1 + B (I p.2.2 + (k : ℤ)) p.2.1) / 2))
          ≤ N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1) ∪
              (Set.Ioo ((B (I p.2.2 - (k : ℤ)) p.2.1 + B (I p.2.2) p.2.1) / 2)
                ((B (I p.2.2) p.2.1 + B (I p.2.2 + (k : ℤ)) p.2.1) / 2) \
                voronoiCellLe (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1))) :=
            measure_mono (by intro x hx; exact (em _).imp_right fun h ↦ ⟨hx, h⟩)
        _ ≤ N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2.1) k
              (B (I p.2.2) p.2.1)) + 0 := (measure_union_le _ _).trans (by rw [hsdiff_zero])
        _ = N_A p.1 (voronoiCellLe (Set.range fun m ↦ B m p.2.1) k
              (B (I p.2.2) p.2.1)) := add_zero _)).symm
  have hD_law : HasLaw D_Ioo μ_nb (P_A.prod (P_B.prod P_I)) := by
    refine ⟨hD_meas.aemeasurable, Measure.ext_of_singleton fun n ↦ ?_⟩
    let e : (Ω_A × Ω_B) × Ω_I ≃ᵐ Ω_A × Ω_B × Ω_I := MeasurableEquiv.prodAssoc
    have he_mp := MeasureTheory.measurePreserving_prodAssoc P_A P_B P_I
    rw [Measure.map_apply hD_meas (measurableSet_singleton n),
      ← he_mp.measure_preimage (hD_meas (measurableSet_singleton n)).nullMeasurableSet,
      Measure.prod_apply_symm ((hD_meas (measurableSet_singleton n)).preimage e.measurable)]
    have hslice : ∀ ω_I : Ω_I,
        (P_A.prod P_B) ((fun r : Ω_A × Ω_B ↦ (r, ω_I)) ⁻¹' (e ⁻¹' (D_Ioo ⁻¹' {n}))) =
          μ_nb {n} := fun ω_I ↦ by
      let _ : IsProbabilityMeasure P_B := hind.isProbabilityMeasure
      have h_i_Ioo : HasLaw (fun r : Ω_A × Ω_B ↦ abPointCount N_A
            (Set.Ioo ((B (I ω_I - (k : ℤ)) r.2 + B (I ω_I) r.2) / 2)
              ((B (I ω_I) r.2 + B (I ω_I + (k : ℤ)) r.2) / 2)) r.1) μ_nb (P_A.prod P_B) :=
        (hasLaw_abDegree_one_dim_poisson hN hlam_A hlam_B hB_meas hind hlaw (I ω_I) hk).congr
          (abDegree_ae_eq_abPointCount_Ioo hN hB_meas hlaw (I ω_I) hk).symm
      have hm_i : Measurable fun r : Ω_A × Ω_B ↦ abPointCount N_A
            (Set.Ioo ((B (I ω_I - (k : ℤ)) r.2 + B (I ω_I) r.2) / 2)
              ((B (I ω_I) r.2 + B (I ω_I + (k : ℤ)) r.2) / 2)) r.1 :=
        measurable_abPointCount_Ioo hN.measurable
          (((hB_meas _).add (hB_meas _)).div_const 2) (((hB_meas _).add (hB_meas _)).div_const 2)
      rw [← h_i_Ioo.map_eq, Measure.map_apply hm_i (measurableSet_singleton n)]; rfl
    simp_rw [hslice]; simp
  exact HasLaw.congr hD_law hae_eq.symm

/-- Closed-form compound Poisson–Erlang probability mass formula for a randomly indexed $B$-site
$B_{I(\omega_I)}$. -/
theorem prob_abDegree_one_dim_poisson_randomIndex_eq {Ω_A Ω_I : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_I]
    {P_A : Measure Ω_A} {P_I : Measure Ω_I} [IsProbabilityMeasure P_I]
    {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {I : Ω_I → ℤ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B)
    (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (hI : Measurable I) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (P_A.prod (P_B.prod P_I)).real
      {p | abDegree N_A (Set.range fun m ↦ B m p.2.1) k (B (I p.2.2) p.2.1) p.1 = n} =
      Real.Gamma (2 * (k : ℝ) + (n : ℝ)) / ((n.factorial : ℝ) * Real.Gamma (2 * (k : ℝ))) *
        ((2 * lam_B) ^ (2 * k) * lam_A ^ n / (2 * lam_B + lam_A) ^ (2 * k + n)) := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure P_B := hind.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P_A.prod (P_B.prod P_I)) := inferInstance
  have hlaw_deg := hasLaw_abDegree_one_dim_poisson_randomIndex
    (P_I := P_I) hN hlam_A hlam_B hB_meas hind hlaw hI hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  rw [hlaw_deg.measureReal_eq (p := (· = n)) (measurableSet_singleton n),
    show {x : ℕ | x = n} = {n} by ext; simp,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (by positivity) hp hp1 n,
    negativeBinomialWeightReal_erlang_eq hlam_A hlam_B hk n]

/-! ### 3. Moments and Coefficient of Variation -/

section MomentsAndCV

private lemma hasLaw_cast_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun p : Ω_A × Ω_B ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ))
      ((TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
          (2 * lam_B / (2 * lam_B + lam_A))).map (Nat.cast : ℕ → ℝ))
      (P_A.prod P_B) :=
  (hasLaw_map Measurable.of_discrete.aemeasurable).comp
    (hasLaw_abDegree_one_dim_poisson hN hlam_A hlam_B hB_meas hind hlaw i hk)

/-- Expectation $\mathbb{E}[D_B] = k (\lambda_A / \lambda_B)$ of the $k$-connectivity degree in
the 1D Poisson AB random geometric graph. -/
theorem integral_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 < lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (P_A.prod P_B)[fun p ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ)] =
      (k : ℝ) * (lam_A / lam_B) := by
  have hlaw_cast :=
    hasLaw_cast_abDegree_one_dim_poisson hN hlam_A.le hlam_B hB_meas hind hlaw i hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [hlaw_cast.integral_eq,
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure (by positivity) hp hp1]
  have hden : 2 * lam_B + lam_A ≠ 0 := by positivity
  field_simp [hlam_B.ne', hden]; ring

/-- Second raw moment $\mathbb{E}[D_B^2] = k \lambda (1 + k \lambda + \frac{1}{2} \lambda)$
with $\lambda = \lambda_A / \lambda_B$. -/
theorem integral_sq_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 < lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    (P_A.prod P_B)[fun p ↦
        (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ) ^ 2] =
      (k : ℝ) * (lam_A / lam_B) *
        (1 + (k : ℝ) * (lam_A / lam_B) + (1 / 2 : ℝ) * (lam_A / lam_B)) := by
  have hlaw_cast :=
    hasLaw_cast_abDegree_one_dim_poisson hN hlam_A.le hlam_B hB_meas hind hlaw i hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hsq :
      (P_A.prod P_B)[fun p ↦
          (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ) ^ 2] =
        ∫ x : ℝ, x ^ 2 ∂((TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
          (2 * lam_B / (2 * lam_B + lam_A))).map (Nat.cast : ℕ → ℝ)) := by
    simpa only [Function.comp_def] using hlaw_cast.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop)
  rw [hsq, TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure (by positivity) hp hp1]
  have hden : 2 * lam_B + lam_A ≠ 0 := by positivity
  field_simp [hlam_B.ne', hden]; ring

/-- Variance $\mathrm{Var}(D_B) = k \lambda + \frac{1}{2} k \lambda^2$ with
$\lambda = \lambda_A / \lambda_B$. -/
theorem variance_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 < lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    variance (fun p ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ))
        (P_A.prod P_B) =
      (k : ℝ) * (lam_A / lam_B) + (1 / 2 : ℝ) * (k : ℝ) * (lam_A / lam_B) ^ 2 := by
  have hlaw_cast :=
    hasLaw_cast_abDegree_one_dim_poisson hN hlam_A.le hlam_B hB_meas hind hlaw i hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [hlaw_cast.variance_eq,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure (by positivity) hp hp1]
  have hden : 2 * lam_B + lam_A ≠ 0 := by positivity
  field_simp [hlam_B.ne', hden]; ring

/-- Coefficient of variation of the 1D Poisson AB random geometric graph degree:
$$c_V(D_B) = \sqrt{\frac{1 + \frac{1}{2}(\lambda_A / \lambda_B)}{k(\lambda_A / \lambda_B)}}.$$ -/
theorem coeffOfVariation_abDegree_one_dim_poisson {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 < lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    coeffOfVariation (fun p ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k (B i p.2) p.1 : ℝ))
        (P_A.prod P_B) =
      Real.sqrt ((1 + (1 / 2 : ℝ) * (lam_A / lam_B)) / ((k : ℝ) * (lam_A / lam_B))) := by
  have hlaw_cast :=
    hasLaw_cast_abDegree_one_dim_poisson hN hlam_A.le hlam_B hB_meas hind hlaw i hk
  have hr : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [coeffOfVariation_eq_of_hasLaw hlaw_cast,
    coeffOfVariation_id_map_cast_negativeBinomialMeasure hr hp hp1]
  congr 1
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hden : 2 * lam_B + lam_A ≠ 0 := by positivity
  field_simp [hlam_A.ne', hlam_B.ne', hk_ne, hden]; ring

/-- Strict concentration as $k$ grows: for $1 \le k_1 < k_2$ and $\lambda_A, \lambda_B > 0$,
the coefficient of variation at $k_2$ is strictly smaller than at $k_1$. -/
theorem coeffOfVariation_abDegree_one_dim_poisson_strictAnti {Ω_A : Type*} [MeasurableSpace Ω_A]
    {P_A : Measure Ω_A} {N_A : Ω_A → Measure ℝ} {B : ℤ → Ω_B → ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 < lam_A) (hlam_B : 0 < lam_B) (hB_meas : ∀ m : ℤ, Measurable (B m))
    (hind : iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B)
    (hlaw : ∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure lam_B) P_B)
    (i : ℤ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    coeffOfVariation (fun p ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k₂ (B i p.2) p.1 : ℝ))
        (P_A.prod P_B) <
      coeffOfVariation (fun p ↦ (abDegree N_A (Set.range fun m ↦ B m p.2) k₁ (B i p.2) p.1 : ℝ))
        (P_A.prod P_B) := by
  have hk₂ : 1 ≤ k₂ := hk₁.trans hlt.le
  rw [coeffOfVariation_abDegree_one_dim_poisson hN hlam_A hlam_B hB_meas hind hlaw i hk₂,
    coeffOfVariation_abDegree_one_dim_poisson hN hlam_A hlam_B hB_meas hind hlaw i hk₁]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hnum : 0 < 1 + (1 / 2 : ℝ) * (lam_A / lam_B) := by positivity
  have hden₁ : 0 < (k₁ : ℝ) * (lam_A / lam_B) := by positivity
  have hden₂ : (k₁ : ℝ) * (lam_A / lam_B) < (k₂ : ℝ) * (lam_A / lam_B) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (div_pos hlam_A hlam_B)
  exact div_lt_div_of_pos_left hnum hden₁ hden₂

end MomentsAndCV

end BiInfiniteSpacings

end Papers.arxiv_2104_03711

end
