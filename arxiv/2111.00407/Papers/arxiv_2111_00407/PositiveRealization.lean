module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.Defs
public import PaperLib.Optimization.Control.PositiveSystem.Rationality
public import PaperLib.Optimization.Control.PositiveSystem.ModalDominantPole
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# Positive Realization Foundations, Regularized RKHS Identification, and Benchmark Model

Complete formalization of Section 4, Appendices A.1--A.2, and the Section 8.1 Monte Carlo
benchmark impulse response of M. Khosravi and R. S. Smith, *Regularized Identification with
Internal Positivity Side-Information*, `arXiv:2111.00407v1`, proved under standard Lean axioms.

## Main declarations

- **External positivity (`thm_ex_pos`, `extPosSet_eq_inter`)**: equivalence of causal and global
  nonnegative-input preservation (`isExternallyPositive_iff_forall_nonneg_input`), entrywise
  nonnegativity characterization on $\ell^1(\mathbb{N})$, and cone identity
  $\overline{\mathscr{P}} = \ell^1 \cap \mathbb{R}_+^{\mathbb{Z}_+}$.
- **Kronecker rationality and internal positivity (`thm_kronecker`, `thm_in_pos`,
  `thm_in_pos_ex_pos`)**: equivalence of rational generating series, finite-dimensional range of
  the $\ell^\infty \to \ell^\infty$ Hankel operator, and finite Hankel rank; entrywise nonnegative
  state-space realization characterization of $\mathscr{P}$; and cone inclusions
  $\mathscr{P} \subseteq \underline{\mathscr{P}} \subseteq \overline{\mathscr{P}}$.
- **Irrational-frequency damped cosine counterexample (`exampleCosineImpulse_generatingSeries_eq`,
  `exampleCosineImpulse_mem_extPosFiniteRankSet`, `exampleCosineImpulse_notMem_intPosSet`,
  `intPosSet_ssubset_extPosFiniteRankSet`)**: explicit rational generating series and strictness
  of $\mathscr{P} \subsetneq \underline{\mathscr{P}}$.
- **Simple dominant-pole positive realization and $\ell^p$ density (`thm_pos_real`,
  `cor_dom_pole_simple`, `unionSimpleDomPoleSet_subset_intPosSet`, `thm_denseness_IP_EP`,
  `thm_denseness_IP_EP_dense`)**: Farina--Benvenuti strictly proper dominant-pole criterion,
  feedthrough splitting proof that $\mathscr{P}_\rho \subseteq \mathscr{P}$ and
  $\mathscr{P}_{(0,1)} \subseteq \mathscr{P}$, and quantitative plus topological $\ell^p$ density
  of $\mathscr{P}_{(0,1)}$ in $\mathscr{P}$ for all $1 \le p \le \infty$.
- **Sequence RKHS theory and regularized identification (`thm_kernel_to_RKHS_def`,
  `thm_kernel_to_RKHS_unique`, `rkhs_abs_apply_le_sqrt_mul_norm_mul_pow`,
  `rkhs_tendsto_div_pow_zero`, `thm_opt_h_rank_of_feasible`, `thm_opt_h_rank`,
  `rem_empiricalLoss_synthesized`)**: Aronszajn--Chen sequence RKHS existence, reproducing
  property, isometric uniqueness, and $\ell^1$ stability characterization; Cauchy--Schwarz
  subdominant decay under `KernelDominated`; and internal positivity of every feasible or optimal
  synthesized impulse response $g_t = h_t + a \rho^t$.
- **Monte Carlo benchmark system (`monteCarloImpulse`, `monteCarloImpulse_generatingSeries_eq`,
  `monteCarloImpulse_mem_simpleDomPoleSet`, `monteCarloImpulse_mem_intPosSet`,
  `monteCarloBenchmark_simulation_mem_intPosSet`)**: nonnegativity, rational generating series,
  finite Hankel rank, and internal positivity of $g_t = \rho^t (1 + \beta^t \cos(2\pi \omega t))$
  for $\rho, \beta \in (0, 1)$ and $\omega \in \mathbb{R}$.

## Source correspondence

Anchored to `arXiv:2111.00407v1`:
- `sec_004_PosiReal2PosiID.tex` (`\label{thm:ex_pos}`, lines 18--26):
  `isExternallyPositive_iff_forall_nonneg_input`, `thm_ex_pos`, `extPosSet_eq_inter`.
- `sec_004_PosiReal2PosiID.tex` (`\label{thm:kronecker}`, `\label{eqn:rank_Hankel_gS}`,
  `\label{thm:in_pos}`, `\label{thm:in_pos_ex_pos}`, lines 52--95):
  `thm_kronecker`, `intPosSet_isRationalGeneratingSeries`, `intPosSet_hasFiniteHankelRank`,
  `thm_in_pos`, `thm_in_pos_ex_pos`, `extPosFiniteRankSet_subset_extPosSet`,
  `intPosSet_subset_extPosSet`.
- `sec_004_PosiReal2PosiID.tex` (`\label{eqn:g_example}`, lines 99--114):
  `exampleCosineImpulse_eq_irrationalCosineImpulse`, `geomMode_generatingSeries_eq`,
  `dampedCosine_generatingSeries_eq`, `exampleCosineImpulse_generatingSeries_eq`,
  `exampleCosineImpulse_nonneg`, `exampleCosineImpulse_mem_extPosFiniteRankSet`,
  `exampleCosineImpulse_notMem_intPosSet`, `exampleCosineImpulse_separates_positivity`,
  `intPosSet_ssubset_extPosFiniteRankSet`, `intPosSet_ne_extPosFiniteRankSet`.
- `sec_004_PosiReal2PosiID.tex` (`\label{thm:pos_real}`, `\label{cor:dom_pole_simple}`,
  `\label{thm:denseness_IP_EP}`, lines 118--152) and `sec_010_Appendix.tex`
  (`\label{sec:pf_dom_pole_simple}`, `\label{sec:pf_denseness_IP_EP}`, lines 7--63):
  `thm_pos_real`, `cor_dom_pole_simple`, `unionSimpleDomPoleSet_subset_intPosSet`,
  `thm_denseness_IP_EP`, `thm_denseness_IP_EP_dense`, `closure_unionSimpleDomPoleSet_lp_eq`.
- `sec_004_PosiReal2PosiID.tex` (`\label{thm:kernel_to_RKHS_def}`, `\label{thm:opt_h_rank}`,
  lines 177--276): `thm_kernel_to_RKHS_def`, `thm_kernel_to_RKHS_unique`,
  `rkhs_abs_apply_le_sqrt_mul_norm_mul_pow`, `rkhs_tendsto_div_pow_zero`,
  `rkhs_memℓp_one_of_kernelDominated`, `thm_opt_h_rank_of_feasible`, `thm_opt_h_rank`,
  `rem_empiricalLoss_synthesized`.
- `sec_008_Numerics.tex` (`\label{ssec:MC}`, lines 5--26):
  `monteCarloImpulse`, `monteCarloImpulse_nonneg`, `monteCarloImpulse_generatingSeries_eq`,
  `hasFiniteHankelRank_monteCarloImpulse`, `monteCarloImpulse_mem_simpleDomPoleSet`,
  `monteCarloImpulse_mem_intPosSet`, `monteCarloBenchmark_simulation_mem_intPosSet`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. External Positivity -/

/-- Causal external positivity over all horizons $\tau \in \mathbb{Z}$ is equivalent to global
input-to-output nonnegativity preservation over bounded signals $u \in \ell^\infty(\mathbb{Z})$. -/
theorem isExternallyPositive_iff_forall_nonneg_input (g : ℕ → ℝ) :
    PositiveSystem.IsExternallyPositive g ↔
      ∀ u : ℤ → ℝ, PositiveSystem.IsBoundedInput u → (∀ t : ℤ, 0 ≤ u t) →
        ∀ t : ℤ, 0 ≤ PositiveSystem.causalReadoutSeq u t g := by
  rw [PositiveSystem.isExternallyPositive_iff]
  constructor
  · intro hg u hu_bdd hu_nonneg t
    exact hg t u hu_bdd (fun k _ ↦ hu_nonneg k) t le_rfl
  · intro hg τ u hu_bdd hu_nonneg t ht
    let u_trunc : ℤ → ℝ := fun k ↦ if k ≤ τ then u k else 0
    have hu_trunc_bdd : PositiveSystem.IsBoundedInput u_trunc := by
      obtain ⟨B, hB⟩ := hu_bdd
      refine ⟨max B 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only [u_trunc]
      split_ifs with hk
      · exact (hB ⟨k, rfl⟩).trans (le_max_left B 0)
      · simp
    have hu_trunc_nonneg : ∀ k : ℤ, 0 ≤ u_trunc k := fun k ↦ by
      dsimp only [u_trunc]
      split_ifs with hk
      · exact hu_nonneg k hk
      · exact le_rfl
    have hread : PositiveSystem.causalReadoutSeq u_trunc t g =
        PositiveSystem.causalReadoutSeq u t g := by
      rw [PositiveSystem.causalReadoutSeq_def, PositiveSystem.causalReadoutSeq_def]
      refine tsum_congr fun s ↦ ?_
      have hle : t - (s : ℤ) ≤ τ := by omega
      simp [u_trunc, hle]
    rw [← hread]
    exact hg u_trunc hu_trunc_bdd hu_trunc_nonneg t

/-- An $\ell^1(\mathbb{N})$ impulse response is externally positive if and only if it is entrywise
nonnegative. -/
theorem thm_ex_pos {g : ℕ → ℝ} (hg : Memℓp g 1) :
    PositiveSystem.IsExternallyPositive g ↔ ∀ t : ℕ, 0 ≤ g t :=
  PositiveSystem.isExternallyPositive_iff_nonneg ⟨g, hg⟩

/-- The set $\overline{\mathscr{P}}$ of stable externally positive impulse responses equals
$\ell^1(\mathbb{N}) \cap \mathbb{R}_+^{\mathbb{N}}$. -/
theorem extPosSet_eq_inter :
    extPosSet = {g : ℕ → ℝ | Memℓp g 1} ∩ {g : ℕ → ℝ | ∀ t : ℕ, 0 ≤ g t} :=
  Set.ext fun _ ↦ mem_extPosSet_iff_nonneg

/-! ### 2. Kronecker's Theorem and Entrywise Nonnegative Realizations -/

/-- Kronecker's theorem for $\ell^1(\mathbb{N})$ impulse responses: rationality of the formal
generating series, finite-dimensionality of the range of $\mathrm{Hankel}(g) : \ell^\infty \to
\ell^\infty$, and finite Hankel rank are mutually equivalent. -/
theorem thm_kronecker (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    (PositiveSystem.IsRationalGeneratingSeries (g : ℕ → ℝ) ↔
      FiniteDimensional ℝ (LinearMap.range (PositiveSystem.hankelCLM g).toLinearMap)) ∧
    (FiniteDimensional ℝ (LinearMap.range (PositiveSystem.hankelCLM g).toLinearMap) ↔
      PositiveSystem.HasFiniteHankelRank (g : ℕ → ℝ)) := by
  have hrat := (PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries (g : ℕ → ℝ)).symm
  have hclm := PositiveSystem.hasFiniteHankelRank_iff_finiteDimensional_range_hankelCLM g
  exact ⟨hrat.trans hclm, hclm.symm⟩

/-- Every internally positive impulse response has a rational formal generating series. -/
theorem intPosSet_isRationalGeneratingSeries {g : ℕ → ℝ} (hg : g ∈ intPosSet) :
    PositiveSystem.IsRationalGeneratingSeries g :=
  (PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries g).mp
    ((mem_intPosSet_iff.mp hg).hasFiniteHankelRank)

/-- Every internally positive impulse response has finite Hankel rank. -/
theorem intPosSet_hasFiniteHankelRank {g : ℕ → ℝ} (hg : g ∈ intPosSet) :
    PositiveSystem.HasFiniteHankelRank g :=
  (mem_intPosSet_iff.mp hg).hasFiniteHankelRank

/-- Characterization of internal positivity via entrywise nonnegative finite-dimensional linear
state-space realizations $(A, b, c, d)$. -/
theorem thm_in_pos (g : ℕ → ℝ) :
    g ∈ intPosSet ↔
      Memℓp g 1 ∧ ∃ (n : ℕ) (S : PositiveSystem.LinearStateSpace n),
        PositiveSystem.IsEntrywiseNonneg S ∧ S.impulseResponse = g := by
  rw [mem_intPosSet_iff, PositiveSystem.isInternallyPositive_iff_exists_entrywiseNonneg]

/-- Every internally positive impulse response is entrywise nonnegative. -/
theorem thm_in_pos_ex_pos {g : ℕ → ℝ} (hg : g ∈ intPosSet) (t : ℕ) : 0 ≤ g t :=
  (mem_intPosSet_iff.mp hg).nonneg t

/-- Every externally positive finite-Hankel-rank impulse response is externally positive
($\underline{\mathscr{P}} \subseteq \overline{\mathscr{P}}$). -/
theorem extPosFiniteRankSet_subset_extPosSet : extPosFiniteRankSet ⊆ extPosSet :=
  fun _ hg ↦ (mem_extPosFiniteRankSet_iff.mp hg).1

/-- Every internally positive impulse response belongs to the externally positive cone
($\mathscr{P} \subseteq \overline{\mathscr{P}}$). -/
theorem intPosSet_subset_extPosSet : intPosSet ⊆ extPosSet :=
  intPosSet_subset_extPosFiniteRankSet.trans extPosFiniteRankSet_subset_extPosSet

/-! ### 3. Damped Cosine Separation Example ($\mathscr{P} \subsetneq \underline{\mathscr{P}}$) -/

/-- Agreement of `exampleCosineImpulse` with `PositiveSystem.irrationalCosineImpulse`. -/
theorem exampleCosineImpulse_eq_irrationalCosineImpulse (ρ ω : ℝ) :
    exampleCosineImpulse ρ ω = PositiveSystem.irrationalCosineImpulse ρ ω := by
  ext t
  rw [exampleCosineImpulse_apply, PositiveSystem.irrationalCosineImpulse_apply]

/-- Rational generating-series identity $(1 - \rho X) \Phi_{f_\rho}(X) = 1$ for the geometric mode
$f_{\rho, t} = \rho^t$. -/
theorem geomMode_generatingSeries_eq (ρ : ℝ) :
    ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (geomMode ρ) = 1 := by
  have hcoe : ((1 - Polynomial.C ρ * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
      1 - PowerSeries.C ρ * PowerSeries.X := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  rw [hcoe, sub_mul, one_mul, mul_assoc]
  ext n
  rcases n with _ | t
  · simp [geomMode_apply]
  · simp [geomMode_apply, PowerSeries.coeff_succ_X_mul, pow_succ']

/-- Rational generating-series identity
$(1 - 2 r \cos(2\pi \omega) X + r^2 X^2) \sum_{t=0}^\infty r^t \cos(2\pi \omega t) X^t =
1 - r \cos(2\pi \omega) X$. -/
theorem dampedCosine_generatingSeries_eq (r ω : ℝ) :
    ((1 - Polynomial.C (2 * r * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
        Polynomial.C (r ^ 2) * Polynomial.X ^ 2 : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries
        (fun t : ℕ ↦ r ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))) =
    ((1 - Polynomial.C (r * Real.cos (2 * Real.pi * ω)) * Polynomial.X : Polynomial ℝ) :
      PowerSeries ℝ) := by
  let θ : ℝ := 2 * Real.pi * ω
  let c : ℝ := Real.cos θ
  have hcoeL : ((1 - Polynomial.C (2 * r * c) * Polynomial.X +
        Polynomial.C (r ^ 2) * Polynomial.X ^ 2 : Polynomial ℝ) : PowerSeries ℝ) =
      1 - PowerSeries.C (2 * r * c) * PowerSeries.X +
        PowerSeries.C (r ^ 2) * (PowerSeries.X * PowerSeries.X) := by
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X,
      sq PowerSeries.X]
  have hcoeR : ((1 - Polynomial.C (r * c) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) =
      1 - PowerSeries.C (r * c) * PowerSeries.X := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  change ((1 - Polynomial.C (2 * r * c) * Polynomial.X +
        Polynomial.C (r ^ 2) * Polynomial.X ^ 2 : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (fun t : ℕ ↦ r ^ t * Real.cos (θ * (t : ℝ))) =
    ((1 - Polynomial.C (r * c) * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ)
  rw [hcoeL, hcoeR, add_mul, sub_mul, one_mul, mul_assoc (PowerSeries.C (2 * r * c)),
    mul_assoc (PowerSeries.C (r ^ 2)), mul_assoc PowerSeries.X]
  ext n
  rcases n with _ | _ | t
  · simp
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PositiveSystem.coeff_generatingSeries]
    norm_num
    dsimp only [c]
    ring
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PositiveSystem.coeff_generatingSeries]
    have hne0 : t + 1 + 1 ≠ 0 := by omega
    have hne1 : t + 1 + 1 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte, mul_zero, sub_zero]
    have hcheb : Real.cos (θ * ((t + 2 : ℕ) : ℝ)) -
        2 * c * Real.cos (θ * ((t + 1 : ℕ) : ℝ)) + Real.cos (θ * (t : ℝ)) = 0 := by
      have h1 : θ * ((t + 2 : ℕ) : ℝ) = θ * ((t + 1 : ℕ) : ℝ) + θ := by push_cast; ring
      have h2 : θ * (t : ℝ) = θ * ((t + 1 : ℕ) : ℝ) - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      dsimp only [c]
      ring
    calc
      r ^ (t + 2) * Real.cos (θ * ((t + 2 : ℕ) : ℝ)) -
          2 * r * c * (r ^ (t + 1) * Real.cos (θ * ((t + 1 : ℕ) : ℝ))) +
          r ^ 2 * (r ^ t * Real.cos (θ * (t : ℝ)))
        = r ^ (t + 2) * (Real.cos (θ * ((t + 2 : ℕ) : ℝ)) -
            2 * c * Real.cos (θ * ((t + 1 : ℕ) : ℝ)) + Real.cos (θ * (t : ℝ))) := by ring
      _ = 0 := by rw [hcheb, mul_zero]

private lemma geom_add_dampedCosine_generatingSeries_eq (ρ r ω : ℝ) :
    (((1 - Polynomial.C ρ * Polynomial.X) *
        (1 - Polynomial.C (2 * r * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (r ^ 2) * Polynomial.X ^ 2) : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries
        (geomMode ρ + fun t : ℕ ↦ r ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))) =
    (((1 - Polynomial.C (2 * r * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (r ^ 2) * Polynomial.X ^ 2) +
        (1 - Polynomial.C ρ * Polynomial.X) *
          (1 - Polynomial.C (r * Real.cos (2 * Real.pi * ω)) * Polynomial.X) : Polynomial ℝ) :
      PowerSeries ℝ) := by
  let Q₁ : Polynomial ℝ := 1 - Polynomial.C ρ * Polynomial.X
  let Q₂ : Polynomial ℝ :=
    1 - Polynomial.C (2 * r * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2
  let P₂ : Polynomial ℝ := 1 - Polynomial.C (r * Real.cos (2 * Real.pi * ω)) * Polynomial.X
  change ((Q₁ * Q₂ : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries
        (geomMode ρ + fun t : ℕ ↦ r ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))) =
    ((Q₂ + Q₁ * P₂ : Polynomial ℝ) : PowerSeries ℝ)
  rw [PositiveSystem.generatingSeries_add, Polynomial.coe_mul Q₁ Q₂,
    Polynomial.coe_add Q₂ (Q₁ * P₂), Polynomial.coe_mul Q₁ P₂]
  calc
    (Q₁ : PowerSeries ℝ) * (Q₂ : PowerSeries ℝ) *
        (PositiveSystem.generatingSeries (geomMode ρ) +
          PositiveSystem.generatingSeries
            (fun t : ℕ ↦ r ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))))
      = (Q₂ : PowerSeries ℝ) * ((Q₁ : PowerSeries ℝ) *
          PositiveSystem.generatingSeries (geomMode ρ)) +
        (Q₁ : PowerSeries ℝ) * ((Q₂ : PowerSeries ℝ) *
          PositiveSystem.generatingSeries
            (fun t : ℕ ↦ r ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)))) := by ring
    _ = (Q₂ : PowerSeries ℝ) + (Q₁ : PowerSeries ℝ) * (P₂ : PowerSeries ℝ) := by
        rw [geomMode_generatingSeries_eq ρ, mul_one, dampedCosine_generatingSeries_eq r ω]

/-- Rational generating-series identity for `exampleCosineImpulse ρ ω`, clearing denominators in
$\Phi_g(X) = \frac{1}{1 - \rho X} + \frac{1 - \rho \cos(2\pi \omega) X}{1 - 2 \rho
\cos(2\pi \omega) X + \rho^2 X^2}$. -/
theorem exampleCosineImpulse_generatingSeries_eq (ρ ω : ℝ) :
    (((1 - Polynomial.C ρ * Polynomial.X) *
        (1 - Polynomial.C (2 * ρ * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (ρ ^ 2) * Polynomial.X ^ 2) : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (exampleCosineImpulse ρ ω) =
    (((1 - Polynomial.C (2 * ρ * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (ρ ^ 2) * Polynomial.X ^ 2) +
        (1 - Polynomial.C ρ * Polynomial.X) *
          (1 - Polynomial.C (ρ * Real.cos (2 * Real.pi * ω)) * Polynomial.X) : Polynomial ℝ) :
      PowerSeries ℝ) := by
  have hsplit : exampleCosineImpulse ρ ω =
      geomMode ρ + fun t : ℕ ↦ ρ ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)) := by
    ext t
    simp [exampleCosineImpulse_apply, geomMode_apply, mul_add]
  rw [hsplit, geom_add_dampedCosine_generatingSeries_eq ρ ρ ω]

/-- Entrywise nonnegativity of `exampleCosineImpulse ρ ω` for $\rho \ge 0$. -/
theorem exampleCosineImpulse_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ω : ℝ) (t : ℕ) :
    0 ≤ exampleCosineImpulse ρ ω t := by
  rw [exampleCosineImpulse_eq_irrationalCosineImpulse]
  exact PositiveSystem.irrationalCosineImpulse_nonneg hρ0 ω t

/-- For $\rho \in (0, 1)$ and any $\omega \in \mathbb{R}$, `exampleCosineImpulse ρ ω` is stable,
externally positive, and of finite Hankel rank ($\underline{\mathscr{P}}$). -/
theorem exampleCosineImpulse_mem_extPosFiniteRankSet {ρ ω : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    exampleCosineImpulse ρ ω ∈ extPosFiniteRankSet := by
  rw [mem_extPosFiniteRankSet_iff, mem_extPosSet_iff,
    exampleCosineImpulse_eq_irrationalCosineImpulse]
  exact ⟨⟨PositiveSystem.memℓp_irrationalCosineImpulse hρ0.le hρ1 ω,
    PositiveSystem.isExternallyPositive_irrationalCosineImpulse hρ0.le hρ1 ω⟩,
    PositiveSystem.hasFiniteHankelRank_irrationalCosineImpulse ρ ω⟩

/-- For $\rho > 0$ and irrational $\omega$, `exampleCosineImpulse ρ ω` admits no positive
state-space realization ($g \notin \mathscr{P}$). -/
theorem exampleCosineImpulse_notMem_intPosSet {ρ ω : ℝ} (hρ0 : 0 < ρ) (hω : Irrational ω) :
    exampleCosineImpulse ρ ω ∉ intPosSet := by
  rw [mem_intPosSet_iff, exampleCosineImpulse_eq_irrationalCosineImpulse]
  exact PositiveSystem.not_isInternallyPositive_irrationalCosine hρ0 hω

/-- For $\rho \in (0, 1)$ and irrational $\omega$, `exampleCosineImpulse ρ ω` belongs to
$\underline{\mathscr{P}} \setminus \mathscr{P}$. -/
theorem exampleCosineImpulse_separates_positivity {ρ ω : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hω : Irrational ω) :
    exampleCosineImpulse ρ ω ∈ extPosFiniteRankSet ∧ exampleCosineImpulse ρ ω ∉ intPosSet :=
  ⟨exampleCosineImpulse_mem_extPosFiniteRankSet hρ0 hρ1,
    exampleCosineImpulse_notMem_intPosSet hρ0 hω⟩

/-- The cone of internally positive impulse responses is strictly contained in the cone of
externally positive finite-Hankel-rank impulse responses ($\mathscr{P} \subsetneq
\underline{\mathscr{P}}$). -/
theorem intPosSet_ssubset_extPosFiniteRankSet : intPosSet ⊂ extPosFiniteRankSet := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨intPosSet_subset_extPosFiniteRankSet, ?_⟩
  intro heq
  have hsep := exampleCosineImpulse_separates_positivity
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) irrational_sqrt_two
  exact hsep.2 (heq ▸ hsep.1)

/-- Non-equality $\mathscr{P} \ne \underline{\mathscr{P}}$ of internally positive and finite-order
externally positive impulse response sets. -/
theorem intPosSet_ne_extPosFiniteRankSet : intPosSet ≠ extPosFiniteRankSet :=
  intPosSet_ssubset_extPosFiniteRankSet.ne

/-! ### 4. Dominant-Pole Positive Realization and $\ell^p$ Density -/

/-- Strictly proper simple dominant-pole positive realization theorem: if $g : \mathbb{N} \to
\mathbb{R}$ is coordinatewise nonnegative, has a strictly proper rational generating series, and
satisfies $\lim_{t \to \infty} g_t / \rho^t = a > 0$ for $\rho \in (0, 1)$, then $g$ is internally
positive. -/
theorem thm_pos_real {g : ℕ → ℝ} (hnonneg : ∀ t : ℕ, 0 ≤ g t)
    (hsp : PositiveSystem.IsStrictlyProperRationalSeries g) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdom : ∃ a : ℝ, 0 < a ∧ Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds a)) :
    g ∈ intPosSet := by
  obtain ⟨a, ha, hlim⟩ := hdom
  rw [PositiveSystem.isStrictlyProperRationalSeries_def] at hsp
  have hfhr : PositiveSystem.HasFiniteHankelRank g :=
    (PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries g).mpr hsp.2
  rw [mem_intPosSet_iff]
  exact PositiveSystem.isInternallyPositive_of_hasFiniteHankelRank_tendsto_div
    hfhr hnonneg hρ0 hρ1 ha hlim

/-- Every simple dominant-pole impulse response in $\mathscr{P}_\rho$ ($\rho \in (0, 1)$) is
internally positive ($\mathscr{P}_\rho \subseteq \mathscr{P}$), proved by splitting off the
feedthrough $d = g_0 \ge 0$ to obtain a strictly proper rational series and applying
`thm_pos_real`. -/
theorem cor_dom_pole_simple {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    simpleDomPoleSet ρ ⊆ intPosSet := by
  intro g hg
  rw [mem_simpleDomPoleSet_iff] at hg
  obtain ⟨hg_l1, hg_nonneg, hg_fhr, a, ha, hlim⟩ := hg
  let g_sp : ℕ → ℝ := fun t ↦ if t = 0 then 0 else g t
  have hsp_nonneg : ∀ t : ℕ, 0 ≤ g_sp t := fun t ↦ by
    dsimp only [g_sp]
    split_ifs
    · exact le_rfl
    · exact hg_nonneg t
  have hsp_rat : PositiveSystem.IsStrictlyProperRationalSeries g_sp := by
    rw [PositiveSystem.isStrictlyProperRationalSeries_def]
    refine ⟨by simp [g_sp], ?_⟩
    have hrat := (PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries g).mp hg_fhr
    rw [PositiveSystem.isRationalGeneratingSeries_iff] at hrat
    obtain ⟨P, Q, hQ0, heq⟩ := hrat
    have hgen_eq : PositiveSystem.generatingSeries g_sp =
        PositiveSystem.generatingSeries g - (Polynomial.C (g 0) : PowerSeries ℝ) := by
      ext t
      rcases t with _ | t
      · simp [g_sp]
      · simp [g_sp]
    rw [PositiveSystem.isRationalGeneratingSeries_iff]
    refine ⟨P - Polynomial.C (g 0) * Q, Q, hQ0, ?_⟩
    rw [hgen_eq, mul_sub, heq, Polynomial.coe_sub, Polynomial.coe_mul,
      mul_comm (Q : PowerSeries ℝ)]
  have hsp_lim : Filter.Tendsto (fun t : ℕ ↦ g_sp t / ρ ^ t) Filter.atTop (nhds a) := by
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have hne : t ≠ 0 := by omega
    simp [g_sp, hne]
  have hsp_pos : g_sp ∈ intPosSet :=
    thm_pos_real hsp_nonneg hsp_rat hρ0 hρ1 ⟨a, ha, hsp_lim⟩
  obtain ⟨_, n, S, hS_nonneg, hS_imp⟩ := (thm_in_pos g_sp).mp hsp_pos
  rw [PositiveSystem.isEntrywiseNonneg_iff] at hS_nonneg
  let S_full : PositiveSystem.LinearStateSpace n :=
    { A := S.A
      b := S.b
      c := S.c
      d := g 0
      hn := S.hn }
  have hS_full_nonneg : PositiveSystem.IsEntrywiseNonneg S_full := by
    rw [PositiveSystem.isEntrywiseNonneg_iff]
    exact ⟨hS_nonneg.1, hS_nonneg.2.1, hS_nonneg.2.2.1, hg_nonneg 0⟩
  have hS_full_imp : S_full.impulseResponse = g := by
    ext t
    rcases t with _ | t
    · simp [S_full]
    · have hsucc := congrFun hS_imp (t + 1)
      simpa [S_full, PositiveSystem.LinearStateSpace.impulseResponse_succ, g_sp] using hsucc
  exact (thm_in_pos g).mpr ⟨hg_l1, n, S_full, hS_full_nonneg, hS_full_imp⟩

/-- The union $\mathscr{P}_{(0,1)} = \bigcup_{\rho \in (0, 1)} \mathscr{P}_\rho$ is contained in
the internally positive cone $\mathscr{P}$. -/
theorem unionSimpleDomPoleSet_subset_intPosSet : unionSimpleDomPoleSet ⊆ intPosSet := by
  intro g hg
  rw [mem_unionSimpleDomPoleSet_iff] at hg
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hgρ⟩ := hg
  exact cor_dom_pole_simple hρ0 hρ1 hgρ

/-- Quantitative $\ell^p$ density of $\mathscr{P}_{(0,1)}$ in $\mathscr{P}$ for every
$p \in [1, \infty]$: for any $g \in \mathscr{P}$ and $\varepsilon > 0$, adding a small dominant
geometric mode $a \rho^t$ with $0 < a < (1 - \rho) \varepsilon$ yields
$g_\varepsilon \in \mathscr{P}_\rho \subseteq \mathscr{P}_{(0,1)}$ within $\ell^p$-distance
$\varepsilon$ of $g$. -/
theorem thm_denseness_IP_EP {g : ℕ → ℝ} (hg : g ∈ intPosSet) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ a : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < a ∧
      synthesizedImpulse ρ a g ∈ simpleDomPoleSet ρ ∧
      synthesizedImpulse ρ a g ∈ unionSimpleDomPoleSet ∧
      ∃ hlp : Memℓp (synthesizedImpulse ρ a g - g) p,
        ‖(⟨synthesizedImpulse ρ a g - g, hlp⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖ < ε := by
  have hg_pos : PositiveSystem.IsInternallyPositive g := mem_intPosSet_iff.mp hg
  obtain ⟨r, _, hr0, hr1, _, _, hr_lim⟩ :=
    PositiveSystem.exists_exponential_bound_of_hasFiniteHankelRank_of_memℓp
      hg_pos.hasFiniteHankelRank hg_pos.mem_l1
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hr_lt : r < ρ := by dsimp [ρ]; linarith
  let a : ℝ := (1 - ρ) * ε / 2
  have ha0 : 0 < a := by
    dsimp [a]
    exact half_pos (mul_pos (sub_pos.mpr hρ1) hε)
  have ha_lt : a < (1 - ρ) * ε := by
    dsimp [a]
    exact half_lt_self (mul_pos (sub_pos.mpr hρ1) hε)
  have hgeom_l1 : Memℓp (geomMode ρ) 1 :=
    memℓp_geomMode (by rw [abs_of_pos hρ0]; exact hρ1)
  have hgeps_eq : synthesizedImpulse ρ a g = g + a • geomMode ρ := by
    ext t
    simp [synthesizedImpulse_apply, geomMode_apply]
  have hgeps_l1 : Memℓp (synthesizedImpulse ρ a g) 1 := by
    rw [hgeps_eq]
    exact hg_pos.mem_l1.add (hgeom_l1.const_smul a)
  have hgeps_nonneg : ∀ t : ℕ, 0 ≤ synthesizedImpulse ρ a g t := fun t ↦ by
    rw [synthesizedImpulse_apply]
    exact add_nonneg (hg_pos.nonneg t) (mul_nonneg ha0.le (pow_nonneg hρ0.le t))
  have hgeps_fhr : PositiveSystem.HasFiniteHankelRank (synthesizedImpulse ρ a g) := by
    rw [hgeps_eq, geomMode_def]
    exact hg_pos.hasFiniteHankelRank.add ((PositiveSystem.hasFiniteHankelRank_pow ρ).smul a)
  have hgeps_lim :
      Filter.Tendsto (fun t : ℕ ↦ synthesizedImpulse ρ a g t / ρ ^ t) Filter.atTop (nhds a) := by
    have hadd : Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t + a) Filter.atTop (nhds (0 + a)) :=
      (hr_lim ρ hr_lt).add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr fun t ↦ ?_
    rw [synthesizedImpulse_apply]
    have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
    field_simp
  have hmem_ρ : synthesizedImpulse ρ a g ∈ simpleDomPoleSet ρ :=
    mem_simpleDomPoleSet_iff.mpr ⟨hgeps_l1, hgeps_nonneg, hgeps_fhr, a, ha0, hgeps_lim⟩
  have hmem_union : synthesizedImpulse ρ a g ∈ unionSimpleDomPoleSet :=
    mem_unionSimpleDomPoleSet_iff.mpr ⟨ρ, ⟨hρ0, hρ1⟩, hmem_ρ⟩
  have hdiff_eq : synthesizedImpulse ρ a g - g = a • geomMode ρ := by
    ext t
    simp [synthesizedImpulse_apply, geomMode_apply]
  have hlp_diff : Memℓp (synthesizedImpulse ρ a g - g) p := by
    rw [hdiff_eq]
    exact (hgeom_l1.of_exponent_ge hp).const_smul a
  refine ⟨ρ, a, hρ0, hρ1, ha0, hmem_ρ, hmem_union, hlp_diff, ?_⟩
  let u_diff : lp (fun _ : ℕ ↦ ℝ) p := ⟨synthesizedImpulse ρ a g - g, hlp_diff⟩
  change ‖u_diff‖ < ε
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [lp.norm_eq_ciSup]
    have hsup_le : (⨆ t : ℕ, ‖u_diff t‖) ≤ a := by
      refine ciSup_le fun t ↦ ?_
      change ‖(synthesizedImpulse ρ a g - g) t‖ ≤ a
      rw [hdiff_eq]
      simp only [Pi.smul_apply, geomMode_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (mul_pos ha0 (pow_pos hρ0 t))]
      exact mul_le_of_le_one_right ha0.le (pow_le_one₀ hρ0.le hρ1.le)
    have h1ρ : (1 - ρ) * ε < ε := mul_lt_of_lt_one_left hε (by linarith)
    exact hsup_le.trans_lt (ha_lt.trans h1ρ)
  · let q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by
      dsimp [q]
      simpa using ENNReal.toReal_mono hp_top hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    rw [lp.norm_eq_tsum_rpow hq0]
    have hterm : (fun t : ℕ ↦ ‖u_diff t‖ ^ q) = fun t : ℕ ↦ a ^ q * (ρ ^ q) ^ t := by
      ext t
      change ‖(synthesizedImpulse ρ a g - g) t‖ ^ q = a ^ q * (ρ ^ q) ^ t
      rw [hdiff_eq]
      simp only [Pi.smul_apply, geomMode_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (mul_pos ha0 (pow_pos hρ0 t))]
      rw [Real.mul_rpow ha0.le (pow_nonneg hρ0.le t), ← Real.rpow_natCast,
        ← Real.rpow_mul hρ0.le, mul_comm (t : ℝ) q, Real.rpow_mul hρ0.le, Real.rpow_natCast]
    have hρq0 : 0 < ρ ^ q := Real.rpow_pos_of_pos hρ0 q
    have hρq1 : ρ ^ q < 1 := Real.rpow_lt_one hρ0.le hρ1 hq0
    have htsum : (∑' t : ℕ, a ^ q * (ρ ^ q) ^ t) = a ^ q * (1 - ρ ^ q)⁻¹ := by
      rw [(summable_geometric_of_lt_one hρq0.le hρq1).tsum_mul_left,
        tsum_geometric_of_lt_one hρq0.le hρq1]
    rw [hterm, htsum]
    have h1sub_pos : 0 < 1 - ρ ^ q := sub_pos.mpr hρq1
    rw [Real.mul_rpow (Real.rpow_nonneg ha0.le q) (inv_nonneg.mpr h1sub_pos.le),
      ← Real.rpow_mul ha0.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
      Real.inv_rpow h1sub_pos.le, ← div_eq_mul_inv]
    have hpow_ineq : (1 - ρ) ^ q ≤ 1 - ρ ^ q := by
      linarith [PositiveSystem.rpow_add_one_sub_rpow_le_one hρ0.le hρ1.le hq1]
    have hdenom_ge : 1 - ρ ≤ (1 - ρ ^ q) ^ (1 / q) := by
      calc
        1 - ρ = ((1 - ρ) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (sub_nonneg.mpr hρ1.le), mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ (1 - ρ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hρ1.le) q) hpow_ineq
            (one_div_nonneg.mpr hq0.le)
    have hdenom_pos : 0 < (1 - ρ ^ q) ^ (1 / q) := Real.rpow_pos_of_pos h1sub_pos (1 / q)
    rw [div_lt_iff₀ hdenom_pos]
    calc
      a < (1 - ρ) * ε := ha_lt
      _ ≤ (1 - ρ ^ q) ^ (1 / q) * ε := mul_le_mul_of_nonneg_right hdenom_ge hε.le
      _ = ε * (1 - ρ ^ q) ^ (1 / q) := mul_comm _ _

/-- Topological $\ell^p$ density ($1 \le p \le \infty$): the simple dominant-pole subset
$\mathscr{P}_{(0,1)}$ is dense in the subspace $\mathscr{P} \subseteq \ell^p(\mathbb{N})$. -/
theorem thm_denseness_IP_EP_dense (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Dense {u : {u : lp (fun _ : ℕ ↦ ℝ) p // (u : ℕ → ℝ) ∈ intPosSet} |
      (u.1 : ℕ → ℝ) ∈ unionSimpleDomPoleSet} := by
  have hp : 1 ≤ p := Fact.out
  rw [Metric.dense_iff]
  rintro ⟨u, hu⟩ ε hε
  obtain ⟨ρ, a, _, _, _, _, hmem_union, hlp_diff, hnorm_lt⟩ := thm_denseness_IP_EP hu hp hε
  have hmem_int : synthesizedImpulse ρ a (u : ℕ → ℝ) ∈ intPosSet :=
    unionSimpleDomPoleSet_subset_intPosSet hmem_union
  have hmem_lp : Memℓp (synthesizedImpulse ρ a (u : ℕ → ℝ)) p :=
    (mem_intPosSet_iff.mp hmem_int).mem_l1.of_exponent_ge hp
  let v_lp : lp (fun _ : ℕ ↦ ℝ) p := ⟨synthesizedImpulse ρ a (u : ℕ → ℝ), hmem_lp⟩
  let v : {w : lp (fun _ : ℕ ↦ ℝ) p // (w : ℕ → ℝ) ∈ intPosSet} := ⟨v_lp, hmem_int⟩
  refine ⟨v, ?_, hmem_union⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  have hsub_eq : v.1 - u =
      (⟨synthesizedImpulse ρ a (u : ℕ → ℝ) - (u : ℕ → ℝ), hlp_diff⟩ : lp (fun _ : ℕ ↦ ℝ) p) := by
    ext t; rfl
  rwa [hsub_eq]

/-- Closure equality in $\ell^p(\mathbb{N})$ ($1 \le p \le \infty$): the $\ell^p$-closures of
$\mathscr{P}_{(0,1)}$ and $\mathscr{P}$ coincide. -/
theorem closure_unionSimpleDomPoleSet_lp_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    closure {u : lp (fun _ : ℕ ↦ ℝ) p | (u : ℕ → ℝ) ∈ unionSimpleDomPoleSet} =
      closure {u : lp (fun _ : ℕ ↦ ℝ) p | (u : ℕ → ℝ) ∈ intPosSet} := by
  have hp : 1 ≤ p := Fact.out
  refine le_antisymm (closure_mono fun u hu ↦ unionSimpleDomPoleSet_subset_intPosSet hu) ?_
  refine closure_minimal ?_ isClosed_closure
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ρ, a, _, _, _, _, hmem_union, hlp_diff, hnorm_lt⟩ := thm_denseness_IP_EP hu hp hε
  have hmem_int : synthesizedImpulse ρ a (u : ℕ → ℝ) ∈ intPosSet :=
    unionSimpleDomPoleSet_subset_intPosSet hmem_union
  have hmem_lp : Memℓp (synthesizedImpulse ρ a (u : ℕ → ℝ)) p :=
    (mem_intPosSet_iff.mp hmem_int).mem_l1.of_exponent_ge hp
  let v_lp : lp (fun _ : ℕ ↦ ℝ) p := ⟨synthesizedImpulse ρ a (u : ℕ → ℝ), hmem_lp⟩
  refine ⟨v_lp, hmem_union, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsub_eq : v_lp - u =
      (⟨synthesizedImpulse ρ a (u : ℕ → ℝ) - (u : ℕ → ℝ), hlp_diff⟩ : lp (fun _ : ℕ ↦ ℝ) p) := by
    ext t; rfl
  rwa [hsub_eq]

/-! ### 5. Sequence RKHS Characterization and Regularized Identification Guarantee -/

/-- Sequence RKHS existence and stability theorem: for any Mercer kernel
$K : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$, `RKHS.SeqRKHS K hK.posSemidef` is a sequence
RKHS containing all kernel sections $K_t$, satisfying the reproducing property
$\langle g, K_t \rangle = g_t$, and lying inside $\ell^1(\mathbb{N})$ if and only if $K$ is a
stable kernel. -/
theorem thm_kernel_to_RKHS_def {K : ℕ → ℕ → ℝ} (hK : RKHS.IsMercerKernel K) :
    RKHS.IsSeqRKHS K (RKHS.SeqRKHS K hK.posSemidef) ∧
      (∀ t : ℕ, (RKHS.seqKerFun (RKHS.SeqRKHS K hK.posSemidef) t : ℕ → ℝ) =
        RKHS.kernelSection K t) ∧
      (∀ (g : RKHS.SeqRKHS K hK.posSemidef) (t : ℕ),
        ⟪g, RKHS.seqKerFun (RKHS.SeqRKHS K hK.posSemidef) t⟫_ℝ = g t) ∧
      ((∀ g : RKHS.SeqRKHS K hK.posSemidef, Memℓp (g : ℕ → ℝ) 1) ↔ RKHS.IsStableKernel K) := by
  have hseq := RKHS.isSeqRKHS_seqRKHS hK.posSemidef
  refine ⟨hseq, fun t ↦ ?_, fun g t ↦ RKHS.inner_seqKerFun g t,
    RKHS.isStableKernel_iff_memℓp_one hK hseq⟩
  ext s
  rw [RKHS.seqKerFun_apply hseq, RKHS.kernelSection_apply]

/-- Isometric uniqueness and polymorphic stability equivalence for any sequence RKHS $H$ associated
with a Mercer kernel $K$. -/
theorem thm_kernel_to_RKHS_unique {K : ℕ → ℕ → ℝ} (hK : RKHS.IsMercerKernel K)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) :
    (∃! e : H ≃ₗᵢ[ℝ] RKHS.SeqRKHS K hK.posSemidef, ∀ (f : H) (t : ℕ), e f t = f t) ∧
      ((∀ g : H, Memℓp (g : ℕ → ℝ) 1) ↔ RKHS.IsStableKernel K) := by
  refine ⟨⟨RKHS.seqRKHSEquiv hK.posSemidef hKH,
    fun f t ↦ RKHS.seqRKHSEquiv_apply hK.posSemidef hKH f t, ?_⟩,
    RKHS.isStableKernel_iff_memℓp_one hK hKH⟩
  intro e he
  ext f : 1
  exact RKHS.ext fun t ↦ (he f t).trans (RKHS.seqRKHSEquiv_apply hK.posSemidef hKH f t).symm

/-- Cauchy--Schwarz exponential decay bound $|h_t| \le \sqrt{C} \|h\|_H \rho_{\mathrm{d}}^t$ for
every $h \in H$ when $|K(t, t)| \le C \rho_{\mathrm{d}}^{2t}$. -/
theorem rkhs_abs_apply_le_sqrt_mul_norm_mul_pow {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {C ρ_d : ℝ} (hC : 0 ≤ C) (hρd : 0 ≤ ρ_d)
    (hdom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (h : H) (t : ℕ) :
    |h t| ≤ Real.sqrt C * ‖h‖ * ρ_d ^ t := by
  have hK_nonneg : 0 ≤ K t t := by
    rw [← RKHS.norm_sq_seqKerFun hKH t]
    exact sq_nonneg _
  have hK_le : K t t ≤ C * (ρ_d ^ t) ^ 2 := by
    calc
      K t t ≤ |K t t| := le_abs_self _
      _ ≤ C * ρ_d ^ (2 * t) := hdom t
      _ = C * (ρ_d ^ t) ^ 2 := by rw [mul_comm 2 t, pow_mul]
  have hsqrt_le : Real.sqrt (K t t) ≤ Real.sqrt C * ρ_d ^ t := by
    calc
      Real.sqrt (K t t) ≤ Real.sqrt (C * (ρ_d ^ t) ^ 2) := Real.sqrt_le_sqrt hK_le
      _ = Real.sqrt C * Real.sqrt ((ρ_d ^ t) ^ 2) := Real.sqrt_mul hC _
      _ = Real.sqrt C * ρ_d ^ t := by rw [Real.sqrt_sq (pow_nonneg hρd t)]
  calc
    |h t| = |⟪RKHS.seqKerFun H t, h⟫_ℝ| := by rw [RKHS.seqKerFun_inner]
    _ ≤ ‖RKHS.seqKerFun H t‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ = Real.sqrt (K t t) * ‖h‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (RKHS.seqKerFun H t)), RKHS.norm_sq_seqKerFun hKH t]
    _ ≤ (Real.sqrt C * ρ_d ^ t) * ‖h‖ := mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg h)
    _ = Real.sqrt C * ‖h‖ * ρ_d ^ t := by ring

/-- Subdominant asymptotic decay $\lim_{t \to \infty} h_t / \rho^t = 0$ for every $h \in H$ under
`KernelDominated K ρ`. -/
theorem rkhs_tendsto_div_pow_zero {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {ρ : ℝ} (hdom : KernelDominated K ρ) (h : H) :
    Filter.Tendsto (fun t : ℕ ↦ (h : ℕ → ℝ) t / ρ ^ t) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, ρ_d, hρd0, hρd_lt, hK_dom⟩ := kernelDominated_iff.mp hdom
  have hρ0 : 0 < ρ := hρd0.trans hρd_lt
  have hratio0 : 0 ≤ ρ_d / ρ := div_nonneg hρd0.le hρ0.le
  have hratio1 : ρ_d / ρ < 1 := (div_lt_one hρ0).mpr hρd_lt
  have hupper : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt C * ‖h‖ * (ρ_d / ρ) ^ t)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul (Real.sqrt C * ‖h‖)
  refine squeeze_zero_norm (fun t ↦ ?_) hupper
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρ0 t), div_pow]
  calc
    |(h : ℕ → ℝ) t| / ρ ^ t
      ≤ Real.sqrt C * ‖h‖ * ρ_d ^ t / ρ ^ t :=
        div_le_div_of_nonneg_right
          (rkhs_abs_apply_le_sqrt_mul_norm_mul_pow hKH hC hρd0.le hK_dom h t) (pow_nonneg hρ0.le t)
    _ = Real.sqrt C * ‖h‖ * (ρ_d ^ t / ρ ^ t) := mul_div_assoc _ _ _

/-- Under `KernelDominated K ρ` with $\rho < 1$, every element $h \in H$ belongs to
$\ell^1(\mathbb{N})$. -/
theorem rkhs_memℓp_one_of_kernelDominated {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {ρ : ℝ} (hρ1 : ρ < 1) (hdom : KernelDominated K ρ) (h : H) :
    Memℓp (h : ℕ → ℝ) 1 := by
  obtain ⟨C, hC, ρ_d, hρd0, hρd_lt, hK_dom⟩ := kernelDominated_iff.mp hdom
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hρd1 : ρ_d < 1 := hρd_lt.trans hρ1
  have hgeom : Summable fun t : ℕ ↦ Real.sqrt C * ‖h‖ * ρ_d ^ t :=
    (summable_geometric_of_lt_one hρd0.le hρd1).mul_left (Real.sqrt C * ‖h‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hgeom
  simpa [Real.norm_eq_abs] using
    rkhs_abs_apply_le_sqrt_mul_norm_mul_pow hKH hC hρd0.le hK_dom h t

/-- Any feasible pair $(a, h)$ of the finite-Hankel-rank regularized identification problem
(`augPair a h ∈ allPositivitySet ρ a_min` and `h ∈ finiteRankSubspaceSet H`) produces a synthesized
impulse response $g_t = h_t + a \rho^t$ in $\mathscr{P}_\rho \subseteq \mathscr{P}$. -/
theorem thm_opt_h_rank_of_feasible {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {ρ a_min a : ℝ} {h : H} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hamin : 0 < a_min) (hdom : KernelDominated K ρ)
    (hpos : augPair a h ∈ allPositivitySet ρ a_min) (hfhr : h ∈ finiteRankSubspaceSet H) :
    synthesizedImpulse ρ a (h : ℕ → ℝ) ∈ simpleDomPoleSet ρ ∧
      synthesizedImpulse ρ a (h : ℕ → ℝ) ∈ intPosSet := by
  rw [mem_allPositivitySet_iff] at hpos
  simp only [augSnd_augPair, augFst_augPair] at hpos
  rw [mem_finiteRankSubspaceSet_iff] at hfhr
  have ha0 : 0 < a := hamin.trans_le hpos.2
  have hh_l1 : Memℓp (h : ℕ → ℝ) 1 := rkhs_memℓp_one_of_kernelDominated hKH hρ1 hdom h
  have hgeom_l1 : Memℓp (geomMode ρ) 1 :=
    memℓp_geomMode (by rw [abs_of_pos hρ0]; exact hρ1)
  have hsynth_eq : synthesizedImpulse ρ a (h : ℕ → ℝ) = (h : ℕ → ℝ) + a • geomMode ρ := by
    ext t
    simp [synthesizedImpulse_apply, geomMode_apply]
  have hg_l1 : Memℓp (synthesizedImpulse ρ a (h : ℕ → ℝ)) 1 := by
    rw [hsynth_eq]
    exact hh_l1.add (hgeom_l1.const_smul a)
  have hg_nonneg : ∀ t : ℕ, 0 ≤ synthesizedImpulse ρ a (h : ℕ → ℝ) t := fun t ↦ by
    rw [synthesizedImpulse_apply]
    exact hpos.1 t
  have hg_fhr : PositiveSystem.HasFiniteHankelRank (synthesizedImpulse ρ a (h : ℕ → ℝ)) := by
    rw [hsynth_eq, geomMode_def]
    exact hfhr.add ((PositiveSystem.hasFiniteHankelRank_pow ρ).smul a)
  have hg_lim : Filter.Tendsto
      (fun t : ℕ ↦ synthesizedImpulse ρ a (h : ℕ → ℝ) t / ρ ^ t) Filter.atTop (nhds a) := by
    have hadd : Filter.Tendsto (fun t : ℕ ↦ (h : ℕ → ℝ) t / ρ ^ t + a)
        Filter.atTop (nhds (0 + a)) :=
      (rkhs_tendsto_div_pow_zero hKH hdom h).add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr fun t ↦ ?_
    rw [synthesizedImpulse_apply]
    have hpow_ne : ρ ^ t ≠ 0 := pow_ne_zero t hρ0.ne'
    field_simp
  have hmem_dom : synthesizedImpulse ρ a (h : ℕ → ℝ) ∈ simpleDomPoleSet ρ :=
    mem_simpleDomPoleSet_iff.mpr ⟨hg_l1, hg_nonneg, hg_fhr, a, ha0, hg_lim⟩
  exact ⟨hmem_dom, cor_dom_pole_simple hρ0 hρ1 hmem_dom⟩

/-- Every minimizer $(a, h)$ of the extended-real regularized finite-Hankel-rank objective `J_F`
yields an internally positive synthesized impulse response $g_t = h_t + a \rho^t$ belonging to
$\mathscr{P}_\rho \subseteq \mathscr{P}$. -/
theorem thm_opt_h_rank {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam a : ℝ} {h : H}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hamin : 0 < a_min) (hdom : KernelDominated K ρ)
    (hmin : IsMinOn (J_F D ρ a_min lam) Set.univ (augPair a h)) :
    synthesizedImpulse ρ a (h : ℕ → ℝ) ∈ simpleDomPoleSet ρ ∧
      synthesizedImpulse ρ a (h : ℕ → ℝ) ∈ intPosSet := by
  have hw_pos : augPair a_min (0 : H) ∈ allPositivitySet ρ a_min := by
    rw [mem_allPositivitySet_iff]
    simp only [augSnd_augPair, augFst_augPair, RKHS.coe_zero, Pi.zero_apply, zero_add]
    exact ⟨fun s ↦ mul_nonneg hamin.le (pow_nonneg hρ0.le s), le_rfl⟩
  have hw_fhr : (0 : H) ∈ finiteRankSubspaceSet H := by
    rw [mem_finiteRankSubspaceSet_iff, RKHS.coe_zero]
    exact PositiveSystem.HasFiniteHankelRank.zero
  have hw_lt_top : J_F D ρ a_min lam (augPair a_min (0 : H)) < ⊤ := by
    rw [J_F_def, augFst_augPair, augSnd_augPair, indicatorWithTop_of_mem hw_pos,
      indicatorWithTop_of_mem hw_fhr, add_zero, add_zero]
    exact WithTop.coe_lt_top _
  have hlt_top : J_F D ρ a_min lam (augPair a h) < ⊤ :=
    (hmin (Set.mem_univ (augPair a_min (0 : H)))).trans_lt hw_lt_top
  have hpos : augPair a h ∈ allPositivitySet ρ a_min := by
    by_contra hnot
    rw [J_F_def, indicatorWithTop_of_notMem hnot, WithTop.add_top, WithTop.top_add] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  have hfhr : h ∈ finiteRankSubspaceSet H := by
    by_contra hnot
    rw [J_F_def, augSnd_augPair, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  exact thm_opt_h_rank_of_feasible hKH hρ0 hρ1 hamin hdom hpos hfhr

/-- Under `KernelDominated K ρ` with $\rho \in (0, 1)$, the empirical loss term
$\mathcal{E}_\rho(a, h)$ equals the sum of squared output prediction errors of the synthesized
impulse response $g_t = h_t + a \rho^t$. -/
theorem rem_empiricalLoss_synthesized {K : ℕ → ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D)
    (hu : PositiveSystem.IsBoundedInput D.u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdom : KernelDominated K ρ) (a : ℝ) (h : H) :
    empiricalLoss D ρ a (h : ℕ → ℝ) =
      ∑ i : Fin n_D,
        (D.y i -
          PositiveSystem.causalReadoutSeq D.u (D.t i) (synthesizedImpulse ρ a (h : ℕ → ℝ))) ^ 2 :=
  empiricalLoss_eq_sum_sq_synthesized D hu (by rw [abs_of_pos hρ0]; exact hρ1) a
    (rkhs_memℓp_one_of_kernelDominated hKH hρ1 hdom h)

/-! ### 6. Monte Carlo Benchmark System -/

/-- Benchmark impulse response $g_t = \rho^t (1 + \beta^t \cos(2\pi \omega t))$ with dominant pole
$\rho$ and damped oscillatory mode at decay factor $\rho \beta$ and frequency $\omega$. -/
noncomputable def monteCarloImpulse (ρ β ω : ℝ) (t : ℕ) : ℝ :=
  ρ ^ t * (1 + β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)))

/-- Function-level definitional identity for `monteCarloImpulse`. -/
theorem monteCarloImpulse_def (ρ β ω : ℝ) :
    monteCarloImpulse ρ β ω =
      fun t : ℕ ↦ ρ ^ t * (1 + β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))) := by rfl

/-- Pointwise evaluation of `monteCarloImpulse`. -/
@[simp]
lemma monteCarloImpulse_apply (ρ β ω : ℝ) (t : ℕ) :
    monteCarloImpulse ρ β ω t =
      ρ ^ t * (1 + β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))) := by rfl

/-- Entrywise nonnegativity of `monteCarloImpulse ρ β ω` for $\rho \ge 0$ and $\beta \in [0, 1]$. -/
theorem monteCarloImpulse_nonneg {ρ β : ℝ} (hρ0 : 0 ≤ ρ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ω : ℝ) (t : ℕ) :
    0 ≤ monteCarloImpulse ρ β ω t := by
  rw [monteCarloImpulse_apply]
  refine mul_nonneg (pow_nonneg hρ0 t) ?_
  have hpow_le : β ^ t ≤ 1 := pow_le_one₀ hβ0 hβ1
  have hcos_ge : -1 ≤ Real.cos (2 * Real.pi * ω * (t : ℝ)) :=
    Real.neg_one_le_cos (2 * Real.pi * ω * (t : ℝ))
  have hprod_ge : -(β ^ t) ≤ β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hcos_ge (pow_nonneg hβ0 t)
    linarith
  linarith

/-- Rational generating-series identity for `monteCarloImpulse ρ β ω`, clearing denominators in
$\Phi_g(X) = \frac{1}{1 - \rho X} + \frac{1 - \rho \beta \cos(2\pi \omega) X}{1 - 2 \rho \beta
\cos(2\pi \omega) X + \rho^2 \beta^2 X^2}$. -/
theorem monteCarloImpulse_generatingSeries_eq (ρ β ω : ℝ) :
    (((1 - Polynomial.C ρ * Polynomial.X) *
        (1 - Polynomial.C (2 * ρ * β * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (ρ ^ 2 * β ^ 2) * Polynomial.X ^ 2) : Polynomial ℝ) : PowerSeries ℝ) *
      PositiveSystem.generatingSeries (monteCarloImpulse ρ β ω) =
    (((1 - Polynomial.C (2 * ρ * β * Real.cos (2 * Real.pi * ω)) * Polynomial.X +
          Polynomial.C (ρ ^ 2 * β ^ 2) * Polynomial.X ^ 2) +
        (1 - Polynomial.C ρ * Polynomial.X) *
          (1 - Polynomial.C (ρ * β * Real.cos (2 * Real.pi * ω)) * Polynomial.X) :
        Polynomial ℝ) : PowerSeries ℝ) := by
  have hsplit : monteCarloImpulse ρ β ω =
      geomMode ρ + fun t : ℕ ↦ (ρ * β) ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)) := by
    ext t
    simp [monteCarloImpulse_apply, geomMode_apply, mul_pow]
    ring
  have h2 : 2 * ρ * β = 2 * (ρ * β) := by ring
  have hsq : ρ ^ 2 * β ^ 2 = (ρ * β) ^ 2 := by ring
  rw [hsplit, h2, hsq, geom_add_dampedCosine_generatingSeries_eq ρ (ρ * β) ω]

/-- Finite Hankel rank of `monteCarloImpulse ρ β ω` for all parameters $\rho, \beta, \omega \in
\mathbb{R}$. -/
theorem hasFiniteHankelRank_monteCarloImpulse (ρ β ω : ℝ) :
    PositiveSystem.HasFiniteHankelRank (monteCarloImpulse ρ β ω) := by
  rw [PositiveSystem.hasFiniteHankelRank_iff_isRationalGeneratingSeries,
    PositiveSystem.isRationalGeneratingSeries_iff]
  refine ⟨_, _, ?_, monteCarloImpulse_generatingSeries_eq ρ β ω⟩
  rw [Polynomial.mul_coeff_zero]
  simp

/-- For $\rho \in (0, 1)$, $\beta \in (0, 1)$, and any $\omega \in \mathbb{R}$, the benchmark
impulse response `monteCarloImpulse ρ β ω` belongs to the simple dominant-pole cone
$\mathscr{P}_\rho$. -/
theorem monteCarloImpulse_mem_simpleDomPoleSet {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ω : ℝ) :
    monteCarloImpulse ρ β ω ∈ simpleDomPoleSet ρ := by
  rw [mem_simpleDomPoleSet_iff]
  have hnonneg : ∀ t : ℕ, 0 ≤ monteCarloImpulse ρ β ω t :=
    monteCarloImpulse_nonneg hρ0.le hβ0.le hβ1.le ω
  have hl1 : Memℓp (monteCarloImpulse ρ β ω) 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    have hgeom : Summable fun t : ℕ ↦ 2 * ρ ^ t :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hgeom
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (hnonneg t), monteCarloImpulse_apply]
    have hcos_le : β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)) ≤ 1 := by
      calc
        β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ))
          ≤ β ^ t * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (pow_nonneg hβ0.le t)
        _ ≤ 1 := by simpa using pow_le_one₀ hβ0.le hβ1.le
    calc
      ρ ^ t * (1 + β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)))
        ≤ ρ ^ t * 2 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0.le t)
      _ = 2 * ρ ^ t := mul_comm _ _
  refine ⟨hl1, hnonneg, hasFiniteHankelRank_monteCarloImpulse ρ β ω, 1, zero_lt_one, ?_⟩
  have hdamped_zero :
      Filter.Tendsto (fun t : ℕ ↦ β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hβ0 t)]
    exact mul_le_of_le_one_right (pow_nonneg hβ0.le t) (Real.abs_cos_le_one _)
  have hlim1 :
      Filter.Tendsto (fun t : ℕ ↦ 1 + β ^ t * Real.cos (2 * Real.pi * ω * (t : ℝ)))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdamped_zero
  refine hlim1.congr fun t ↦ ?_
  rw [monteCarloImpulse_apply, mul_div_cancel_left₀ _ (pow_ne_zero t hρ0.ne')]

/-- For $\rho \in (0, 1)$, $\beta \in (0, 1)$, and any $\omega \in \mathbb{R}$, the benchmark
impulse response `monteCarloImpulse ρ β ω` is internally positive ($\mathscr{P}$). -/
theorem monteCarloImpulse_mem_intPosSet {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (ω : ℝ) :
    monteCarloImpulse ρ β ω ∈ intPosSet :=
  cor_dom_pole_simple hρ0 hρ1 (monteCarloImpulse_mem_simpleDomPoleSet hρ0 hρ1 hβ0 hβ1 ω)

/-- Concrete Monte Carlo simulation configuration $\rho = 0.98$, $\beta = 0.92$, and
$\omega = \pi^2 / 10$ belongs to $\mathscr{P}_{0.98} \subseteq \mathscr{P}$. -/
theorem monteCarloBenchmark_simulation_mem_intPosSet :
    monteCarloImpulse (98 / 100) (92 / 100) (Real.pi ^ 2 / 10) ∈ simpleDomPoleSet (98 / 100) ∧
      monteCarloImpulse (98 / 100) (92 / 100) (Real.pi ^ 2 / 10) ∈ intPosSet :=
  ⟨monteCarloImpulse_mem_simpleDomPoleSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.pi ^ 2 / 10),
   monteCarloImpulse_mem_intPosSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.pi ^ 2 / 10)⟩

end Papers.arxiv_2111_00407
