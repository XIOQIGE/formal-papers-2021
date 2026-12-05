module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Sequential Anomaly Detection under Sampling Constraints: Problem Formulation

Foundational definitions and structural lemmas for Sections 1 and 2 of Aristomenis Tsopelakos
and Georgios Fellouris, *Sequential anomaly detection under sampling constraints*
(`arXiv:2111.09989`), covering exponential decay, asymptotic comparisons, the multi-source
problem specification (and density constructor), uniform `(0, 1)` randomization, abstract and
canonical observation spaces, sampling rules, the filtration `ℱ_n^R`, stopping and decision rules,
error and sampling constraints, and first-order asymptotic optimality.

## Main declarations

* Exponential decay & asymptotics: `IsExpDecaying`, `asympFilter`, `arbitraryAsympFilter`,
  `asympRateFilter`, `AsympLe`, `AsympGe`, `AsympEq`, and algebraic/order closure lemmas.
* Problem & spaces: `AnomalyProblem`, `AnomalyProblem.ofDensities`, `uniformUnitMeasure`,
  `AnomalySpace`, `CanonicalOmega`, `canonicalSpace`.
* Sampling, stopping, decisions, and optimality: `samplingSigma`, `preObsSigma`, `IsSamplingRule`,
  `samplingFiltration`, `indep_step_samplingFiltration`, `sampleCount`, `sampleFreq`,
  `stoppedSampleCount`, `IsStoppingRule`, `IsDecisionRule`, `SatisfiesErrorConstraints`,
  `SatisfiesSamplingConstraint`, `SatisfiesCondSamplingConstraint`, `optimalExpectedTimeENNReal`,
  `optimalExpectedTime`, `IsAsymptoticallyOptimalUnder`, `IsAsymptoticallyOptimal`.

## Source correspondence

* `arxiv.tex`: Section 1 (`\label{sec:Intro}`, lines 152–155) and
  Section 2 (`\label{sec:formul}`, lines 157–212; `\label{KL}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_09989

/-! ### Exponential decay and asymptotic comparison relations -/

section Asymptotics

/-- A sequence `a : ℕ → ℝ` is exponentially decaying if there exist `c > 0` and `d > 0` such
that `a n ≤ c * exp (-d * n)` for all `n ≥ 1`. -/
def IsExpDecaying (a : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → a n ≤ c * Real.exp (-d * (n : ℝ))

/-- Definitional unfolding of `IsExpDecaying`. -/
theorem isExpDecaying_def (a : ℕ → ℝ) : IsExpDecaying a =
    (∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → a n ≤ c * Real.exp (-d * (n : ℝ))) := rfl

/-- Characterization of `IsExpDecaying`. -/
theorem isExpDecaying_iff {a : ℕ → ℝ} : IsExpDecaying a ↔
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → a n ≤ c * Real.exp (-d * (n : ℝ)) := Iff.rfl

/-- The identically zero sequence is exponentially decaying. -/
theorem isExpDecaying_zero : IsExpDecaying (fun _ ↦ (0 : ℝ)) :=
  ⟨1, one_pos, 1, one_pos, fun _ _ ↦ by positivity⟩

/-- Domination by an exponentially decaying sequence preserves exponential decay. -/
theorem IsExpDecaying.mono {a b : ℕ → ℝ} (hb : IsExpDecaying b)
    (hab : ∀ n : ℕ, 1 ≤ n → a n ≤ b n) : IsExpDecaying a := by
  rcases hb with ⟨c, hc, d, hd, hbd⟩
  exact ⟨c, hc, d, hd, fun n hn ↦ (hab n hn).trans (hbd n hn)⟩

/-- Exponential decay is closed under pointwise addition. -/
theorem IsExpDecaying.add {a b : ℕ → ℝ} (ha : IsExpDecaying a) (hb : IsExpDecaying b) :
    IsExpDecaying (fun n ↦ a n + b n) := by
  rcases ha with ⟨c₁, hc₁, d₁, hd₁, h₁⟩
  rcases hb with ⟨c₂, hc₂, d₂, hd₂, h₂⟩
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, min d₁ d₂, lt_min hd₁ hd₂, fun n hn ↦ ?_⟩
  have he₁ := Real.exp_le_exp.mpr (by nlinarith [min_le_left d₁ d₂] : -d₁ * n ≤ -(min d₁ d₂) * n)
  have he₂ := Real.exp_le_exp.mpr (by nlinarith [min_le_right d₁ d₂] : -d₂ * n ≤ -(min d₁ d₂) * n)
  calc a n + b n ≤ c₁ * Real.exp (-d₁ * n) + c₂ * Real.exp (-d₂ * n) :=
        add_le_add (h₁ n hn) (h₂ n hn)
    _ ≤ (c₁ + c₂) * Real.exp (-(min d₁ d₂) * n) := by rw [add_mul]; gcongr

/-- Multiplying an exponentially decaying sequence on the right by a nonnegative constant preserves
exponential decay. -/
theorem IsExpDecaying.mul_const {a : ℕ → ℝ} (ha : IsExpDecaying a) {C : ℝ} (hC : 0 ≤ C) :
    IsExpDecaying (fun n ↦ a n * C) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · simpa using isExpDecaying_zero
  · rcases ha with ⟨c, hc, d, hd, h⟩
    refine ⟨c * C, mul_pos hc hCpos, d, hd, fun n hn ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (h n hn) hC).trans_eq (by ring)

/-- Multiplying an exponentially decaying sequence on the left by a nonnegative constant preserves
exponential decay. -/
theorem IsExpDecaying.const_mul {a : ℕ → ℝ} (ha : IsExpDecaying a) {C : ℝ} (hC : 0 ≤ C) :
    IsExpDecaying (fun n ↦ C * a n) := by
  simpa [mul_comm] using ha.mul_const hC

/-- A finite sum of exponentially decaying sequences is exponentially decaying. -/
theorem isExpDecaying_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, IsExpDecaying (f i)) : IsExpDecaying (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isExpDecaying_zero
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A nonnegative exponentially decaying sequence is summable. -/
theorem IsExpDecaying.summable {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha : IsExpDecaying a) :
    Summable a := by
  rcases ha with ⟨c, hc, d, hd, h⟩
  have hgeom : Summable (fun n : ℕ ↦ c * (Real.exp (-d)) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left c).comp_injective Nat.succ_injective
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun m ↦ ha_nn (m + 1))
    (fun m ↦ (h (m + 1) (Nat.le_add_left 1 m)).trans_eq ?_) hgeom)
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- If `(a_n)` is nonnegative and exponentially decaying and `ζ ∈ (0, 1]`, then the tail sum
sequence `n ↦ ∑' m, a (m + ⌈ζ * n⌉)` is also exponentially decaying. -/
theorem IsExpDecaying.tsum_tail {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha : IsExpDecaying a)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioc (0 : ℝ) 1) :
    IsExpDecaying (fun n ↦ ∑' m : ℕ, a (m + Nat.ceil (ζ * n))) := by
  have hsum : Summable a := ha.summable ha_nn
  rcases ha with ⟨c, hc, d, hd, h⟩
  have hq_lt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  refine ⟨c / (1 - Real.exp (-d)), div_pos hc (sub_pos.mpr hq_lt), d * ζ, mul_pos hd hζ.1,
    fun n hn ↦ ?_⟩
  have hceil_pos : 1 ≤ Nat.ceil (ζ * n) := Nat.ceil_pos.mpr (mul_pos hζ.1 (by positivity))
  have hshift := (summable_nat_add_iff (Nat.ceil (ζ * n))).mpr hsum
  have hbound := (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left
    (c * Real.exp (-d * (Nat.ceil (ζ * n) : ℝ)))
  calc ∑' m : ℕ, a (m + Nat.ceil (ζ * n))
      ≤ ∑' m : ℕ, c * Real.exp (-d * (Nat.ceil (ζ * n) : ℝ)) * (Real.exp (-d)) ^ m := by
        refine hshift.tsum_le_tsum (fun m ↦ (h _ ((Nat.le_add_left _ _).trans' hceil_pos)).trans_eq
          ?_) hbound
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    _ = (c / (1 - Real.exp (-d))) * Real.exp (-d * (Nat.ceil (ζ * n) : ℝ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt]; ring
    _ ≤ (c / (1 - Real.exp (-d))) * Real.exp (-(d * ζ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil (ζ * (n : ℝ))]))
          (div_pos hc (sub_pos.mpr hq_lt)).le

/-- Any sequence of the form `n ↦ C * n * exp (-d * n)` with `d > 0` is exponentially decaying. -/
theorem isExpDecaying_nat_mul_exp {C d : ℝ} (hd : 0 < d) :
    IsExpDecaying (fun n : ℕ ↦ C * (n : ℝ) * Real.exp (-d * (n : ℝ))) := by
  by_cases hC : C ≤ 0
  · exact ⟨1, one_pos, 1, one_pos, fun n _ ↦
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (Nat.cast_nonneg n))
        (Real.exp_pos _).le).trans (by positivity)⟩
  · have hCpos : 0 < C := lt_of_not_ge hC
    refine ⟨2 * C / d, by positivity, d / 2, by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hle : (d / 2) * (n : ℝ) ≤ Real.exp ((d / 2) * (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((d / 2) * (n : ℝ))]
    have hn_exp : (n : ℝ) * Real.exp (-(d / 2) * (n : ℝ)) ≤ 2 / d := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left hn_pos.le (by positivity) hle).trans_eq (by field_simp)
    have hsplit : Real.exp (-d * (n : ℝ)) =
        Real.exp (-(d / 2) * (n : ℝ)) * Real.exp (-(d / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc C * (n : ℝ) * Real.exp (-d * (n : ℝ))
        = C * ((n : ℝ) * Real.exp (-(d / 2) * (n : ℝ))) * Real.exp (-(d / 2) * (n : ℝ)) := by
          rw [hsplit]; ring
      _ ≤ C * (2 / d) * Real.exp (-(d / 2) * (n : ℝ)) := by gcongr
      _ = (2 * C / d) * Real.exp (-(d / 2) * (n : ℝ)) := by ring

/-- Any sequence eventually dominated by an exponentially decaying sequence is itself
exponentially decaying. -/
theorem isExpDecaying_of_eventually_le {a b : ℕ → ℝ} (hb : IsExpDecaying b)
    (h : ∀ᶠ n in atTop, a n ≤ b n) : IsExpDecaying a := by
  rw [eventually_atTop] at h; rcases h with ⟨N, hN⟩; rcases hb with ⟨c, hc, d, hd, hbd⟩
  let f : ℕ → ℝ := fun m ↦ max (a m) 0 * Real.exp (d * (m : ℝ))
  let C' : ℝ := c + ∑ m ∈ Finset.range N, f m
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, f m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  refine ⟨C', add_pos_of_pos_of_nonneg hc hsum_nn, d, hd, fun n hn ↦ ?_⟩
  by_cases hNle : N ≤ n
  · exact (hN n hNle).trans ((hbd n hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum_nn) (Real.exp_pos _).le))
  · have hterm₀ : f n ≤ ∑ m ∈ Finset.range N, f m := Finset.single_le_sum (f := f)
      (fun m _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (lt_of_not_ge hNle))
    have hterm : f n ≤ C' := hterm₀.trans (le_add_of_nonneg_left hc.le)
    calc a n ≤ max (a n) 0 := le_max_left _ _
      _ = f n * Real.exp (-d * (n : ℝ)) := by dsimp [f]; rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C' * Real.exp (-d * (n : ℝ)) := mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le

/-- Asymptotic regime filter for `(α, β) → (0+, 0+)` satisfying `|log α| / |log β| → r`. -/
noncomputable def asympFilter (r : ℝ) : Filter (ℝ × ℝ) :=
  ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) ⊓
    Filter.comap (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (𝓝 r)

/-- Unconstrained asymptotic regime filter for `(α, β) → (0+, 0+)`. -/
noncomputable def arbitraryAsympFilter : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))

/-- The filter governing `α, β → 0+`: unconstrained when `l = u` and constrained by
`|log α| / |log β| → r` when `l < u`. -/
noncomputable def asympRateFilter (l u : ℕ) (r : ℝ) : Filter (ℝ × ℝ) :=
  if l = u then arbitraryAsympFilter else asympFilter r

/-- Definitional unfolding of `asympFilter`. -/
theorem asympFilter_def (r : ℝ) : asympFilter r = ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) ⊓
    Filter.comap (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (𝓝 r) := rfl

/-- Definitional unfolding of `arbitraryAsympFilter`. -/
theorem arbitraryAsympFilter_def : arbitraryAsympFilter = (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)) := rfl

/-- Definitional unfolding of `asympRateFilter`. -/
theorem asympRateFilter_def (l u : ℕ) (r : ℝ) :
    asympRateFilter l u r = if l = u then arbitraryAsympFilter else asympFilter r := rfl

@[simp]
theorem asympRateFilter_self (l : ℕ) (r : ℝ) :
    asympRateFilter l l r = arbitraryAsympFilter := ite_eq_left rfl

@[simp]
theorem asympRateFilter_of_ne {l u : ℕ} (h : l ≠ u) (r : ℝ) :
    asympRateFilter l u r = asympFilter r := ite_eq_right h

/-- `asympFilter r` is weaker than `arbitraryAsympFilter`. -/
theorem asympFilter_le_arbitraryAsympFilter (r : ℝ) : asympFilter r ≤ arbitraryAsympFilter :=
  inf_le_left

/-- For every `r > 0`, `asympFilter r` is nontrivial (`NeBot`), witnessed by `β ↦ (β ^ r, β)`. -/
theorem neBot_asympFilter {r : ℝ} (hr : 0 < r) : (asympFilter r).NeBot := by
  have h_tendsto : Tendsto (fun β : ℝ ↦ (β ^ r, β)) (𝓝[>] (0 : ℝ)) (asympFilter r) := by
    rw [asympFilter, tendsto_inf]
    refine ⟨Tendsto.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩) tendsto_id, ?_⟩
    · have hcont := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto
      rw [Real.zero_rpow hr.ne'] at hcont; exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ using Real.rpow_pos_of_pos hβ r
    · rw [tendsto_comap_iff]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      have hlog_ne : Real.log β ≠ 0 := (Real.log_neg hβ.1 hβ.2).ne
      dsimp only [Function.comp_def]
      rw [Real.log_rpow hβ.1, abs_mul, abs_of_pos hr, mul_div_assoc,
        div_self (abs_ne_zero.mpr hlog_ne), mul_one]
  exact h_tendsto.neBot

/-- `arbitraryAsympFilter` is nontrivial (`NeBot`). -/
theorem neBot_arbitraryAsympFilter : arbitraryAsympFilter.NeBot := by
  rw [arbitraryAsympFilter_def]; infer_instance

/-- `asympRateFilter l u r` is nontrivial (`NeBot`) whenever `l = u` or `0 < r`. -/
theorem neBot_asympRateFilter {l u : ℕ} {r : ℝ} (h : l = u ∨ 0 < r) :
    (asympRateFilter l u r).NeBot := by
  by_cases hlu : l = u
  · simpa [hlu] using neBot_arbitraryAsympFilter
  · simp only [asympRateFilter_of_ne hlu]; exact neBot_asympFilter (h.resolve_left hlu)

/-- Asymptotic upper bound `f ≲ g` along `F`: `∀ ε > 0`, eventually `f p ≤ (1 + ε) * g p`. -/
def AsympLe (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ p in F, f p ≤ (1 + ε) * g p

/-- Asymptotic lower bound `f ≳ g` along `F`: `∀ ε > 0`, eventually `(1 - ε) * g p ≤ f p`. -/
def AsympGe (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ p in F, (1 - ε) * g p ≤ f p

/-- First-order asymptotic equivalence `f ~ g` along filter `F`: `f p / g p → 1`. -/
def AsympEq (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) : Prop := Tendsto (fun p ↦ f p / g p) F (𝓝 1)

/-- Definitional unfolding of `AsympLe`. -/
theorem asympLe_def (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) :
    AsympLe f g F = (∀ ε > (0 : ℝ), ∀ᶠ p in F, f p ≤ (1 + ε) * g p) := rfl

/-- Definitional unfolding of `AsympGe`. -/
theorem asympGe_def (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) :
    AsympGe f g F = (∀ ε > (0 : ℝ), ∀ᶠ p in F, (1 - ε) * g p ≤ f p) := rfl

/-- Definitional unfolding of `AsympEq`. -/
theorem asympEq_def (f g : ℝ × ℝ → ℝ) (F : Filter (ℝ × ℝ)) :
    AsympEq f g F = Tendsto (fun p ↦ f p / g p) F (𝓝 1) := rfl

/-- Asymptotic equivalence implies asymptotic upper domination when `g` is eventually
nonnegative. -/
theorem AsympEq.asympLe {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (h : AsympEq f g F) (hg : ∀ᶠ p in F, 0 ≤ g p) : AsympLe f g F := by
  intro ε hε
  filter_upwards [hg, h (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    h (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with p hgp hp1 hp2
  have hgne : g p ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, h0, div_zero] at hp2; norm_num at hp2
  calc f p = (f p / g p) * g p := (div_mul_cancel₀ (f p) hgne).symm
    _ ≤ (1 + ε) * g p := mul_le_mul_of_nonneg_right hp1.le hgp

/-- Asymptotic equivalence implies asymptotic lower domination when `g` is eventually
nonnegative. -/
theorem AsympEq.asympGe {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (h : AsympEq f g F) (hg : ∀ᶠ p in F, 0 ≤ g p) : AsympGe f g F := by
  intro ε hε
  filter_upwards [hg, h (Ioi_mem_nhds (by linarith : 1 - ε < (1 : ℝ))),
    h (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with p hgp hp1 hp2
  have hgne : g p ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, h0, div_zero] at hp2; norm_num at hp2
  calc (1 - ε) * g p ≤ (f p / g p) * g p := mul_le_mul_of_nonneg_right hp1.le hgp
    _ = f p := div_mul_cancel₀ (f p) hgne

/-- Transitivity of `AsympLe` when the right-hand function is eventually nonnegative. -/
theorem AsympLe.trans {f g h : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hfg : AsympLe f g F) (hgh : AsympLe g h F) (hh : ∀ᶠ p in F, 0 ≤ h p) : AsympLe f h F := by
  intro ε hε
  let δ : ℝ := min 1 (ε / 3)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    nlinarith [min_le_left (1 : ℝ) (ε / 3), min_le_right (1 : ℝ) (ε / 3)]
  filter_upwards [hfg δ hδ, hgh δ hδ, hh] with p hp1 hp2 hhp
  calc f p ≤ (1 + δ) * g p := hp1
    _ ≤ (1 + δ) * ((1 + δ) * h p) := mul_le_mul_of_nonneg_left hp2 (by linarith)
    _ = ((1 + δ) * (1 + δ)) * h p := by ring
    _ ≤ (1 + ε) * h p := mul_le_mul_of_nonneg_right hsq hhp

/-- Transitivity of `AsympGe` when the right-hand function is eventually nonnegative. -/
theorem AsympGe.trans {f g h : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hfg : AsympGe f g F) (hgh : AsympGe g h F) (hh : ∀ᶠ p in F, 0 ≤ h p) : AsympGe f h F := by
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have h1δ : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have hsq : 1 - ε ≤ (1 - δ) * (1 - δ) := by nlinarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  filter_upwards [hfg δ hδ, hgh δ hδ, hh] with p hp1 hp2 hhp
  calc (1 - ε) * h p ≤ ((1 - δ) * (1 - δ)) * h p := mul_le_mul_of_nonneg_right hsq hhp
    _ = (1 - δ) * ((1 - δ) * h p) := by ring
    _ ≤ (1 - δ) * g p := mul_le_mul_of_nonneg_left hp2 h1δ
    _ ≤ f p := hp1

/-- Symmetry of asymptotic equivalence `AsympEq`. -/
theorem AsympEq.symm {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)} (h : AsympEq f g F) :
    AsympEq g f F := by
  have hinv : (fun p ↦ g p / f p) = fun p ↦ (f p / g p)⁻¹ := funext fun p ↦ (inv_div _ _).symm
  rw [AsympEq, hinv]; simpa using h.inv₀ one_ne_zero

/-- Transitivity of asymptotic equivalence `AsympEq`. -/
theorem AsympEq.trans {f g h : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hfg : AsympEq f g F) (hgh : AsympEq g h F) : AsympEq f h F := by
  have hprod : Tendsto (fun p ↦ (f p / g p) * (g p / h p)) F (𝓝 (1 * 1)) := hfg.mul hgh
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [hfg (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with p hp
  have hgp : g p ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, h0, div_zero] at hp; norm_num at hp
  exact div_mul_div_cancel₀ hgp

/-- Two-sided asymptotic domination implies asymptotic equivalence when `g` is eventually
strictly positive. -/
theorem asympEq_of_asympLe_of_asympGe {f g : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hle : AsympLe f g F) (hge : AsympGe f g F) (hg : ∀ᶠ p in F, 0 < g p) : AsympEq f g F := by
  rw [AsympEq, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hle (ε / 2) (by positivity), hge (ε / 2) (by positivity), hg] with p hp1 hp2 hgp
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hgp).mpr hp2], by linarith [(div_le_iff₀ hgp).mpr hp1]⟩

/-- Monotonicity of `AsympLe` under filter refinement. -/
theorem AsympLe.mono_filter {f g : ℝ × ℝ → ℝ} {F₁ F₂ : Filter (ℝ × ℝ)}
    (hF : F₁ ≤ F₂) (h : AsympLe f g F₂) : AsympLe f g F₁ :=
  fun ε hε ↦ (h ε hε).filter_mono hF

/-- Monotonicity of `AsympGe` under filter refinement. -/
theorem AsympGe.mono_filter {f g : ℝ × ℝ → ℝ} {F₁ F₂ : Filter (ℝ × ℝ)}
    (hF : F₁ ≤ F₂) (h : AsympGe f g F₂) : AsympGe f g F₁ :=
  fun ε hε ↦ (h ε hε).filter_mono hF

/-- Monotonicity of `AsympEq` under filter refinement. -/
theorem AsympEq.mono_filter {f g : ℝ × ℝ → ℝ} {F₁ F₂ : Filter (ℝ × ℝ)}
    (hF : F₁ ≤ F₂) (h : AsympEq f g F₂) : AsympEq f g F₁ :=
  h.mono_left hF

end Asymptotics

/-! ### Multi-source sequential anomaly detection problem specification -/

section Problem

/-- Specification of a sequential anomaly detection problem with `M` independent sources over an
observation space `𝕊`, prior bounds `l ≤ u ≤ M` on the number of anomalous sources (with
`0 < l < M` when `l = u`), and null/anomalous probability distributions for each source having
positive finite Kullback–Leibler divergences in both directions. -/
structure AnomalyProblem (𝕊 : Type*) [MeasurableSpace 𝕊] where
  /-- Number of data sources. -/
  M : ℕ
  /-- Lower bound on the number of anomalous sources. -/
  l : ℕ
  /-- Upper bound on the number of anomalous sources. -/
  u : ℕ
  /-- Ordering between lower and upper bounds on the number of anomalous sources. -/
  hl_le : l ≤ u
  /-- Upper bound cannot exceed the total number of sources. -/
  hu_le : u ≤ M
  /-- When `l = u`, the common value lies strictly between `0` and `M`. -/
  hl_eq : l = u → 0 < l ∧ l < M
  /-- Null distribution of observations from each source. -/
  nullMeasure : Fin M → Measure 𝕊
  /-- Anomalous distribution of observations from each source. -/
  anomMeasure : Fin M → Measure 𝕊
  /-- Each null distribution is a probability measure. -/
  isProb_null : ∀ i, IsProbabilityMeasure (nullMeasure i)
  /-- Each anomalous distribution is a probability measure. -/
  isProb_anom : ∀ i, IsProbabilityMeasure (anomMeasure i)
  /-- Positivity of `D_KL(anomMeasure i ‖ nullMeasure i)` for every source. -/
  klAnom_pos : ∀ i, 0 < InformationTheory.klDiv (anomMeasure i) (nullMeasure i)
  /-- Finiteness of `D_KL(anomMeasure i ‖ nullMeasure i)` for every source. -/
  klAnom_ne_top : ∀ i, InformationTheory.klDiv (anomMeasure i) (nullMeasure i) ≠ ⊤
  /-- Positivity of `D_KL(nullMeasure i ‖ anomMeasure i)` for every source. -/
  klNull_pos : ∀ i, 0 < InformationTheory.klDiv (nullMeasure i) (anomMeasure i)
  /-- Finiteness of `D_KL(nullMeasure i ‖ anomMeasure i)` for every source. -/
  klNull_ne_top : ∀ i, InformationTheory.klDiv (nullMeasure i) (anomMeasure i) ≠ ⊤

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom

namespace AnomalyProblem

variable {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)

/-- The number of sources `M` is strictly positive. -/
theorem pos_M : 0 < prob.M := by
  by_cases hlu : prob.l = prob.u
  · exact (prob.hl_eq hlu).1.trans (prob.hl_eq hlu).2
  · exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_ne prob.hl_le hlu)) prob.hu_le

/-- Typeclass instance witnessing `prob.M ≠ 0`. -/
instance : NeZero prob.M := ⟨prob.pos_M.ne'⟩

/-- The family `𝒫_{l, u}` of admissible subsets of anomalous sources. -/
def admissibleSets : Set (Finset (Fin prob.M)) := {A | prob.l ≤ A.card ∧ A.card ≤ prob.u}

@[simp]
theorem mem_admissibleSets_iff (A : Finset (Fin prob.M)) :
    A ∈ prob.admissibleSets ↔ prob.l ≤ A.card ∧ A.card ≤ prob.u := Iff.rfl

/-- The family of admissible subsets of anomalous sources is nonempty. -/
theorem nonempty_admissibleSets : prob.admissibleSets.Nonempty := by
  refine ⟨(Finset.univ : Finset (Fin prob.l)).map
    ⟨Fin.castLE (prob.hl_le.trans prob.hu_le), Fin.castLE_injective _⟩, ?_⟩
  simp [prob.hl_le]

/-- Real-valued Kullback–Leibler information number `I_i = D_KL(f_{1i} ‖ f_{0i})`. -/
noncomputable def anomKL (i : Fin prob.M) : ℝ :=
  (InformationTheory.klDiv (prob.anomMeasure i) (prob.nullMeasure i)).toReal

/-- Definitional unfolding of `anomKL`. -/
theorem anomKL_def (i : Fin prob.M) : prob.anomKL i =
    (InformationTheory.klDiv (prob.anomMeasure i) (prob.nullMeasure i)).toReal := rfl

/-- Every anomalous Kullback–Leibler information number `I_i` is strictly positive. -/
theorem anomKL_pos (i : Fin prob.M) : 0 < prob.anomKL i :=
  ENNReal.toReal_pos (prob.klAnom_pos i).ne' (prob.klAnom_ne_top i)

/-- Real-valued Kullback–Leibler information number `J_i = D_KL(f_{0i} ‖ f_{1i})`. -/
noncomputable def nullKL (i : Fin prob.M) : ℝ :=
  (InformationTheory.klDiv (prob.nullMeasure i) (prob.anomMeasure i)).toReal

/-- Definitional unfolding of `nullKL`. -/
theorem nullKL_def (i : Fin prob.M) : prob.nullKL i =
    (InformationTheory.klDiv (prob.nullMeasure i) (prob.anomMeasure i)).toReal := rfl

/-- Every null Kullback–Leibler information number `J_i` is strictly positive. -/
theorem nullKL_pos (i : Fin prob.M) : 0 < prob.nullKL i :=
  ENNReal.toReal_pos (prob.klNull_pos i).ne' (prob.klNull_ne_top i)

/-- Local log-likelihood ratio function `g_i = log(f_{1i} / f_{0i})` of source `i`. -/
noncomputable def llrFun (i : Fin prob.M) : 𝕊 → ℝ :=
  MeasureTheory.llr (prob.anomMeasure i) (prob.nullMeasure i)

/-- Definitional unfolding of `llrFun`. -/
theorem llrFun_def (i : Fin prob.M) :
    prob.llrFun i = MeasureTheory.llr (prob.anomMeasure i) (prob.nullMeasure i) := rfl

/-- `llrFun i` is measurable. -/
@[fun_prop]
theorem measurable_llrFun (i : Fin prob.M) : Measurable (prob.llrFun i) :=
  MeasureTheory.measurable_llr _ _

/-- `anomMeasure i` is absolutely continuous with respect to `nullMeasure i`. -/
theorem anomMeasure_ac (i : Fin prob.M) : prob.anomMeasure i ≪ prob.nullMeasure i :=
  (InformationTheory.klDiv_ne_top_iff.mp (prob.klAnom_ne_top i)).1

/-- `nullMeasure i` is absolutely continuous with respect to `anomMeasure i`. -/
theorem nullMeasure_ac (i : Fin prob.M) : prob.nullMeasure i ≪ prob.anomMeasure i :=
  (InformationTheory.klDiv_ne_top_iff.mp (prob.klNull_ne_top i)).1

/-- `llrFun i` is integrable under `anomMeasure i`. -/
theorem integrable_llrFun_anom (i : Fin prob.M) : Integrable (prob.llrFun i) (prob.anomMeasure i) :=
  (InformationTheory.klDiv_ne_top_iff.mp (prob.klAnom_ne_top i)).2

/-- Under `nullMeasure i`, `llr (nullMeasure i) (anomMeasure i)` equals `-llrFun i` a.e. -/
theorem llr_null_anom_ae (i : Fin prob.M) :
    MeasureTheory.llr (prob.nullMeasure i) (prob.anomMeasure i) =ᵐ[prob.nullMeasure i]
      -prob.llrFun i := by
  filter_upwards [MeasureTheory.neg_llr (prob.nullMeasure_ac i)] with x hx
  simp only [Pi.neg_apply, llrFun] at hx ⊢; linarith

/-- `llrFun i` is integrable under `nullMeasure i`. -/
theorem integrable_llrFun_null (i : Fin prob.M) :
    Integrable (prob.llrFun i) (prob.nullMeasure i) := by
  have h := (InformationTheory.klDiv_ne_top_iff.mp (prob.klNull_ne_top i)).2
  rw [integrable_congr (prob.llr_null_anom_ae i)] at h; simpa using h.neg

/-- The expectation of `llrFun i` under `anomMeasure i` equals `prob.anomKL i`. -/
theorem integral_llrFun_anom (i : Fin prob.M) :
    ∫ x, prob.llrFun i x ∂(prob.anomMeasure i) = prob.anomKL i := by
  rw [anomKL, InformationTheory.toReal_klDiv_of_measure_eq (prob.anomMeasure_ac i) (by simp),
    llrFun]

/-- The expectation of `llrFun i` under `nullMeasure i` equals `-prob.nullKL i`. -/
theorem integral_llrFun_null (i : Fin prob.M) :
    ∫ x, prob.llrFun i x ∂(prob.nullMeasure i) = -prob.nullKL i := by
  rw [nullKL, InformationTheory.toReal_klDiv_of_measure_eq (prob.nullMeasure_ac i) (by simp),
    integral_congr_ae (prob.llr_null_anom_ae i)]
  simp only [Pi.neg_apply, integral_neg, neg_neg]

/-- Constructs an `AnomalyProblem 𝕊` from reference measures `ν i` and measurable densities
`f₀ i, f₁ i : 𝕊 → ℝ≥0∞` integrating to `1`, with matching supports and positive finite
Kullback–Leibler integrals. -/
noncomputable def ofDensities {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M)
    (hl_eq : l = u → 0 < l ∧ l < M) (ν : Fin M → Measure 𝕊)
    (f₀ f₁ : Fin M → 𝕊 → ℝ≥0∞) (hf₀_meas : ∀ i, Measurable (f₀ i))
    (hf₁_meas : ∀ i, Measurable (f₁ i)) (hf₀_int : ∀ i, ∫⁻ x, f₀ i x ∂(ν i) = 1)
    (hf₁_int : ∀ i, ∫⁻ x, f₁ i x ∂(ν i) = 1)
    (hsupp : ∀ i, ∀ᵐ x ∂(ν i), f₀ i x = 0 ↔ f₁ i x = 0)
    (hint₁ : ∀ i, Integrable (fun x ↦ (f₁ i x).toReal *
      Real.log ((f₁ i x).toReal / (f₀ i x).toReal)) (ν i))
    (hint₀ : ∀ i, Integrable (fun x ↦ (f₀ i x).toReal *
      Real.log ((f₀ i x).toReal / (f₁ i x).toReal)) (ν i))
    (hpos₁ : ∀ i, 0 < ∫ x, (f₁ i x).toReal *
      Real.log ((f₁ i x).toReal / (f₀ i x).toReal) ∂(ν i))
    (hpos₀ : ∀ i, 0 < ∫ x, (f₀ i x).toReal *
      Real.log ((f₀ i x).toReal / (f₁ i x).toReal) ∂(ν i)) : AnomalyProblem 𝕊 := by
  have hkl : ∀ (i : Fin M) (g₀ g₁ : 𝕊 → ℝ≥0∞), Measurable g₀ → Measurable g₁ →
      (∫⁻ x, g₀ x ∂(ν i) = 1) → (∫⁻ x, g₁ x ∂(ν i) = 1) →
      (∀ᵐ x ∂(ν i), g₀ x = 0 ↔ g₁ x = 0) →
      Integrable (fun x ↦ (g₁ x).toReal * Real.log ((g₁ x).toReal / (g₀ x).toReal)) (ν i) →
      (0 < ∫ x, (g₁ x).toReal * Real.log ((g₁ x).toReal / (g₀ x).toReal) ∂(ν i)) →
      0 < InformationTheory.klDiv ((ν i).withDensity g₁) ((ν i).withDensity g₀) ∧
        InformationTheory.klDiv ((ν i).withDensity g₁) ((ν i).withDensity g₀) ≠ ⊤ := by
    intro i g₀ g₁ hg₀ hg₁ hI₀ hI₁ hsup hint hpos
    have hprob₀ : IsProbabilityMeasure ((ν i).withDensity g₀) :=
      ⟨by simp [withDensity_apply _ MeasurableSet.univ, hI₀]⟩
    have hprob₁ : IsProbabilityMeasure ((ν i).withDensity g₁) :=
      ⟨by simp [withDensity_apply _ MeasurableSet.univ, hI₁]⟩
    have hac : (ν i).withDensity g₁ ≪ (ν i).withDensity g₀ := fun s hs ↦ by
      have hm := measurableSet_toMeasurable ((ν i).withDensity g₀) s
      have hs0 : (ν i).withDensity g₀ (toMeasurable ((ν i).withDensity g₀) s) = 0 := by
        simpa using hs
      rw [withDensity_apply _ hm, setLIntegral_eq_zero_iff' hm hg₀.aemeasurable.restrict] at hs0
      refine measure_mono_null (subset_toMeasurable ((ν i).withDensity g₀) s) ?_
      rw [withDensity_apply _ hm, setLIntegral_eq_zero_iff' hm hg₁.aemeasurable.restrict]
      exact (hsup.and hs0).mono fun x ⟨hxs, hx0⟩ hmem ↦ hxs.mp (hx0 hmem)
    have hlt₀ : ∀ᵐ x ∂(ν i), g₀ x < ⊤ := ae_lt_top hg₀ (by simp [hI₀])
    have hlt₁ : ∀ᵐ x ∂(ν i), g₁ x < ⊤ := ae_lt_top hg₁ (by simp [hI₁])
    have hwd : ((ν i).withDensity g₀).withDensity (g₁ / g₀) = (ν i).withDensity g₁ := by
      rw [← withDensity_mul _ hg₀ (hg₁.div hg₀)]
      refine withDensity_congr_ae ((hlt₀.and hsup).mono fun x ⟨hx0, hxs⟩ ↦ ?_)
      exact ENNReal.mul_div_cancel' (fun h0 ↦ hxs.mp h0) (fun htop ↦ absurd htop hx0.ne)
    have hrn := Measure.rnDeriv_withDensity ((ν i).withDensity g₀) (hg₁.div hg₀)
    rw [hwd] at hrn
    have hllr : MeasureTheory.llr ((ν i).withDensity g₁) ((ν i).withDensity g₀)
        =ᵐ[(ν i).withDensity g₁] fun x ↦ Real.log ((g₁ x).toReal / (g₀ x).toReal) :=
      Filter.Eventually.mono (hac.ae_le hrn) fun x hx ↦ by
        rw [MeasureTheory.llr, hx, Pi.div_apply, ENNReal.toReal_div]
    have hint_llr : Integrable (MeasureTheory.llr ((ν i).withDensity g₁) ((ν i).withDensity g₀))
        ((ν i).withDensity g₁) := by
      rw [integrable_congr hllr, integrable_withDensity_iff_integrable_smul₀' hg₁.aemeasurable hlt₁]
      simpa [smul_eq_mul] using hint
    have htoReal : 0 < (InformationTheory.klDiv ((ν i).withDensity g₁)
        ((ν i).withDensity g₀)).toReal := by
      rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
        integral_withDensity_eq_integral_toReal_smul₀ hg₁.aemeasurable hlt₁]
      simpa [smul_eq_mul] using hpos
    exact ⟨(ENNReal.toReal_pos_iff.mp htoReal).1, InformationTheory.klDiv_ne_top hac hint_llr⟩
  exact
    { M := M, l := l, u := u, hl_le := hl_le, hu_le := hu_le, hl_eq := hl_eq
      nullMeasure := fun i ↦ (ν i).withDensity (f₀ i)
      anomMeasure := fun i ↦ (ν i).withDensity (f₁ i)
      isProb_null := fun i ↦ ⟨by simp [withDensity_apply _ MeasurableSet.univ, hf₀_int i]⟩
      isProb_anom := fun i ↦ ⟨by simp [withDensity_apply _ MeasurableSet.univ, hf₁_int i]⟩
      klAnom_pos := fun i ↦ (hkl i (f₀ i) (f₁ i) (hf₀_meas i) (hf₁_meas i) (hf₀_int i)
        (hf₁_int i) (hsupp i) (hint₁ i) (hpos₁ i)).1
      klAnom_ne_top := fun i ↦ (hkl i (f₀ i) (f₁ i) (hf₀_meas i) (hf₁_meas i) (hf₀_int i)
        (hf₁_int i) (hsupp i) (hint₁ i) (hpos₁ i)).2
      klNull_pos := fun i ↦ (hkl i (f₁ i) (f₀ i) (hf₁_meas i) (hf₀_meas i) (hf₁_int i)
        (hf₀_int i) ((hsupp i).mono fun _ h ↦ h.symm) (hint₀ i) (hpos₀ i)).1
      klNull_ne_top := fun i ↦ (hkl i (f₁ i) (f₀ i) (hf₁_meas i) (hf₀_meas i) (hf₁_int i)
        (hf₀_int i) ((hsupp i).mono fun _ h ↦ h.symm) (hint₀ i) (hpos₀ i)).2 }

end AnomalyProblem

end Problem
attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom

/-! ### Uniform `(0, 1)` randomization and sequential observation spaces -/

section Spaces

/-- The uniform probability distribution on the open unit interval `(0, 1) ⊆ ℝ`. -/
noncomputable def uniformUnitMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def : uniformUnitMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- `uniformUnitMeasure` is a probability measure. -/
instance : IsProbabilityMeasure uniformUnitMeasure :=
  ⟨by rw [uniformUnitMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo]; simp⟩

/-- For `c ∈ [0, 1]`, the uniform `(0, 1)` probability of `(-∞, c]` is `c`. -/
theorem uniformUnitMeasure_real_Iic {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnitMeasure.real (Set.Iic c) = c := by
  rw [uniformUnitMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    Set.inter_comm]
  have hsub₁ : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c ⊆ Set.Ioc (0 : ℝ) c := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hsub₂ : Set.Ioo (0 : ℝ) c ⊆ Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c :=
    fun _ hx ↦ ⟨⟨hx.1, hx.2.trans_le hc.2⟩, hx.2.le⟩
  have h_eq : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c) = ENNReal.ofReal c := le_antisymm
    ((measure_mono hsub₁).trans (by rw [Real.volume_Ioc, sub_zero]))
    ((show ENNReal.ofReal c = volume (Set.Ioo (0 : ℝ) c) by rw [Real.volume_Ioo, sub_zero]).trans_le
      (measure_mono hsub₂))
  rw [h_eq, ENNReal.toReal_ofReal hc.1]

/-- A measurable space hosting `M` independent i.i.d. observation sequences `{X_i(n)}` and an
independent i.i.d. sequence `{Z(n)}` of vectors of `M + 1` uniform `(0, 1)` randomizers under
each admissible anomalous-source scenario `A ∈ 𝒫_{l, u}`. -/
structure AnomalySpace {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (Ω : Type*) [MeasurableSpace Ω] where
  /-- Probability measure `P_A` when the anomalous subset is `A`. -/
  meas : Finset (Fin prob.M) → Measure Ω
  /-- `P_A` is a probability measure for every admissible `A`. -/
  isProb : ∀ A ∈ prob.admissibleSets, IsProbabilityMeasure (meas A)
  /-- Observation process `X_i(n)` from source `i` at time `n`. -/
  obs : Fin prob.M → ℕ → Ω → 𝕊
  /-- Every observation `X_i(n)` is measurable. -/
  measurable_obs : ∀ i n, Measurable (obs i n)
  /-- Randomization variables `Z_k(n)` at time `n`. -/
  rand : ℕ → Fin (prob.M + 1) → Ω → ℝ
  /-- Every randomization variable `Z_k(n)` is measurable. -/
  measurable_rand : ∀ n k, Measurable (rand n k)
  /-- Across time `n : ℕ`, the pairs `(Z(n), (X_i(n))_i)` are mutually independent under `P_A`. -/
  indep_time : ∀ A ∈ prob.admissibleSets,
    ProbabilityTheory.iIndepFun (fun n ω ↦ (fun k ↦ rand n k ω, fun i ↦ obs i n ω)) (meas A)
  /-- Within each time `n : ℕ`, all randomization variables `Z_k(n)` and source observations
  `X_i(n)` are mutually independent under `P_A`. -/
  indep_within : ∀ A ∈ prob.admissibleSets, ∀ n : ℕ,
    ProbabilityTheory.iIndep
      (Sum.elim (fun k ↦ MeasurableSpace.comap (rand n k) inferInstance)
        (fun i ↦ MeasurableSpace.comap (obs i n) inferInstance))
      (meas A)
  /-- Each `Z_k(n)` has the uniform `(0, 1)` distribution under every admissible `P_A`. -/
  law_rand : ∀ A ∈ prob.admissibleSets, ∀ n k, (meas A).map (rand n k) = uniformUnitMeasure
  /-- Each `X_i(n)` has distribution `anomMeasure i` if `i ∈ A` and `nullMeasure i` otherwise. -/
  law_obs : ∀ A ∈ prob.admissibleSets, ∀ i n,
    (meas A).map (obs i n) = if i ∈ A then prob.anomMeasure i else prob.nullMeasure i

namespace AnomalySpace

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω] {prob : AnomalyProblem 𝕊}
  (S : AnomalySpace prob Ω)

/-- At each time `n`, the `M + 1` uniform randomizers `(Z_k(n))_k` are mutually independent. -/
theorem iIndepFun_rand {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun k ω ↦ S.rand n k ω) (S.meas A) :=
  (S.indep_within A hA n).precomp Sum.inl_injective

/-- At each time `n`, the `M` source observations `(X_i(n))_i` are mutually independent. -/
theorem iIndepFun_obs {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ S.obs i n ω) (S.meas A) :=
  (S.indep_within A hA n).precomp Sum.inr_injective

/-- At each time `n`, the randomization vector `Z(n)` is independent of the observation vector
`X(n)`. -/
theorem indepFun_rand_obs {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω k ↦ S.rand n k ω) (fun ω i ↦ S.obs i n ω) (S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let m : Fin (prob.M + 1) ⊕ Fin prob.M → MeasurableSpace Ω :=
    Sum.elim (fun k ↦ MeasurableSpace.comap (S.rand n k) inferInstance)
      (fun i ↦ MeasurableSpace.comap (S.obs i n) inferInstance)
  have hle : ∀ x, m x ≤ ‹MeasurableSpace Ω› := fun x ↦ by
    cases x with
    | inl k => exact (S.measurable_rand n k).comap_le
    | inr i => exact (S.measurable_obs i n).comap_le
  have hind := ProbabilityTheory.indep_iSup_of_disjoint hle (S.indep_within A hA n)
    Set.isCompl_range_inl_range_inr.disjoint
  have h1 : (⨆ x ∈ Set.range Sum.inl, m x) =
      MeasurableSpace.comap (fun ω k ↦ S.rand n k ω) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; exact le_antisymm
      (iSup₂_le fun _ ⟨k, hk⟩ ↦ hk ▸ le_iSup_of_le k (by simp [m, Function.comp_def]))
      (iSup_le fun k ↦ le_iSup₂_of_le (Sum.inl k) ⟨k, rfl⟩ (by simp [m, Function.comp_def]))
  have h2 : (⨆ x ∈ Set.range Sum.inr, m x) =
      MeasurableSpace.comap (fun ω i ↦ S.obs i n ω) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; exact le_antisymm
      (iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup_of_le i (by simp [m, Function.comp_def]))
      (iSup_le fun i ↦ le_iSup₂_of_le (Sum.inr i) ⟨i, rfl⟩ (by simp [m, Function.comp_def]))
  rw [h1, h2] at hind; exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mpr hind

end AnomalySpace

/-- The canonical sample space `ℕ → (Fin (M + 1) → ℝ) × (Fin M → 𝕊)` hosting the i.i.d.
randomization vectors and source observations. -/
abbrev CanonicalOmega (𝕊 : Type*) (M : ℕ) : Type _ :=
  ℕ → (Fin (M + 1) → ℝ) × (Fin M → 𝕊)

/-- Canonical `AnomalySpace` over `CanonicalOmega 𝕊 prob.M`, constructed as the countable product
of step measures. -/
noncomputable def canonicalSpace {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊) :
    AnomalySpace prob (CanonicalOmega 𝕊 prob.M) :=
  let μ₁ : Measure (Fin (prob.M + 1) → ℝ) := Measure.pi fun _ ↦ uniformUnitMeasure
  let μ₂ : Finset (Fin prob.M) → Measure (Fin prob.M → 𝕊) := fun A ↦
    Measure.pi fun i ↦ if i ∈ A then prob.anomMeasure i else prob.nullMeasure i
  { meas := fun A ↦ Measure.infinitePi fun _ : ℕ ↦ μ₁.prod (μ₂ A)
    isProb := fun A _ ↦ by
      have : ∀ i : Fin prob.M,
          IsProbabilityMeasure (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) :=
        fun i ↦ by split_ifs <;> infer_instance
      infer_instance
    obs := fun i n ω ↦ (ω n).2 i
    measurable_obs := fun i n ↦
      (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply n))
    rand := fun n k ω ↦ (ω n).1 k
    measurable_rand := fun n k ↦
      (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply n))
    indep_time := fun A _ ↦ by
      have : ∀ i : Fin prob.M,
          IsProbabilityMeasure (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) :=
        fun i ↦ by split_ifs <;> infer_instance
      exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁.prod (μ₂ A))
        (X := fun _ p ↦ (fun k ↦ p.1 k, fun i ↦ p.2 i))
        (fun _ ↦ ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i).comp measurable_snd))
    indep_within := fun A _ n ↦ by
      classical
      have : ∀ i : Fin prob.M,
          IsProbabilityMeasure (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) :=
        fun i ↦ by split_ifs <;> infer_instance
      let m₁ : Fin (prob.M + 1) → MeasurableSpace (Fin (prob.M + 1) → ℝ) :=
        fun k ↦ MeasurableSpace.comap (fun x ↦ x k) inferInstance
      let m₂ : Fin prob.M → MeasurableSpace (Fin prob.M → 𝕊) :=
        fun i ↦ MeasurableSpace.comap (fun y ↦ y i) inferInstance
      have hi₁ : ProbabilityTheory.iIndep m₁ μ₁ :=
        (ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).iIndep
      have hi₂ : ProbabilityTheory.iIndep m₂ (μ₂ A) :=
        (ProbabilityTheory.iIndepFun_pi (X := fun _ y ↦ y) (fun _ ↦ aemeasurable_id)).iIndep
      rw [ProbabilityTheory.iIndep_iff]
      intro S f hf
      have hex₁ : ∀ k, Sum.inl k ∈ S → ∃ s : Set ℝ, MeasurableSet s ∧
          f (Sum.inl k) = (fun ω : CanonicalOmega 𝕊 prob.M ↦ (ω n).1 k) ⁻¹' s := fun k hk ↦ by
        rcases hf (Sum.inl k) hk with ⟨s, hs, h⟩; exact ⟨s, hs, h.symm⟩
      have hex₂ : ∀ i, Sum.inr i ∈ S → ∃ t : Set 𝕊, MeasurableSet t ∧
          f (Sum.inr i) = (fun ω : CanonicalOmega 𝕊 prob.M ↦ (ω n).2 i) ⁻¹' t := fun i hi ↦ by
        rcases hf (Sum.inr i) hi with ⟨t, ht, h⟩; exact ⟨t, ht, h.symm⟩
      choose A₁ hAm hAeq using hex₁
      choose B₁ hBm hBeq using hex₂
      let S₁ := S.preimage Sum.inl Sum.inl_injective.injOn
      let S₂ := S.preimage Sum.inr Sum.inr_injective.injOn
      let A' : Fin (prob.M + 1) → Set (Fin (prob.M + 1) → ℝ) := fun k ↦
        if hk : Sum.inl k ∈ S then (fun x ↦ x k) ⁻¹' A₁ k hk else Set.univ
      let B' : Fin prob.M → Set (Fin prob.M → 𝕊) := fun i ↦
        if hi : Sum.inr i ∈ S then (fun y ↦ y i) ⁻¹' B₁ i hi else Set.univ
      have hA'm : ∀ k, MeasurableSet[m₁ k] (A' k) := fun k ↦ by
        dsimp [A']; split_ifs with hk
        · exact ⟨A₁ k hk, hAm k hk, rfl⟩
        · exact @MeasurableSet.univ _ (m₁ k)
      have hB'm : ∀ i, MeasurableSet[m₂ i] (B' i) := fun i ↦ by
        dsimp [B']; split_ifs with hi
        · exact ⟨B₁ i hi, hBm i hi, rfl⟩
        · exact @MeasurableSet.univ _ (m₂ i)
      have hAm_amb : ∀ k, MeasurableSet (A' k) := fun k ↦ by
        dsimp [A']; split_ifs with hk <;>
          [exact (measurable_pi_apply k) (hAm k hk); exact MeasurableSet.univ]
      have hBm_amb : ∀ i, MeasurableSet (B' i) := fun i ↦ by
        dsimp [B']; split_ifs with hi <;>
          [exact (measurable_pi_apply i) (hBm i hi); exact MeasurableSet.univ]
      have hinter : (⋂ x ∈ S, f x) =
          (fun ω : CanonicalOmega 𝕊 prob.M ↦ ω n) ⁻¹'
            ((⋂ k ∈ S₁, A' k) ×ˢ (⋂ i ∈ S₂, B' i)) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, S₁, S₂, Finset.mem_preimage]
        refine ⟨fun hp ↦ ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hp₁, hp₂⟩ x hx ↦ ?_⟩
        · have hp' := hp _ hk; rw [hAeq k hk] at hp'; simpa [A', hk] using hp'
        · have hp' := hp _ hi; rw [hBeq i hi] at hp'; simpa [B', hi] using hp'
        · cases x with
          | inl k => rw [hAeq k hx]; simpa [A', hx] using hp₁ k hx
          | inr i => rw [hBeq i hx]; simpa [B', hx] using hp₂ i hx
      have hset_m : MeasurableSet ((⋂ k ∈ S₁, A' k) ×ˢ (⋂ i ∈ S₂, B' i)) :=
        (MeasurableSet.biInter S₁.countable_toSet fun k _ ↦ hAm_amb k).prod
          (MeasurableSet.biInter S₂.countable_toSet fun i _ ↦ hBm_amb i)
      have hsplit : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by ext x; cases x <;> simp [S₁, S₂]
      have hdisj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; cases h
      rw [hinter, ← Measure.map_apply (measurable_pi_apply n) hset_m,
        Measure.infinitePi_map_eval, Measure.prod_prod,
        hi₁.meas_biInter (fun k _ ↦ hA'm k), hi₂.meas_biInter (fun i _ ↦ hB'm i),
        hsplit, Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
      congr 1 <;> refine Finset.prod_congr rfl fun j hj ↦ ?_
      · have hjS : Sum.inl j ∈ S := Finset.mem_preimage.mp hj
        have hpe : f (Sum.inl j) = (fun ω : CanonicalOmega 𝕊 prob.M ↦ ω n) ⁻¹'
            (A' j ×ˢ Set.univ) := by rw [hAeq j hjS]; ext ω; simp [A', hjS]
        rw [hpe, ← Measure.map_apply (measurable_pi_apply n) ((hAm_amb j).prod MeasurableSet.univ),
          Measure.infinitePi_map_eval, Measure.prod_prod, measure_univ, mul_one]
      · have hjS : Sum.inr j ∈ S := Finset.mem_preimage.mp hj
        have hpe : f (Sum.inr j) = (fun ω : CanonicalOmega 𝕊 prob.M ↦ ω n) ⁻¹'
            (Set.univ ×ˢ B' j) := by rw [hBeq j hjS]; ext ω; simp [B', hjS]
        rw [hpe, ← Measure.map_apply (measurable_pi_apply n) (MeasurableSet.univ.prod (hBm_amb j)),
          Measure.infinitePi_map_eval, Measure.prod_prod, measure_univ, one_mul]
    law_rand := fun A _ n k ↦ by
      have : ∀ i : Fin prob.M, IsProbabilityMeasure
          (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) :=
        fun i ↦ by split_ifs <;> infer_instance
      change (Measure.infinitePi _).map (((fun x : Fin (prob.M + 1) → ℝ ↦ x k) ∘ Prod.fst) ∘
        (fun ω : CanonicalOmega 𝕊 prob.M ↦ ω n)) = uniformUnitMeasure
      rw [← Measure.map_map ((measurable_pi_apply k).comp measurable_fst) (measurable_pi_apply n),
        Measure.infinitePi_map_eval, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul,
        (measurePreserving_eval (fun _ : Fin (prob.M + 1) ↦ uniformUnitMeasure) k).map_eq]
    law_obs := fun A _ i n ↦ by
      have : ∀ j : Fin prob.M, IsProbabilityMeasure
          (if j ∈ A then prob.anomMeasure j else prob.nullMeasure j) :=
        fun j ↦ by split_ifs <;> infer_instance
      change (Measure.infinitePi _).map (((fun y : Fin prob.M → 𝕊 ↦ y i) ∘ Prod.snd) ∘
        (fun ω : CanonicalOmega 𝕊 prob.M ↦ ω n)) = _
      rw [← Measure.map_map ((measurable_pi_apply i).comp measurable_snd) (measurable_pi_apply n),
        Measure.infinitePi_map_eval, ← Measure.map_map (measurable_pi_apply i) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact (measurePreserving_eval
        (fun j : Fin prob.M ↦ if j ∈ A then prob.anomMeasure j else prob.nullMeasure j) i).map_eq }

/-- Definitional unfolding of `(canonicalSpace prob).meas`. -/
theorem canonicalSpace_meas {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (A : Finset (Fin prob.M)) :
    (canonicalSpace prob).meas A = Measure.infinitePi fun _ : ℕ ↦
      (Measure.pi fun _ : Fin (prob.M + 1) ↦ uniformUnitMeasure).prod
        (Measure.pi fun i : Fin prob.M ↦
          if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) := rfl

@[simp]
theorem canonicalSpace_obs {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (i : Fin prob.M) (n : ℕ) (ω : CanonicalOmega 𝕊 prob.M) :
    (canonicalSpace prob).obs i n ω = (ω n).2 i := rfl

@[simp]
theorem canonicalSpace_rand {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    (n : ℕ) (k : Fin (prob.M + 1)) (ω : CanonicalOmega 𝕊 prob.M) :
    (canonicalSpace prob).rand n k ω = (ω n).1 k := rfl

end Spaces

/-! ### Sampling rules, filtration `ℱ_n^R`, stopping and decision rules, and optimality -/

section Counts

variable {Ω : Type*}

/-- Number of times `N_i^R(n)` that source `i` is sampled during steps `1, ..., n`. -/
def sampleCount {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then 1 else 0

/-- Definitional unfolding of `sampleCount`. -/
theorem sampleCount_def {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    sampleCount R i n ω = ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then 1 else 0 := rfl

@[simp]
theorem sampleCount_zero {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (ω : Ω) :
    sampleCount R i 0 ω = 0 := by simp [sampleCount]

/-- One-step recursion for `sampleCount`. -/
theorem sampleCount_succ {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    sampleCount R i (n + 1) ω = sampleCount R i n ω + if i ∈ R (n + 1) ω then 1 else 0 := by
  rw [sampleCount, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), sampleCount_def]

/-- `sampleCount R i n ω` never exceeds `n`. -/
theorem sampleCount_le {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    sampleCount R i n ω ≤ n := by
  calc sampleCount R i n ω ≤ ∑ _m ∈ Finset.Icc 1 n, 1 :=
        Finset.sum_le_sum fun m _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

/-- Empirical sampling proportion `π_i^R(n) = N_i^R(n) / n`. -/
noncomputable def sampleFreq {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ)
    (ω : Ω) : ℝ := (sampleCount R i n ω : ℝ) / n

/-- Definitional unfolding of `sampleFreq`. -/
theorem sampleFreq_def {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    sampleFreq R i n ω = (sampleCount R i n ω : ℝ) / n := rfl

/-- Empirical sampling proportions are nonnegative. -/
theorem sampleFreq_nonneg {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    0 ≤ sampleFreq R i n ω := by rw [sampleFreq_def]; positivity

/-- Empirical sampling proportions are at most `1`. -/
theorem sampleFreq_le_one {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M) (n : ℕ) (ω : Ω) :
    sampleFreq R i n ω ≤ 1 := by
  rw [sampleFreq_def]; rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (sampleCount_le R i n ω)) (Nat.cast_nonneg n)

/-- Stopped sample count `N_i^R(T)` in `ℝ≥0∞` up to stopping time `T`. -/
noncomputable def stoppedSampleCount {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M)
    (T : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' m : ℕ, if 1 ≤ m ∧ (m : WithTop ℕ) ≤ T ω ∧ i ∈ R m ω then 1 else 0

/-- Definitional unfolding of `stoppedSampleCount`. -/
theorem stoppedSampleCount_def {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M)
    (T : Ω → WithTop ℕ) (ω : Ω) : stoppedSampleCount R i T ω =
      ∑' m : ℕ, if 1 ≤ m ∧ (m : WithTop ℕ) ≤ T ω ∧ i ∈ R m ω then 1 else 0 := rfl

/-- At finite stopping times `T ω ≠ ⊤`, `stoppedSampleCount R i T ω` agrees with
`sampleCount R i (T ω).untopA ω`. -/
theorem stoppedSampleCount_of_ne_top {M : ℕ} (R : ℕ → Ω → Finset (Fin M)) (i : Fin M)
    {T : Ω → WithTop ℕ} {ω : Ω} (hT : T ω ≠ ⊤) :
    stoppedSampleCount R i T ω = (sampleCount R i (T ω).untopA ω : ℝ≥0∞) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hT
  have huntop : (T ω).untopA = k := by rw [← hk]; rfl
  rw [huntop, stoppedSampleCount_def]
  have hfin : ∑' m : ℕ, (if 1 ≤ m ∧ (m : WithTop ℕ) ≤ T ω ∧ i ∈ R m ω then (1 : ℝ≥0∞) else 0) =
      ∑ m ∈ Finset.Icc 1 k, if 1 ≤ m ∧ (m : WithTop ℕ) ≤ T ω ∧ i ∈ R m ω then
        (1 : ℝ≥0∞) else 0 := by
    refine tsum_eq_sum fun m hm ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hm; split_ifs with h
    · exact absurd (WithTop.coe_le_coe.mp (hk.symm ▸ h.2.1)) (not_le_of_gt (hm h.1))
    · rfl
  rw [hfin, sampleCount_def, Nat.cast_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm; have hle : (m : WithTop ℕ) ≤ T ω := hk ▸ WithTop.coe_le_coe.mpr hm.2
  by_cases hi : i ∈ R m ω <;> simp [hm.1, hle, hi]

end Counts

section Policies

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma measurable_ite_some_none {mΩ : MeasurableSpace Ω} {P : Ω → Prop}
    [DecidablePred P] (hP : MeasurableSet[mΩ] {ω | P ω}) {X : Ω → 𝕊}
    (hX : Measurable[mΩ] X) :
    Measurable[mΩ, MeasurableSpace.map Option.some inferInstance]
      (fun ω ↦ if P ω then some (X ω) else none) := by
  intro s hs
  have hs' : MeasurableSet (Option.some ⁻¹' s) := hs
  by_cases hnone : none ∈ s
  · have heq : (fun ω ↦ if P ω then some (X ω) else none) ⁻¹' s =
        {ω | ¬ P ω} ∪ ({ω | P ω} ∩ X ⁻¹' (Option.some ⁻¹' s)) := by
      ext ω; by_cases h : P ω <;> simp [h, hnone]
    rw [heq]; exact hP.compl.union (hP.inter (hX hs'))
  · have heq : (fun ω ↦ if P ω then some (X ω) else none) ⁻¹' s =
        {ω | P ω} ∩ X ⁻¹' (Option.some ⁻¹' s) := by
      ext ω; by_cases h : P ω <;> simp [h, hnone]
    rw [heq]; exact hP.inter (hX hs')

/-- The `σ`-algebra `ℱ_n^R` generated by randomization up to time `n` and observations from
sampled sources up to time `n`:
`ℱ_0^R = σ(Z(0))` and `ℱ_{n+1}^R = σ(ℱ_n^R, Z(n+1), {X_i(n+1) : i ∈ R(n+1)})`. -/
@[instance_reducible]
noncomputable def samplingSigma (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) : ℕ → MeasurableSpace Ω
  | 0 => ⨆ k, MeasurableSpace.comap (S.rand 0 k) inferInstance
  | n + 1 =>
    samplingSigma prob S R n
      ⊔ (⨆ k, MeasurableSpace.comap (S.rand (n + 1) k) inferInstance)
      ⊔ (⨆ i, MeasurableSpace.comap
          (fun ω ↦ if i ∈ R (n + 1) ω then some (S.obs i (n + 1) ω) else none)
          (MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance))

/-- Base equation `ℱ_0^R = σ(Z(0))`. -/
theorem samplingSigma_zero (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) :
    samplingSigma prob S R 0 = ⨆ k, MeasurableSpace.comap (S.rand 0 k) inferInstance := rfl

/-- Step equation for `ℱ_{n+1}^R`. -/
theorem samplingSigma_succ (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) :
    samplingSigma prob S R (n + 1) =
      samplingSigma prob S R n
        ⊔ (⨆ k, MeasurableSpace.comap (S.rand (n + 1) k) inferInstance)
        ⊔ (⨆ i, MeasurableSpace.comap
            (fun ω ↦ if i ∈ R (n + 1) ω then some (S.obs i (n + 1) ω) else none)
            (MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance)) := rfl

/-- The pre-observation `σ`-algebra `ℱ_n^R ∨ σ(Z(n + 1))` containing history through time `n`
and the fresh step-`n + 1` randomization vector `Z(n + 1)` used to choose `R(n + 1)`. -/
@[instance_reducible]
noncomputable def preObsSigma (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) : MeasurableSpace Ω :=
  samplingSigma prob S R n ⊔ (⨆ k, MeasurableSpace.comap (S.rand (n + 1) k) inferInstance)

/-- Definitional unfolding of `preObsSigma`. -/
theorem preObsSigma_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) : preObsSigma prob S R n =
      samplingSigma prob S R n ⊔ (⨆ k, MeasurableSpace.comap (S.rand (n + 1) k) inferInstance) :=
  rfl

/-- `ℱ_n^R ≤ ℱ_n^R ∨ σ(Z(n + 1))`. -/
theorem samplingSigma_le_preObsSigma (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) :
    samplingSigma prob S R n ≤ preObsSigma prob S R n := le_sup_left

/-- `ℱ_n^R ∨ σ(Z(n + 1)) ≤ ℱ_{n + 1}^R`. -/
theorem preObsSigma_le_samplingSigma_succ (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) :
    preObsSigma prob S R n ≤ samplingSigma prob S R (n + 1) := by
  rw [preObsSigma_def, samplingSigma_succ]; exact le_sup_left

/-- A sequence `R : ℕ → Ω → Finset (Fin prob.M)` is a valid (possibly randomized) sampling rule if
for every `n`, `R (n + 1)` is measurable with respect to `ℱ_n^R ∨ σ(Z(n + 1))`. -/
def IsSamplingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) : Prop :=
  ∀ n : ℕ, Measurable[preObsSigma prob S R n] (R (n + 1))

/-- Definitional unfolding of `IsSamplingRule`. -/
theorem isSamplingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) :
    IsSamplingRule prob S R = (∀ n : ℕ, Measurable[preObsSigma prob S R n] (R (n + 1))) := rfl

/-- Any `ℱ_n^R`-predictable sampling sequence is a valid sampling rule. -/
theorem IsSamplingRule.of_measurable_samplingSigma {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    (h : ∀ n : ℕ, Measurable[samplingSigma prob S R n] (R (n + 1))) : IsSamplingRule prob S R :=
  fun n ↦ (h n).mono (samplingSigma_le_preObsSigma prob S R n) le_rfl

/-- For a valid sampling rule `R`, `R (n + 1)` is `ℱ_{n + 1}^R`-measurable. -/
theorem IsSamplingRule.measurable_succ {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (n : ℕ) :
    Measurable[samplingSigma prob S R (n + 1)] (R (n + 1)) :=
  (hR n).mono (preObsSigma_le_samplingSigma_succ prob S R n) le_rfl

/-- For a valid sampling rule `R`, the event `{i ∈ R (n + 1)}` is `preObsSigma n`-measurable. -/
theorem IsSamplingRule.measurableSet_mem {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (n : ℕ) (i : Fin prob.M) :
    MeasurableSet[preObsSigma prob S R n] {ω | i ∈ R (n + 1) ω} :=
  (hR n) (MeasurableSet.of_discrete (s := {B : Finset (Fin prob.M) | i ∈ B}))

/-- `samplingSigma` is monotone in time. -/
theorem samplingSigma_mono (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) : Monotone (samplingSigma prob S R) :=
  monotone_nat_of_le_succ fun n ↦ by rw [samplingSigma_succ]; exact le_sup_left.trans le_sup_left

/-- `Z_k(m)` is `ℱ_n^R`-measurable whenever `m ≤ n`. -/
theorem measurable_samplingSigma_rand (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {m n : ℕ} (hmn : m ≤ n) (k : Fin (prob.M + 1)) :
    Measurable[samplingSigma prob S R n] (S.rand m k) := by
  refine Measurable.mono ?_ (samplingSigma_mono prob S R hmn) le_rfl
  cases m with
  | zero =>
    rw [samplingSigma_zero]
    exact Measurable.of_comap_le <|
      le_iSup (fun k ↦ MeasurableSpace.comap (S.rand 0 k) inferInstance) k
  | succ m =>
    rw [samplingSigma_succ]
    exact Measurable.of_comap_le ((le_iSup (fun k ↦
      MeasurableSpace.comap (S.rand (m + 1) k) inferInstance) k).trans
        (le_sup_right.trans le_sup_left))

/-- The masked observation `ω ↦ if i ∈ R m ω then some (X_i(m)(ω)) else none` is
`ℱ_n^R`-measurable whenever `1 ≤ m` and `m ≤ n`. -/
theorem measurable_samplingSigma_obs_ite (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (i : Fin prob.M) :
    Measurable[samplingSigma prob S R n,
      MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance]
      (fun ω ↦ if i ∈ R m ω then some (S.obs i m ω) else none) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine Measurable.mono ?_ (samplingSigma_mono prob S R hmn) le_rfl
  rw [samplingSigma_succ]
  exact Measurable.of_comap_le ((le_iSup (fun i ↦ MeasurableSpace.comap
    (fun ω ↦ if i ∈ R (m' + 1) ω then some (S.obs i (m' + 1) ω) else none)
    (MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance)) i).trans le_sup_right)

/-- If `f : 𝕊 → E` is measurable, then `ω ↦ if i ∈ R (m + 1) ω then f (X_i(m+1) ω) else c`
is `ℱ_n^R`-measurable whenever `m + 1 ≤ n`. -/
theorem measurable_samplingSigma_ite_obs {E : Type*} [MeasurableSpace E]
    (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M))
    {m n : ℕ} (hmn : m + 1 ≤ n) (i : Fin prob.M) {f : 𝕊 → E} (hf : Measurable f) (c : E) :
    Measurable[samplingSigma prob S R n]
      (fun ω ↦ if i ∈ R (m + 1) ω then f (S.obs i (m + 1) ω) else c) := by
  have hopt := measurable_samplingSigma_obs_ite prob S R (Nat.le_add_left 1 m) hmn i
  have hdec : Measurable[MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance]
      (Option.elim' c f) := fun _ hs ↦ hf hs
  convert hdec.comp hopt using 1; ext ω; dsimp only [Function.comp_def]; split_ifs <;> simp

/-- For a valid sampling rule `R`, every `ℱ_n^R` is a sub-`σ`-algebra of the ambient `σ`-algebra
on `Ω`. -/
theorem samplingSigma_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (n : ℕ) :
    samplingSigma prob S R n ≤ (inferInstance : MeasurableSpace Ω) := by
  induction n with
  | zero => rw [samplingSigma_zero]; exact iSup_le fun k ↦ (S.measurable_rand 0 k).comap_le
  | succ n ih =>
    have hpre : preObsSigma prob S R n ≤ (inferInstance : MeasurableSpace Ω) :=
      sup_le ih (iSup_le fun k ↦ (S.measurable_rand (n + 1) k).comap_le)
    rw [samplingSigma_succ]
    refine sup_le hpre (iSup_le fun i ↦ ?_)
    exact (measurable_ite_some_none (hpre _ (hR.measurableSet_mem n i))
      (S.measurable_obs i (n + 1))).comap_le

/-- For a valid sampling rule `R`, `preObsSigma prob S R n` is a sub-`σ`-algebra of the ambient
`σ`-algebra on `Ω`. -/
theorem preObsSigma_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (n : ℕ) :
    preObsSigma prob S R n ≤ (inferInstance : MeasurableSpace Ω) :=
  (preObsSigma_le_samplingSigma_succ prob S R n).trans (samplingSigma_le prob S hR (n + 1))

/-- The filtration `{ℱ_n^R}_{n ≥ 0}` induced by a sampling rule `R`. -/
noncomputable def samplingFiltration (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq := samplingSigma prob S R
  mono' := samplingSigma_mono prob S R
  le' := samplingSigma_le prob S hR

@[simp]
theorem samplingFiltration_apply (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) (n : ℕ) :
    samplingFiltration prob S R hR n = samplingSigma prob S R n := rfl

/-- At every step `n`, the new pair `(Z(n + 1), X(n + 1))` is independent of `ℱ_n^R` under
every admissible `P_A`. -/
theorem indep_step_samplingFiltration (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (n : ℕ) :
    ProbabilityTheory.Indep (samplingFiltration prob S R hR n)
      (MeasurableSpace.comap
        (fun ω ↦ (fun k ↦ S.rand (n + 1) k ω, fun i ↦ S.obs i (n + 1) ω)) inferInstance)
      (S.meas A) := by
  let step : ℕ → Ω → (Fin (prob.M + 1) → ℝ) × (Fin prob.M → 𝕊) :=
    fun m ω ↦ (fun k ↦ S.rand m k ω, fun i ↦ S.obs i m ω)
  have hstep_meas : ∀ m, Measurable (step m) := fun m ↦
    (measurable_pi_iff.mpr fun k ↦ S.measurable_rand m k).prodMk
      (measurable_pi_iff.mpr fun i ↦ S.measurable_obs i m)
  have hblock_le : ∀ m,
      samplingSigma prob S R m ≤ TauCeti.Probability.blockSigma step (Set.Iic m) := by
    intro m; induction m with
    | zero =>
      rw [samplingSigma_zero]
      exact iSup_le fun k ↦ Measurable.comap_le <| (measurable_pi_apply k).comp
        (measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem (Z := step)
          (Set.mem_Iic.mpr le_rfl)))
    | succ m ih =>
      have hbm := TauCeti.Probability.blockSigma_mono (Z := step)
        (Set.Iic_subset_Iic.mpr (Nat.le_succ m))
      have hsm : Measurable[TauCeti.Probability.blockSigma step (Set.Iic (m + 1))] (step (m + 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := step) (Set.mem_Iic.mpr le_rfl)
      have hpre_le : preObsSigma prob S R m ≤
          TauCeti.Probability.blockSigma step (Set.Iic (m + 1)) :=
        sup_le (ih.trans hbm) (iSup_le fun k ↦
          ((measurable_pi_apply k).comp (measurable_fst.comp hsm)).comap_le)
      rw [samplingSigma_succ]
      refine sup_le hpre_le (iSup_le fun i ↦ ?_)
      exact (measurable_ite_some_none (hpre_le _ (hR.measurableSet_mem m i))
        ((measurable_pi_apply i).comp (measurable_snd.comp hsm))).comap_le
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (S.indep_time A hA) hstep_meas (Set.disjoint_singleton_right.mpr (by simp : n + 1 ∉ Set.Iic n))
  have hsing : TauCeti.Probability.blockSigma step {n + 1} =
      MeasurableSpace.comap (step (n + 1)) inferInstance := by
    rw [TauCeti.Probability.blockSigma_def]; simp
  rw [hsing] at hind; change ProbabilityTheory.Indep (samplingSigma prob S R n) _ (S.meas A)
  exact ProbabilityTheory.indep_of_indep_of_le_left hind (hblock_le n)

/-- On `ℱ_0^R = σ(Z(0))`, all admissible measures `P_A` agree. -/
theorem meas_trim_zero_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A C : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) :
    (S.meas A).trim ((samplingFiltration prob S R hR).le 0) =
      (S.meas C).trim ((samplingFiltration prob S R hR).le 0) := by
  have hcomap : samplingSigma prob S R 0 =
      MeasurableSpace.comap (fun ω k ↦ S.rand 0 k ω) inferInstance := by
    rw [samplingSigma_zero, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def]
  have hmap_eq : ∀ D ∈ prob.admissibleSets, (S.meas D).map (fun ω k ↦ S.rand 0 k ω) =
      Measure.pi (fun _ : Fin (prob.M + 1) ↦ uniformUnitMeasure) := fun D hD ↦ by
    have : IsProbabilityMeasure (S.meas D) := S.isProb D hD
    rw [(S.iIndepFun_rand hD 0).map_fun_eq_pi_map (fun k ↦ (S.measurable_rand 0 k).aemeasurable)]
    exact congrArg Measure.pi (funext fun k ↦ S.law_rand D hD 0 k)
  refine @Measure.ext Ω (samplingFiltration prob S R hR 0) _ _ fun s hs ↦ ?_
  have hs' := hs; change MeasurableSet[samplingSigma prob S R 0] s at hs
  rw [hcomap] at hs; rcases hs with ⟨t, ht, rfl⟩
  rw [trim_measurableSet_eq ((samplingFiltration prob S R hR).le 0) hs',
    trim_measurableSet_eq ((samplingFiltration prob S R hR).le 0) hs']
  have hm0 : Measurable (fun ω k ↦ S.rand 0 k ω) :=
    measurable_pi_iff.mpr fun k ↦ S.measurable_rand 0 k
  rw [← Measure.map_apply hm0 ht, ← Measure.map_apply hm0 ht, hmap_eq A hA, hmap_eq C hC]

/-- A stopping time `T : Ω → WithTop ℕ` is a valid stopping rule for `R` if it is a stopping time
with respect to `ℱ_n^R` and satisfies `1 ≤ T` everywhere. -/
def IsStoppingRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) (T : Ω → WithTop ℕ) : Prop :=
  IsStoppingTime (samplingFiltration prob S R hR) T ∧ ∀ ω, (1 : WithTop ℕ) ≤ T ω

/-- Definitional unfolding of `IsStoppingRule`. -/
theorem isStoppingRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) (T : Ω → WithTop ℕ) :
    IsStoppingRule prob S R hR T =
      (IsStoppingTime (samplingFiltration prob S R hR) T ∧ ∀ ω, (1 : WithTop ℕ) ≤ T ω) := rfl

omit [MeasurableSpace Ω] in
private lemma set_succ_le_eq_compl_le (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
  ext ω; by_cases h : T ω = ⊤
  · simp [h]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hk]
    exact (WithTop.coe_le_coe (α := ℕ)).trans <|
      Nat.succ_le_iff.trans (WithTop.coe_lt_coe (α := ℕ)).symm

private lemma lintegral_withTop_nat_eq_tsum (μ : Measure Ω) {T : Ω → WithTop ℕ}
    (hT : ∀ n : ℕ, MeasurableSet {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω}) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ = ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} := by
  have hpt : ∀ ω, ENat.toENNReal (T ω) =
      ∑' n : ℕ, {ω' | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
    by_cases h : T ω = ⊤
    · have hind : ∀ n : ℕ, {ω' | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator
          (1 : Ω → ℝ≥0∞) ω = 1 := fun n ↦ by rw [Set.indicator_of_mem (by simp [h]), Pi.one_apply]
      rw [(congrArg ENat.toENNReal h).trans ENat.toENNReal_top]
      simp_rw [hind]; exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
      have heq : ∑' n : ℕ, {ω' | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator
          (1 : Ω → ℝ≥0∞) ω = ∑ n ∈ Finset.range k, (1 : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range k)]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω := by
            rw [← hk]; exact (WithTop.coe_le_coe (α := ℕ)).mpr (Finset.mem_range.mp hn)
          rw [Set.indicator_of_mem hle, Pi.one_apply]
        · intro n hn
          have hnle : ¬ (((n + 1 : ℕ) : WithTop ℕ) ≤ T ω) := by
            rw [← hk]; exact mt (WithTop.coe_le_coe (α := ℕ)).mp
              (not_le.mpr (Nat.lt_succ_iff.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))))
          rw [Set.indicator_of_notMem hnle]
      rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)]
  simp_rw [funext hpt]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hT n)).aemeasurable]
  congr 1 with n; exact lintegral_indicator_one (hT n)

/-- Expected stopped sample count equals the sum over steps `n ≥ 0` of the probabilities that
`n + 1 ≤ T` and `i ∈ R (n + 1)`. -/
theorem lintegral_stoppedSampleCount_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (μ : Measure Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) (i : Fin prob.M) :
    ∫⁻ ω, stoppedSampleCount R i T ω ∂μ =
      ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} := by
  have hpt : ∀ ω, stoppedSampleCount R i T ω =
      ∑' n : ℕ, {ω' | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω' ∧ i ∈ R (n + 1) ω'}.indicator
        (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
    rw [stoppedSampleCount_def, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : ¬ (1 ≤ (0 : ℕ) ∧ ((0 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R 0 ω) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]; congr 1 with n
    by_cases h : ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨Nat.le_add_left 1 n, h⟩ hn,
        Set.indicator_of_mem h, Pi.one_apply]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy.2 h, Set.indicator_of_notMem h]
  have hm : ∀ n : ℕ, MeasurableSet {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} :=
    fun n ↦ by
      have hm1 : MeasurableSet {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} := by
        rw [set_succ_le_eq_compl_le]; exact ((samplingFiltration prob S R hR).le n _ (hT.1 n)).compl
      exact hm1.inter ((preObsSigma_le prob S hR n) _ (hR.measurableSet_mem n i))
  simp_rw [funext hpt]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hm n)).aemeasurable]
  congr 1 with n; exact lintegral_indicator_one (hm n)

/-- A sequence `Δ : ℕ → Ω → Finset (Fin prob.M)` is a valid decision rule if each `Δ n` is
`ℱ_n^R`-measurable and takes values in `prob.admissibleSets`. -/
def IsDecisionRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (Δ : ℕ → Ω → Finset (Fin prob.M)) : Prop :=
  (∀ n : ℕ, Measurable[samplingSigma prob S R n] (Δ n)) ∧ ∀ n ω, Δ n ω ∈ prob.admissibleSets

/-- Definitional unfolding of `IsDecisionRule`. -/
theorem isDecisionRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (Δ : ℕ → Ω → Finset (Fin prob.M)) :
    IsDecisionRule prob S R Δ = ((∀ n : ℕ, Measurable[samplingSigma prob S R n] (Δ n)) ∧
      ∀ n ω, Δ n ω ∈ prob.admissibleSets) := rfl

/-- Familywise error constraints: under every admissible `A`, the probabilities of at least one
false alarm and at least one missed detection upon stopping are at most `α` and `β`. -/
def SatisfiesErrorConstraints (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : Ω → WithTop ℕ) (Δ : ℕ → Ω → Finset (Fin prob.M)) (α β : ℝ) : Prop :=
  ∀ A ∈ prob.admissibleSets,
    (S.meas A).real {ω | T ω < ⊤ ∧ (MeasureTheory.stoppedValue Δ T ω \ A).Nonempty} ≤ α ∧
    (S.meas A).real {ω | T ω < ⊤ ∧ (A \ MeasureTheory.stoppedValue Δ T ω).Nonempty} ≤ β

/-- Definitional unfolding of `SatisfiesErrorConstraints`. -/
theorem satisfiesErrorConstraints_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : Ω → WithTop ℕ) (Δ : ℕ → Ω → Finset (Fin prob.M)) (α β : ℝ) :
    SatisfiesErrorConstraints prob S T Δ α β = (∀ A ∈ prob.admissibleSets,
      (S.meas A).real {ω | T ω < ⊤ ∧ (MeasureTheory.stoppedValue Δ T ω \ A).Nonempty} ≤ α ∧
      (S.meas A).real {ω | T ω < ⊤ ∧ (A \ MeasureTheory.stoppedValue Δ T ω).Nonempty} ≤ β) := rfl

/-- Sampling budget constraint: under every admissible `A`, the expected total number of samples
taken up to stopping is at most `K` times the expected stopping time. -/
def SatisfiesSamplingConstraint (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (T : Ω → WithTop ℕ) (K : ℝ) : Prop :=
  ∀ A ∈ prob.admissibleSets, ∑ i : Fin prob.M, ∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A) ≤
    ENNReal.ofReal K * ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)

/-- Definitional unfolding of `SatisfiesSamplingConstraint`. -/
theorem satisfiesSamplingConstraint_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (T : Ω → WithTop ℕ) (K : ℝ) :
    SatisfiesSamplingConstraint prob S R T K = (∀ A ∈ prob.admissibleSets,
      ∑ i : Fin prob.M, ∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A) ≤
        ENNReal.ofReal K * ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)) := rfl

/-- Conditional sampling budget constraint: for every admissible `A` and step `n`, on `{n + 1 ≤ T}`,
the conditional expectation of `|R(n + 1)|` given `ℱ_n^R` is at most `K` almost surely. -/
def SatisfiesCondSamplingConstraint (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (T : Ω → WithTop ℕ) (K : ℝ) : Prop :=
  ∀ A ∈ prob.admissibleSets, ∀ n : ℕ,
    ∀ᵐ ω ∂(S.meas A), ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω →
      (S.meas A)[fun ω' ↦ ((R (n + 1) ω').card : ℝ) | samplingSigma prob S R n] ω ≤ K

/-- Definitional unfolding of `SatisfiesCondSamplingConstraint`. -/
theorem satisfiesCondSamplingConstraint_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (T : Ω → WithTop ℕ) (K : ℝ) :
    SatisfiesCondSamplingConstraint prob S R T K = (∀ A ∈ prob.admissibleSets, ∀ n : ℕ,
      ∀ᵐ ω ∂(S.meas A), ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω →
        (S.meas A)[fun ω' ↦ ((R (n + 1) ω').card : ℝ) | samplingSigma prob S R n] ω ≤ K) := rfl

/-- The conditional sampling budget constraint implies the global sampling budget constraint for
every stopping rule. -/
theorem satisfiesSamplingConstraint_of_cond (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) {K : ℝ}
    (hcond : SatisfiesCondSamplingConstraint prob S R T K) :
    SatisfiesSamplingConstraint prob S R T K := by
  intro A hA; let μ := S.meas A; have : IsProbabilityMeasure μ := S.isProb A hA
  have hT_filt : ∀ n : ℕ,
      MeasurableSet[samplingSigma prob S R n] {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} := fun n ↦ by
    rw [set_succ_le_eq_compl_le]; exact (hT.1 n).compl
  have hT_meas : ∀ n : ℕ, MeasurableSet {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} := fun n ↦
    (samplingFiltration prob S R hR).le n _ (hT_filt n)
  have hK0 : 0 ≤ K := by
    have hnn : 0 ≤ᵐ[μ] μ[fun ω' ↦ ((R 1 ω').card : ℝ) | samplingSigma prob S R 0] :=
      condExp_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    rcases (hnn.and (hcond A hA 0)).exists with ⟨ω, h1, h2⟩
    exact h1.trans (h2 (hT.2 ω))
  have hstep : ∀ n : ℕ,
      ∑ i : Fin prob.M, μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} ≤
        ENNReal.ofReal K * μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} := by
    intro n; let sn := {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω}; have hsn_m := hT_meas n
    have hRm : ∀ i : Fin prob.M, MeasurableSet {ω | i ∈ R (n + 1) ω} := fun i ↦
      (preObsSigma_le prob S hR n) _ (hR.measurableSet_mem n i)
    have hLHS_eq :
        ∑ i : Fin prob.M, μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} =
          ∫⁻ ω in sn, ((R (n + 1) ω).card : ℝ≥0∞) ∂μ := by
      have hterm : ∀ i : Fin prob.M,
          μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} =
            ∫⁻ ω in sn, ({ω' | i ∈ R (n + 1) ω'}.indicator (1 : Ω → ℝ≥0∞)) ω ∂μ := fun i ↦ by
        rw [lintegral_indicator_one (hRm i), Measure.restrict_apply (hRm i), Set.inter_comm]; rfl
      simp_rw [hterm]
      rw [← lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hRm i)]
      refine setLIntegral_congr_fun hsn_m fun ω _ ↦ ?_
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hR_int : Integrable (fun ω ↦ ((R (n + 1) ω).card : ℝ)) μ := by
      refine Integrable.of_bound
        (((Measurable.of_discrete : Measurable (fun B : Finset (Fin prob.M) ↦ (B.card : ℝ))).comp
          ((hR n).mono (preObsSigma_le prob S hR n) le_rfl)).aestronglyMeasurable)
        (prob.M : ℝ) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin prob.M))
    have hreal_bound : ∫ ω in sn, ((R (n + 1) ω).card : ℝ) ∂μ ≤ K * μ.real sn := by
      rw [← setIntegral_condExp (samplingSigma_le prob S hR n) hR_int (hT_filt n)]
      calc ∫ ω in sn, μ[fun ω' ↦ ((R (n + 1) ω').card : ℝ) | samplingSigma prob S R n] ω ∂μ
          ≤ ∫ _ω in sn, K ∂μ := by
            refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (integrable_const K).integrableOn ?_
            rw [EventuallyLE, ae_restrict_iff' hsn_m]
            exact (hcond A hA n).mono fun ω hω hmem ↦ hω hmem
        _ = K * μ.real sn := by simp [measureReal_def, mul_comm]
    have hlint_eq : ∫⁻ ω in sn, ((R (n + 1) ω).card : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (∫ ω in sn, ((R (n + 1) ω).card : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hR_int.integrableOn
        (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
      exact setLIntegral_congr_fun hsn_m fun _ _ ↦ by simp
    rw [hLHS_eq, hlint_eq]
    exact (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq
      (by rw [ENNReal.ofReal_mul hK0, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ sn)])
  calc ∑ i : Fin prob.M, ∫⁻ ω, stoppedSampleCount R i T ω ∂μ
      = ∑ i : Fin prob.M, ∑' n : ℕ,
          μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} := by
        congr 1 with i; exact lintegral_stoppedSampleCount_eq prob S μ hR hT i
    _ = ∑' n : ℕ, ∑ i : Fin prob.M,
          μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω} :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ ≤ ∑' n : ℕ, ENNReal.ofReal K * μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal K * ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal K * ∫⁻ ω, ENat.toENNReal (T ω) ∂μ := by
        rw [lintegral_withTop_nat_eq_tsum μ hT_meas]

/-- Minimum expected time to stopping `𝒥_A(α, β, K)` in `ℝ≥0∞` over all policies `(R, T, Δ)` in
`𝒞(α, β, l, u, K)`. -/
noncomputable def optimalExpectedTimeENNReal (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (A : Finset (Fin prob.M)) (α β K : ℝ) : ℝ≥0∞ :=
  ⨅ (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) (T : Ω → WithTop ℕ)
    (_hT : IsStoppingRule prob S R hR T) (Δ : ℕ → Ω → Finset (Fin prob.M))
    (_hΔ : IsDecisionRule prob S R Δ) (_herr : SatisfiesErrorConstraints prob S T Δ α β)
    (_hsamp : SatisfiesSamplingConstraint prob S R T K),
    ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)

/-- Real-valued minimum expected time to stopping `𝒥_A(α, β, K)`. -/
noncomputable def optimalExpectedTime (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (A : Finset (Fin prob.M)) (α β K : ℝ) : ℝ :=
  (optimalExpectedTimeENNReal prob S A α β K).toReal

/-- Definitional unfolding of `optimalExpectedTimeENNReal`. -/
theorem optimalExpectedTimeENNReal_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (A : Finset (Fin prob.M)) (α β K : ℝ) :
    optimalExpectedTimeENNReal prob S A α β K =
      ⨅ (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R) (T : Ω → WithTop ℕ)
        (_hT : IsStoppingRule prob S R hR T) (Δ : ℕ → Ω → Finset (Fin prob.M))
        (_hΔ : IsDecisionRule prob S R Δ) (_herr : SatisfiesErrorConstraints prob S T Δ α β)
        (_hsamp : SatisfiesSamplingConstraint prob S R T K),
        ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) := rfl

/-- Definitional unfolding of `optimalExpectedTime`. -/
theorem optimalExpectedTime_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (A : Finset (Fin prob.M)) (α β K : ℝ) :
    optimalExpectedTime prob S A α β K = (optimalExpectedTimeENNReal prob S A α β K).toReal := rfl

/-- Any admissible policy `(R, T, Δ)` upper-bounds `optimalExpectedTimeENNReal`. -/
theorem optimalExpectedTimeENNReal_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (A : Finset (Fin prob.M)) {α β K : ℝ} {R : ℕ → Ω → Finset (Fin prob.M)}
    (hR : IsSamplingRule prob S R) {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    {Δ : ℕ → Ω → Finset (Fin prob.M)} (hΔ : IsDecisionRule prob S R Δ)
    (herr : SatisfiesErrorConstraints prob S T Δ α β)
    (hsamp : SatisfiesSamplingConstraint prob S R T K) :
    optimalExpectedTimeENNReal prob S A α β K ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) :=
  iInf₂_le_of_le R hR <| iInf₂_le_of_le T hT <| iInf₂_le_of_le Δ hΔ <| iInf₂_le herr hsamp

/-- A family of stopping times `(α, β) ↦ T α β` is first-order asymptotically optimal under
`P_A` at budget `K` (and log-error ratio `r` when `l < u`) if `E_A[T(α, β)] ~ 𝒥_A(α, β, K)`. -/
def IsAsymptoticallyOptimalUnder (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : ℝ → ℝ → Ω → WithTop ℕ) (K r : ℝ) (A : Finset (Fin prob.M)) : Prop :=
  AsympEq (fun p : ℝ × ℝ ↦ (∫⁻ ω, ENat.toENNReal (T p.1 p.2 ω) ∂(S.meas A)).toReal)
    (fun p : ℝ × ℝ ↦ optimalExpectedTime prob S A p.1 p.2 K) (asympRateFilter prob.l prob.u r)

/-- Definitional unfolding of `IsAsymptoticallyOptimalUnder`. -/
theorem isAsymptoticallyOptimalUnder_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : ℝ → ℝ → Ω → WithTop ℕ) (K r : ℝ) (A : Finset (Fin prob.M)) :
    IsAsymptoticallyOptimalUnder prob S T K r A =
      AsympEq (fun p : ℝ × ℝ ↦ (∫⁻ ω, ENat.toENNReal (T p.1 p.2 ω) ∂(S.meas A)).toReal)
        (fun p : ℝ × ℝ ↦ optimalExpectedTime prob S A p.1 p.2 K)
        (asympRateFilter prob.l prob.u r) := rfl

/-- A family of stopping times `(α, β) ↦ T α β` is asymptotically optimal if it is
asymptotically optimal under `P_A` simultaneously for every admissible `A ∈ 𝒫_{l, u}`. -/
def IsAsymptoticallyOptimal (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : ℝ → ℝ → Ω → WithTop ℕ) (K r : ℝ) : Prop :=
  ∀ A ∈ prob.admissibleSets, IsAsymptoticallyOptimalUnder prob S T K r A

/-- Definitional unfolding of `IsAsymptoticallyOptimal`. -/
theorem isAsymptoticallyOptimal_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (T : ℝ → ℝ → Ω → WithTop ℕ) (K r : ℝ) : IsAsymptoticallyOptimal prob S T K r =
      (∀ A ∈ prob.admissibleSets, IsAsymptoticallyOptimalUnder prob S T K r A) := rfl

end Policies

end Papers.arxiv_2111_09989
