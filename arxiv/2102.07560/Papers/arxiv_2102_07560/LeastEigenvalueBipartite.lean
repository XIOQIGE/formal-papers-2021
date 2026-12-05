module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07560.LeastEigenvalueChromatic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Bipartite Gain Bounds for the Least Eigenvalue

Formalizes the bipartite bounds for `λ₁(Φ)` in Section 4 (`\label{sec:least-eig-bounds}`,
`lines 411–499`) of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*
(`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Bipartition-oriented gain average**: `aThetaBip`, `aThetaBip_def`,
  `card_edgeFinset_eq_sum_bipartite`, `card_edgeFinset_eq_sum_bipartite_real`, `aThetaBip_nonneg`,
  `aThetaBip_le_two`, `aThetaBip_eq_aTheta_of_lt`, `aThetaBip_eq_aGain_of_zero`,
  `aThetaBip_eq_aTheta_of_im_eq_zero`.
- **Lemma 4.6 (`\label{chromres-3}`)**: `card_left_pos_of_isBipartiteWith`,
  `card_right_pos_of_isBipartiteWith`, `bipartiteRayleighBound`, `bipartiteRayleighBound_def`,
  `bipartiteRayleighBound_zero`, `minLapEigenvalue_le_bipartite_rayleigh`,
  `minLapEigenvalue_le_bipartite_rayleigh_of_lt`.
- **Theorem 4.7 (`\label{bipart-refine}`) and optimality**: `bipartiteOptBound`,
  `bipartiteOptBound_def`, `bipartiteOptBound_a_one`, `bipartiteOptBound_a_one_of_le`,
  `bipartiteOptBound_le_bipartiteRayleigh`, `bipartiteRayleighBound_attained_ne_one`,
  `bipartiteRayleighBound_attained_one_of_le`, `tendsto_bipartiteRayleighBound_one_atTop`,
  `bipartiteRayleighBound_one_limit_lt_zero`, `minLapEigenvalue_le_bipartite_opt`,
  `minLapEigenvalue_le_bipartite_opt_of_lt`, `minLapEigenvalue_le_bipartite_source_piecewise`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`:
- Section 4, Lemma 4.6 (`\label{chromres-3}`, `lines 411–439`):
  `aThetaBip`, `bipartiteRayleighBound`, `minLapEigenvalue_le_bipartite_rayleigh`,
  `minLapEigenvalue_le_bipartite_rayleigh_of_lt`.
- Section 4, Theorem 4.7 (`\label{bipart-refine}`, `lines 445–499`):
  `bipartiteOptBound`, `minLapEigenvalue_le_bipartite_opt`,
  `minLapEigenvalue_le_bipartite_opt_of_lt`, `minLapEigenvalue_le_bipartite_source_piecewise`,
  optimality and `Filter.atTop` limit theorems.

## Formalization notes

- In Lemma 4.6 (`\label{chromres-3}`, `lines 411–427`), the proof uses the `V₁ → V₂` oriented
  sum `aThetaBip` rather than the fixed index-order `aTheta` of Definition 4.1 (`line 227`).
  On complex gain graphs with nonzero imaginary part and interleaved vertex order across `V₁` and
  `V₂`, `aTheta` can differ from `aThetaBip` and invalidate Lemma 4.6 and Theorem 4.7 (see
  `README.md#formalization-notes`). `minLapEigenvalue_le_bipartite_rayleigh` and
  `minLapEigenvalue_le_bipartite_opt` hold unconditionally for `aThetaBip`, and the `*_of_lt`
  theorems recover `aTheta` when `V₁` precedes `V₂` (or for real gains / `θ = 0`).
- In Theorem 4.7 (`\label{bipart-refine}`, `lines 445–498`):
  (1) When `a = 1`, the source states `m / |V₂|` (attained at `γ = 0`); this upper bound is valid
  (`minLapEigenvalue_le_bipartite_source_piecewise`), but when `|V₂| < |V₁|` it is the maximum of
  Lemma 4.6 over `γ`, whereas the infimum `m / |V₁| = m / max(|V₁|, |V₂|)` is approached as
  `γ → ∞` (`bipartiteOptBound_a_one` and `tendsto_bipartiteRayleighBound_one_atTop`).
  (2) In the `a ≠ 1` proof (`lines 488–493`), the critical point printed with `+ √(...)`
  evaluates to `(m / 2)(n + √(...)) / (|V₁| |V₂|)` (the maximum over `γ`); the minimum
  `bipartiteOptBound` is attained at the `- √(...)` root
  `(|V₂| - |V₁| - √(...)) / (2 (a - 1) |V₁|)` (`bipartiteRayleighBound_attained_ne_one`).
-/

public section

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Bipartition-Oriented Gain Average `aThetaBip` -/

private lemma norm_ofAdj_mul_exp {V : Type*} {G : SimpleGraph V} (φ : G.UnitGain) {u v : V}
    (h : G.Adj u v) (θ : ℝ) :
    ‖(φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 := by
  rw [norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma sum_bipartite_eq_sum_univ_ite {V : Type*} [Fintype V] [DecidableEq V]
    (V₁ V₂ : Finset V) (g : V → V → ℝ) :
    (∑ u ∈ V₁, ∑ v ∈ V₂, g u v) =
      ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0 := by
  have hV1 : V₁ = Finset.univ.filter (fun u : V ↦ u ∈ V₁) := by ext; simp
  have hV2 : V₂ = Finset.univ.filter (fun v : V ↦ v ∈ V₂) := by ext; simp
  conv_lhs => rw [hV1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ V₁
  · simp only [hu, true_and, ↓reduceIte]
    conv_lhs => rw [hV2, Finset.sum_filter]
  · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]

section BipartiteGainAverage

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Phase-rotated average gain deviation `a_θ(Φ)` oriented from `V₁` to `V₂`
(evaluating to `0` by totalized real division when `G.edgeFinset` is empty). -/
noncomputable def aThetaBip (φ : G.UnitGain) (V₁ V₂ : Finset V) (θ : ℝ) : ℝ :=
  (∑ u ∈ V₁, ∑ v ∈ V₂,
    if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) else 0) /
    (G.edgeFinset.card : ℝ)

/-- Definitional expansion of `aThetaBip`. -/
theorem aThetaBip_def (φ : G.UnitGain) (V₁ V₂ : Finset V) (θ : ℝ) :
    aThetaBip φ V₁ V₂ θ =
      (∑ u ∈ V₁, ∑ v ∈ V₂,
        if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) else 0) /
        (G.edgeFinset.card : ℝ) := by rfl

/-- In a graph bipartite on `(V₁, V₂)`, the number of edges equals the `V₁ × V₂` adjacency
count. -/
theorem card_edgeFinset_eq_sum_bipartite {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    G.edgeFinset.card = ∑ u ∈ V₁, ∑ v ∈ V₂, if G.Adj u v then 1 else 0 := by
  rw [← G.isBipartiteWith_sum_degrees_eq_card_edges hbip]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← G.card_neighborFinset_eq_degree, G.isBipartiteWith_neighborFinset hbip hu,
    Finset.card_filter]

/-- Real-cast version of `card_edgeFinset_eq_sum_bipartite`. -/
theorem card_edgeFinset_eq_sum_bipartite_real {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    (G.edgeFinset.card : ℝ) = ∑ u ∈ V₁, ∑ v ∈ V₂, if G.Adj u v then (1 : ℝ) else 0 := by
  have h := congrArg (Nat.cast (R := ℝ)) (card_edgeFinset_eq_sum_bipartite hbip)
  simpa using h

/-- Nonnegativity of `aThetaBip`. -/
theorem aThetaBip_nonneg (φ : G.UnitGain) (V₁ V₂ : Finset V) (θ : ℝ) :
    0 ≤ aThetaBip φ V₁ V₂ θ := by
  rw [aThetaBip_def]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
    (Nat.cast_nonneg _)
  split_ifs with h
  · have hre := (Complex.re_le_norm _).trans_eq (norm_ofAdj_mul_exp φ h θ)
    linarith
  · exact le_rfl

/-- Upper bound `aThetaBip φ V₁ V₂ θ ≤ 2` on a bipartite graph. -/
theorem aThetaBip_le_two (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (θ : ℝ) :
    aThetaBip φ V₁ V₂ θ ≤ 2 := by
  rw [aThetaBip_def]
  by_cases he : G.edgeFinset.Nonempty
  · have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    rw [div_le_iff₀ hm_pos, card_edgeFinset_eq_sum_bipartite_real hbip, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · have habs := Complex.abs_re_le_norm ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I))
      rw [norm_ofAdj_mul_exp φ h θ] at habs
      linarith [(abs_le.mp habs).1]
    · norm_num
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    simp [he]

/-- When every edge from `V₁` to `V₂` satisfies `u < v` under `[LinearOrder V]`, `aThetaBip`
coincides with `aTheta`. -/
theorem aThetaBip_eq_aTheta_of_lt [LinearOrder V] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hlt : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u < v) (θ : ℝ) :
    aThetaBip φ V₁ V₂ θ = aTheta φ θ := by
  rw [aThetaBip_def, aTheta_def]
  congr 1
  let g : V → V → ℝ := fun u v ↦
    if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) else 0
  have hL :
      (∑ u ∈ V₁, ∑ v ∈ V₂,
        if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) else 0) =
      ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0 :=
    sum_bipartite_eq_sum_univ_ite V₁ V₂ g
  have hR :
      (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        (1 - (φ.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) =
      ∑ i : V, ∑ j : V, if i < j then g i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · by_cases hlt_ij : i < j
      · simp only [hij, hlt_ij, and_self, ↓reduceIte, g, ↓reduceDIte, φ.adjMatrix_apply_of_adj hij]
      · simp only [hij, hlt_ij, false_and, ↓reduceIte]
    · by_cases hlt_ij : i < j <;> simp only [hij, hlt_ij, and_false, ↓reduceIte, g, ↓reduceDIte]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : G.Adj i j
  · rcases hbip.mem_of_adj hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi' : i ∈ V₁ := Finset.mem_coe.mp hi
      have hj' : j ∈ V₂ := Finset.mem_coe.mp hj
      have hlt_ij : i < j := hlt i hi' j hj' hij
      simp only [hi', hj', and_self, hlt_ij, ↓reduceIte]
    · have hi1 : i ∉ V₁ := fun hi1 ↦
        Set.disjoint_right.mp hbip.disjoint hi (Finset.mem_coe.mpr hi1)
      have hji_lt : j < i := hlt j (Finset.mem_coe.mp hj) i (Finset.mem_coe.mp hi) hij.symm
      have hij_nlt : ¬ i < j := lt_asymm hji_lt
      simp only [hi1, false_and, hij_nlt, ↓reduceIte]
  · simp only [g, hij, ↓reduceDIte, ite_self]

/-- At `θ = 0`, `aThetaBip φ V₁ V₂ 0` unconditionally equals `aGain φ` on any bipartite graph. -/
theorem aThetaBip_eq_aGain_of_zero [LinearOrder V] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    aThetaBip φ V₁ V₂ 0 = aGain φ := by
  rw [aThetaBip_def, aGain_eq_symm]
  let g : V → V → ℝ := fun u v ↦
    if h : G.Adj u v then (1 - (φ.ofAdj h : ℂ).re) else 0
  have hg_symm : ∀ u v : V, g u v = g v u := fun u v ↦ by
    by_cases h : G.Adj u v
    · simp only [g, h, h.symm, ↓reduceDIte, φ.coe_ofAdj_symm h, Complex.star_def,
        Complex.conj_re]
    · have h' : ¬ G.Adj v u := fun hadj ↦ h hadj.symm
      simp only [g, h, h', ↓reduceDIte]
  have hbip_num :
      (∑ u ∈ V₁, ∑ v ∈ V₂,
        if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)).re)
        else 0) =
      ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0 := by
    have h0 : ∀ u v : V,
        (if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)).re)
          else 0) = g u v := fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceDIte, g, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      · simp only [h, ↓reduceDIte, g]
    simp_rw [h0]
    exact sum_bipartite_eq_sum_univ_ite V₁ V₂ g
  have hdart : (∑ d : G.Dart, (1 - (φ.ofAdj d.adj : ℂ).re)) = ∑ u : V, ∑ v : V, g u v := by
    have hfilt : (∑ u : V, ∑ v : V, g u v) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), g p.1 p.2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : G.Adj u v <;> simp only [g, h, ↓reduceDIte, ↓reduceIte]
    rw [hfilt]
    refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
      (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun d _ ↦ by cases d; rfl) (fun _ _ ↦ rfl)
      fun d _ ↦ ?_
    rcases d with ⟨⟨u, v⟩, h⟩
    simp only [g, h, ↓reduceDIte]
  have hsplit : (∑ u : V, ∑ v : V, g u v) =
      2 * ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0 := by
    have hadd : (∑ u : V, ∑ v : V, g u v) =
        (∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0) +
        (∑ u : V, ∑ v : V, if u ∈ V₂ ∧ v ∈ V₁ then g u v else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : G.Adj u v
      · rcases hbip.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hu1 : u ∈ V₁ := Finset.mem_coe.mp hu
          have hv2 : v ∈ V₂ := Finset.mem_coe.mp hv
          have hu2 : u ∉ V₂ := fun hu2 ↦
            Set.disjoint_left.mp hbip.disjoint hu (Finset.mem_coe.mpr hu2)
          simp only [hu1, hv2, and_self, hu2, false_and, ↓reduceIte, add_zero]
        · have hu2 : u ∈ V₂ := Finset.mem_coe.mp hu
          have hv1 : v ∈ V₁ := Finset.mem_coe.mp hv
          have hu1 : u ∉ V₁ := fun hu1 ↦
            Set.disjoint_right.mp hbip.disjoint hu (Finset.mem_coe.mpr hu1)
          simp only [hu2, hv1, and_self, hu1, false_and, ↓reduceIte, zero_add]
      · simp only [g, h, ↓reduceDIte, ite_self, add_zero]
    have hsym : (∑ u : V, ∑ v : V, if u ∈ V₂ ∧ v ∈ V₁ then g u v else 0) =
        ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then g u v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [and_comm (a := v ∈ V₂) (b := u ∈ V₁), hg_symm v u]
    rw [hadd, hsym, ← two_mul]
  rw [hbip_num, hdart, hsplit]
  by_cases hm : (G.edgeFinset.card : ℝ) = 0
  · simp [hm]
  · exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

/-- When every edge gain is real (`Im(φ(u, v)) = 0`), `aThetaBip` equals `aTheta` for all `θ`
regardless of vertex ordering. -/
theorem aThetaBip_eq_aTheta_of_im_eq_zero [LinearOrder V] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (him : ∀ {u v : V} (h : G.Adj u v), (φ.ofAdj h : ℂ).im = 0) (θ : ℝ) :
    aThetaBip φ V₁ V₂ θ = aTheta φ θ := by
  have him_re : ∀ {u v : V} (h : G.Adj u v),
      ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re =
        (φ.ofAdj h : ℂ).re * Real.cos θ := fun {u v} h ↦ by
    have hexp : (Complex.exp (θ * Complex.I)).re = Real.cos θ := by
      rw [Complex.exp_ofReal_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [Complex.mul_re, him h, zero_mul, sub_zero, hexp]
  by_cases he : G.edgeFinset.Nonempty
  · have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    have h0 := aThetaBip_eq_aGain_of_zero φ hbip
    rw [aThetaBip_def, aGain_def, aTheta_def] at h0
    have hnum0 : (∑ u ∈ V₁, ∑ v ∈ V₂, if h : G.Adj u v then (1 - (φ.ofAdj h : ℂ).re) else 0) =
        ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
          (1 - (φ.adjMatrix i j).re) := by
      have h' := (div_left_inj₀ hm_pos.ne').mp h0
      have h0exp : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
      simpa [h0exp] using h'
    have hL :
        (∑ u ∈ V₁, ∑ v ∈ V₂,
          if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) else 0) =
        (1 - Real.cos θ) * (G.edgeFinset.card : ℝ) +
          Real.cos θ *
            ∑ u ∈ V₁, ∑ v ∈ V₂, if h : G.Adj u v then (1 - (φ.ofAdj h : ℂ).re) else 0 := by
      rw [card_edgeFinset_eq_sum_bipartite_real hbip, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with h
      · rw [him_re h]; ring
      · ring
    have hR :
        (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
          (1 - (φ.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) =
        (1 - Real.cos θ) * (G.edgeFinset.card : ℝ) +
          Real.cos θ *
            ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
              (1 - (φ.adjMatrix i j).re) := by
      have hcard : (G.edgeFinset.card : ℝ) =
          ∑ i : V, ∑ _j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), (1 : ℝ) := by
        have h2 : 2 * ∑ i : V, ∑ _j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), (1 : ℝ) =
            2 * (G.edgeFinset.card : ℝ) := by
          have hdeg : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
            exact_mod_cast G.sum_degrees_eq_twice_card_edges
          rw [← hdeg]
          have hsum_deg : (∑ u : V, (G.degree u : ℝ)) =
              ∑ i : V, ∑ j : V, if G.Adj i j then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← G.card_neighborFinset_eq_degree,
              show G.neighborFinset u = Finset.univ.filter (G.Adj u) from by
                ext v; simp [SimpleGraph.mem_neighborFinset],
              Finset.card_filter]
            push_cast
            rfl
          rw [hsum_deg]
          have hpair : (∑ i : V, ∑ j : V, if G.Adj i j then (1 : ℝ) else 0) =
              (∑ i : V, ∑ j : V, if i < j ∧ G.Adj i j then (1 : ℝ) else 0) +
              (∑ i : V, ∑ j : V, if j < i ∧ G.Adj j i then (1 : ℝ) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : G.Adj i j
            · rcases lt_trichotomy i j with h12 | rfl | h21
              · simp [hij, h12, lt_asymm h12]
              · exact absurd rfl hij.ne
              · simp [hij, hij.symm, h21, lt_asymm h21]
            · simp [hij, show ¬ G.Adj j i from fun h' ↦ hij h'.symm]
          rw [hpair, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun i j ↦ if j < i ∧ G.Adj j i then (1 : ℝ) else 0), ← two_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
        linarith
      rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : G.Adj i j := (Finset.mem_filter.mp hj).2.2
      rw [φ.adjMatrix_apply_of_adj hij, him_re hij]
      ring
    rw [aThetaBip_def, aTheta_def, hL, hR, hnum0]
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [aThetaBip_def, aTheta_def, he, Finset.card_empty, Nat.cast_zero, div_zero, div_zero]

end BipartiteGainAverage

/-! ### 2. Bipartite Rayleigh Bound -/

section BipartiteRayleigh

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Positivity of `V₁.card` when `G` is bipartite on `(V₁, V₂)` with at least one edge. -/
theorem card_left_pos_of_isBipartiteWith {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (he : G.edgeFinset.Nonempty) :
    0 < V₁.card := by
  obtain ⟨e, he_mem⟩ := he
  rcases e with ⟨u, v⟩
  rcases hbip.mem_of_adj ((G.mem_edgeFinset).mp he_mem) with ⟨hu, _⟩ | ⟨_, hv⟩
  · exact Finset.card_pos.mpr ⟨u, Finset.mem_coe.mp hu⟩
  · exact Finset.card_pos.mpr ⟨v, Finset.mem_coe.mp hv⟩

/-- Positivity of `V₂.card` when `G` is bipartite on `(V₁, V₂)` with at least one edge. -/
theorem card_right_pos_of_isBipartiteWith {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (he : G.edgeFinset.Nonempty) :
    0 < V₂.card :=
  card_left_pos_of_isBipartiteWith hbip.symm he

/-- Parametric bipartite Rayleigh upper bound `(m / v₁) * (((γ - 1)² + 2 γ a) / (γ² + v₂ / v₁))`.
-/
noncomputable def bipartiteRayleighBound (m v₁ v₂ a γ : ℝ) : ℝ :=
  (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁))

/-- Definitional expansion of `bipartiteRayleighBound`. -/
theorem bipartiteRayleighBound_def (m v₁ v₂ a γ : ℝ) :
    bipartiteRayleighBound m v₁ v₂ a γ =
      (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁)) := by rfl

/-- Evaluation of `bipartiteRayleighBound` at `γ = 0`. -/
theorem bipartiteRayleighBound_zero (m v₁ v₂ a : ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    bipartiteRayleighBound m v₁ v₂ a 0 = m / v₂ := by
  rw [bipartiteRayleighBound_def]
  field_simp [hv₁, hv₂]
  ring

private lemma bipartiteRayleighBound_eq_div (m v₁ v₂ a γ : ℝ) (hv₁ : v₁ ≠ 0) :
    bipartiteRayleighBound m v₁ v₂ a γ =
      m * ((γ - 1) ^ 2 + 2 * γ * a) / (v₁ * γ ^ 2 + v₂) := by
  rw [bipartiteRayleighBound_def]
  have hden : γ ^ 2 + v₂ / v₁ = (v₁ * γ ^ 2 + v₂) / v₁ := by
    rw [add_div' _ _ _ hv₁, mul_comm]
  rw [hden, div_div_eq_mul_div, div_mul_div_comm, ← mul_assoc, mul_comm v₁]
  exact mul_div_mul_right _ _ hv₁

private noncomputable def bipartiteTestVec [DecidableEq V] (V₁ : Finset V) (γ θ : ℝ)
    (v : V) : ℂ :=
  if v ∈ V₁ then (γ : ℂ) else Complex.exp (θ * Complex.I)

private noncomputable def bipartiteEdgeTerm [DecidableEq V] (φ : G.UnitGain) (V₁ : Finset V)
    (γ θ : ℝ) (u v : V) : ℝ :=
  if h : G.Adj u v then
    ‖bipartiteTestVec V₁ γ θ u - (φ.ofAdj h : ℂ) * bipartiteTestVec V₁ γ θ v‖ ^ 2
  else 0

/-- For a bipartite unit gain graph on `(V₁, V₂)` with `V₁ ∪ V₂ = Finset.univ` and at least one
edge, `λ₁(Φ)` satisfies the `γ`-parametric Rayleigh upper bound with `aThetaBip φ V₁ V₂ θ` for all
`γ, θ : ℝ`. -/
theorem minLapEigenvalue_le_bipartite_rayleigh [DecidableEq V] (φ : G.UnitGain)
    {V₁ V₂ : Finset V} (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V))
    (hcov : V₁ ∪ V₂ = Finset.univ) (he : G.edgeFinset.Nonempty) (γ θ : ℝ) :
    φ.minLapEigenvalue ≤
      bipartiteRayleighBound (G.edgeFinset.card : ℝ) (V₁.card : ℝ) (V₂.card : ℝ)
        (aThetaBip φ V₁ V₂ θ) γ := by
  have hv₁_pos : (0 : ℝ) < (V₁.card : ℝ) :=
    Nat.cast_pos.mpr (card_left_pos_of_isBipartiteWith hbip he)
  have hv₂_pos : (0 : ℝ) < (V₂.card : ℝ) :=
    Nat.cast_pos.mpr (card_right_pos_of_isBipartiteWith hbip he)
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_coe.mp hbip.disjoint
  have hden_pos : (0 : ℝ) < (V₁.card : ℝ) * γ ^ 2 + (V₂.card : ℝ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hv₁_pos.le (sq_nonneg γ)) hv₂_pos
  have hnorm_sq : ∑ v : V, ‖bipartiteTestVec V₁ γ θ v‖ ^ 2 =
      (V₁.card : ℝ) * γ ^ 2 + (V₂.card : ℝ) := by
    rw [← hcov, Finset.sum_union hdisj]
    have h1 : ∑ v ∈ V₁, ‖bipartiteTestVec V₁ γ θ v‖ ^ 2 = (V₁.card : ℝ) * γ ^ 2 := by
      have hconst : ∑ v ∈ V₁, ‖bipartiteTestVec V₁ γ θ v‖ ^ 2 = ∑ _ ∈ V₁, γ ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by
          simp [bipartiteTestVec, hv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ V₂, ‖bipartiteTestVec V₁ γ θ v‖ ^ 2 = (V₂.card : ℝ) := by
      have hconst : ∑ v ∈ V₂, ‖bipartiteTestVec V₁ γ θ v‖ ^ 2 = ∑ _ ∈ V₂, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdisj hv
          simp [bipartiteTestVec, hv1, Complex.norm_exp_ofReal_mul_I]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have hq_symm : ∀ u v : V, bipartiteEdgeTerm φ V₁ γ θ u v = bipartiteEdgeTerm φ V₁ γ θ v u :=
    fun u v ↦ by
      by_cases h : G.Adj u v
      · simp only [bipartiteEdgeTerm, h, h.symm, ↓reduceDIte]
        rw [← edgeDiffNormSq_mk_of_adj φ (bipartiteTestVec V₁ γ θ) h, Sym2.eq_swap,
          edgeDiffNormSq_mk_of_adj φ (bipartiteTestVec V₁ γ θ) h.symm]
      · have h' : ¬ G.Adj v u := fun hadj ↦ h hadj.symm
        simp only [bipartiteEdgeTerm, h, h', ↓reduceDIte]
  have hq_split : (∑ u : V, ∑ v : V, bipartiteEdgeTerm φ V₁ γ θ u v) =
      2 * ∑ u ∈ V₁, ∑ v ∈ V₂, bipartiteEdgeTerm φ V₁ γ θ u v := by
    have hadd : (∑ u : V, ∑ v : V, bipartiteEdgeTerm φ V₁ γ θ u v) =
        (∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then bipartiteEdgeTerm φ V₁ γ θ u v else 0) +
        (∑ u : V, ∑ v : V, if u ∈ V₂ ∧ v ∈ V₁ then bipartiteEdgeTerm φ V₁ γ θ u v else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : G.Adj u v
      · rcases hbip.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hu1 : u ∈ V₁ := Finset.mem_coe.mp hu
          have hv2 : v ∈ V₂ := Finset.mem_coe.mp hv
          have hu2 : u ∉ V₂ := fun hu2 ↦
            Set.disjoint_left.mp hbip.disjoint hu (Finset.mem_coe.mpr hu2)
          simp only [hu1, hv2, and_self, hu2, false_and, ↓reduceIte, add_zero]
        · have hu2 : u ∈ V₂ := Finset.mem_coe.mp hu
          have hv1 : v ∈ V₁ := Finset.mem_coe.mp hv
          have hu1 : u ∉ V₁ := fun hu1 ↦
            Set.disjoint_right.mp hbip.disjoint hu (Finset.mem_coe.mpr hu1)
          simp only [hu2, hv1, and_self, hu1, false_and, ↓reduceIte, zero_add]
      · simp only [bipartiteEdgeTerm, h, ↓reduceDIte, ite_self, add_zero]
    have hsym : (∑ u : V, ∑ v : V, if u ∈ V₂ ∧ v ∈ V₁ then bipartiteEdgeTerm φ V₁ γ θ u v else 0) =
        ∑ u : V, ∑ v : V, if u ∈ V₁ ∧ v ∈ V₂ then bipartiteEdgeTerm φ V₁ γ θ u v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [and_comm (a := v ∈ V₂) (b := u ∈ V₁), hq_symm v u]
    rw [hadd, hsym, ← two_mul, ← sum_bipartite_eq_sum_univ_ite V₁ V₂ (bipartiteEdgeTerm φ V₁ γ θ)]
  have hq_edge : ∀ (u : V) (_hu : u ∈ V₁) (v : V) (hv : v ∈ V₂) (h : G.Adj u v),
      bipartiteEdgeTerm φ V₁ γ θ u v =
        (γ - 1) ^ 2 + 2 * γ * (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re) :=
    fun u hu v hv h ↦ by
      have hv1 : v ∉ V₁ := Finset.disjoint_right.mp hdisj hv
      simp only [bipartiteEdgeTerm, h, ↓reduceDIte, bipartiteTestVec, hu, hv1, ↓reduceIte]
      set z : ℂ := (φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)
      have hz_norm : ‖z‖ = 1 := norm_ofAdj_mul_exp φ h θ
      have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have hnsq := congrArg (· ^ 2) hz_norm
        rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnsq
        linarith
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        mul_neg, neg_mul]
      linear_combination hz_sq
  have hquad : (∑ u ∈ V₁, ∑ v ∈ V₂, bipartiteEdgeTerm φ V₁ γ θ u v) =
      (G.edgeFinset.card : ℝ) * ((γ - 1) ^ 2 + 2 * γ * aThetaBip φ V₁ V₂ θ) := by
    have ha_mul : (G.edgeFinset.card : ℝ) * aThetaBip φ V₁ V₂ θ =
        ∑ u ∈ V₁, ∑ v ∈ V₂,
          if h : G.Adj u v then (1 - ((φ.ofAdj h : ℂ) * Complex.exp (θ * Complex.I)).re)
          else 0 := by
      rw [aThetaBip_def, mul_div_cancel₀ _ hm_pos.ne']
    rw [mul_add, ← mul_assoc, mul_comm (G.edgeFinset.card : ℝ) (2 * γ), mul_assoc, ha_mul,
      card_edgeFinset_eq_sum_bipartite_real hbip, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    split_ifs with h
    · rw [hq_edge u hu v hv h]
      ring
    · simp only [bipartiteEdgeTerm, h, ↓reduceDIte]
      ring
  have hle : φ.minLapEigenvalue * ((V₁.card : ℝ) * γ ^ 2 + (V₂.card : ℝ)) ≤
      (G.edgeFinset.card : ℝ) * ((γ - 1) ^ 2 + 2 * γ * aThetaBip φ V₁ V₂ θ) := by
    have hray := φ.minLapEigenvalue_mul_le_rayleigh (bipartiteTestVec V₁ γ θ)
    have hray_eq : (∑ u : V, ∑ v : V,
        if h : G.Adj u v then
          ‖bipartiteTestVec V₁ γ θ u - (φ.ofAdj h : ℂ) * bipartiteTestVec V₁ γ θ v‖ ^ 2
        else 0) = ∑ u : V, ∑ v : V, bipartiteEdgeTerm φ V₁ γ θ u v := rfl
    rw [hnorm_sq, hray_eq, hq_split, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), hquad]
      at hray
    exact hray
  rw [bipartiteRayleighBound_eq_div _ _ _ _ _ hv₁_pos.ne']
  exact (le_div_iff₀ hden_pos).mpr hle

/-- Specialization of `minLapEigenvalue_le_bipartite_rayleigh` to `aTheta φ θ` when `V₁` precedes
`V₂` along `[LinearOrder V]`. -/
theorem minLapEigenvalue_le_bipartite_rayleigh_of_lt [DecidableEq V] [LinearOrder V]
    (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hcov : V₁ ∪ V₂ = Finset.univ)
    (he : G.edgeFinset.Nonempty) (hlt : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u < v) (γ θ : ℝ) :
    φ.minLapEigenvalue ≤
      bipartiteRayleighBound (G.edgeFinset.card : ℝ) (V₁.card : ℝ) (V₂.card : ℝ)
        (aTheta φ θ) γ := by
  rw [← aThetaBip_eq_aTheta_of_lt φ hbip hlt θ]
  exact minLapEigenvalue_le_bipartite_rayleigh φ hbip hcov he γ θ

end BipartiteRayleigh

/-! ### 3. Optimal Bipartite Bound and Asymptotic Infimum -/

section BipartiteOptimal

/-- Optimal bipartite upper bound formula
`(m / 2) * (n - √(n² - 4 a (2 - a) v₁ v₂)) / (v₁ v₂)`. -/
noncomputable def bipartiteOptBound (m n v₁ v₂ a : ℝ) : ℝ :=
  (m / 2) * (n - Real.sqrt (n ^ 2 - 4 * a * (2 - a) * v₁ * v₂)) / (v₁ * v₂)

/-- Definitional expansion of `bipartiteOptBound`. -/
theorem bipartiteOptBound_def (m n v₁ v₂ a : ℝ) :
    bipartiteOptBound m n v₁ v₂ a =
      (m / 2) * (n - Real.sqrt (n ^ 2 - 4 * a * (2 - a) * v₁ * v₂)) / (v₁ * v₂) := by rfl

private lemma disc_eq (v₁ v₂ a : ℝ) :
    (v₁ + v₂) ^ 2 - 4 * a * (2 - a) * v₁ * v₂ =
      (v₂ - v₁) ^ 2 + 4 * (a - 1) ^ 2 * v₁ * v₂ := by ring

/-- At `a = 1` with `n = v₁ + v₂` and `0 < v₁, v₂`, `bipartiteOptBound` simplifies to
`m / max v₁ v₂`. -/
theorem bipartiteOptBound_a_one (m : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    bipartiteOptBound m (v₁ + v₂) v₁ v₂ 1 = m / max v₁ v₂ := by
  rw [bipartiteOptBound_def]
  have hsq : (v₁ + v₂) ^ 2 - 4 * 1 * (2 - 1) * v₁ * v₂ = (v₁ - v₂) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_or_gt v₁ v₂ with hle | hlt
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]
    field_simp [hv₁.ne', hv₂.ne']
    ring
  · rw [abs_of_pos (sub_pos.mpr hlt), max_eq_left hlt.le]
    field_simp [hv₁.ne', hv₂.ne']
    ring

/-- When `a = 1` and `v₁ ≤ v₂`, `bipartiteOptBound` equals `m / v₂`. -/
theorem bipartiteOptBound_a_one_of_le (m : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hle : v₁ ≤ v₂) :
    bipartiteOptBound m (v₁ + v₂) v₁ v₂ 1 = m / v₂ := by
  rw [bipartiteOptBound_a_one m hv₁ hv₂, max_eq_right hle]

/-- Universal lower optimality: `bipartiteOptBound m (v₁ + v₂) v₁ v₂ a` is at most
`bipartiteRayleighBound m v₁ v₂ a γ` for every `γ : ℝ`. -/
theorem bipartiteOptBound_le_bipartiteRayleigh {m v₁ v₂ : ℝ} (hm : 0 ≤ m) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (a γ : ℝ) :
    bipartiteOptBound m (v₁ + v₂) v₁ v₂ a ≤ bipartiteRayleighBound m v₁ v₂ a γ := by
  set D : ℝ := Real.sqrt ((v₁ + v₂) ^ 2 - 4 * a * (2 - a) * v₁ * v₂)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (v₂ - v₁) ^ 2 + 4 * (a - 1) ^ 2 * v₁ * v₂ := by
    dsimp [D]
    rw [Real.sq_sqrt (by rw [disc_eq]; positivity)]
    exact disc_eq v₁ v₂ a
  have hden_pos : 0 < v₁ * γ ^ 2 + v₂ := by positivity
  rw [bipartiteOptBound_def, bipartiteRayleighBound_def]
  change (m / 2) * (v₁ + v₂ - D) / (v₁ * v₂) ≤
    (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁))
  have hL : (m / 2) * (v₁ + v₂ - D) / (v₁ * v₂) =
      m * ((v₁ + v₂ - D) * (v₁ * γ ^ 2 + v₂)) / (2 * v₁ * v₂ * (v₁ * γ ^ 2 + v₂)) := by
    field_simp [hv₁.ne', hv₂.ne', hden_pos.ne']
  have hR : (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁)) =
      m * (2 * v₁ * v₂ * ((γ - 1) ^ 2 + 2 * γ * a)) /
        (2 * v₁ * v₂ * (v₁ * γ ^ 2 + v₂)) := by
    field_simp [hv₁.ne', hv₂.ne', hden_pos.ne']
  rw [hL, hR]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [← sub_nonneg]
  by_cases ha : a = 1
  · subst ha
    have hD_abs : D = |v₁ - v₂| := by
      dsimp [D]
      rw [show (v₁ + v₂) ^ 2 - 4 * 1 * (2 - 1) * v₁ * v₂ = (v₁ - v₂) ^ 2 by ring,
        Real.sqrt_sq_eq_abs]
    rcases le_or_gt v₁ v₂ with hle | hlt
    · rw [hD_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hid : 2 * v₁ * v₂ * ((γ - 1) ^ 2 + 2 * γ * 1) -
          (v₁ + v₂ - -(v₁ - v₂)) * (v₁ * γ ^ 2 + v₂) = 2 * v₁ * (v₂ - v₁) * γ ^ 2 := by ring
      have hsub : 0 ≤ v₂ - v₁ := sub_nonneg.mpr hle
      rw [hid]; positivity
    · rw [hD_abs, abs_of_pos (sub_pos.mpr hlt)]
      have hid : 2 * v₁ * v₂ * ((γ - 1) ^ 2 + 2 * γ * 1) -
          (v₁ + v₂ - (v₁ - v₂)) * (v₁ * γ ^ 2 + v₂) = 2 * v₂ * (v₁ - v₂) := by ring
      have hsub : 0 < v₁ - v₂ := sub_pos.mpr hlt
      rw [hid]; positivity
  · have hDa : (v₂ - v₁) ^ 2 < D ^ 2 := by
      rw [hD_sq]
      have hpos : 0 < 4 * (a - 1) ^ 2 * v₁ * v₂ := by
        have ha1 : (a - 1) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha)
        positivity
      linarith
    have habs : |v₂ - v₁| < D := by
      rw [← abs_of_nonneg hD_nonneg]
      exact sq_lt_sq.mp hDa
    have hc_pos : 0 < v₂ - v₁ + D := by
      linarith [(abs_lt.mp habs).1]
    have hmul_sq : (v₂ - v₁ + D) * (2 * v₁ * v₂ * ((γ - 1) ^ 2 + 2 * γ * a) -
        (v₁ + v₂ - D) * (v₁ * γ ^ 2 + v₂)) =
        v₁ * ((v₂ - v₁ + D) * γ + 2 * (a - 1) * v₂) ^ 2 := by
      linear_combination v₂ * hD_sq
    have hsq_nn : 0 ≤ v₁ * ((v₂ - v₁ + D) * γ + 2 * (a - 1) * v₂) ^ 2 := by positivity
    rw [← hmul_sq] at hsq_nn
    exact nonneg_of_mul_nonneg_right hsq_nn hc_pos

/-- Exact attainment of `bipartiteOptBound` in `bipartiteRayleighBound` when `a ≠ 1` at the
minimum root `γ = (v₂ - v₁ - √((v₁ + v₂)² - 4 a (2 - a) v₁ v₂)) / (2 (a - 1) v₁)`. -/
theorem bipartiteRayleighBound_attained_ne_one (m : ℝ) {v₁ v₂ a : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (ha : a ≠ 1) :
    bipartiteRayleighBound m v₁ v₂ a
        ((v₂ - v₁ - Real.sqrt ((v₁ + v₂) ^ 2 - 4 * a * (2 - a) * v₁ * v₂)) /
          (2 * (a - 1) * v₁)) =
      bipartiteOptBound m (v₁ + v₂) v₁ v₂ a := by
  set D : ℝ := Real.sqrt ((v₁ + v₂) ^ 2 - 4 * a * (2 - a) * v₁ * v₂)
  set γ : ℝ := (v₂ - v₁ - D) / (2 * (a - 1) * v₁)
  have hD_sq : D ^ 2 = (v₁ + v₂) ^ 2 - 4 * a * (2 - a) * v₁ * v₂ := by
    dsimp [D]
    exact Real.sq_sqrt (by rw [disc_eq]; positivity)
  have hdenom1 : 2 * (a - 1) * v₁ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha)) hv₁.ne'
  have hden_pos : 0 < v₁ * γ ^ 2 + v₂ := by positivity
  have hquad : (a - 1) * v₁ * γ ^ 2 + (v₁ - v₂) * γ - (a - 1) * v₂ = 0 := by
    have hu : 2 * (a - 1) * v₁ * γ = v₂ - v₁ - D := mul_div_cancel₀ _ hdenom1
    have hsq : (2 * (a - 1) * v₁ * γ - (v₂ - v₁)) ^ 2 = D ^ 2 := by rw [hu]; ring
    rw [hD_sq] at hsq
    have h4 : 4 * (a - 1) * v₁ * ((a - 1) * v₁ * γ ^ 2 + (v₁ - v₂) * γ - (a - 1) * v₂) = 0 := by
      linear_combination hsq
    exact (mul_eq_zero.mp h4).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha)) hv₁.ne')
  have hD_eq : v₁ + v₂ - D = 2 * v₁ * (1 + (a - 1) * γ) := by
    have hu : 2 * (a - 1) * v₁ * γ = v₂ - v₁ - D := mul_div_cancel₀ _ hdenom1
    linarith
  rw [bipartiteRayleighBound_def, bipartiteOptBound_def]
  change (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁)) =
    (m / 2) * (v₁ + v₂ - D) / (v₁ * v₂)
  rw [hD_eq]
  have hL : (m / v₁) * (((γ - 1) ^ 2 + 2 * γ * a) / (γ ^ 2 + v₂ / v₁)) =
      m * v₂ * ((γ - 1) ^ 2 + 2 * γ * a) / (v₂ * (v₁ * γ ^ 2 + v₂)) := by
    field_simp [hv₁.ne', hv₂.ne', hden_pos.ne']
  have hR : (m / 2) * (2 * v₁ * (1 + (a - 1) * γ)) / (v₁ * v₂) =
      m * (1 + (a - 1) * γ) * (v₁ * γ ^ 2 + v₂) / (v₂ * (v₁ * γ ^ 2 + v₂)) := by
    field_simp [hv₁.ne', hv₂.ne', hden_pos.ne']
  rw [hL, hR]
  congr 1
  linear_combination -m * γ * hquad

/-- Exact attainment of `bipartiteOptBound` at `γ = 0` when `a = 1` and `v₁ ≤ v₂`. -/
theorem bipartiteRayleighBound_attained_one_of_le (m : ℝ) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (hle : v₁ ≤ v₂) :
    bipartiteRayleighBound m v₁ v₂ 1 0 = bipartiteOptBound m (v₁ + v₂) v₁ v₂ 1 := by
  rw [bipartiteRayleighBound_zero m v₁ v₂ 1 hv₁.ne' hv₂.ne',
    bipartiteOptBound_a_one_of_le m hv₁ hv₂ hle]

/-- As `γ → ∞` (`Filter.atTop`), `bipartiteRayleighBound m v₁ v₂ 1 γ` converges to `m / v₁`. -/
theorem tendsto_bipartiteRayleighBound_one_atTop (m : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁) (v₂ : ℝ) :
    Filter.Tendsto (fun γ ↦ bipartiteRayleighBound m v₁ v₂ 1 γ) Filter.atTop (nhds (m / v₁)) := by
  have hinv : Filter.Tendsto (fun γ : ℝ ↦ (γ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hnum : Filter.Tendsto (fun γ : ℝ ↦ 1 + (γ ^ 2)⁻¹) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  have hden : Filter.Tendsto (fun γ : ℝ ↦ 1 + (v₂ / v₁) * (γ ^ 2)⁻¹) Filter.atTop
      (nhds (1 + (v₂ / v₁) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hdiv : Filter.Tendsto
      (fun γ : ℝ ↦ (m / v₁) * ((1 + (γ ^ 2)⁻¹) / (1 + (v₂ / v₁) * (γ ^ 2)⁻¹)))
      Filter.atTop (nhds (m / v₁)) := by
    have hq := (tendsto_const_nhds (x := m / v₁)).mul
      (hnum.div hden (by norm_num : (1 + (v₂ / v₁) * (0 : ℝ)) ≠ 0))
    simpa using hq
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with γ hγ
  have hγ0 : γ ≠ 0 := by linarith
  rw [bipartiteRayleighBound_def]
  field_simp [hv₁.ne', hγ0]
  ring

/-- When `v₂ < v₁` and `0 < m`, the `γ → ∞` limit `m / v₁` at `a = 1` is strictly smaller than
the `γ = 0` value `m / v₂`. -/
theorem bipartiteRayleighBound_one_limit_lt_zero {m v₁ v₂ : ℝ} (hm : 0 < m) (hv₂ : 0 < v₂)
    (hlt : v₂ < v₁) :
    m / v₁ < bipartiteRayleighBound m v₁ v₂ 1 0 := by
  have hv₁ : 0 < v₁ := hv₂.trans hlt
  rw [bipartiteRayleighBound_zero m v₁ v₂ 1 hv₁.ne' hv₂.ne']
  exact div_lt_div_of_pos_left hm hv₂ hlt

/-- Optimal bipartite upper bound on `λ₁(Φ)` for all `θ : ℝ` (combining the `a ≠ 1` critical-point
minimum and the `a = 1` infimum `m / max(|V₁|, |V₂|)`). -/
theorem minLapEigenvalue_le_bipartite_opt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hcov : V₁ ∪ V₂ = Finset.univ)
    (he : G.edgeFinset.Nonempty) (θ : ℝ) :
    φ.minLapEigenvalue ≤
      bipartiteOptBound (G.edgeFinset.card : ℝ) (Fintype.card V : ℝ)
        (V₁.card : ℝ) (V₂.card : ℝ) (aThetaBip φ V₁ V₂ θ) := by
  have hv₁_pos : (0 : ℝ) < (V₁.card : ℝ) :=
    Nat.cast_pos.mpr (card_left_pos_of_isBipartiteWith hbip he)
  have hv₂_pos : (0 : ℝ) < (V₂.card : ℝ) :=
    Nat.cast_pos.mpr (card_right_pos_of_isBipartiteWith hbip he)
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_coe.mp hbip.disjoint
  have hcard : (Fintype.card V : ℝ) = (V₁.card : ℝ) + (V₂.card : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_univ, ← hcov, Finset.card_union_of_disjoint hdisj] :
      Fintype.card V = V₁.card + V₂.card)
  rw [hcard]
  by_cases ha : aThetaBip φ V₁ V₂ θ = 1
  · rw [ha, bipartiteOptBound_a_one _ hv₁_pos hv₂_pos]
    rcases le_or_gt (V₁.card : ℝ) (V₂.card : ℝ) with hle | hlt
    · rw [max_eq_right hle]
      have h0 := minLapEigenvalue_le_bipartite_rayleigh φ hbip hcov he 0 θ
      rwa [bipartiteRayleighBound_zero _ _ _ _ hv₁_pos.ne' hv₂_pos.ne'] at h0
    · rw [max_eq_left hlt.le]
      refine ge_of_tendsto
        (tendsto_bipartiteRayleighBound_one_atTop (G.edgeFinset.card : ℝ) hv₁_pos (V₂.card : ℝ))
        (Filter.Eventually.of_forall fun γ ↦ ?_)
      have hγ := minLapEigenvalue_le_bipartite_rayleigh φ hbip hcov he γ θ
      rwa [ha] at hγ
  · let γ₀ : ℝ :=
      ((V₂.card : ℝ) - (V₁.card : ℝ) -
        Real.sqrt (((V₁.card : ℝ) + (V₂.card : ℝ)) ^ 2 -
          4 * aThetaBip φ V₁ V₂ θ * (2 - aThetaBip φ V₁ V₂ θ) *
            (V₁.card : ℝ) * (V₂.card : ℝ))) /
        (2 * (aThetaBip φ V₁ V₂ θ - 1) * (V₁.card : ℝ))
    have hγ := minLapEigenvalue_le_bipartite_rayleigh φ hbip hcov he γ₀ θ
    rwa [bipartiteRayleighBound_attained_ne_one _ hv₁_pos hv₂_pos ha] at hγ

/-- Specialization of `minLapEigenvalue_le_bipartite_opt` to `aTheta φ θ` when `V₁` precedes `V₂`
along `[LinearOrder V]`. -/
theorem minLapEigenvalue_le_bipartite_opt_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hcov : V₁ ∪ V₂ = Finset.univ)
    (he : G.edgeFinset.Nonempty) (hlt : ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → u < v) (θ : ℝ) :
    φ.minLapEigenvalue ≤
      bipartiteOptBound (G.edgeFinset.card : ℝ) (Fintype.card V : ℝ)
        (V₁.card : ℝ) (V₂.card : ℝ) (aTheta φ θ) := by
  rw [← aThetaBip_eq_aTheta_of_lt φ hbip hlt θ]
  exact minLapEigenvalue_le_bipartite_opt φ hbip hcov he θ

/-- Piecewise bipartite upper bound matching `m / |V₂|` when `aThetaBip φ V₁ V₂ θ = 1` and
`bipartiteOptBound` otherwise. -/
theorem minLapEigenvalue_le_bipartite_source_piecewise {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {V₁ V₂ : Finset V}
    (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) (hcov : V₁ ∪ V₂ = Finset.univ)
    (he : G.edgeFinset.Nonempty) (θ : ℝ) :
    φ.minLapEigenvalue ≤
      if aThetaBip φ V₁ V₂ θ = 1 then (G.edgeFinset.card : ℝ) / (V₂.card : ℝ)
      else bipartiteOptBound (G.edgeFinset.card : ℝ) (Fintype.card V : ℝ)
        (V₁.card : ℝ) (V₂.card : ℝ) (aThetaBip φ V₁ V₂ θ) := by
  split_ifs with ha
  · have hv₁_pos : (0 : ℝ) < (V₁.card : ℝ) :=
      Nat.cast_pos.mpr (card_left_pos_of_isBipartiteWith hbip he)
    have hv₂_pos : (0 : ℝ) < (V₂.card : ℝ) :=
      Nat.cast_pos.mpr (card_right_pos_of_isBipartiteWith hbip he)
    have h0 := minLapEigenvalue_le_bipartite_rayleigh φ hbip hcov he 0 θ
    rwa [bipartiteRayleighBound_zero _ _ _ _ hv₁_pos.ne' hv₂_pos.ne'] at h0
  · exact minLapEigenvalue_le_bipartite_opt φ hbip hcov he θ

end BipartiteOptimal

end Papers.arxiv_2102_07560
