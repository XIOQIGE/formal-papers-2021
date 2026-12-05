module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.GenDyckDescent
public import PaperLib.Combinatorics.LatticePath.GenDyckHeight
public import Papers.arxiv_2108_13709.AlgorithmA
public import Papers.arxiv_2108_13709.AlgorithmBCount
public import Papers.arxiv_2108_13709.CompleteHypergraph

/-!
# Main Theorems, Graph Corollary, and Section 3 Bridges (`arXiv:2108.13709`)

Synthesis of the connected-component maximum, Section 3 generalized Dyck-path lemmas, combined
Theorem `main:thm` (including its existential-function packaging), and the `k = 2` Chebyshev
corollary recovering the non-regular Csikvári–Nagy bound from Adam Sanitt and John Talbot,
*"The density Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Connected-component maximum & Section 3 bridges**:
  `Papers.arxiv_2108_13709.criticalEdgeDensity_eq_max_components`,
  `Papers.arxiv_2108_13709.lemmaFull_dyckClosing`,
  `Papers.arxiv_2108_13709.lemmaBound1_descent`,
  `Papers.arxiv_2108_13709.genDyckCharPoly_succ_eq_sum`,
  `Papers.arxiv_2108_13709.lemmaBound2_height`,
  `Papers.arxiv_2108_13709.lemmaBound2_height_empty_of_lt`.
- **Theorem `main:thm` & `k = 2` Chebyshev corollary**:
  `Papers.arxiv_2108_13709.gammaConst_pred_eq`,
  `Papers.arxiv_2108_13709.algBConst_lt_gammaConst`,
  `Papers.arxiv_2108_13709.algBConst_lt_mul_exp`,
  `Papers.arxiv_2108_13709.not_regular_iff_exists_degree_lt`,
  `Papers.arxiv_2108_13709.main_theorem`,
  `Papers.arxiv_2108_13709.exists_main_theorem`,
  `Papers.arxiv_2108_13709.algBConst_two_eq`,
  `Papers.arxiv_2108_13709.algBConst_two_lt_four`,
  `Papers.arxiv_2108_13709.criticalEdgeDensity_le_of_two_not_regular`.

## Source correspondence

- `arxiv.tex`:
  - Section 1 (`sec:introduction`, line 75): `criticalEdgeDensity_eq_max_components`.
  - Section 2, Theorem `main:thm` & line 106 (`CN:eq`): `main_theorem`, `exists_main_theorem`,
    `algBConst_two_eq`, `algBConst_two_lt_four`, `criticalEdgeDensity_le_of_two_not_regular`.
  - Section 3 (`gendyck:sec`, lines 169–200): `lemmaFull_dyckClosing`, `lemmaBound1_descent`,
    `genDyckCharPoly_succ_eq_sum`, `lemmaBound2_height`.

## Formalization Notes

- `arxiv.tex` line 198 (`h < m` vacuity of characteristic root in
  Lemma `bound2:lem`): isolated via the root-bearing condition `m ≤ h` in `lemmaBound2_height`
  and the empty-path regime `lemmaBound2_height_empty_of_lt` (see `Examples.lean` and
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function Combinatorics TauCeti TauCeti.UniformHypergraph

/-! ### Component maximum and Section 3 generalized Dyck lemmas -/

section ComponentAndDyckBridges

/-- When `V` is finite and nonempty and `1 ≤ k`, `criticalEdgeDensity H` is attained as the
maximum over the connected components of `H`. -/
theorem criticalEdgeDensity_eq_max_components {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (hk : 1 ≤ k) (H : UniformHypergraph k V) :
    ∃ C ∈ H.toHypergraph.components,
      criticalEdgeDensity H = criticalEdgeDensity (induceSubtype H C) ∧
      ∀ C' ∈ H.toHypergraph.components,
        criticalEdgeDensity (induceSubtype H C') ≤ criticalEdgeDensity (induceSubtype H C) := by
  classical
  have hcomp_fin : H.toHypergraph.components.Finite :=
    H.toHypergraph.finite_components (H.toHypergraph_vertexSet ▸ Set.finite_univ)
  let F : Finset (Set V) := hcomp_fin.toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨H.toHypergraph.componentOf v, hcomp_fin.mem_toFinset.mpr
      (H.toHypergraph.componentOf_mem_components (H.toHypergraph_vertexSet ▸ Set.mem_univ v))⟩
  obtain ⟨C, hCF, hCmax⟩ :=
    F.exists_max_image (fun C ↦ criticalEdgeDensity (induceSubtype H C)) hF_ne
  have hC : C ∈ H.toHypergraph.components := hcomp_fin.mem_toFinset.mp hCF
  have hle_all : ∀ C' ∈ H.toHypergraph.components,
      criticalEdgeDensity (induceSubtype H C') ≤ criticalEdgeDensity (induceSubtype H C) :=
    fun C' hC' ↦ hCmax C' (hcomp_fin.mem_toFinset.mpr hC')
  have hcrit_eq : criticalEdgeDensity H = criticalEdgeDensity (induceSubtype H C) := by
    rw [criticalEdgeDensity_eq_sup_components hk H]
    refine le_antisymm
      (csSup_le ⟨_, C, hC, rfl⟩ fun _ ⟨C', hC', hd⟩ ↦ hd ▸ hle_all C' hC')
      (le_csSup ⟨criticalEdgeDensity (induceSubtype H C),
        fun _ ⟨C', hC', hd⟩ ↦ hd ▸ hle_all C' hC'⟩ ⟨C, hC, rfl⟩)
  exact ⟨C, hC, hcrit_eq, hle_all⟩

/-- **Lemma `full:lem`**: full-path closing injection reducing open `h`-height-bounded and
`d`-descent-bounded partial `m`-Dyck paths to closed paths of length `t * (m + 1)` with
`t ≤ (s + 4 * h) / (m + 1)`. -/
theorem lemmaFull_dyckClosing {h m s d l : ℕ} (hmh : m ≤ h) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hd : 1 ≤ d) (hl : 1 ≤ l) (hmax : 2 ≤ max d m) :
    ∃ t ≤ (s + 4 * h) / (m + 1),
      (genDyckFinset m s 0 l (some h) (some d)).card ≤
        (genDyckFinset m (t * (m + 1)) 0 0 (some h) (some d)).card :=
  card_genDyckFinset_le_full hmh hm hs hd hl hmax

/-- **Lemma `bound1:lem`**: unique positive saddle point `τ` of `φ_{m,d}(x) = x φ'_{m,d}(x)`,
exponential upper bound `|D_m(t(m+1), 0, ·, d)| ≤ c_a * α(m, d)^t` (`c_a` independent of `t`),
and strict separation `α(m, d) < γ_m`. -/
theorem lemmaBound1_descent {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hmax : 2 ≤ max d m) :
    (∃! τ : ℝ, 0 < τ ∧
      (phiPoly m d).eval τ = τ * (Polynomial.derivative (phiPoly m d)).eval τ) ∧
      (∃ c_a > 0, ∀ t : ℕ, 1 ≤ t →
        ((genDyckFinset m (t * (m + 1)) 0 0 none (some d)).card : ℝ) ≤
          c_a * (alphaConst m d) ^ t) ∧
      alphaConst m d < gammaConst m := by
  have hτ : 0 < saddleTau m d := saddleTau_pos hm hd hmax
  have hca : 0 < (phiPoly m d).eval (saddleTau m d) := by
    rw [eval_phiPoly]
    refine lt_of_lt_of_le zero_lt_one ?_
    have h0 := Finset.single_le_sum (f := fun i ↦ (saddleTau m d) ^ (m * i))
      (fun _ _ ↦ pow_nonneg hτ.le _) (Finset.mem_range.mpr (Nat.succ_pos d))
    simpa using h0
  exact ⟨existsUnique_saddle_phiPoly hm hd hmax,
    ⟨(phiPoly m d).eval (saddleTau m d), hca, fun t _ ↦
      card_genDyckFinset_closed_descent_le hm hd hmax t⟩,
    alphaConst_lt_gammaConst hm hd hmax⟩

/-- Explicit binomial index correspondence matching
`∑_{i=0}^{⌊(h+1)/(m+1)⌋} (-X)^i binom(h - m*i + 1, i)` in Lemma `bound2:lem`. -/
theorem genDyckCharPoly_succ_eq_sum (m h : ℕ) :
    genDyckCharPoly m (h + 1) =
      ∑ i ∈ Finset.range ((h + 1) / (m + 1) + 1),
        (-Polynomial.X) ^ i * Polynomial.C (((h - m * i + 1).choose i : ℕ) : ℝ) := by
  rw [genDyckCharPoly_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have hmi : m * i ≤ h := by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hmul : i * (m + 1) ≤ h + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp hi
      rw [mul_add, mul_one, mul_comm i m] at hmul
      omega
  rw [Nat.sub_add_comm hmi]

/-- **Lemma `bound2:lem`** (in the nontrivial root-bearing regime `1 ≤ m ≤ h`):
`smallestCharPolyRoot m h` is the smallest positive root of `genDyckCharPoly m (h + 1)`,
`betaConst m h` is its reciprocal, `|D_m(t(m+1), 0, h, ·)| ≤ c_b * (betaConst m h)^t`, and
`betaConst 1 h = 4 * cos^2 (π / (h + 2))`. -/
theorem lemmaBound2_height {m h : ℕ} (hm : 1 ≤ m) (hh : m ≤ h) :
    (genDyckCharPoly m (h + 1)).eval (smallestCharPolyRoot m h) = 0 ∧
      (∀ x : ℝ, 0 ≤ x → x < smallestCharPolyRoot m h →
        0 < (genDyckCharPoly m (h + 1)).eval x) ∧
      betaConst m h = (smallestCharPolyRoot m h)⁻¹ ∧
      (∃ c_b > 0, ∀ t : ℕ, 1 ≤ t →
        ((genDyckFinset m (t * (m + 1)) 0 0 (some h) none).card : ℝ) ≤
          c_b * (betaConst m h) ^ t) ∧
      (m = 1 → betaConst m h = 4 * (Real.cos (Real.pi / ((h : ℝ) + 2))) ^ 2) := by
  obtain ⟨c_b, hcb_pos, hcb⟩ := exists_const_card_genDyckFinset_height_le hm hh
  exact ⟨eval_smallestCharPolyRoot hm hh,
    fun x hx0 hxlt ↦ pos_eval_of_lt_smallestCharPolyRoot hm hh hx0 hxlt,
    betaConst_def m h,
    ⟨c_b, hcb_pos, fun t _ ↦ hcb t⟩,
    fun hm1 ↦ by subst hm1; exact betaConst_one hh⟩

/-- Degenerate height regime `h < m`: every closed path with `t ≥ 1` falls is
forbidden by height bound `h`, so `genDyckFinset m (t * (m + 1)) 0 0 (some h) none = ∅`. -/
theorem lemmaBound2_height_empty_of_lt {m h t : ℕ} (hh : h < m) (ht : 1 ≤ t) :
    genDyckFinset m (t * (m + 1)) 0 0 (some h) none = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hbd : p.IsHeightBounded h := (mem_genDyckFinset_iff.mp hp).1 h rfl
  have hfall : 0 < p.fallCount := by
    have hmul := p.mul_add_one_fallCount_eq
    have hpos : 0 < t * (m + 1) := Nat.mul_pos ht (Nat.succ_pos m)
    by_contra h0
    have hfc : p.fallCount = 0 := by omega
    rw [hfc, mul_zero] at hmul
    omega
  rw [GenDyckPath.fallCount_def, Finset.card_pos] at hfall
  obtain ⟨i, hi⟩ := hfall
  have hstep : p.steps i = .fall := (Finset.mem_filter.mp hi).2
  have hle := p.le_height_of_step_fall i.isLt hstep
  have hht := hbd i.1 i.isLt.le
  omega

end ComponentAndDyckBridges

/-! ### Theorem `main:thm` and the `k = 2` Chebyshev corollary -/

section MainTheoremAndGraphCorollary

/-- Closed-form identity `γ_{k-1} = k * (k / (k - 1))^(k - 1)` for `2 ≤ k`. -/
theorem gammaConst_pred_eq {k : ℕ} (hk : 2 ≤ k) :
    gammaConst (k - 1) = (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) := by
  rw [gammaConst_def]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hcast, show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
    show 1 + 1 / ((k : ℝ) - 1) = (k : ℝ) / ((k : ℝ) - 1) by field_simp [hk1]; ring]

/-- Strict bound `algBConst k h < γ_{k-1}` for all `2 ≤ k`. -/
theorem algBConst_lt_gammaConst {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    algBConst k h < gammaConst (k - 1) := by
  rw [algBConst_def, gammaConst_def]
  exact betaConst_lt_gammaConst (by omega : 1 ≤ k - 1) (h - 1)

/-- Strict bound `algBConst k h < k * exp 1` for all `2 ≤ k`. -/
theorem algBConst_lt_mul_exp {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    algBConst k h < (k : ℝ) * Real.exp 1 := by
  rw [algBConst_def, show (k : ℝ) = (((k - 1 : ℕ) + 1 : ℕ) : ℝ) by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm]
  push_cast
  exact betaConst_lt_mul_exp (by omega : 1 ≤ k - 1) (h - 1)

/-- A hypergraph on a finite nonempty vertex set fails to be `Δ`-regular iff some vertex has
degree strictly below `H.maxDegree`. -/
theorem not_regular_iff_exists_degree_lt {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (H : UniformHypergraph k V) :
    (¬ ∀ v : V, H.degree v = H.maxDegree) ↔ ∃ v₀ : V, H.degree v₀ < H.maxDegree := by
  push Not
  exact exists_congr fun v ↦
    ⟨fun hne ↦ lt_of_le_of_ne (H.degree_le_maxDegree v) hne, Nat.ne_of_lt⟩

/-- **Theorem `main:thm`**: for every `k`-uniform hypergraph `H` (`2 ≤ k`) of order `h` with
maximum degree `Δ` and maximum disjoint degree `Δ₀`, `d_crit(H) ≤ 1 - 1 / (α * Δ)` for
`α = algAConst k Δ₀`; if additionally `H` is connected and not `Δ`-regular, then
`d_crit(H) ≤ 1 - 1 / (β * (Δ - 1))` for `β = algBConst k h`; moreover both `α` and `β`
satisfy `≤ k * (k / (k - 1))^(k - 1) < k * e`. -/
theorem main_theorem {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hk : 2 ≤ k) (H : UniformHypergraph k V) :
    let α := algAConst k (maxDisjointDegree H)
    let β := algBConst k (Fintype.card V)
    let Δ := H.maxDegree
    criticalEdgeDensity H ≤ 1 - 1 / (α * (Δ : ℝ)) ∧
      (H.toHypergraph.IsConnected → (¬ ∀ v : V, H.degree v = Δ) →
        criticalEdgeDensity H ≤ 1 - 1 / (β * ((Δ : ℝ) - 1))) ∧
      α ≤ (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) ∧
      α < (k : ℝ) * Real.exp 1 ∧
      β ≤ (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) ∧
      β < (k : ℝ) * Real.exp 1 := by
  have hγ := gammaConst_pred_eq hk
  exact ⟨criticalEdgeDensity_le_of_algA hk H,
    fun hconn hnotreg ↦ criticalEdgeDensity_le_of_algB hk H hconn
      ((not_regular_iff_exists_degree_lt H).mp hnotreg),
    ((algAConst_lt_gammaConst hk).trans_eq hγ).le,
    algAConst_lt_mul_exp hk,
    ((algBConst_lt_gammaConst hk (Fintype.card V)).trans_eq hγ).le,
    algBConst_lt_mul_exp hk (Fintype.card V)⟩

/-- Existential-function packaging of **Theorem `main:thm`**, demonstrating explicitly that
`α(k, Δ₀)` depends only on `(k, Δ₀)` and `β(k, h)` depends only on `(k, h)`. -/
theorem exists_main_theorem :
    ∃ (α : ℕ → ℕ → ℝ) (β : ℕ → ℕ → ℝ),
      (∀ k d h : ℕ, 2 ≤ k →
        α k d ≤ (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) ∧
        α k d < (k : ℝ) * Real.exp 1 ∧
        β k h ≤ (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) ∧
        β k h < (k : ℝ) * Real.exp 1) ∧
      (∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {k : ℕ},
        2 ≤ k → ∀ H : UniformHypergraph k V,
          criticalEdgeDensity H ≤ 1 - 1 / (α k (maxDisjointDegree H) * (H.maxDegree : ℝ)) ∧
          (H.toHypergraph.IsConnected → (¬ ∀ v : V, H.degree v = H.maxDegree) →
            criticalEdgeDensity H ≤
              1 - 1 / (β k (Fintype.card V) * ((H.maxDegree : ℝ) - 1)))) := by
  refine ⟨algAConst, algBConst, fun k d h hk ↦ ?_, fun hk H ↦ ?_⟩
  · have hγ := gammaConst_pred_eq hk
    exact ⟨((algAConst_lt_gammaConst hk).trans_eq hγ).le, algAConst_lt_mul_exp hk,
      ((algBConst_lt_gammaConst hk h).trans_eq hγ).le, algBConst_lt_mul_exp hk h⟩
  · have hm := main_theorem hk H
    exact ⟨hm.1, hm.2.1⟩

/-- For `k = 2` and `2 ≤ h`, `algBConst 2 h = 4 * cos^2 (π / (h + 1))`. -/
theorem algBConst_two_eq {h : ℕ} (hh : 2 ≤ h) :
    algBConst 2 h = 4 * (Real.cos (Real.pi / ((h : ℝ) + 1))) ^ 2 := by
  rw [algBConst_def, show 2 - 1 = 1 from rfl, betaConst_one (by omega)]
  have hcast : ((h - 1 : ℕ) : ℝ) + 2 = (h : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    ring
  rw [hcast]

/-- For `k = 2` and `2 ≤ h`, `algBConst 2 h < 4`. -/
theorem algBConst_two_lt_four {h : ℕ} (hh : 2 ≤ h) : algBConst 2 h < 4 := by
  rw [algBConst_two_eq hh]
  set θ := Real.pi / ((h : ℝ) + 1)
  have hh3 : (3 : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ h + 1)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_le : θ ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh3
  have hθ_lt_pi : θ < Real.pi := hθ_le.trans_lt (by linarith [Real.pi_pos])
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hθ_lt_pi.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hsq_lt : (Real.cos θ) ^ 2 < 1 := by nlinarith
  linarith

/-- **Corollary (`arxiv.tex` L106, recovering `CN:eq` for non-regular connected 2-graphs)**:
for any connected `2`-uniform hypergraph `H` on a finite nonempty vertex set that is not
`Δ`-regular, `d_crit(H) ≤ 1 - 1 / (4 cos^2(π / (|V| + 1)) * (Δ - 1)) ≤ 1 - 1 / (4 * (Δ - 1))`.
-/
theorem criticalEdgeDensity_le_of_two_not_regular {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (H : UniformHypergraph 2 V) (hconn : H.toHypergraph.IsConnected)
    (hnotreg : ¬ ∀ v : V, H.degree v = H.maxDegree) :
    criticalEdgeDensity H ≤
        1 - 1 / (4 * (Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1))) ^ 2 *
          ((H.maxDegree : ℝ) - 1)) ∧
      criticalEdgeDensity H ≤ 1 - 1 / (4 * ((H.maxDegree : ℝ) - 1)) := by
  have hnr' := (not_regular_iff_exists_degree_lt H).mp hnotreg
  obtain ⟨hΔ2, hh2, -⟩ := two_le_maxDegree_of_connected_not_regular le_rfl hconn hnr'
  have hbound := criticalEdgeDensity_le_of_algB le_rfl H hconn hnr'
  rw [algBConst_two_eq hh2] at hbound
  have hβ_pos : 0 < algBConst 2 (Fintype.card V) :=
    lt_of_lt_of_le zero_lt_one (one_le_algBConst 2 (Fintype.card V))
  rw [algBConst_two_eq hh2] at hβ_pos
  have hβ_lt : 4 * (Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1))) ^ 2 < 4 := by
    rw [← algBConst_two_eq hh2]; exact algBConst_two_lt_four hh2
  have hΔ1 : (0 : ℝ) < (H.maxDegree : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔ2
    linarith
  have hden_lt : 4 * (Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1))) ^ 2 *
      ((H.maxDegree : ℝ) - 1) < 4 * ((H.maxDegree : ℝ) - 1) :=
    mul_lt_mul_of_pos_right hβ_lt hΔ1
  have hdiv_lt : 1 / (4 * ((H.maxDegree : ℝ) - 1)) <
      1 / (4 * (Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1))) ^ 2 *
        ((H.maxDegree : ℝ) - 1)) :=
    one_div_lt_one_div_of_lt (mul_pos hβ_pos hΔ1) hden_lt
  exact ⟨hbound, by linarith⟩

end MainTheoremAndGraphCorollary

end Papers.arxiv_2108_13709
