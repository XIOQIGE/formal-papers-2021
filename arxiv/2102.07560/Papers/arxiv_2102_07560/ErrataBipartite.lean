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

public import Papers.arxiv_2102_07560.LeastEigenvalueBipartite

import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Bipartite Gain Bounds

Formalizes compiling counterexamples on finite connected bipartite graphs for the source statement
and proof discrepancies in Lemma 4.6 (`\label{chromres-3}`, `lines 411–439`) and Theorem 4.7
(`\label{bipart-refine}`, `lines 445–499`) of M. Rajesh Kannan, Navish Kumar, and
Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues of gain Laplacian matrices*
(`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Lemma 4.6 & Theorem 4.7 orientation mismatch (`aTheta` vs `aThetaBip`, `lines 414, 456–460`)**:
  `cycle4Graph`, `instDecidableRelCycle4GraphAdj`, `cycle4Graph_connected`,
  `cycle4Left`, `cycle4Right`, `cycle4Graph_isBipartiteWith`, `cycle4Gain`,
  `cycle4Gain_not_le_bipartite_aTheta`.
- **Theorem 4.7 non-optimality of `m / |V₂|` at `a_θ = 1` when `|V₂| < |V₁|` (`lines 448, 458`)**:
  `path3BipGraph`, `instDecidableRelPath3BipGraphAdj`, `path3BipGraph_connected`,
  `path3Left`, `path3Right`, `path3BipGraph_isBipartiteWith`,
  `path3BipGraph_one_rayleigh_lt_source_a_one`.
- **Theorem 4.7 proof critical-point sign (`+ √(...)` vs `- √(...)`, `lines 488–497`)**:
  `completeGraph_fin_two_one_plus_root_gt_opt`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 4,
Lemma 4.6 (`\label{chromres-3}`, `lines 411–439`) and Theorem 4.7 (`\label{bipart-refine}`,
`lines 445–499`).

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv-2102.07560/LeastEigenvalueBipartite.lean`
for the repaired statements (`minLapEigenvalue_le_bipartite_rayleigh`,
`minLapEigenvalue_le_bipartite_opt`, and `bipartiteRayleighBound_attained_ne_one`).
-/

public section

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Orientation Mismatch Counterexample on Complex Unbalanced `(C₄, φ)` -/

section ErratumBipartiteOrientation

/-- The `4`-cycle `C₄` on `Fin 4` connecting even vertices `{0, 2}` to odd vertices `{1, 3}`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := u.1 % 2 ≠ v.1 % 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- `cycle4Graph` has decidable adjacency. -/
instance instDecidableRelCycle4GraphAdj : DecidableRel cycle4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.1 % 2 ≠ v.1 % 2))

/-- `cycle4Graph` is connected. -/
theorem cycle4Graph_connected : cycle4Graph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, cycle4Graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : cycle4Graph.Adj 0 1)).trans
        (Adj.reachable (by decide : cycle4Graph.Adj 1 2))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

/-- Even-indexed color class `V₁ = {0, 2}` of `cycle4Graph`. -/
def cycle4Left : Finset (Fin 4) := {0, 2}

/-- Odd-indexed color class `V₂ = {1, 3}` of `cycle4Graph`. -/
def cycle4Right : Finset (Fin 4) := {1, 3}

/-- `cycle4Graph` is bipartite with color classes `cycle4Left` and `cycle4Right`. -/
theorem cycle4Graph_isBipartiteWith :
    cycle4Graph.IsBipartiteWith (cycle4Left : Set (Fin 4)) (cycle4Right : Set (Fin 4)) where
  disjoint := Finset.disjoint_coe.mpr (by decide)
  mem_of_adj := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [cycle4Graph, cycle4Left, cycle4Right]

private noncomputable def circlePosI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma coe_circlePosI : (circlePosI : ℂ) = Complex.I := rfl

private lemma coe_circlePosI_inv : ((circlePosI⁻¹ : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_inv_eq_conj, coe_circlePosI, Complex.conj_I]

/-- Complex unit gain on `cycle4Graph` assigning `-i` whenever `u < v` and `+i` whenever `v < u`,
so `a_{-π/2}(Φ) = 2` while the `4`-cycle `0 - 1 - 2 - 3 - 0` has gain `(-i)³ i = -1 ≠ 1`. -/
noncomputable def cycle4Gain : cycle4Graph.UnitGain where
  toFun u v _ := if u < v then circlePosI⁻¹ else circlePosI
  symm' u v hadj := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have hn : ¬ v < u := lt_asymm hlt
      simp only [hlt, hn, ↓reduceIte, inv_inv]
    · exact absurd heq hadj.ne
    · have hn : ¬ u < v := lt_asymm hgt
      simp only [hgt, hn, ↓reduceIte]

private lemma cycle4Gain_not_isBalanced : ¬ cycle4Gain.IsBalanced := by
  intro hbal
  have a01 : cycle4Graph.Adj 0 1 := by decide
  have a12 : cycle4Graph.Adj 1 2 := by decide
  have a23 : cycle4Graph.Adj 2 3 := by decide
  have a30 : cycle4Graph.Adj 3 0 := by decide
  let c : cycle4Graph.Walk 0 0 := .cons a01 (.cons a12 (.cons a23 (.cons a30 .nil)))
  have hc1 : c.gain cycle4Gain = 1 := (cycle4Gain.isBalanced_iff_forall_closed_walk.mp hbal) c
  have hval : (c.gain cycle4Gain : ℂ) = -1 := by
    simp only [c, Walk.gain_cons, Walk.gain_nil, mul_one]
    have h01 : cycle4Gain.toFun 0 1 a01 = circlePosI⁻¹ := rfl
    have h12 : cycle4Gain.toFun 1 2 a12 = circlePosI⁻¹ := rfl
    have h23 : cycle4Gain.toFun 2 3 a23 = circlePosI⁻¹ := rfl
    have h30 : cycle4Gain.toFun 3 0 a30 = circlePosI := rfl
    rw [h01, h12, h23, h30]
    simp only [Circle.coe_mul, coe_circlePosI_inv, coe_circlePosI]
    norm_num
  have h1 : (c.gain cycle4Gain : ℂ) = 1 := by rw [hc1, Circle.coe_one]
  have hcontra : (-1 : ℂ) = 1 := hval.symm.trans h1
  norm_num at hcontra

private lemma cycle4Gain_aTheta_neg_pi_div_two :
    aTheta cycle4Gain (-Real.pi / 2) = 2 := by
  have hm : (cycle4Graph.edgeFinset.card : ℝ) = 4 := by
    have hc : cycle4Graph.edgeFinset.card = 4 := by
      rw [card_edgeFinset_eq_sum_bipartite cycle4Graph_isBipartiteWith]
      decide
    exact_mod_cast hc
  have hexp : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_ofReal_mul_I, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    simp
  rw [aTheta_def, hm]
  have hsum :
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ cycle4Graph.Adj i j),
        (1 - (cycle4Gain.adjMatrix i j * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)).re)) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ cycle4Graph.Adj i j then (2 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · obtain ⟨hlt, hadj⟩ := h
      have hof : cycle4Gain.toFun i j hadj = circlePosI⁻¹ := by simp [cycle4Gain, hlt]
      rw [cycle4Gain.adjMatrix_apply_of_adj hadj, hof, coe_circlePosI_inv, hexp]
      norm_num
    · rfl
  rw [hsum]
  have h8 : (∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ cycle4Graph.Adj i j then (2 : ℝ) else 0) = 8 := by
    exact_mod_cast
      (by decide : (∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ cycle4Graph.Adj i j then 2 else 0) = 8)
  rw [h8]
  norm_num

/-- On the connected bipartite graph `(cycle4Graph, cycle4Gain)` with color classes
`V₁ = {0, 2}` and `V₂ = {1, 3}`, substituting the index-ordered `aTheta` (`a_{-π/2} = 2`) into
`bipartiteRayleighBound` at `γ = -1` and into `bipartiteOptBound` gives `0`, strictly smaller than
`λ₁(cycle4Gain) > 0`. -/
theorem cycle4Gain_not_le_bipartite_aTheta :
    let m : ℝ := (cycle4Graph.edgeFinset.card : ℝ)
    let n : ℝ := (Fintype.card (Fin 4) : ℝ)
    let v₁ : ℝ := (cycle4Left.card : ℝ)
    let v₂ : ℝ := (cycle4Right.card : ℝ)
    let a : ℝ := aTheta cycle4Gain (-Real.pi / 2)
    cycle4Graph.Connected ∧
      cycle4Graph.IsBipartiteWith (cycle4Left : Set (Fin 4)) (cycle4Right : Set (Fin 4)) ∧
      cycle4Left ∪ cycle4Right = Finset.univ ∧
      bipartiteRayleighBound m v₁ v₂ a (-1) < cycle4Gain.minLapEigenvalue ∧
      (if a = 1 then m / v₂ else bipartiteOptBound m n v₁ v₂ a) <
        cycle4Gain.minLapEigenvalue := by
  have hpos : 0 < cycle4Gain.minLapEigenvalue :=
    lt_of_le_of_ne cycle4Gain.minLapEigenvalue_nonneg fun h0 ↦
      cycle4Gain_not_isBalanced
        ((UnitGain.Connected.minLapEigenvalue_eq_zero_iff cycle4Graph_connected cycle4Gain).mp
          h0.symm)
  have hcov : cycle4Left ∪ cycle4Right = Finset.univ := by decide
  have hm : (cycle4Graph.edgeFinset.card : ℝ) = 4 := by
    have hc : cycle4Graph.edgeFinset.card = 4 := by
      rw [card_edgeFinset_eq_sum_bipartite cycle4Graph_isBipartiteWith]
      decide
    exact_mod_cast hc
  have hv1 : (cycle4Left.card : ℝ) = 2 := by exact_mod_cast (by decide : cycle4Left.card = 2)
  have hv2 : (cycle4Right.card : ℝ) = 2 := by exact_mod_cast (by decide : cycle4Right.card = 2)
  have hn : (Fintype.card (Fin 4) : ℝ) = 4 := by
    exact_mod_cast (by decide : Fintype.card (Fin 4) = 4)
  refine ⟨cycle4Graph_connected, cycle4Graph_isBipartiteWith, hcov, ?_, ?_⟩
  · have h0 : bipartiteRayleighBound (cycle4Graph.edgeFinset.card : ℝ) (cycle4Left.card : ℝ)
        (cycle4Right.card : ℝ) (aTheta cycle4Gain (-Real.pi / 2)) (-1) = 0 := by
      rw [bipartiteRayleighBound_def, hm, hv1, hv2, cycle4Gain_aTheta_neg_pi_div_two]
      norm_num
    rwa [h0]
  · have h0 : (if aTheta cycle4Gain (-Real.pi / 2) = 1 then
        (cycle4Graph.edgeFinset.card : ℝ) / (cycle4Right.card : ℝ)
      else bipartiteOptBound (cycle4Graph.edgeFinset.card : ℝ) (Fintype.card (Fin 4) : ℝ)
        (cycle4Left.card : ℝ) (cycle4Right.card : ℝ) (aTheta cycle4Gain (-Real.pi / 2))) = 0 := by
      rw [cycle4Gain_aTheta_neg_pi_div_two, hm, hn, hv1, hv2]
      simp only [show ¬ ((2 : ℝ) = 1) by norm_num, ↓reduceIte, bipartiteOptBound_def]
      have hsq16 : Real.sqrt ((4 : ℝ) ^ 2 - 4 * 2 * (2 - 2) * 2 * 2) = 4 := by
        rw [show (4 : ℝ) ^ 2 - 4 * 2 * (2 - 2) * 2 * 2 = 4 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hsq16]
      norm_num
    rwa [h0]

end ErratumBipartiteOrientation

/-! ### 2. Non-Optimality of `m / |V₂|` at `a_θ = 1` on `(P₃, 1)` when `|V₂| < |V₁|` -/

section ErratumBipartiteAOne

/-- The `3`-vertex path `P₃ = K_{1,2}` on `Fin 3` with center `0` and leaves `1, 2`. -/
def path3BipGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- `path3BipGraph` has decidable adjacency. -/
instance instDecidableRelPath3BipGraphAdj : DecidableRel path3BipGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- `path3BipGraph` is connected. -/
theorem path3BipGraph_connected : path3BipGraph.Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 3, path3BipGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
    · exact Adj.reachable (Or.inl ⟨rfl, by decide⟩)
  exact (h0 u).symm.trans (h0 v)

/-- Leaf color class `V₁ = {1, 2}` (`|V₁| = 2`) of `path3BipGraph`. -/
def path3Left : Finset (Fin 3) := {1, 2}

/-- Center color class `V₂ = {0}` (`|V₂| = 1`) of `path3BipGraph`. -/
def path3Right : Finset (Fin 3) := {0}

/-- `path3BipGraph` is bipartite with color classes `path3Left` and `path3Right`. -/
theorem path3BipGraph_isBipartiteWith :
    path3BipGraph.IsBipartiteWith (path3Left : Set (Fin 3)) (path3Right : Set (Fin 3)) where
  disjoint := Finset.disjoint_coe.mpr (by decide)
  mem_of_adj := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [path3BipGraph, path3Left, path3Right]

/-- On the connected bipartite graph `(P₃, 1)` with `V₁ = {1, 2}` (`|V₁| = 2`), `V₂ = {0}`
(`|V₂| = 1`), and `θ = π / 2`, both `aTheta` and `aThetaBip` equal `1`, yet at `γ = 2` the
parametric bound `bipartiteRayleighBound` equals `10 / 9 < 2 = m / |V₂|`, showing `m / |V₂|` is
not the optimal value of the parametric bound over `γ ∈ ℝ`. -/
theorem path3BipGraph_one_rayleigh_lt_source_a_one :
    let φ : path3BipGraph.UnitGain := 1
    let m : ℝ := (path3BipGraph.edgeFinset.card : ℝ)
    let v₁ : ℝ := (path3Left.card : ℝ)
    let v₂ : ℝ := (path3Right.card : ℝ)
    let θ : ℝ := Real.pi / 2
    path3BipGraph.Connected ∧
      path3BipGraph.IsBipartiteWith (path3Left : Set (Fin 3)) (path3Right : Set (Fin 3)) ∧
      path3Left ∪ path3Right = Finset.univ ∧
      aThetaBip φ path3Left path3Right θ = 1 ∧
      aTheta φ θ = 1 ∧
      bipartiteRayleighBound m v₁ v₂ (aThetaBip φ path3Left path3Right θ) 2 < m / v₂ := by
  let φ : path3BipGraph.UnitGain := 1
  have hcov : path3Left ∪ path3Right = Finset.univ := by decide
  have hm_nat : path3BipGraph.edgeFinset.card = 2 := by
    rw [card_edgeFinset_eq_sum_bipartite path3BipGraph_isBipartiteWith]
    decide
  have hm : (path3BipGraph.edgeFinset.card : ℝ) = 2 := by exact_mod_cast hm_nat
  have hv1 : (path3Left.card : ℝ) = 2 := by exact_mod_cast (by decide : path3Left.card = 2)
  have hv2 : (path3Right.card : ℝ) = 1 := by exact_mod_cast (by decide : path3Right.card = 1)
  have ha_bip : aThetaBip φ path3Left path3Right (Real.pi / 2) = 1 := by
    rw [aThetaBip_def, hm]
    have h1 : ∀ u ∈ path3Left, ∀ v ∈ path3Right,
        (if h : path3BipGraph.Adj u v then
          (1 - ((φ.ofAdj h : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)).re)
        else 0) = if path3BipGraph.Adj u v then 1 else 0 := fun u _ v _ ↦ by
      split_ifs with h
      · rw [Complex.exp_ofReal_mul_I]
        simp [φ, Real.cos_pi_div_two]
      · rfl
    have hsum :
        (∑ u ∈ path3Left, ∑ v ∈ path3Right,
          if h : path3BipGraph.Adj u v then
            (1 - ((φ.ofAdj h : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)).re)
          else 0) =
        ∑ u ∈ path3Left, ∑ v ∈ path3Right, if path3BipGraph.Adj u v then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ h1 u hu v hv
    rw [hsum, ← card_edgeFinset_eq_sum_bipartite_real path3BipGraph_isBipartiteWith, hm]
    norm_num
  have ha_eq : aTheta φ (Real.pi / 2) = 1 := by
    rw [← aThetaBip_eq_aTheta_of_im_eq_zero φ path3BipGraph_isBipartiteWith
      (fun h ↦ by simp [φ]), ha_bip]
  refine ⟨path3BipGraph_connected, path3BipGraph_isBipartiteWith, hcov, ha_bip, ha_eq, ?_⟩
  rw [ha_bip, bipartiteRayleighBound_def, hm, hv1, hv2]
  norm_num

end ErratumBipartiteAOne

/-! ### 3. Critical-Point Root Sign Counterexample on `(K₂, 1)` when `a_θ ≠ 1` -/

section ErratumBipartiteRootSign

/-- On the connected bipartite graph `(K₂, 1)` with `V₁ = {0}`, `V₂ = {1}`, and `θ = 0`, we have
`a_0 = 0 ≠ 1`, and substituting the `+ √(...)` quadratic root `γ₊ = -1` into
`bipartiteRayleighBound` yields `2` (the maximum over `γ`), strictly exceeding the minimum
`bipartiteOptBound = 0` attained at the `- √(...)` root `γ₋ = 1`. -/
theorem completeGraph_fin_two_one_plus_root_gt_opt :
    let G : SimpleGraph (Fin 2) := ⊤
    let φ : G.UnitGain := 1
    let V₁ : Finset (Fin 2) := {0}
    let V₂ : Finset (Fin 2) := {1}
    let m : ℝ := (G.edgeFinset.card : ℝ)
    let n : ℝ := (Fintype.card (Fin 2) : ℝ)
    let v₁ : ℝ := (V₁.card : ℝ)
    let v₂ : ℝ := (V₂.card : ℝ)
    let a : ℝ := aThetaBip φ V₁ V₂ 0
    let γ_plus : ℝ := (v₂ - v₁ + Real.sqrt (n ^ 2 - 4 * a * (2 - a) * v₁ * v₂)) /
      (2 * (a - 1) * v₁)
    G.Connected ∧ G.IsBipartiteWith (V₁ : Set (Fin 2)) (V₂ : Set (Fin 2)) ∧
      V₁ ∪ V₂ = Finset.univ ∧ a ≠ 1 ∧
      bipartiteOptBound m n v₁ v₂ a < bipartiteRayleighBound m v₁ v₂ a γ_plus := by
  let G : SimpleGraph (Fin 2) := ⊤
  let φ : G.UnitGain := 1
  let V₁ : Finset (Fin 2) := {0}
  let V₂ : Finset (Fin 2) := {1}
  have hbip : G.IsBipartiteWith (V₁ : Set (Fin 2)) (V₂ : Set (Fin 2)) :=
    { disjoint := Finset.disjoint_coe.mpr (by decide)
      mem_of_adj := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [G, V₁, V₂] }
  have hcov : V₁ ∪ V₂ = Finset.univ := by decide
  have hm : (G.edgeFinset.card : ℝ) = 1 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  have hn : (Fintype.card (Fin 2) : ℝ) = 2 := by
    exact_mod_cast (by decide : Fintype.card (Fin 2) = 2)
  have hv1 : (V₁.card : ℝ) = 1 := by exact_mod_cast (by decide : V₁.card = 1)
  have hv2 : (V₂.card : ℝ) = 1 := by exact_mod_cast (by decide : V₂.card = 1)
  have ha : aThetaBip φ V₁ V₂ 0 = 0 := by
    rw [aThetaBip_def, hm, Finset.sum_singleton, Finset.sum_singleton]
    have hadj : G.Adj 0 1 := by decide
    simp [hadj, φ]
  refine ⟨SimpleGraph.connected_top, hbip, hcov, by rw [ha]; norm_num, ?_⟩
  change bipartiteOptBound (G.edgeFinset.card : ℝ) (Fintype.card (Fin 2) : ℝ)
      (V₁.card : ℝ) (V₂.card : ℝ) (aThetaBip φ V₁ V₂ 0) <
    bipartiteRayleighBound (G.edgeFinset.card : ℝ) (V₁.card : ℝ) (V₂.card : ℝ)
      (aThetaBip φ V₁ V₂ 0)
      (((V₂.card : ℝ) - (V₁.card : ℝ) +
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) ^ 2 -
          4 * aThetaBip φ V₁ V₂ 0 * (2 - aThetaBip φ V₁ V₂ 0) *
            (V₁.card : ℝ) * (V₂.card : ℝ))) /
        (2 * (aThetaBip φ V₁ V₂ 0 - 1) * (V₁.card : ℝ)))
  rw [hm, hn, hv1, hv2, ha, bipartiteOptBound_def, bipartiteRayleighBound_def]
  have hsq4 : Real.sqrt ((2 : ℝ) ^ 2 - 4 * 0 * (2 - 0) * 1 * 1) = 2 := by
    rw [show (2 : ℝ) ^ 2 - 4 * 0 * (2 - 0) * 1 * 1 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsq4]
  norm_num

end ErratumBipartiteRootSign

end Papers.arxiv_2102_07560
