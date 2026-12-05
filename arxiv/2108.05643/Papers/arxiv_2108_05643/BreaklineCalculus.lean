module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Breakline Differentiability Locus and Effective Kink Calculus

Formalizes the effective-kink decomposition of shallow ReLU network realization functions, the
hyperplane non-covering lemma for distinct breaklines in an orientation cone, the directional
derivative jump `\Delta_i` along `\mathfrak{n}_i`, and the exact non-differentiability locus
`\bigcup_{i=1}^n \{x \in \mathbb{R}^{d_0} : \mathfrak{n}_i \cdot x = o_i\}` used in Section 3
(Lemma 3.1) of Dereich and Kassing (`arXiv:2108.05643v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_05643.neuronBreakline`, `Papers.arxiv_2108_05643.neuronKink`,
  `Papers.arxiv_2108_05643.effectiveKink`, `Papers.arxiv_2108_05643.networkBreaklines`:
  neuron breaklines, kinks, and effective kink `\Delta(S)` of a breakline `S` in `\mathbb{W}`.
- `Papers.arxiv_2108_05643.exists_affine_decomp_response`: decomposition of
  `\mathfrak{N}^{\mathbb{W}}` into effective-kink ReLU terms over `networkBreaklines` plus an
  affine function.
- `Papers.arxiv_2108_05643.exists_mem_breaklineHyperplane_avoiding_others`: existence of a point
  on `P_i` avoiding `P_j` for all `j \neq i`.
- `Papers.arxiv_2108_05643.directional_kink_jump`,
  `Papers.arxiv_2108_05643.differentiableAt_stdResponse_add_affine_iff`: directional derivative
  jump `\Delta_i` along `(S i).1` and exact differentiability characterization.

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 3, Proof of Lemma 3.1 (lines 414–442 & 459–463):
  - Effective kink `\Delta(S)` and affine decomposition (lines 415–429, 459–463):
    `effectiveKink`, `exists_affine_decomp_response`.
  - Non-differentiability locus and directional kink jump (lines 431–436):
    `exists_mem_breaklineHyperplane_avoiding_others`, `directional_kink_jump`,
    `differentiableAt_stdResponse_add_affine_iff`, `eq_of_breaklineHyperplane_eq`.

## Formalization Notes

None.
-/

public section

open Function Module Set Topology
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Effective kink of a breakline and affine-difference calculus -/

/-- Neuron breakline `(O.posNormal (W.1 j), O.offsetOf (W.1 j) (W.2.1 j))` associated with the
`j`-th hidden neuron of `\mathbb{W}`. Only neurons with `W.1 j \neq 0` induce breaklines. -/
noncomputable def neuronBreakline {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (j : Fin d₁) : Breakline d₀ :=
  (O.posNormal (W.1 j), O.offsetOf (W.1 j) (W.2.1 j))

@[simp]
theorem neuronBreakline_apply {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (j : Fin d₁) :
    neuronBreakline O W j = (O.posNormal (W.1 j), O.offsetOf (W.1 j) (W.2.1 j)) :=
  by rfl

/-- Neuron kink `\|w_j^1\| w_j^2 \in \mathbb{R}` of the `j`-th hidden neuron of `\mathbb{W}`. -/
noncomputable def neuronKink {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (j : Fin d₁) : ℝ :=
  ‖W.1 j‖ * W.2.2.1 j

@[simp]
theorem neuronKink_apply {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (j : Fin d₁) :
    neuronKink W j = ‖W.1 j‖ * W.2.2.1 j :=
  by rfl

/-- Effective kink `\Delta(S)` of a breakline `S \in \mathbb{R}^{d_0} \times \mathbb{R}` in a
shallow network `\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}` (lines 405–408, 417), summing
`neuronKink W j` over neurons with `w_j^1 \neq 0` and breakline `S`. -/
noncomputable def effectiveKink {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (S : Breakline d₀) : ℝ := by
  classical
  exact ∑ j : Fin d₁,
    if W.1 j ≠ 0 ∧ neuronBreakline O W j = S then neuronKink W j else 0

theorem effectiveKink_def {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (S : Breakline d₀) :
    effectiveKink O W S =
      ∑ j : Fin d₁,
        if W.1 j ≠ 0 ∧ neuronBreakline O W j = S then neuronKink W j else 0 := by
  classical
  rfl

/-- For a non-degenerate network `\mathbb{W}`, `effectiveKink O W S` equals the sum of kinks of
`effectiveTupleOf O W hW` over neurons with breakline `S`. -/
theorem effectiveKink_eq_sum_effectiveTupleOf {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (S : Breakline d₀) :
    effectiveKink O W S =
      ∑ j : Fin d₁,
        if (effectiveTupleOf O W hW).breakline j = S
        then (effectiveTupleOf O W hW).kinks j else 0 := by
  classical
  rw [effectiveKink_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : W.1 j ≠ 0 := (isNonDegenerate_iff.mp hW j).2
  simp [hw, neuronBreakline, neuronKink, EffectiveTuple.breakline_apply]

/-- Finite set `\mathcal{P}` of neuron breaklines of `\mathbb{W}` arising from neurons with
`w_j^1 \neq 0`. -/
noncomputable def networkBreaklines {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) : Finset (Breakline d₀) := by
  classical
  exact (Finset.univ.filter fun j : Fin d₁ ↦ W.1 j ≠ 0).image (neuronBreakline O W)

theorem mem_networkBreaklines_iff {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) {S : Breakline d₀} :
    S ∈ networkBreaklines O W ↔ ∃ j : Fin d₁, W.1 j ≠ 0 ∧ neuronBreakline O W j = S := by
  classical
  simp [networkBreaklines]

theorem effectiveKink_eq_zero_of_notMem {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) {S : Breakline d₀} (hS : S ∉ networkBreaklines O W) :
    effectiveKink O W S = 0 := by
  rw [effectiveKink_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj
  · exact False.elim (hS ((mem_networkBreaklines_iff O W).mpr ⟨j, hj⟩))
  · rfl

theorem mem_unitSphere_of_mem_networkBreaklines {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) {S : Breakline d₀} (hS : S ∈ networkBreaklines O W) :
    S.1 ∈ O.unitSphere := by
  obtain ⟨j, hj, rfl⟩ := (mem_networkBreaklines_iff O W).mp hS
  exact O.posNormal_mem_unitSphere hj

/-- Basic ReLU identity `(t)_+ - (-t)_+ = t` (line 447). -/
theorem relu_sub_relu_neg (t : ℝ) : Real.relu t - Real.relu (-t) = t := by
  rcases le_total 0 t with ht | ht
  · have hnt : -t ≤ 0 := by linarith
    rw [Real.relu_of_nonneg ht, Real.relu_of_nonpos hnt, sub_zero]
  · have hnt : 0 ≤ -t := by linarith
    rw [Real.relu_of_nonpos ht, Real.relu_of_nonneg hnt, zero_sub, neg_neg]

/-- For `\sigma \in \{1, -1\}`, `\Delta (\sigma t)_+ = \Delta (t)_+ - \mathbf{1}_{\{\sigma = -1\}}
\Delta t` (lines 421–423, 447). -/
theorem relu_orient_eq {Δ σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Δ * Real.relu (σ * t) =
      Δ * Real.relu t + (if σ = -1 then -Δ * t else 0) := by
  rcases hσ with rfl | rfl
  · have h1 : (1 : ℝ) ≠ -1 := by norm_num
    simp [h1]
  · simp only [↓reduceIte, neg_one_mul]
    have h := congrArg (fun u ↦ Δ * u) (relu_sub_relu_neg t)
    linarith

/-- Affine functions are closed under addition and subtraction. -/
theorem IsAffineFunc.add {d₀ : ℕ} {f g : InputSpace d₀ → ℝ}
    (hf : IsAffineFunc f) (hg : IsAffineFunc g) :
    IsAffineFunc (fun x ↦ f x + g x) := by
  rw [isAffineFunc_iff] at hf hg ⊢
  rcases hf with ⟨a₁, b₁, hf₁⟩
  rcases hg with ⟨a₂, b₂, hg₁⟩
  refine ⟨a₁ + a₂, b₁ + b₂, fun x ↦ ?_⟩
  rw [hf₁ x, hg₁ x, inner_add_left]
  ring

theorem IsAffineFunc.sub {d₀ : ℕ} {f g : InputSpace d₀ → ℝ}
    (hf : IsAffineFunc f) (hg : IsAffineFunc g) :
    IsAffineFunc (fun x ↦ f x - g x) := by
  rw [isAffineFunc_iff] at hf hg ⊢
  rcases hf with ⟨a₁, b₁, hf₁⟩
  rcases hg with ⟨a₂, b₂, hg₁⟩
  refine ⟨a₁ - a₂, b₁ - b₂, fun x ↦ ?_⟩
  rw [hf₁ x, hg₁ x, inner_sub_left]
  ring

theorem isAffineFunc_const {d₀ : ℕ} (c : ℝ) : IsAffineFunc (fun _ : InputSpace d₀ ↦ c) :=
  isAffineFunc_iff.mpr ⟨0, c, fun x ↦ by simp⟩

/-- Every shallow network response `\mathfrak{N}^{\mathbb{W}}` decomposes into a sum over its
breaklines `S \in \mathcal{P}` with effective kinks `\Delta(S)` plus an affine function
(lines 425–429, 459–462). -/
theorem exists_affine_decomp_response {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) :
    ∃ (a : InputSpace d₀) (b : ℝ), ∀ x : InputSpace d₀,
      response W x =
        (∑ S ∈ networkBreaklines O W,
          effectiveKink O W S * Real.relu (⟪S.1, x⟫_ℝ - S.2)) + ⟪a, x⟫_ℝ + b := by
  classical
  have hneuron : ∀ j : Fin d₁, ∃ (aj : InputSpace d₀) (bj : ℝ), ∀ x : InputSpace d₀,
      W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j) =
        (if W.1 j ≠ 0
          then neuronKink W j *
            Real.relu (⟪(neuronBreakline O W j).1, x⟫_ℝ - (neuronBreakline O W j).2)
          else 0) + ⟪aj, x⟫_ℝ + bj := fun j ↦ by
    by_cases hw : W.1 j = 0
    · refine ⟨0, W.2.2.1 j * Real.relu (W.2.1 j), fun x ↦ ?_⟩
      simp [hw]
    · have hnorm_pos : 0 < ‖W.1 j‖ := norm_pos_iff.mpr hw
      have hne : ‖W.1 j‖ ≠ 0 := hnorm_pos.ne'
      have hsq := O.orient_sq_of_ne_zero hw
      have hσ := O.orient_eq_one_or_neg_one hw
      let σ := O.orient (W.1 j)
      let nVec := O.posNormal (W.1 j)
      let o := O.offsetOf (W.1 j) (W.2.1 j)
      let Δ := neuronKink W j
      refine ⟨if σ = -1 then (-Δ) • nVec else 0,
        if σ = -1 then Δ * o else 0, fun x ↦ ?_⟩
      have harg : ⟪W.1 j, x⟫_ℝ + W.2.1 j = ‖W.1 j‖ * (σ * (⟪nVec, x⟫_ℝ - o)) := by
        simp only [σ, nVec, o, OrientationCone.posNormal_def, OrientationCone.offsetOf_def,
          real_inner_smul_left]
        calc ⟪W.1 j, x⟫_ℝ + W.2.1 j
            = (O.orient (W.1 j) * O.orient (W.1 j)) * ⟪W.1 j, x⟫_ℝ +
                (O.orient (W.1 j) * O.orient (W.1 j)) * W.2.1 j := by rw [hsq]; ring
          _ = ‖W.1 j‖ * (O.orient (W.1 j) *
                (O.orient (W.1 j) / ‖W.1 j‖ * ⟪W.1 j, x⟫_ℝ -
                  -(O.orient (W.1 j) / ‖W.1 j‖) * W.2.1 j)) := by
              field_simp [hne]; ring
      have hterm : W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j) =
          Δ * Real.relu (σ * (⟪nVec, x⟫_ℝ - o)) := by
        rw [harg, Real.relu_smul_of_nonneg hnorm_pos.le]
        simp only [Δ, neuronKink_apply]
        ring
      rw [hterm, relu_orient_eq hσ]
      simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte, neuronBreakline_apply]
      change Δ * Real.relu (⟪nVec, x⟫_ℝ - o) +
          (if σ = -1 then -Δ * (⟪nVec, x⟫_ℝ - o) else 0) =
        Δ * Real.relu (⟪nVec, x⟫_ℝ - o) +
          ⟪if σ = -1 then (-Δ) • nVec else 0, x⟫_ℝ +
          (if σ = -1 then Δ * o else 0)
      split_ifs
      · rw [real_inner_smul_left]; ring
      · simp
  choose aVec bVec hEq using hneuron
  refine ⟨∑ j : Fin d₁, aVec j, W.2.2.2 + ∑ j : Fin d₁, bVec j, fun x ↦ ?_⟩
  rw [response_apply]
  have hsum : ∑ j : Fin d₁, W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j) =
      (∑ j : Fin d₁,
        if W.1 j ≠ 0
        then neuronKink W j *
          Real.relu (⟪(neuronBreakline O W j).1, x⟫_ℝ - (neuronBreakline O W j).2)
        else 0) +
      ⟪∑ j : Fin d₁, aVec j, x⟫_ℝ + ∑ j : Fin d₁, bVec j := by
    calc ∑ j : Fin d₁, W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j)
        = ∑ j : Fin d₁, ((if W.1 j ≠ 0
            then neuronKink W j *
              Real.relu (⟪(neuronBreakline O W j).1, x⟫_ℝ - (neuronBreakline O W j).2)
            else 0) + ⟪aVec j, x⟫_ℝ + bVec j) :=
          Finset.sum_congr rfl fun j _ ↦ hEq j x
      _ = (∑ j : Fin d₁,
            if W.1 j ≠ 0
            then neuronKink W j *
              Real.relu (⟪(neuronBreakline O W j).1, x⟫_ℝ - (neuronBreakline O W j).2)
            else 0) +
          (∑ j : Fin d₁, ⟪aVec j, x⟫_ℝ) + ∑ j : Fin d₁, bVec j := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [sum_inner]
  have hgroup :
      (∑ j : Fin d₁,
        if W.1 j ≠ 0
        then neuronKink W j *
          Real.relu (⟪(neuronBreakline O W j).1, x⟫_ℝ - (neuronBreakline O W j).2)
        else 0) =
      ∑ S ∈ networkBreaklines O W,
        effectiveKink O W S * Real.relu (⟪S.1, x⟫_ℝ - S.2) := by
    have h1 : ∀ S ∈ networkBreaklines O W,
        effectiveKink O W S * Real.relu (⟪S.1, x⟫_ℝ - S.2) =
          ∑ j : Fin d₁,
            if W.1 j ≠ 0 ∧ neuronBreakline O W j = S
            then neuronKink W j * Real.relu (⟪S.1, x⟫_ℝ - S.2) else 0 := fun S _ ↦ by
      rw [effectiveKink_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hw : W.1 j = 0
    · simp [hw]
    · have hmem : neuronBreakline O W j ∈ networkBreaklines O W :=
        (mem_networkBreaklines_iff O W).mpr ⟨j, hw, rfl⟩
      rw [Finset.sum_eq_single (neuronBreakline O W j)]
      · simp [hw]
      · intro S _ hSne
        have hnot_eq : ¬ (W.1 j ≠ 0 ∧ neuronBreakline O W j = S) := fun h ↦ hSne h.2.symm
        simp only [hnot_eq, ↓reduceIte]
      · intro hnot
        exact False.elim (hnot hmem)
  rw [hsum, hgroup]
  ring

/-! ### Non-differentiability on breaklines and directional kink jump -/

/-- Given pairwise distinct breaklines `S : Fin n → Breakline d₀` with normals in `O.unitSphere`,
every hyperplane `P_i` contains a point `x` avoiding `P_j` for all `j \neq i` (lines 432–436). -/
theorem exists_mem_breaklineHyperplane_avoiding_others {d₀ n : ℕ}
    (O : OrientationCone d₀) {S : Fin n → Breakline d₀}
    (hS_norm : ∀ j : Fin n, (S j).1 ∈ O.unitSphere)
    (hS_inj : Function.Injective S) (i : Fin n) :
    ∃ x : InputSpace d₀, x ∈ breaklineHyperplane (S i) ∧
      ∀ j : Fin n, j ≠ i → x ∉ breaklineHyperplane (S j) := by
  classical
  let x₀ : InputSpace d₀ := (S i).2 • (S i).1
  have hnorm_i : ‖(S i).1‖ = 1 := O.norm_eq_one_of_mem_unitSphere (hS_norm i)
  have hinner_ii : ⟪(S i).1, (S i).1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_i, one_pow]
  have hx₀ : x₀ ∈ breaklineHyperplane (S i) := by
    rw [mem_breaklineHyperplane_iff]
    change ⟪(S i).1, (S i).2 • (S i).1⟫_ℝ = (S i).2
    rw [real_inner_smul_right, hinner_ii, mul_one]
  let badIdx : Finset (Fin n) := Finset.univ.filter fun j ↦ (S j).1 ≠ (S i).1
  have hex_dir : ∃ v : InputSpace d₀, ⟪(S i).1, v⟫_ℝ = 0 ∧
      ∀ j ∈ badIdx, ⟪(S j).1, v⟫_ℝ ≠ 0 := by
    suffices ∀ F : Finset (Fin n), F ⊆ badIdx →
        ∃ v : InputSpace d₀, ⟪(S i).1, v⟫_ℝ = 0 ∧ ∀ j ∈ F, ⟪(S j).1, v⟫_ℝ ≠ 0 by
      exact this badIdx Finset.Subset.rfl
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp, by simp⟩
    | @insert k F hkF ih =>
      intro hFsub
      obtain ⟨v, hvi, hvF⟩ := ih (Finset.Subset.trans (Finset.subset_insert k F) hFsub)
      have hk_bad : (S k).1 ≠ (S i).1 :=
        (Finset.mem_filter.mp (hFsub (Finset.mem_insert_self k F))).2
      let wk : InputSpace d₀ := (S k).1 - ⟪(S i).1, (S k).1⟫_ℝ • (S i).1
      have hwk_i : ⟪(S i).1, wk⟫_ℝ = 0 := by
        change ⟪(S i).1, (S k).1 - ⟪(S i).1, (S k).1⟫_ℝ • (S i).1⟫_ℝ = 0
        rw [inner_sub_right, real_inner_smul_right, hinner_ii, mul_one, sub_self]
      have hwk_ne : wk ≠ 0 := by
        intro h0
        have hlin := O.linearIndependent_pair_of_mem_unitSphere
          (hS_norm k) (hS_norm i) hk_bad
        rw [LinearIndependent.pair_iff] at hlin
        have hrel : (1 : ℝ) • (S k).1 + (-⟪(S i).1, (S k).1⟫_ℝ) • (S i).1 = 0 := by
          simpa [wk, sub_eq_add_neg, neg_smul] using h0
        exact one_ne_zero (hlin 1 (-⟪(S i).1, (S k).1⟫_ℝ) hrel).1
      have hwk_k : ⟪(S k).1, wk⟫_ℝ ≠ 0 := by
        intro h0
        have hself : ⟪wk, wk⟫_ℝ = 0 := by
          calc ⟪wk, wk⟫_ℝ
              = ⟪(S k).1, wk⟫_ℝ - ⟪(S i).1, (S k).1⟫_ℝ * ⟪(S i).1, wk⟫_ℝ := by
                change ⟪(S k).1 - ⟪(S i).1, (S k).1⟫_ℝ • (S i).1, wk⟫_ℝ = _
                rw [inner_sub_left, real_inner_smul_left]
            _ = 0 := by rw [h0, hwk_i, mul_zero, sub_zero]
        exact hwk_ne (inner_self_eq_zero.mp hself)
      by_cases hvk : ⟪(S k).1, v⟫_ℝ ≠ 0
      · refine ⟨v, hvi, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjF
        · exact hvk
        · exact hvF j hjF
      · have hvk0 : ⟪(S k).1, v⟫_ℝ = 0 := not_not.mp hvk
        let forbidden : Finset ℝ :=
          insert 0 (F.image fun j ↦ -⟪(S j).1, v⟫_ℝ / ⟪(S j).1, wk⟫_ℝ)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
        refine ⟨v + t • wk, ?_, fun j hj ↦ ?_⟩
        · rw [inner_add_right, real_inner_smul_right, hvi, hwk_i, mul_zero, add_zero]
        · rcases Finset.mem_insert.mp hj with rfl | hjF
          · rw [inner_add_right, real_inner_smul_right, hvk0, zero_add]
            have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
            exact mul_ne_zero ht0 hwk_k
          · rw [inner_add_right, real_inner_smul_right]
            by_cases hjw : ⟪(S j).1, wk⟫_ℝ = 0
            · rw [hjw, mul_zero, add_zero]
              exact hvF j hjF
            · intro hsum0
              apply ht
              refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjF, ?_⟩)
              have hteq : t * ⟪(S j).1, wk⟫_ℝ = -⟪(S j).1, v⟫_ℝ := by linarith
              exact ((eq_div_iff hjw).mpr hteq).symm
  obtain ⟨v, hvi, hv_bad⟩ := hex_dir
  let badScalars : Finset ℝ :=
    badIdx.image fun j ↦ ((S j).2 - ⟪(S j).1, x₀⟫_ℝ) / ⟪(S j).1, v⟫_ℝ
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badScalars
  have hx0i : ⟪(S i).1, x₀⟫_ℝ = (S i).2 := mem_breaklineHyperplane_iff.mp hx₀
  refine ⟨x₀ + s • v, ?_, fun j hji ↦ ?_⟩
  · rw [mem_breaklineHyperplane_iff]
    have hadd : ⟪(S i).1, x₀ + s • v⟫_ℝ = ⟪(S i).1, x₀⟫_ℝ + s * ⟪(S i).1, v⟫_ℝ := by
      rw [inner_add_right (S i).1 x₀ (s • v), real_inner_smul_right (S i).1 v s]
    rw [hadd, hvi, mul_zero, add_zero, hx0i]
  · rw [mem_breaklineHyperplane_iff]
    have hadd : ⟪(S j).1, x₀ + s • v⟫_ℝ = ⟪(S j).1, x₀⟫_ℝ + s * ⟪(S j).1, v⟫_ℝ := by
      rw [inner_add_right (S j).1 x₀ (s • v), real_inner_smul_right (S j).1 v s]
    rw [hadd]
    by_cases hpar : (S j).1 = (S i).1
    · have ho_ne : (S j).2 ≠ (S i).2 := by
        intro ho
        apply hji
        apply hS_inj
        exact Prod.ext hpar ho
      rw [hpar, hvi, mul_zero, add_zero, hx0i]
      exact ho_ne.symm
    · have hj_bad : j ∈ badIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpar⟩
      have hjv : ⟪(S j).1, v⟫_ℝ ≠ 0 := hv_bad j hj_bad
      intro hhit
      apply hs
      refine Finset.mem_image.mpr ⟨j, hj_bad, ?_⟩
      have hseq : s * ⟪(S j).1, v⟫_ℝ = (S j).2 - ⟪(S j).1, x₀⟫_ℝ := by linarith
      exact ((eq_div_iff hjv).mpr hseq).symm

/-- Uniqueness of right derivatives on `[0, \infty)` at `0`. -/
theorem hasDerivWithinAt_Ici_unique {g : ℝ → ℝ} {r₁ r₂ : ℝ}
    (h₁ : HasDerivWithinAt g r₁ (Set.Ici 0) 0)
    (h₂ : HasDerivWithinAt g r₂ (Set.Ici 0) 0) :
    r₁ = r₂ :=
  (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₁ h₂

/-- Uniqueness of left derivatives on `(-\infty, 0]` at `0`. -/
theorem hasDerivWithinAt_Iic_unique {g : ℝ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : HasDerivWithinAt g l₁ (Set.Iic 0) 0)
    (h₂ : HasDerivWithinAt g l₂ (Set.Iic 0) 0) :
    l₁ = l₂ :=
  (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h₁ h₂

/-- At any point `x \in P_i \setminus \bigcup_{j \neq i} P_j`, the right and left directional
derivatives of `stdResponse + affine` along `(S i).1` differ by `\Delta_i` (lines 434–436). -/
theorem directional_kink_jump {d₀ n : ℕ}
    (O : OrientationCone d₀) {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    (hS_norm : ∀ j : Fin n, (S j).1 ∈ O.unitSphere)
    (a : InputSpace d₀) (b : ℝ) (i : Fin n) {x : InputSpace d₀}
    (hxi : x ∈ breaklineHyperplane (S i))
    (hx_other : ∀ j : Fin n, j ≠ i → x ∉ breaklineHyperplane (S j)) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • (S i).1) +
          ⟪a, x + t • (S i).1⟫_ℝ + b)
      (Δ i + ⟪a, (S i).1⟫_ℝ +
        ∑ j ∈ Finset.univ.erase i,
          if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, (S i).1⟫_ℝ else 0)
      (Set.Ici 0) 0 ∧
    HasDerivWithinAt
      (fun t : ℝ ↦
        stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • (S i).1) +
          ⟪a, x + t • (S i).1⟫_ℝ + b)
      (⟪a, (S i).1⟫_ℝ +
        ∑ j ∈ Finset.univ.erase i,
          if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, (S i).1⟫_ℝ else 0)
      (Set.Iic 0) 0 := by
  classical
  have hnorm_i : ‖(S i).1‖ = 1 := O.norm_eq_one_of_mem_unitSphere (hS_norm i)
  have hinner_ii : ⟪(S i).1, (S i).1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_i, one_pow]
  have hxi_eq : ⟪(S i).1, x⟫_ℝ = (S i).2 := mem_breaklineHyperplane_iff.mp hxi
  let U := ⋂ j ∈ Finset.univ.erase i,
    {t : ℝ |
      if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
      then 0 < ⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2
      else ⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2 < 0}
  have hopen_other : IsOpen U := by
    refine isOpen_biInter_finset fun j _ ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ ⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2 := by
      fun_prop
    split_ifs
    · exact isOpen_Ioi.preimage hcont
    · exact isOpen_Iio.preimage hcont
  have h0_mem : (0 : ℝ) ∈ U := by
    simp only [U, mem_iInter, Finset.mem_erase, ne_eq]
    intro j ⟨hji, _⟩
    change (if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
      then 0 < ⟪(S j).1, x + (0 : ℝ) • (S i).1⟫_ℝ - (S j).2
      else ⟪(S j).1, x + (0 : ℝ) • (S i).1⟫_ℝ - (S j).2 < 0)
    rw [zero_smul, add_zero]
    split_ifs with hpos
    · exact hpos
    · have hne_mem : ⟪(S j).1, x⟫_ℝ ≠ (S j).2 := by
        simpa [mem_breaklineHyperplane_iff] using hx_other j hji
      exact lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hne_mem)
  let cSlope : ℝ :=
    ⟪a, (S i).1⟫_ℝ +
      ∑ j ∈ Finset.univ.erase i,
        if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, (S i).1⟫_ℝ else 0
  let cVal : ℝ :=
    ⟪a, x⟫_ℝ + b +
      ∑ j ∈ Finset.univ.erase i,
        if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * (⟪(S j).1, x⟫_ℝ - (S j).2) else 0
  have hformula : ∀ t ∈ U,
      (stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • (S i).1) +
        ⟪a, x + t • (S i).1⟫_ℝ + b) =
        Δ i * Real.relu t + cSlope * t + cVal := fun t ht ↦ by
    rw [stdResponse_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_term :
        Δ i * Real.relu (⟪(S i).1, x + t • (S i).1⟫_ℝ - (S i).2) = Δ i * Real.relu t := by
      rw [inner_add_right, real_inner_smul_right, hxi_eq, hinner_ii, mul_one, add_sub_cancel_left]
    have hother_sum :
        (∑ j ∈ Finset.univ.erase i,
          Δ j * Real.relu (⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2)) =
        (∑ j ∈ Finset.univ.erase i,
          if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * (⟪(S j).1, x⟫_ℝ - (S j).2) else 0) +
        (∑ j ∈ Finset.univ.erase i,
          if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, (S i).1⟫_ℝ else 0) * t := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have htj : (if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
          then 0 < ⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2
          else ⟪(S j).1, x + t • (S i).1⟫_ℝ - (S j).2 < 0) :=
        mem_iInter₂.mp ht j hj
      split_ifs at htj ⊢ with hpos
      · rw [Real.relu_of_nonneg htj.le, inner_add_right, real_inner_smul_right]
        ring
      · rw [Real.relu_of_nonpos htj.le]
        ring
    rw [hi_term, hother_sum, inner_add_right, real_inner_smul_right]
    simp only [cSlope, cVal]
    ring
  have h0val :
      stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + (0 : ℝ) • (S i).1) +
        ⟪a, x + (0 : ℝ) • (S i).1⟫_ℝ + b = cVal := by
    have h0 := hformula 0 h0_mem
    rw [Real.relu_zero, mul_zero, mul_zero, zero_add, zero_add] at h0
    exact h0
  constructor
  · have hlin : HasDerivWithinAt (fun t : ℝ ↦ (Δ i + cSlope) * t + cVal)
        (Δ i + cSlope) (Set.Ici 0) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (Δ i + cSlope) * t + cVal)
          ((Δ i + cSlope) * 1 + 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (Δ i + cSlope)).add (hasDerivAt_const (0 : ℝ) cVal)
      rw [mul_one, add_zero] at hd1
      exact hd1.hasDerivWithinAt
    have hev : (fun t : ℝ ↦
        stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • (S i).1) +
          ⟪a, x + t • (S i).1⟫_ℝ + b) =ᶠ[𝓝[Set.Ici 0] 0]
        (fun t : ℝ ↦ (Δ i + cSlope) * t + cVal) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hopen_other.mem_nhds h0_mem] with t htU ht0
      rw [hformula t htU, Real.relu_of_nonneg ht0]
      ring
    have hr := hlin.congr_of_eventuallyEq hev (by rw [h0val]; ring)
    have hslope_eq : Δ i + cSlope =
        Δ i + ⟪a, (S i).1⟫_ℝ +
          ∑ j ∈ Finset.univ.erase i,
            if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, (S i).1⟫_ℝ else 0 := by
      simp only [cSlope]
      ring
    rwa [hslope_eq] at hr
  · have hlin : HasDerivWithinAt (fun t : ℝ ↦ cSlope * t + cVal)
        cSlope (Set.Iic 0) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ cSlope * t + cVal) (cSlope * 1 + 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul cSlope).add (hasDerivAt_const (0 : ℝ) cVal)
      rw [mul_one, add_zero] at hd1
      exact hd1.hasDerivWithinAt
    have hev : (fun t : ℝ ↦
        stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • (S i).1) +
          ⟪a, x + t • (S i).1⟫_ℝ + b) =ᶠ[𝓝[Set.Iic 0] 0]
        (fun t : ℝ ↦ cSlope * t + cVal) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hopen_other.mem_nhds h0_mem] with t htU ht0
      rw [hformula t htU, Real.relu_of_nonpos ht0, mul_zero, zero_add]
    exact hlin.congr_of_eventuallyEq hev (by rw [h0val]; ring)

/-- A 1D curve `g : ℝ → ℝ` with distinct right and left derivatives at `0` cannot be differentiable
at `0`. -/
private lemma not_differentiableAt_of_right_left_deriv_ne {g : ℝ → ℝ} {r l : ℝ}
    (hr : HasDerivWithinAt g r (Set.Ici 0) 0)
    (hl : HasDerivWithinAt g l (Set.Iic 0) 0) (hne : r ≠ l) :
    ¬ DifferentiableAt ℝ g 0 := by
  intro hg
  have hd := hg.hasDerivAt
  have hr' := hasDerivWithinAt_Ici_unique hr hd.hasDerivWithinAt
  have hl' := hasDerivWithinAt_Iic_unique hl hd.hasDerivWithinAt
  exact hne (hr'.trans hl'.symm)

/-- Exact characterization of the differentiability locus of
`\mathfrak{N}^{\mathfrak{n}, o, \Delta}` plus an affine function when breaklines are pairwise
distinct and kinks are nonzero: non-differentiability holds iff `x` lies on
`\bigcup_{i=1}^n \{x : \mathfrak{n}_i \cdot x = o_i\}` (line 433). -/
theorem differentiableAt_stdResponse_add_affine_iff {d₀ n : ℕ}
    (O : OrientationCone d₀) {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ}
    (hS_norm : ∀ j : Fin n, (S j).1 ∈ O.unitSphere)
    (hS_inj : Function.Injective S)
    (hΔ : ∀ j : Fin n, Δ j ≠ 0)
    (a : InputSpace d₀) (b : ℝ) (x : InputSpace d₀) :
    DifferentiableAt ℝ
      (fun y ↦ stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ y + ⟪a, y⟫_ℝ + b) x ↔
      ∀ i : Fin n, x ∉ breaklineHyperplane (S i) := by
  classical
  refine ⟨?_, fun hx ↦ ?_⟩
  · intro hdiff i hxi
    let f : InputSpace d₀ → ℝ :=
      fun y ↦ stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ y + ⟪a, y⟫_ℝ + b
    let L : InputSpace d₀ →L[ℝ] ℝ := fderiv ℝ f x
    let I : Finset (Fin n) := Finset.univ.filter fun j ↦ x ∈ breaklineHyperplane (S j)
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    have hcone_eq : ∀ v : InputSpace d₀,
        (∑ j ∈ I, Δ j * Real.relu ⟪(S j).1, v⟫_ℝ) +
          (⟪a, v⟫_ℝ + ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ⟪(S j).1, x⟫_ℝ - (S j).2),
            Δ j * ⟪(S j).1, v⟫_ℝ) = L v := fun v ↦ by
      have hcurve : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (L v) 0 := by
        have h1 : HasFDerivAt (fun t : ℝ ↦ x + t • v)
            (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
          (hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).add
            ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v)
        rw [zero_add] at h1
        have h2 : HasFDerivAt f L (x + (0 : ℝ) • v) := by
          rw [zero_smul, add_zero]
          exact hdiff.hasFDerivAt
        have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • v)
            ((L.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) 1) 0 :=
          (h2.comp (0 : ℝ) h1).hasDerivAt
        simpa [Function.comp_def] using hcomp
      let Uv : Set ℝ :=
        ⋂ j ∈ Finset.univ.filter (fun j ↦ x ∉ breaklineHyperplane (S j)),
          {t : ℝ |
            if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
            then 0 < ⟪(S j).1, x + t • v⟫_ℝ - (S j).2
            else ⟪(S j).1, x + t • v⟫_ℝ - (S j).2 < 0}
      have hUv_open : IsOpen Uv := by
        refine isOpen_biInter_finset fun j _ ↦ ?_
        have hcont : Continuous fun t : ℝ ↦ ⟪(S j).1, x + t • v⟫_ℝ - (S j).2 := by fun_prop
        split_ifs
        · exact isOpen_Ioi.preimage hcont
        · exact isOpen_Iio.preimage hcont
      have h0Uv : (0 : ℝ) ∈ Uv := by
        simp only [Uv, mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        change (if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
          then 0 < ⟪(S j).1, x + (0 : ℝ) • v⟫_ℝ - (S j).2
          else ⟪(S j).1, x + (0 : ℝ) • v⟫_ℝ - (S j).2 < 0)
        rw [zero_smul, add_zero]
        split_ifs with hpos
        · exact hpos
        · have hne_mem : ⟪(S j).1, x⟫_ℝ ≠ (S j).2 := by
            simpa [mem_breaklineHyperplane_iff] using hj
          exact lt_of_le_of_ne (not_lt.mp hpos) (sub_ne_zero.mpr hne_mem)
      let slopeR := (∑ j ∈ I, Δ j * Real.relu ⟪(S j).1, v⟫_ℝ) +
        (⟪a, v⟫_ℝ + ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ⟪(S j).1, x⟫_ℝ - (S j).2),
          Δ j * ⟪(S j).1, v⟫_ℝ)
      have hval : ∀ t ∈ Uv, 0 ≤ t → f (x + t • v) = f x + slopeR * t := fun t htU ht0 ↦ by
        have hsplit : ∀ j : Fin n,
            Δ j * Real.relu (⟪(S j).1, x + t • v⟫_ℝ - (S j).2) =
              Δ j * Real.relu (⟪(S j).1, x⟫_ℝ - (S j).2) +
              (if j ∈ I then Δ j * Real.relu ⟪(S j).1, v⟫_ℝ
               else if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, v⟫_ℝ
               else 0) * t := fun j ↦ by
          by_cases hjI : j ∈ I
          · have hxj : ⟪(S j).1, x⟫_ℝ = (S j).2 :=
              mem_breaklineHyperplane_iff.mp (Finset.mem_filter.mp hjI).2
            simp only [hjI, ↓reduceIte, inner_add_right, real_inner_smul_right, hxj, sub_self,
              Real.relu_zero, mul_zero, zero_add, add_sub_cancel_left]
            rw [Real.relu_smul_of_nonneg ht0]
            ring
          · have hjnot : x ∉ breaklineHyperplane (S j) := fun h ↦
              hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            have htj : (if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2
                then 0 < ⟪(S j).1, x + t • v⟫_ℝ - (S j).2
                else ⟪(S j).1, x + t • v⟫_ℝ - (S j).2 < 0) :=
              mem_iInter₂.mp htU j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjnot⟩)
            simp only [hjI, ↓reduceIte]
            split_ifs at htj ⊢ with hpos
            · rw [Real.relu_of_nonneg htj.le, Real.relu_of_nonneg hpos.le, inner_add_right,
                real_inner_smul_right]
              ring
            · have hxle : ⟪(S j).1, x⟫_ℝ - (S j).2 ≤ 0 := not_lt.mp hpos
              rw [Real.relu_of_nonpos htj.le, Real.relu_of_nonpos hxle]
              ring
        have hsum_eq :
            (∑ j : Fin n,
              (if j ∈ I then Δ j * Real.relu ⟪(S j).1, v⟫_ℝ
               else if 0 < ⟪(S j).1, x⟫_ℝ - (S j).2 then Δ j * ⟪(S j).1, v⟫_ℝ
               else 0)) =
            (∑ j ∈ I, Δ j * Real.relu ⟪(S j).1, v⟫_ℝ) +
            (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ⟪(S j).1, x⟫_ℝ - (S j).2),
              Δ j * ⟪(S j).1, v⟫_ℝ) := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjI : j ∈ I
          · have hxj : ⟪(S j).1, x⟫_ℝ = (S j).2 :=
              mem_breaklineHyperplane_iff.mp (Finset.mem_filter.mp hjI).2
            simp [hjI, hxj]
          · have hjnot : x ∉ breaklineHyperplane (S j) := fun h ↦
              hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hjnot, ↓reduceIte,
              zero_add]
        change stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (x + t • v) +
            ⟪a, x + t • v⟫_ℝ + b =
          (stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ x + ⟪a, x⟫_ℝ + b) + slopeR * t
        rw [stdResponse_apply, stdResponse_apply, Finset.sum_congr rfl fun j _ ↦ hsplit j,
          Finset.sum_add_distrib, ← Finset.sum_mul, hsum_eq, inner_add_right,
          real_inner_smul_right]
        simp only [slopeR]
        ring
      have hr : HasDerivWithinAt (fun t : ℝ ↦ f (x + t • v)) slopeR (Set.Ici 0) 0 := by
        have hlin : HasDerivWithinAt (fun t : ℝ ↦ f x + slopeR * t) slopeR (Set.Ici 0) 0 := by
          have hd1 : HasDerivAt (fun t : ℝ ↦ f x + slopeR * t) (0 + slopeR * 1) 0 :=
            (hasDerivAt_const (0 : ℝ) (f x)).add ((hasDerivAt_id (0 : ℝ)).const_mul slopeR)
          rw [zero_add, mul_one] at hd1
          exact hd1.hasDerivWithinAt
        have hev : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝[Set.Ici 0] 0]
            (fun t : ℝ ↦ f x + slopeR * t) := by
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [hUv_open.mem_nhds h0Uv] with t htU ht0
          exact hval t htU ht0
        exact hlin.congr_of_eventuallyEq hev (by simp)
      exact hasDerivWithinAt_Ici_unique hr hcurve.hasDerivWithinAt
    -- Re-index `I` as `Fin I.card`: the homogeneous breaklines `((S j).1, 0)` for `j ∈ I`
    -- are pairwise distinct by `hS_inj`.
    let eI : Fin I.card ≃ {j // j ∈ I} := I.equivFin.symm
    let S₀ : Fin I.card → Breakline d₀ := fun k ↦ ((S (eI k).1).1, 0)
    let Δ₀ : Fin I.card → ℝ := fun k ↦ Δ (eI k).1
    have hS₀_norm : ∀ k : Fin I.card, (S₀ k).1 ∈ O.unitSphere := fun k ↦ hS_norm (eI k).1
    have hS₀_inj : Function.Injective S₀ := by
      intro k₁ k₂ hk
      have hn_eq : (S₀ k₁).1 = (S₀ k₂).1 := congrArg Prod.fst hk
      dsimp only [S₀] at hn_eq
      have hx₁ : ⟪(S (eI k₁).1).1, x⟫_ℝ = (S (eI k₁).1).2 :=
        mem_breaklineHyperplane_iff.mp (Finset.mem_filter.mp (eI k₁).2).2
      have hx₂ : ⟪(S (eI k₂).1).1, x⟫_ℝ = (S (eI k₂).1).2 :=
        mem_breaklineHyperplane_iff.mp (Finset.mem_filter.mp (eI k₂).2).2
      have ho_eq : (S (eI k₁).1).2 = (S (eI k₂).1).2 := by rw [← hx₁, hn_eq, hx₂]
      have hj_eq : (eI k₁).1 = (eI k₂).1 := hS_inj (Prod.ext hn_eq ho_eq)
      exact eI.injective (Subtype.ext hj_eq)
    let i₀ : Fin I.card := eI.symm ⟨i, hiI⟩
    obtain ⟨v₀, hv₀_on, hv₀_off⟩ :=
      exists_mem_breaklineHyperplane_avoiding_others O hS₀_norm hS₀_inj i₀
    let a' : InputSpace d₀ :=
      a + ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ⟪(S j).1, x⟫_ℝ - (S j).2), Δ j • (S j).1
    have hL_eq : ∀ v : InputSpace d₀,
        stdResponse (fun k ↦ (S₀ k).1) (fun k ↦ (S₀ k).2) Δ₀ v + ⟪a', v⟫_ℝ + 0 = L v := fun v ↦ by
      rw [add_zero, stdResponse_apply]
      have hsumI :
          (∑ k : Fin I.card, Δ₀ k * Real.relu (⟪(S₀ k).1, v⟫_ℝ - (S₀ k).2)) =
          ∑ j ∈ I, Δ j * Real.relu ⟪(S j).1, v⟫_ℝ := by
        simp only [S₀, Δ₀, sub_zero]
        rw [← Finset.sum_coe_sort I]
        exact eI.sum_comp fun u : {j // j ∈ I} ↦ Δ u.1 * Real.relu ⟪(S u.1).1, v⟫_ℝ
      have ha' : ⟪a', v⟫_ℝ =
          ⟪a, v⟫_ℝ + ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < ⟪(S j).1, x⟫_ℝ - (S j).2),
            Δ j * ⟪(S j).1, v⟫_ℝ := by
        simp only [a', inner_add_left, sum_inner, real_inner_smul_left]
      rw [hsumI, ha', hcone_eq v]
    have hjump := directional_kink_jump O (Δ := Δ₀) hS₀_norm a' 0 i₀ hv₀_on hv₀_off
    have hcurve_diff : DifferentiableAt ℝ (fun t : ℝ ↦ L (v₀ + t • (S₀ i₀).1)) 0 := by
      have hcont_diff : Differentiable ℝ (fun t : ℝ ↦ L (v₀ + t • (S₀ i₀).1)) := by fun_prop
      exact hcont_diff 0
    have hcurve_eq : (fun t : ℝ ↦
        stdResponse (fun k ↦ (S₀ k).1) (fun k ↦ (S₀ k).2) Δ₀ (v₀ + t • (S₀ i₀).1) +
          ⟪a', v₀ + t • (S₀ i₀).1⟫_ℝ + 0) =
        fun t : ℝ ↦ L (v₀ + t • (S₀ i₀).1) := funext fun t ↦ hL_eq _
    rw [hcurve_eq] at hjump
    refine not_differentiableAt_of_right_left_deriv_ne hjump.1 hjump.2 ?_ hcurve_diff
    have hΔi₀ : Δ₀ i₀ ≠ 0 := hΔ (eI i₀).1
    intro hEq
    exact hΔi₀ (by linarith)
  · have hstd := hasFDerivAt_effectiveResponse_off_breaklines
      (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) 0 hx
    rw [← stdResponse_def] at hstd
    have hsum1 : DifferentiableAt ℝ
        (fun y ↦ stdResponse (fun j ↦ (S j).1) (fun j ↦ (S j).2) Δ y + ⟪a, y⟫_ℝ) x :=
      hstd.differentiableAt.add ((innerSL ℝ a).differentiableAt)
    exact hsum1.add (differentiableAt_const b)

/-- Two breaklines with normals in `O.unitSphere` that define the same hyperplane `P` are equal. -/
theorem eq_of_breaklineHyperplane_eq {d₀ : ℕ} (O : OrientationCone d₀)
    {S₁ S₂ : Breakline d₀} (h₁ : S₁.1 ∈ O.unitSphere) (h₂ : S₂.1 ∈ O.unitSphere)
    (hP : breaklineHyperplane S₁ = breaklineHyperplane S₂) :
    S₁ = S₂ := by
  by_contra hne
  let Svec : Fin 2 → Breakline d₀ := ![S₁, S₂]
  have hnorm : ∀ j : Fin 2, (Svec j).1 ∈ O.unitSphere := by
    intro j; fin_cases j <;> assumption
  have hinj : Function.Injective Svec := by
    intro j₁ j₂ hj
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact False.elim (hne hj)
    · exact False.elim (hne hj.symm)
    · rfl
  obtain ⟨x, hx0, hx1⟩ := exists_mem_breaklineHyperplane_avoiding_others O hnorm hinj 0
  have hx0' : x ∈ breaklineHyperplane S₂ := hP ▸ hx0
  exact hx1 1 (by decide) hx0'

end Papers.arxiv_2108_05643
