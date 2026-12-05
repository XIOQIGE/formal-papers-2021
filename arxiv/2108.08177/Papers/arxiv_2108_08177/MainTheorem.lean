module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.GrayWirelength
public import Papers.arxiv_2108_08177.Theorem16

/-!
# Circular Wirelength Theorem for Hypercubes

This module assembles the main theorem of Qinghui Liu and Zhiyi Tang, *A note on circular
wirelength for hypercubes* (`arXiv:2108.08177v1`): the key type inequality `\eqref{kerineq}`, the
optimality of the reflected Gray code embedding `grayEmbedding n` for all `2 ≤ n` and `n = 1`
(Theorem `\ref{key}`), the exact `n = 1` counterexample to the closed-form formula
`3 · 2^{2n-3} - 2^{n-1}`, and non-vacuity checks including the `n = 6` sample embedding from
Section 4.

## Main declarations

* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_n_sub_three_of_twentyFour_mul`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_n_sub_three`:
  `\eqref{kerineq}` and the Section 4 bound `θ(n, 2^{n-1}, t) ≥ θ(n, 2^{n-1}, 2^{n-3})` for
  `2^{n-3}/3 ≤ t ≤ 2^{n-2}` and `3 ≤ n`.
* `Papers.arxiv_2108_08177.wirelength_ge_wirelength_grayEmbedding`: every embedding
  `η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))` (`2 ≤ n`) has wirelength at least
  `wirelength (grayEmbedding n)`.
* `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph`: Theorem `\ref{key}` for
  `2 ≤ n`, `minWirelength (hypercubeGraph n) (cycleGraph (2 ^ n)) = wirelength (grayEmbedding n) =
  3 * 2 ^ (2 * n - 3) - 2 ^ (n - 1)`.
* `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph_one`: exact `n = 1` value
  `minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) = wirelength (grayEmbedding 1) = 1`.
* `Papers.arxiv_2108_08177.wirelength_ge_wirelength_grayEmbedding_of_pos`,
  `Papers.arxiv_2108_08177.minWirelength_hypercubeGraph_cycleGraph_eq_gray`: all-`n ≥ 1`
  Gray-code optimality part of Theorem `\ref{key}`, showing `wirelength (grayEmbedding n) ≤
  wirelength η` and `minWirelength (hypercubeGraph n) (cycleGraph (2 ^ n)) =
  wirelength (grayEmbedding n)`.
* `Papers.arxiv_2108_08177.not_minWirelength_eq_formula_one`: disproof of the closed-form
  formula `3 · 2^{2n-3} - 2^{n-1}` at `n = 1` in both `ℕ` and `ℝ`.
* `Papers.arxiv_2108_08177.nonempty_graphEmbedding_hypercubeGraph_cycleGraph`,
  `Papers.arxiv_2108_08177.nonvacuity_kerineq_four_three`,
  `Papers.arxiv_2108_08177.sampleEmbeddingSix`: non-vacuity witnesses for `Q_n → C_{2^n}`
  embeddings, the strict-inequality instance `n = 4, t = 3` of `\eqref{kerineq}`, and the
  explicit `Q_6 → C_{64}` sample embedding from lines 1278--1285 of `arXiv:2108.08177v1`.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`):
  * Section 1 (`\label{key}`, `\eqref{kerineq}`, lines 103--109, 178--182).
  * Section 4 (Proof of Theorem `\ref{key}` and sample `Q_6 → C_{64}` embedding, lines
    1141--1285).

## Formalization Notes

* Section 1, Theorem `\ref{key}` (lines 103--109 of `arXiv:2108.08177v1`) and Section 2.4,
  Proposition `\ref{graycwl}` (lines 538--541): both state `WL(Q_n, C_{2^n}; \xi_n) =
  3 · 2^{2n-3} - 2^{n-1}` for `n ≥ 1`, whereas at `n = 1` the true wirelength is `1` while the
  formula gives `1/2` over `ℝ` and `2` under truncated natural-number subtraction
  (`not_minWirelength_eq_formula_one`).
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

/-! ### 1. Key Type Inequality `\eqref{kerineq}` -/

/-- Section 4 bound (line 1185): for `3 ≤ n` and `(1/3) · 2^{n-3} ≤ t ≤ 2^{n-2}` (expressed as
`2 ^ n ≤ 24 * t` and `2 * t ≤ 2 ^ (n - 1)`),
`minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) ≤ minHypercubeThetaOfType n (2 ^ (n - 1)) t`.
-/
theorem minHypercubeThetaOfType_ge_n_sub_three_of_twentyFour_mul {n t : ℕ} (hn : 3 ≤ n)
    (ht_lo : 2 ^ n ≤ 24 * t) (ht_hi : 2 * t ≤ 2 ^ (n - 1)) :
    minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) ≤
      minHypercubeThetaOfType n (2 ^ (n - 1)) t := by
  rw [minHypercubeThetaOfType_n_sub_three hn]
  exact minHypercubeThetaOfType_half_ge_three_mul_two_pow hn ht_hi ht_lo

/-- Equation `\eqref{kerineq}`: for `3 ≤ n` and `2 ^ (n - 3) ≤ t` with `2 * t ≤ 2 ^ (n - 1)`,
`minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) ≤ minHypercubeThetaOfType n (2 ^ (n - 1)) t`.
-/
theorem minHypercubeThetaOfType_ge_n_sub_three {n t : ℕ} (hn : 3 ≤ n)
    (ht1 : 2 ^ (n - 3) ≤ t) (ht2 : 2 * t ≤ 2 ^ (n - 1)) :
    minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) ≤
      minHypercubeThetaOfType n (2 ^ (n - 1)) t := by
  have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
    ring
  exact minHypercubeThetaOfType_ge_n_sub_three_of_twentyFour_mul hn (by omega) ht2

/-! ### 2. Lower Bounds and Theorem `\ref{key}` -/

private lemma one_le_dist_of_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (η : GraphEmbedding G H) {u v : V} (hadj : G.Adj u v) :
    1 ≤ H.dist (η.toEquiv u) (η.toEquiv v) := by
  have hne : η.toEquiv u ≠ η.toEquiv v := η.toEquiv.injective.ne hadj.ne
  rw [← η.path_shortest hadj]
  exact Nat.pos_of_ne_zero fun h0 ↦ hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)

private lemma wirelength_grayEmbedding_eq_sum_grayTypeModel {n : ℕ} (hn : 3 ≤ n) :
    wirelength (grayEmbedding n) =
      ∑ i : Fin (4 * 2 ^ (n - 3)),
        minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel (2 ^ (n - 3)) i) := by
  have hn1 : 1 ≤ n := by omega
  let K := 2 ^ (n - 3)
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have h4K : 4 * K = 2 ^ (n - 1) := by
    dsimp [K]
    conv_rhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  rw [wirelength_eq_sum_equivToPartitionPath hn1 (grayEmbedding n)]
  simp_rw [grayEmbedding_toEquiv, ← grayPath_def]
  have hcongr : (∑ j : Fin (2 ^ (n - 1)), hypercubeTheta n (grayPath n hn1 j.castSucc).1) =
      ∑ j : Fin (2 ^ (n - 1)),
        minHypercubeThetaOfType n (2 ^ (n - 1))
          (grayTypeModel K ⟨(j.val + 3 * K) % (4 * K), Nat.mod_lt _ (by positivity)⟩) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hypercubeTheta_grayPath_castSucc hn j, hypercubeType_grayPath_castSucc hn j]
  rw [hcongr]
  let σ : Equiv.Perm (Fin (4 * K)) :=
    { toFun := fun i ↦ ⟨(i.val + 3 * K) % (4 * K), Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + K) % (4 * K), Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by
        ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + 3 * K + K = i.val + 4 * K by ring,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i ↦ by
        ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + K + 3 * K = i.val + 4 * K by ring,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have h1 :
      (∑ j : Fin (2 ^ (n - 1)),
        minHypercubeThetaOfType n (2 ^ (n - 1))
          (grayTypeModel K ⟨(j.val + 3 * K) % (4 * K), Nat.mod_lt _ (by positivity)⟩)) =
      ∑ i : Fin (4 * K), minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel K (σ i)) :=
    Fintype.sum_equiv (finCongr h4K.symm) _ _ fun j ↦ rfl
  rw [h1]
  exact Equiv.Perm.sum_comp σ Finset.univ
    (fun i ↦ minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel K i)) (by simp)

private lemma minHypercubeThetaOfType_weight_cond {n : ℕ} (hn : 3 ≤ n) :
    let w := fun t ↦ minHypercubeThetaOfType n (2 ^ (n - 1)) t
    ∀ m ≤ 2 ^ (n - 3), w 0 + 2 * (∑ t ∈ Finset.Icc 1 m, w t) ≤ (2 * m + 1) * w m := by
  intro w m hm
  have hsub : ∀ t ≤ 2 ^ (n - 3), w t = 2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1) :=
    fun t ht ↦ minHypercubeThetaOfType_small hn ht
  have hw0 : w 0 = 2 ^ (n - 1) := by
    rw [hsub 0 (Nat.zero_le _), minHypercubeTheta_zero, mul_zero, zero_add]
  have hIcc : (∑ t ∈ Finset.Icc 1 m, w t) =
      2 * (∑ t ∈ Finset.Icc 1 m, minHypercubeTheta (n - 2) t) + m * 2 ^ (n - 1) := by
    have hcongr : (∑ t ∈ Finset.Icc 1 m, w t) =
        ∑ t ∈ Finset.Icc 1 m, (2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1)) :=
      Finset.sum_congr rfl fun t ht ↦ hsub t ((Finset.mem_Icc.mp ht).2.trans hm)
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  have hrange : (∑ t ∈ Finset.range (m + 1), minHypercubeTheta (n - 2) t) =
      ∑ t ∈ Finset.Icc 1 m, minHypercubeTheta (n - 2) t := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le m)),
      Nat.Ico_succ_singleton 0, Finset.sum_singleton, minHypercubeTheta_zero, zero_add,
      Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  have hthm13 := two_mul_sum_minHypercubeTheta_le (n := n - 2) (k := m) (by omega)
    (by simpa [show n - 2 - 1 = n - 3 by omega] using hm)
  rw [hw0, hIcc, hsub m hm, ← hrange]
  set S := ∑ t ∈ Finset.range (m + 1), minHypercubeTheta (n - 2) t
  set thetaM := minHypercubeTheta (n - 2) m
  have h1 : 2 ^ (n - 1) + 2 * (2 * S + m * 2 ^ (n - 1)) =
      (2 * m + 1) * 2 ^ (n - 1) + 2 * (2 * S) := by ring
  have h2 : (2 * m + 1) * (2 * thetaM + 2 ^ (n - 1)) =
      (2 * m + 1) * 2 ^ (n - 1) + 2 * ((2 * m + 1) * thetaM) := by ring
  rw [h1, h2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hthm13) _

/-- Any embedding `η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))` (`2 ≤ n`) has
wirelength at least `wirelength (grayEmbedding n)`. -/
theorem wirelength_ge_wirelength_grayEmbedding {n : ℕ} (hn : 2 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :
    wirelength (grayEmbedding n) ≤ wirelength η := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [wirelength_grayEmbedding (by decide : 2 ≤ 2), wirelength_def]
    have hsum : (∑ _e ∈ (hypercubeGraph 2).edgeFinset, 1) ≤
        ∑ e ∈ (hypercubeGraph 2).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (cycleGraph (2 ^ 2)).dist (η.toEquiv u) (η.toEquiv v),
            fun _ _ ↦ SimpleGraph.dist_comm⟩ e := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
      have hadj : (hypercubeGraph 2).Adj u v := ((hypercubeGraph 2).mem_edgeFinset).mp he
      rw [Sym2.lift_mk]
      exact one_le_dist_of_adj η hadj
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_edgeFinset_hypercubeGraph] at hsum
    simpa using hsum
  · have hn1 : 1 ≤ n := by omega
    let K := 2 ^ (n - 3)
    have hK : 1 ≤ K := Nat.one_le_two_pow
    have h4K : 4 * K = 2 ^ (n - 1) := by
      dsimp [K]
      conv_rhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
      ring
    have h2n2 : 2 ^ (n - 2) = 2 * K := by
      dsimp [K]
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    let e : Fin (4 * K) ≃ Fin (2 ^ (n - 1)) := finCongr h4K
    let F := equivToPartitionPath hn1 η.toEquiv
    have hF : IsPartitionPath hn1 F := isPartitionPath_equivToPartitionPath hn1 η.toEquiv
    let w : ℕ → ℕ := fun t ↦ minHypercubeThetaOfType n (2 ^ (n - 1)) t
    let u₀ : Fin (4 * K) → ℕ := fun i ↦ hypercubeType (F (e i).castSucc).1
    let u : Fin (4 * K) → ℕ := fun i ↦ min (u₀ i) K
    have hu₀_cc : IsCircularContinuous u₀ := by
      rw [isCircularContinuous_iff]
      intro i j hij
      have hcc := (isCircularContinuous_iff.mp (isCircularContinuous_typeSeq hn1 hF)) (e i) (e j)
      refine hcc ?_
      change j.val = (i.val + 1) % (4 * K) at hij
      simpa [e, h4K] using hij
    have hu_cc : IsCircularContinuous u := hu₀_cc.min_const K
    have hu_le : ∀ i, u i ≤ K := fun i ↦ min_le_right _ _
    have hu_win : ∀ i : Fin (4 * K),
        ∃ d < 2 * K, u ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ = K := by
      intro i
      obtain ⟨d, hd, hge⟩ := exists_typeSeq_ge_in_window hn3 hF (e i)
      refine ⟨d, by omega, ?_⟩
      have hidx : e ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ =
          ⟨((e i).val + d) % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩ := by
        ext; simp [e, h4K]
      have hge' : K ≤ u₀ ⟨(i.val + d) % (4 * K), Nat.mod_lt _ (by omega)⟩ := by
        dsimp [u₀]; rw [hidx]; exact hge
      exact min_eq_right hge'
    have hmain := sum_circularContinuous_ge_grayTypeModel hK
      (minHypercubeThetaOfType_weight_cond hn3) hu_cc hu_le hu_win
    have hclamp : (∑ i : Fin (4 * K), w (u i)) ≤ ∑ i : Fin (4 * K), w (u₀ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : u₀ i ≤ K
      · simp [u, min_eq_left hi]
      · have hgt : K < u₀ i := Nat.lt_of_not_ge hi
        rw [show u i = K from min_eq_right hgt.le]
        have h2u : 2 * u₀ i ≤ 2 ^ (n - 1) := by
          have := two_mul_hypercubeType_le_card hn1 (F (e i).castSucc).1
          rwa [(F (e i).castSucc).2] at this
        exact minHypercubeThetaOfType_ge_n_sub_three hn3 hgt.le h2u
    have hreindex : (∑ i : Fin (4 * K), w (u₀ i)) =
        ∑ j : Fin (2 ^ (n - 1)), w (hypercubeType (F j.castSucc).1) :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have htheta_sum : (∑ j : Fin (2 ^ (n - 1)), w (hypercubeType (F j.castSucc).1)) ≤
        ∑ j : Fin (2 ^ (n - 1)), hypercubeTheta n (F j.castSucc).1 :=
      Finset.sum_le_sum fun j _ ↦ minHypercubeThetaOfType_le (F j.castSucc).2 rfl
    rw [wirelength_grayEmbedding_eq_sum_grayTypeModel hn3]
    rw [wirelength_eq_sum_equivToPartitionPath hn1 η]
    exact hmain.trans (hclamp.trans (hreindex ▸ htheta_sum))

/-- Theorem `\ref{key}` (`n ≥ 2`): for `2 ≤ n`, the minimum circular wirelength of `Q_n` into
`C_{2^n}` is attained by the reflected Gray code embedding `grayEmbedding n` and equals
`3 * 2 ^ (2 * n - 3) - 2 ^ (n - 1)`. -/
theorem minWirelength_hypercubeGraph_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    minWirelength (hypercubeGraph n) (cycleGraph (2 ^ n)) = wirelength (grayEmbedding n) ∧
      wirelength (grayEmbedding n) = 3 * 2 ^ (2 * n - 3) - 2 ^ (n - 1) := by
  refine ⟨le_antisymm (minWirelength_le_wirelength (grayEmbedding n)) ?_,
    wirelength_grayEmbedding hn⟩
  rw [minWirelength_def]
  exact le_csInf ⟨_, ⟨grayEmbedding n, rfl⟩⟩ fun _ ⟨η, hη⟩ ↦
    hη ▸ wirelength_ge_wirelength_grayEmbedding hn η

/-- Exact `n = 1` circular wirelength: `minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) = 1`,
attained by `grayEmbedding 1`. -/
theorem minWirelength_hypercubeGraph_cycleGraph_one :
    minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) = wirelength (grayEmbedding 1) ∧
      wirelength (grayEmbedding 1) = 1 := by
  refine ⟨le_antisymm (minWirelength_le_wirelength (grayEmbedding 1)) ?_,
    wirelength_grayEmbedding_one⟩
  rw [minWirelength_def]
  refine le_csInf ⟨_, ⟨grayEmbedding 1, rfl⟩⟩ fun _ ⟨η, hη⟩ ↦ ?_
  subst hη
  rw [wirelength_grayEmbedding_one, wirelength_def]
  have hadj : (hypercubeGraph 1).Adj (fun _ ↦ false) (fun _ ↦ true) :=
    ⟨0, by decide, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
  have hmem : s(fun _ : Fin 1 ↦ false, fun _ : Fin 1 ↦ true) ∈ (hypercubeGraph 1).edgeFinset :=
    (hypercubeGraph 1).mem_edgeFinset.mpr hadj
  have hle := Finset.single_le_sum
    (f := fun e ↦ Sym2.lift ⟨fun u v ↦ (cycleGraph (2 ^ 1)).dist (η.toEquiv u) (η.toEquiv v),
      fun _ _ ↦ SimpleGraph.dist_comm⟩ e)
    (fun _ _ ↦ Nat.zero_le _) hmem
  rw [Sym2.lift_mk] at hle
  exact (one_le_dist_of_adj η hadj).trans hle

/-- All-`n ≥ 1` Gray-code lower bound (Theorem `\ref{key}`): every embedding
`η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))` (`1 ≤ n`) has wirelength at least
`wirelength (grayEmbedding n)`. -/
theorem wirelength_ge_wirelength_grayEmbedding_of_pos {n : ℕ} (hn : 1 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :
    wirelength (grayEmbedding n) ≤ wirelength η := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact minWirelength_hypercubeGraph_cycleGraph_one.1.symm.trans_le
      (minWirelength_le_wirelength η)
  · exact wirelength_ge_wirelength_grayEmbedding hn2 η

/-- All-`n ≥ 1` Gray-code optimality part of Theorem `\ref{key}`: for all `1 ≤ n`, the minimum
circular wirelength of `Q_n` into `C_{2^n}` equals `wirelength (grayEmbedding n)`. -/
theorem minWirelength_hypercubeGraph_cycleGraph_eq_gray {n : ℕ} (hn : 1 ≤ n) :
    minWirelength (hypercubeGraph n) (cycleGraph (2 ^ n)) = wirelength (grayEmbedding n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact minWirelength_hypercubeGraph_cycleGraph_one.1
  · exact (minWirelength_hypercubeGraph_cycleGraph hn2).1

/-- Disproof of the literal `n ≥ 1` closed-form formula `3 · 2^{2n-3} - 2^{n-1}` in Theorem
`\ref{key}` and Proposition `\ref{graycwl}` at `n = 1`, both in `ℕ` (where `1 ≠ 2`) and in `ℝ`
(where `1 ≠ 1 / 2`). -/
theorem not_minWirelength_eq_formula_one :
    minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) ≠ 3 * 2 ^ (2 * 1 - 3) - 2 ^ (1 - 1) ∧
      wirelength (grayEmbedding 1) ≠ 3 * 2 ^ (2 * 1 - 3) - 2 ^ (1 - 1) ∧
      (minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) : ℝ) ≠
        3 * (2 : ℝ) ^ (2 * (1 : ℤ) - 3) - (2 : ℝ) ^ ((1 : ℤ) - 1) ∧
      (wirelength (grayEmbedding 1) : ℝ) ≠
        3 * (2 : ℝ) ^ (2 * (1 : ℤ) - 3) - (2 : ℝ) ^ ((1 : ℤ) - 1) := by
  have hmin : minWirelength (hypercubeGraph 1) (cycleGraph (2 ^ 1)) = 1 :=
    minWirelength_hypercubeGraph_cycleGraph_one.1.trans
      minWirelength_hypercubeGraph_cycleGraph_one.2
  have hgray : wirelength (grayEmbedding 1) = 1 := wirelength_grayEmbedding_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmin]; decide
  · rw [hgray]; decide
  · rw [hmin]; norm_num
  · rw [hgray]; norm_num

/-! ### 3. Non-Vacuity Witnesses and Section 4 `Q_6 → C_{64}` Sample Embedding -/

/-- Non-vacuity for all `n : ℕ`: `GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))` is
inhabited by `grayEmbedding n`. -/
theorem nonempty_graphEmbedding_hypercubeGraph_cycleGraph (n : ℕ) :
    Nonempty (GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :=
  ⟨grayEmbedding n⟩

/-- Concrete strict-inequality non-vacuity witness for `\eqref{kerineq}`
(`minHypercubeThetaOfType_ge_n_sub_three`) at `n = 4, t = 3`. -/
theorem nonvacuity_kerineq_four_three :
    3 ≤ 4 ∧ 2 ^ (4 - 3) < 3 ∧ 2 * 3 ≤ 2 ^ (4 - 1) ∧
      (∃ S : Finset (Fin 4 → Bool), S.card = 2 ^ (4 - 1) ∧ hypercubeType S = 3) ∧
      minHypercubeThetaOfType 4 (2 ^ (4 - 1)) (2 ^ (4 - 3)) ≤
        minHypercubeThetaOfType 4 (2 ^ (4 - 1)) 3 :=
  ⟨by decide, by decide, by decide,
    exists_card_eq_and_hypercubeType_eq (by decide) (by decide) (by decide),
    minHypercubeThetaOfType_ge_n_sub_three (by decide) (by decide) (by decide)⟩

private def sampleSixTable : Vector (Fin 64) 64 :=
  #v[ 0,  1,  3,  2,  6,  7,  5,  4, 12, 13, 15, 14, 10, 11,  9,  8,
     24, 25, 27, 26, 30, 31, 29, 28, 20, 21, 23, 22, 18, 19, 17, 16,
     48, 55, 53, 52, 60, 61, 63, 62, 58, 50, 54, 40, 41, 43, 56, 59,
     34, 42, 39, 46, 36, 37, 57, 49, 51, 38, 47, 45, 44, 35, 33, 32]

private def sampleSixInvTable : Vector (Fin 64) 64 :=
  #v[ 0,  1,  3,  2,  7,  6,  4,  5, 15, 14, 12, 13,  8,  9, 11, 10,
     31, 30, 28, 29, 24, 25, 27, 26, 16, 17, 19, 18, 23, 22, 20, 21,
     63, 62, 48, 61, 52, 53, 57, 50, 43, 44, 49, 45, 60, 59, 51, 58,
     32, 55, 41, 56, 35, 34, 42, 33, 46, 54, 40, 47, 36, 37, 39, 38]

private lemma sampleSix_left_inv :
    ∀ k : Fin 64, sampleSixInvTable[sampleSixTable[k.val]] = k := by
  decide

private lemma sampleSix_right_inv :
    ∀ k : Fin 64, sampleSixTable[sampleSixInvTable[k.val]] = k := by
  decide

private def msbSix (x : Fin 6 → Bool) : ℕ :=
  (if x 0 then 32 else 0) + (if x 1 then 16 else 0) + (if x 2 then 8 else 0) +
  (if x 3 then 4 else 0) + (if x 4 then 2 else 0) + (if x 5 then 1 else 0)

private lemma msbSix_lt (x : Fin 6 → Bool) : msbSix x < 64 := by
  dsimp [msbSix]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> decide

private lemma msbSix_testBit :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6),
      Nat.testBit ((if b0 then 32 else 0) + (if b1 then 16 else 0) + (if b2 then 8 else 0) +
        (if b3 then 4 else 0) + (if b4 then 2 else 0) + (if b5 then 1 else 0)) (5 - i.val) =
      ![b0, b1, b2, b3, b4, b5] i := by
  decide

private lemma testBit_msbSix :
    ∀ k : Fin 64,
      (if Nat.testBit k.val 5 then 32 else 0) + (if Nat.testBit k.val 4 then 16 else 0) +
      (if Nat.testBit k.val 3 then 8 else 0) + (if Nat.testBit k.val 2 then 4 else 0) +
      (if Nat.testBit k.val 1 then 2 else 0) + (if Nat.testBit k.val 0 then 1 else 0) =
      k.val := by
  decide

private def lexSixEquiv : (Fin 6 → Bool) ≃ Fin 64 where
  toFun x := ⟨msbSix x, msbSix_lt x⟩
  invFun k i := Nat.testBit k.val (5 - i.val)
  left_inv x := by
    ext i
    have h := msbSix_testBit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i
    have hi : ![x 0, x 1, x 2, x 3, x 4, x 5] i = x i := by fin_cases i <;> rfl
    exact h.trans hi
  right_inv k := Fin.ext (testBit_msbSix k)

private def sampleEquivSix : (Fin 6 → Bool) ≃ Fin 64 :=
  lexSixEquiv.trans
    { toFun := fun k ↦ sampleSixTable[k.val]
      invFun := fun k ↦ sampleSixInvTable[k.val]
      left_inv := sampleSix_left_inv
      right_inv := sampleSix_right_inv }

/-- The explicit sample embedding `η : Q_6 → C_{64}` from lines 1278--1285 of `arXiv:2108.08177v1`
(`cwl-2021.tex`), distinct from `grayEmbedding 6` and obeying `wirelength (grayEmbedding 6) ≤
wirelength sampleEmbeddingSix`. -/
noncomputable def sampleEmbeddingSix :
    GraphEmbedding (hypercubeGraph 6) (cycleGraph (2 ^ 6)) :=
  GraphEmbedding.ofEquiv
    (by rw [show (2 ^ 6 : ℕ) = 63 + 1 by decide]; exact connected_cycleGraph_add_one)
    sampleEquivSix

private lemma grayEquiv_const_false :
    ∀ m : ℕ, (grayEquiv m (fun _ : Fin m ↦ false)).val = 0
  | 0 => by rw [grayEquiv_zero]; rfl
  | m + 1 => by
    have hcons : (fun _ : Fin (m + 1) ↦ false) =
        Fin.cons false (fun _ : Fin m ↦ false) := by
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩ <;> rfl
    rw [hcons, grayEquiv_cons_false, grayEquiv_const_false m]

theorem sampleEmbeddingSix_spec :
    sampleEmbeddingSix.toEquiv ≠ grayEquiv 6 ∧
      wirelength (grayEmbedding 6) ≤ wirelength sampleEmbeddingSix ∧
      wirelength (grayEmbedding 6) = 1504 := by
  refine ⟨?_, wirelength_ge_wirelength_grayEmbedding (by decide : 2 ≤ 6) sampleEmbeddingSix,
    by rw [wirelength_grayEmbedding (by decide : 2 ≤ 6)]; decide⟩
  intro h
  let x₀ : Fin 6 → Bool := Fin.cons true (fun _ : Fin 5 ↦ false)
  have hval := congrArg (fun e : (Fin 6 → Bool) ≃ Fin 64 ↦ (e x₀).val) h
  have hL : (sampleEmbeddingSix.toEquiv x₀).val = 48 := by
    simp only [sampleEmbeddingSix, GraphEmbedding.ofEquiv_toEquiv, sampleEquivSix,
      Equiv.trans_apply, Equiv.coe_fn_mk, lexSixEquiv, msbSix, x₀]
    decide
  have hR : (grayEquiv 6 x₀).val = 63 := by
    dsimp [x₀]
    rw [grayEquiv_cons_true, grayEquiv_const_false 5]
    norm_num
  omega

end Papers.arxiv_2108_08177
