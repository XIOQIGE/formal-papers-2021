module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobey Mathis and Kiko Kawamura,
   "Revolving sequences and Terdragon", arXiv:2106.10549 (v1),
   https://arxiv.org/abs/2106.10549. Original paper copyright (c) 2021 Tobey Mathis and
   Kiko Kawamura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2106_10549.TerdragonSetEquation

/-!
# Terdragon Attractor Identification, Cyclic Decomposition, and Specializations

This module completes the formalization of Section 3 of Tobey Mathis and Kiko Kawamura,
*Revolving sequences and Terdragon* (`arXiv:2106.10549v1`,
`6-19-Revolving_Terdragon.tex`, lines 356–580) under standard Lean
axioms:

1. **Unconditional Corollary 3.4** (`closure_terdragonNormalizedSet_eq_attractor`,
   `closure_terdragonNormalizedZeroSet_eq_attractor`): for all $\alpha \neq 0$, $|\alpha| < 1$,
   $|\beta| < 1$, and $0 < |\theta| = 2\pi q / p \le \pi$, the closures of both
   $T_{1,\alpha,\beta,\theta}$ and its zero-inclusive counterpart $T_{1,\alpha,\beta,\theta}^{(0)}$
   coincide with the self-similar attractor of the three-branch IFS `terdragonIFS α β θ`.
2. **Cyclic Rotation Decomposition** (`terdragonFullSet_eq_insert_zero_iUnion_rotUnit_pow`,
   `terdragonFullSet_eq_iUnion_rotUnit_pow`): decomposition of $T_{\alpha,\beta,\theta}$ into
   rotated copies of $T_{1,\alpha,\beta,\theta}$.
3. **Classical Terdragon Specializations** (`terdragonAlpha`, `terdragonBeta`, `terdragonAngle`,
   `setHutchinsonOp_terdragonNormalizedZeroSet_terdragon`,
   `closure_terdragonNormalizedSet_terdragon_eq_attractor`, `terdragonPiDivThreeAngle`,
   `closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor`): verification of the
   exact self-similarity equation for $T_{1,\alpha,\beta,\theta}^{(0)}$ at the Terdragon parameters
   $\alpha = \frac{1}{2} - \frac{\sqrt{3}i}{6}$, $\beta = \overline{\alpha}$, $\theta =
   \frac{2\pi}{3}$, and attractor identification for both panels of Figure 4 ($\theta =
   \frac{2\pi}{3}$ and $\theta = \frac{\pi}{3}$).

## Main declarations

* `closure_terdragonNormalizedSet_eq_attractor`,
  `closure_terdragonNormalizedZeroSet_eq_attractor`: Corollary 3.4.
* `terdragon_q_zero_closure_counterexample`,
  `not_closure_terdragonNormalizedSet_eq_attractor_of_q_zero_allowed`,
  `not_closure_terdragonNormalizedZeroSet_eq_attractor_of_q_zero_allowed`: boundary counterexample
  and negated-universal disproofs of Corollary 3.4 at $q = 0$ ($\theta = 0$).
* `terdragonFullSet_eq_insert_zero_iUnion_rotUnit_pow`,
  `terdragonFullSet_eq_iUnion_rotUnit_pow`: cyclic rotation decomposition of
  $T_{\alpha,\beta,\theta}$.
* `terdragonAlpha`, `terdragonBeta`, `terdragonAngle`,
  `setHutchinsonOp_terdragonNormalizedZeroSet_terdragon`,
  `closure_terdragonNormalizedSet_terdragon_eq_attractor`, `terdragonPiDivThreeAngle`,
  `closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor`: Terdragon specializations.

## Source correspondence

* `6-19-Revolving_Terdragon.tex`, Section 3:
  * Equations `\eqref{eq:IFS3}` and Figure 4 (lines 359–367, 425–435): `terdragonAlpha`,
    `terdragonBeta`, `terdragonAngle`, `terdragonPiDivThreeAngle`,
    `setHutchinsonOp_terdragonNormalizedZeroSet_terdragon`,
    `closure_terdragonNormalizedSet_terdragon_eq_attractor`,
    `closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor`.
  * Corollary 3.4 (lines 574–576): `closure_terdragonNormalizedSet_eq_attractor`,
    `closure_terdragonNormalizedZeroSet_eq_attractor`, `terdragon_q_zero_closure_counterexample`,
    `not_closure_terdragonNormalizedSet_eq_attractor_of_q_zero_allowed`,
    `not_closure_terdragonNormalizedZeroSet_eq_attractor_of_q_zero_allowed`.

## Formalization Notes

* Corollary 3.4 (lines 574–576): although Section 1 (line 134) permits $q \in \mathbb{N}_0$ in
  $|\theta| = 2\pi q / p \le \pi$, at $q = 0$ ($\theta = 0$) we have $e^{i\theta} = 1$, collapsing
  the transitions of $W^3_0$ to $\{0, 1\}$ with at most one $(1, 0)$ transition; consequently, at
  $(\alpha, \beta, \theta) = (1/3, -1/4, 0)$ ($p = 1, q = 0$), every point in
  $\overline{T_{1,\alpha,\beta,0}}$ and $\overline{T^{(0)}_{1,\alpha,\beta,0}}$ has real part
  $\le 1/3$, whereas $1/2 = \mathrm{Fix}(\Psi_2)$ belongs to the IFS attractor
  (`terdragon_q_zero_closure_counterexample`,
  `not_closure_terdragonNormalizedSet_eq_attractor_of_q_zero_allowed`,
  `not_closure_terdragonNormalizedZeroSet_eq_attractor_of_q_zero_allowed`).
* See also `Papers/arxiv_2106_10549/TerdragonSetEquation.lean` and
  `README.md#formalization-notes` for the boundary analysis and refutation of literal
  Theorem 3.3.
-/

@[expose] public section

namespace Papers.arxiv_2106_10549

open Dynamics

/-! ### Corollary 3.4: Closure Equals the Self-Similar Attractor -/

/-- **Unconditional Corollary 3.4**: for all $\alpha \neq 0$, $|\alpha| < 1$, $|\beta| < 1$, and
$0 < |\theta| = 2\pi q / p \le \pi$, the closure of $T_{1,\alpha,\beta,\theta}$ coincides with the
self-similar attractor of the three-branch IFS `terdragonIFS α β θ`. -/
theorem closure_terdragonNormalizedSet_eq_attractor {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi) :
    closure (terdragonNormalizedSet α β θ) =
      ((terdragonIFS_isHyperbolicIFS hα β θ).attractor : Set ℂ) := by
  let hw := terdragonIFS_isHyperbolicIFS hα β θ
  let T := terdragonNormalizedSet α β θ
  let A := (hw.attractor : Set ℂ)
  have hT_ne : T.Nonempty := by
    refine ⟨terdragonSeries α β (fun _ ↦ 1), ⟨fun _ ↦ 1, ?_, ?_, rfl⟩⟩
    · exact ⟨fun _ ↦ one_mem_revolvingAlphabet θ, fun _ _ _ ↦ Or.inl rfl⟩
    · exact ⟨⟨0, one_ne_zero⟩, fun _ _ _ ↦ rfl⟩
  apply Set.Subset.antisymm
  · refine closure_minimal (fun z hz ↦ ?_) hw.attractor.isCompact.isClosed
    have h0_mem_A : (0 : ℂ) ∈ A := by
      have hfix : Function.IsFixedPt (ifsWordComp (terdragonIFS α β θ) [0]) 0 := by
        simp [Function.IsFixedPt, ifsWordComp_def]
      rw [eq_ifsWordFixedPoint_of_isFixedPt hw (by simp : ([0] : List (Fin 3)) ≠ []) hfix]
      exact ifsWordFixedPoint_mem_attractor hw _
    have hα_mem_A : α ∈ A := by
      have hstep :
          terdragonIFS α β θ 1 0 ∈ ⋃ i : Fin 3, terdragonIFS α β θ i '' (hw.attractor : Set ℂ) :=
        Set.mem_iUnion.mpr ⟨1, Set.mem_image_of_mem _ h0_mem_A⟩
      rw [iUnion_image_attractor hw] at hstep
      simpa [A] using hstep
    let r : ℝ := max ‖α‖ ‖β‖
    have hr_nonneg : 0 ≤ r := le_max_of_le_left (norm_nonneg α)
    have hr_lt_one : r < 1 := max_lt hα hβ
    have hgeom : Summable fun n : ℕ ↦ r ^ (n + 1) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one).comp_injective (add_left_injective 1)
    let C : ℝ := ∑' n : ℕ, r ^ (n + 1)
    have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ pow_nonneg hr_nonneg _
    have hunif : ∀ w ∈ T, Metric.infDist w A ≤ C := by
      rintro w ⟨δ, hδ_trc, _, rfl⟩
      have hsum := summable_norm_terdragonSeries hα hβ (norm_le_one_of_satisfiesTRC hδ_trc)
      calc Metric.infDist (terdragonSeries α β δ) A
          ≤ dist (terdragonSeries α β δ) 0 := Metric.infDist_le_dist_of_mem h0_mem_A
        _ = ‖terdragonSeries α β δ‖ := dist_zero_right _
        _ ≤ ∑' n : ℕ,
              ‖δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n‖ :=
            norm_tsum_le_tsum_norm hsum
        _ ≤ C := hsum.tsum_le_tsum
            (norm_terdragonTerm_le (norm_le_one_of_satisfiesTRC hδ_trc)) hgeom
    have hind : ∀ k : ℕ, ∀ w ∈ T, Metric.infDist w A ≤ ‖α‖ ^ k * C := by
      intro k
      induction k with
      | zero =>
        intro w hwT
        simpa using hunif w hwT
      | succ k ih =>
        intro w hwT
        rcases terdragonNormalizedSet_subset_insert_setHutchinsonOp hα0 hα hβ hwT with
          hw_eq | hstep
        · rw [hw_eq, Metric.infDist_zero_of_mem hα_mem_A]
          exact mul_nonneg (pow_nonneg (norm_nonneg α) _) hC_nonneg
        · rcases mem_setHutchinsonOp_iff.mp hstep with ⟨i, y, hyT, rfl⟩
          have hsub : terdragonIFS α β θ i '' A ⊆ A := image_attractor_subset hw i
          have hlip : LipschitzWith (Real.toNNReal ‖α‖) (terdragonIFS α β θ i) :=
            (terdragonIFS_isHyperbolicIFSWith hα β θ).lipschitzWith i
          have hle1 : Metric.infDist (terdragonIFS α β θ i y) A ≤
              Metric.infDist (terdragonIFS α β θ i y) (terdragonIFS α β θ i '' A) :=
            Metric.infDist_le_infDist_of_subset hsub (hw.attractor.nonempty.image _)
          have hle2 : Metric.infDist (terdragonIFS α β θ i y) (terdragonIFS α β θ i '' A) ≤
              ‖α‖ * Metric.infDist y A := by
            by_cases hα_zero : ‖α‖ = 0
            · obtain ⟨a₀, ha₀⟩ := hw.attractor.nonempty
              have hdist0 :
                  dist (terdragonIFS α β θ i y) (terdragonIFS α β θ i a₀) = 0 := by
                have := hlip.dist_le_mul y a₀
                rw [Real.coe_toNNReal ‖α‖ (norm_nonneg α), hα_zero, zero_mul] at this
                exact le_antisymm this dist_nonneg
              have hle0 := Metric.infDist_le_dist_of_mem (x := terdragonIFS α β θ i y)
                (Set.mem_image_of_mem (terdragonIFS α β θ i) ha₀)
              rw [hdist0] at hle0
              rw [hα_zero, zero_mul]
              exact hle0
            · have hα_pos : 0 < ‖α‖ := lt_of_le_of_ne (norm_nonneg α) (Ne.symm hα_zero)
              rw [← div_le_iff₀' hα_pos]
              refine (Metric.le_infDist hw.attractor.nonempty).mpr fun a haA ↦ ?_
              rw [div_le_iff₀' hα_pos]
              calc Metric.infDist (terdragonIFS α β θ i y) (terdragonIFS α β θ i '' A)
                  ≤ dist (terdragonIFS α β θ i y) (terdragonIFS α β θ i a) :=
                    Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ haA)
                _ ≤ ‖α‖ * dist y a := by
                    simpa [Real.coe_toNNReal ‖α‖ (norm_nonneg α)] using hlip.dist_le_mul y a
          calc Metric.infDist (terdragonIFS α β θ i y) A
              ≤ ‖α‖ * Metric.infDist y A := hle1.trans hle2
            _ ≤ ‖α‖ * (‖α‖ ^ k * C) :=
                mul_le_mul_of_nonneg_left (ih y hyT) (norm_nonneg α)
            _ = ‖α‖ ^ (k + 1) * C := by rw [pow_succ']; ring
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖α‖ ^ k * C) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα).mul_const C
    have hinf0 : Metric.infDist z A = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ hind k z hz)
        Metric.infDist_nonneg
    exact (hw.attractor.isCompact.isClosed.mem_iff_infDist_zero hw.attractor.nonempty).mpr hinf0
  · refine attractor_subset_of_mapsTo hw isClosed_closure hT_ne.closure fun i ↦ ?_
    have hmaps : Set.MapsTo (terdragonIFS α β θ i) T T := fun z hz ↦
      setHutchinsonOp_terdragonIFS_subset hα0 hα hβ hp hq hθ hθ_le
        (image_subset_setHutchinsonOp (terdragonIFS α β θ) T i (Set.mem_image_of_mem _ hz))
    exact hmaps.closure ((terdragonIFS_isHyperbolicIFS hα β θ).continuous i)

/-- **Corollary 3.4 for the zero-inclusive normalized set**: the closure of
$T_{1,\alpha,\beta,\theta}^{(0)}$ also equals the self-similar attractor of `terdragonIFS α β θ`.
-/
theorem closure_terdragonNormalizedZeroSet_eq_attractor {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi) :
    closure (terdragonNormalizedZeroSet α β θ) =
      ((terdragonIFS_isHyperbolicIFS hα β θ).attractor : Set ℂ) := by
  let hw := terdragonIFS_isHyperbolicIFS hα β θ
  have h0_mem_A : (0 : ℂ) ∈ (hw.attractor : Set ℂ) := by
    have hfix : Function.IsFixedPt (ifsWordComp (terdragonIFS α β θ) [0]) 0 := by
      simp [Function.IsFixedPt, ifsWordComp_def]
    rw [eq_ifsWordFixedPoint_of_isFixedPt hw (by simp : ([0] : List (Fin 3)) ≠ []) hfix]
    exact ifsWordFixedPoint_mem_attractor hw _
  have hcl_ins :
      closure (insert (0 : ℂ) (terdragonNormalizedSet α β θ)) =
        insert 0 (closure (terdragonNormalizedSet α β θ)) := by
    apply Set.Subset.antisymm
    · rw [← Set.singleton_union]
      exact closure_minimal (Set.union_subset_union_right _ subset_closure)
        (isClosed_singleton.union isClosed_closure)
    · exact Set.insert_subset (subset_closure (Set.mem_insert 0 _))
        (closure_mono (Set.subset_insert 0 _))
  rw [terdragonNormalizedZeroSet_eq_insert_zero, hcl_ins,
    closure_terdragonNormalizedSet_eq_attractor hα0 hα hβ hp hq hθ hθ_le,
    Set.insert_eq_of_mem h0_mem_A]

private lemma re_terdragonSeries_q_zero_le {δ : ℕ → ℂ} (hδ : SatisfiesTRC 0 δ) :
    (terdragonSeries (1 / 3) (-1 / 4) δ).re ≤ 1 / 3 := by
  classical
  have hδ01 : ∀ n, δ n = 0 ∨ δ n = 1 := by
    intro n
    rcases mem_revolvingAlphabet_iff.mp (hδ.1 n) with h0 | ⟨k, hk⟩
    · exact Or.inl h0
    · right
      rw [rotUnit_zero, one_zpow] at hk
      exact hk.symm
  let g : ℕ → ℝ := fun n ↦
    (δ n * (1 / 3 : ℂ) ^ (n + 1) * ((-1 / 4 : ℂ) / (1 / 3 : ℂ)) ^ binaryStaticSeq δ n).re
  have hsum_c : Summable fun n : ℕ ↦
      δ n * (1 / 3 : ℂ) ^ (n + 1) * ((-1 / 4 : ℂ) / (1 / 3 : ℂ)) ^ binaryStaticSeq δ n :=
    summable_terdragonSeries (by norm_num) (by norm_num) (norm_le_one_of_satisfiesTRC hδ)
  have hre : (terdragonSeries (1 / 3) (-1 / 4) δ).re = ∑' n : ℕ, g n := by
    rw [terdragonSeries_def]
    exact Complex.reCLM.map_tsum hsum_c
  have hsum_g : Summable g := Complex.reCLM.summable hsum_c
  have hnot_lt : ∀ {n₁ n₂ : ℕ}, n₁ < n₂ →
      δ n₁ = 1 → binaryStaticSeq δ n₁ = 0 → δ n₂ = 1 → False := by
    intro n₁ n₂ hlt h1 hb1 h2
    have hex : ∃ j > n₁, δ j ≠ 0 := ⟨n₂, hlt, by simp [h2]⟩
    have hfind_ne : δ (Nat.find hex) ≠ 0 := (Nat.find_spec hex).2
    have hfind1 : δ (Nat.find hex) = 1 := (hδ01 (Nat.find hex)).resolve_left hfind_ne
    have hb_eq : binaryStaticSeq δ n₁ = 1 := by
      rw [binaryStaticSeq_def, dite_eq_left hex, ite_eq_left (h1.trans hfind1.symm)]
    omega
  have hg_one : ∀ n : ℕ, δ n = 1 → binaryStaticSeq δ n = 1 → g n ≤ 0 := by
    intro n hn1 hb1
    have h13 : (1 / 3 : ℂ) ≠ 0 := by norm_num
    have hcalc : (1 : ℂ) * (1 / 3 : ℂ) ^ (n + 1) * ((-1 / 4 : ℂ) / (1 / 3 : ℂ)) ^ 1 =
        ((-(1 / 4 : ℝ) * (1 / 3 : ℝ) ^ n : ℝ) : ℂ) := by
      rw [pow_one, one_mul, pow_succ', mul_comm (1 / 3 : ℂ), mul_assoc,
        mul_div_cancel₀ _ h13, mul_comm]
      push_cast
      ring
    have hterm : g n = -(1 / 4 : ℝ) * (1 / 3 : ℝ) ^ n := by
      simp only [g, hn1, hb1, hcalc, Complex.ofReal_re]
    rw [hterm]
    have hpow_nonneg : 0 ≤ (1 / 3 : ℝ) ^ n := pow_nonneg (by norm_num) n
    linarith
  rw [hre]
  by_cases hex0 : ∃ n₀ : ℕ, δ n₀ = 1 ∧ binaryStaticSeq δ n₀ = 0
  · obtain ⟨n₀, hn₀_1, hn₀_b⟩ := hex0
    have hle : ∀ n : ℕ, g n ≤ if n = n₀ then (1 / 3 : ℝ) else 0 := by
      intro n
      by_cases hnn₀ : n = n₀
      · subst hnn₀
        simp only [g, hn₀_1, hn₀_b, one_mul, pow_zero, mul_one, ↓reduceIte]
        have hpow_c : ((1 / 3 : ℂ) ^ (n + 1)) = (((1 / 3 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hpow_c, Complex.ofReal_re]
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      · simp only [hnn₀, ↓reduceIte]
        rcases hδ01 n with hn0 | hn1
        · simp [g, hn0]
        · have hb_ne0 : binaryStaticSeq δ n ≠ 0 := by
            intro hb0
            rcases lt_trichotomy n n₀ with hlt | rfl | hgt
            · exact hnot_lt hlt hn1 hb0 hn₀_1
            · exact hnn₀ rfl
            · exact hnot_lt hgt hn₀_1 hn₀_b hn1
          exact hg_one n hn1 ((binaryStaticSeq_eq_zero_or_one δ n).resolve_left hb_ne0)
    have hsum_ite : Summable fun n : ℕ ↦ if n = n₀ then (1 / 3 : ℝ) else 0 :=
      summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ ite_eq_right (Finset.notMem_singleton.mp hn)
    calc ∑' n : ℕ, g n
        ≤ ∑' n : ℕ, (if n = n₀ then (1 / 3 : ℝ) else 0) :=
          hsum_g.tsum_le_tsum hle hsum_ite
      _ = 1 / 3 := tsum_ite_eq n₀ (fun _ : ℕ ↦ (1 / 3 : ℝ))
  · push Not at hex0
    have hnonpos : ∀ n : ℕ, g n ≤ 0 := by
      intro n
      rcases hδ01 n with hn0 | hn1
      · simp [g, hn0]
      · exact hg_one n hn1 ((binaryStaticSeq_eq_zero_or_one δ n).resolve_left (hex0 n hn1))
    calc ∑' n : ℕ, g n
        ≤ 0 := tsum_nonpos hnonpos
      _ ≤ 1 / 3 := by norm_num

/-- **Counterexample to Corollary 3.4 at $q = 0$ ($\theta = 0$)**: although
`6-19-Revolving_Terdragon.tex:134` allows $q \in \mathbb{N}_0$, at
$(\alpha, \beta, \theta) = (1/3, -1/4, 0)$ ($p = 1, q = 0$) we have $e^{i\theta} = 1$, collapsing
the nonzero transitions of $W^3_0$, so every point in $\overline{T_{1,\alpha,\beta,0}}$ and
$\overline{T^{(0)}_{1,\alpha,\beta,0}}$ has real part $\le 1/3$, whereas $1/2 =
\mathrm{Fix}(\Psi_2)$
belongs to the IFS attractor. -/
theorem terdragon_q_zero_closure_counterexample :
    let α : ℂ := 1 / 3
    let β : ℂ := -1 / 4
    let θ : ℝ := 0
    α ≠ 0 ∧ β ≠ 0 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
      |θ| = 2 * Real.pi * (0 : ℕ) / (1 : ℕ) ∧ |θ| ≤ Real.pi ∧
      closure (terdragonNormalizedSet α β θ) ≠
        ((terdragonIFS_isHyperbolicIFS (by norm_num : ‖α‖ < 1) β θ).attractor : Set ℂ) ∧
      closure (terdragonNormalizedZeroSet α β θ) ≠
        ((terdragonIFS_isHyperbolicIFS (by norm_num : ‖α‖ < 1) β θ).attractor : Set ℂ) := by
  dsimp only
  let α : ℂ := 1 / 3
  let β : ℂ := -1 / 4
  let θ : ℝ := 0
  have hα : ‖α‖ < 1 := by norm_num [α]
  let hw := terdragonIFS_isHyperbolicIFS hα β θ
  have hhalf_mem : (1 / 2 : ℂ) ∈ (hw.attractor : Set ℂ) := by
    have hfix : Function.IsFixedPt (ifsWordComp (terdragonIFS α β θ) [1]) (1 / 2 : ℂ) := by
      change ((1 / 3 : ℂ) * rotUnit 0) * (1 / 2 : ℂ) + (1 / 3 : ℂ) = 1 / 2
      rw [rotUnit_zero]
      norm_num
    rw [eq_ifsWordFixedPoint_of_isFixedPt hw (by simp : ([1] : List (Fin 3)) ≠ []) hfix]
    exact ifsWordFixedPoint_mem_attractor hw _
  have hcl1 : closure (terdragonNormalizedSet α β θ) ⊆ {z : ℂ | z.re ≤ 1 / 3} := by
    refine closure_minimal ?_ (isClosed_Iic.preimage Complex.continuous_re)
    rintro z ⟨δ, hδ, _, rfl⟩
    exact re_terdragonSeries_q_zero_le hδ
  have hcl2 : closure (terdragonNormalizedZeroSet α β θ) ⊆ {z : ℂ | z.re ≤ 1 / 3} := by
    refine closure_minimal ?_ (isClosed_Iic.preimage Complex.continuous_re)
    rintro z ⟨δ, hδ, _, rfl⟩
    exact re_terdragonSeries_q_zero_le hδ
  refine ⟨by norm_num [α], by norm_num [β], hα, by norm_num [β],
    by simp, by simp [Real.pi_nonneg], ?_, ?_⟩
  · intro heq
    have hmem : (1 / 2 : ℂ) ∈ closure (terdragonNormalizedSet α β θ) := heq.symm ▸ hhalf_mem
    have hle := hcl1 hmem
    norm_num at hle
  · intro heq
    have hmem : (1 / 2 : ℂ) ∈ closure (terdragonNormalizedZeroSet α β θ) := heq.symm ▸ hhalf_mem
    have hle := hcl2 hmem
    norm_num at hle

/-- Literal Corollary 3.4 fails when $q = 0$ ($\theta = 0$) is permitted: `0 < q` is necessary. -/
theorem not_closure_terdragonNormalizedSet_eq_attractor_of_q_zero_allowed :
    ¬ (∀ (α β : ℂ) (θ : ℝ) (p q : ℕ),
        α ≠ 0 → ‖α‖ < 1 → ‖β‖ < 1 → 0 < p →
        |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) → |θ| ≤ Real.pi →
        ∀ hα : ‖α‖ < 1,
          closure (terdragonNormalizedSet α β θ) =
            ((terdragonIFS_isHyperbolicIFS hα β θ).attractor : Set ℂ)) := by
  intro h
  obtain ⟨hα0, _, hα, hβ, hθ, hθ_le, hne1, _⟩ := terdragon_q_zero_closure_counterexample
  exact hne1 (h (1 / 3) (-1 / 4) 0 1 0 hα0 hα hβ Nat.one_pos hθ hθ_le hα)

/-- Literal Corollary 3.4 for $T^{(0)}_{1,\alpha,\beta,\theta}$ also fails when $q = 0$
($\theta = 0$) is permitted. -/
theorem not_closure_terdragonNormalizedZeroSet_eq_attractor_of_q_zero_allowed :
    ¬ (∀ (α β : ℂ) (θ : ℝ) (p q : ℕ),
        α ≠ 0 → ‖α‖ < 1 → ‖β‖ < 1 → 0 < p →
        |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) → |θ| ≤ Real.pi →
        ∀ hα : ‖α‖ < 1,
          closure (terdragonNormalizedZeroSet α β θ) =
            ((terdragonIFS_isHyperbolicIFS hα β θ).attractor : Set ℂ)) := by
  intro h
  obtain ⟨hα0, _, hα, hβ, hθ, hθ_le, _, hne2⟩ := terdragon_q_zero_closure_counterexample
  exact hne2 (h (1 / 3) (-1 / 4) 0 1 0 hα0 hα hβ Nat.one_pos hθ hθ_le hα)

/-! ### Cyclic Rotation Decomposition and Terdragon Specialization -/

/-- Unconditional cyclic rotation decomposition of $T_{\alpha,\beta,\theta}$:
$T_{\alpha,\beta,\theta} = \{0\} \cup \bigcup_{l=0}^{p-1} e^{l i \theta} T_{1,\alpha,\beta,\theta}$.
-/
theorem terdragonFullSet_eq_insert_zero_iUnion_rotUnit_pow {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hp : 0 < p) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    terdragonFullSet α β θ =
      insert 0 (⋃ l ∈ Finset.range p,
        (fun z ↦ rotUnit θ ^ l * z) '' terdragonNormalizedSet α β θ) := by
  ext z
  simp only [mem_terdragonFullSet_iff, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_range,
    Set.mem_image, mem_terdragonNormalizedSet_iff]
  constructor
  · rintro ⟨δ, hδ_trc, rfl⟩
    by_cases hex : ∃ n : ℕ, δ n ≠ 0
    · right
      let n₀ : ℕ := Nat.find hex
      have hn₀_ne : δ n₀ ≠ 0 := Nat.find_spec hex
      have hn₀_min : ∀ k < n₀, δ k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
      have hmem : δ n₀ ∈ revolvingAlphabet θ := hδ_trc.1 n₀
      rw [revolvingAlphabet_eq_insert_image_Iio hp hθ] at hmem
      rcases hmem with h0 | ⟨l, hl_lt, hl_eq⟩
      · exact absurd h0 hn₀_ne
      · dsimp only at hl_eq
        rw [← rotUnit_pow] at hl_eq
        let δ' : ℕ → ℂ := fun n ↦ rotUnit θ ^ (-(l : ℤ)) * δ n
        have hne_inv : rotUnit θ ^ (-(l : ℤ)) ≠ 0 := zpow_ne_zero _ (rotUnit_ne_zero θ)
        refine ⟨l, hl_lt, terdragonSeries α β δ', ⟨δ',
          satisfiesTRC_rotUnit_zpow_mul (-(l : ℤ)) hδ_trc, ?_, rfl⟩, ?_⟩
        · refine ⟨⟨n₀, mul_ne_zero hne_inv hn₀_ne⟩, fun m hkm hm_ne ↦ ?_⟩
          have hm_δ : δ m ≠ 0 := right_ne_zero_of_mul hm_ne
          have hle : n₀ ≤ m := Nat.find_min' hex hm_δ
          rcases hle.eq_or_lt with rfl | hlt
          · dsimp only [δ']
            rw [← hl_eq, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ), neg_add_cancel,
              zpow_zero]
          · exact absurd ((mul_eq_zero.mp (hkm n₀ hlt)).resolve_left hne_inv) hn₀_ne
        · have hscale : terdragonSeries α β δ = rotUnit θ ^ l * terdragonSeries α β δ' := by
            rw [terdragonSeries_const_mul hne_inv]
            simp only [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ),
              add_neg_cancel, zpow_zero, one_mul]
          exact hscale.symm
    · left
      have hδ0 : δ = 0 := by
        ext n
        exact not_not.mp fun hn ↦ hex ⟨n, hn⟩
      simp [hδ0]
  · rintro (rfl | ⟨l, _, _, ⟨δ', hδ'_trc, _, rfl⟩, rfl⟩)
    · exact ⟨0, satisfiesTRC_zero θ, terdragonSeries_zero α β⟩
    · refine ⟨fun n ↦ rotUnit θ ^ l * δ' n, satisfiesTRC_rotUnit_pow_mul l hδ'_trc, ?_⟩
      exact terdragonSeries_const_mul (pow_ne_zero l (rotUnit_ne_zero θ)) α β δ'

/-- When $(0 : \mathbb{C}) \in T_{1,\alpha,\beta,\theta}$, $T_{\alpha,\beta,\theta}$ is the exact
$p$-fold cyclic union $\bigcup_{l=0}^{p-1} e^{l i \theta} T_{1,\alpha,\beta,\theta}$. -/
theorem terdragonFullSet_eq_iUnion_rotUnit_pow {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hp : 0 < p) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hzero : (0 : ℂ) ∈ terdragonNormalizedSet α β θ) :
    terdragonFullSet α β θ =
      ⋃ l ∈ Finset.range p, (fun z ↦ rotUnit θ ^ l * z) '' terdragonNormalizedSet α β θ := by
  rw [terdragonFullSet_eq_insert_zero_iUnion_rotUnit_pow hp hθ, Set.insert_eq_of_mem]
  exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hp,
    ⟨0, hzero, by simp⟩⟩⟩

/-- Classical Terdragon contraction parameter $\alpha = \frac{1}{2} - \frac{\sqrt{3} i}{6}$. -/
noncomputable def terdragonAlpha : ℂ :=
  1 / 2 - (Real.sqrt 3 / 6 : ℝ) * Complex.I

/-- Definitional unfolding of `terdragonAlpha`. -/
theorem terdragonAlpha_def :
    terdragonAlpha = 1 / 2 - (Real.sqrt 3 / 6 : ℝ) * Complex.I :=
  rfl

/-- Classical Terdragon translation parameter $\beta = \overline{\alpha}$. -/
noncomputable def terdragonBeta : ℂ :=
  starRingEnd ℂ terdragonAlpha

/-- Definitional unfolding of `terdragonBeta`. -/
theorem terdragonBeta_def : terdragonBeta = starRingEnd ℂ terdragonAlpha :=
  rfl

/-- Classical Terdragon rotation angle $\theta = \frac{2\pi}{3}$. -/
noncomputable def terdragonAngle : ℝ :=
  2 * Real.pi / 3

/-- Definitional unfolding of `terdragonAngle`. -/
theorem terdragonAngle_def : terdragonAngle = 2 * Real.pi / 3 :=
  rfl

/-- The squared norm of `terdragonAlpha` is `1 / 3`, so `‖terdragonAlpha‖ = 1 / √3`. -/
theorem norm_terdragonAlpha : ‖terdragonAlpha‖ = 1 / Real.sqrt 3 := by
  have hsq : ‖terdragonAlpha‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [Complex.sq_norm, terdragonAlpha_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, sub_zero, Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, zero_div,
      Complex.mul_im, zero_sub]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [one_div_pow, hs]
    nlinarith
  have h1 : 0 ≤ ‖terdragonAlpha‖ := norm_nonneg _
  have h2 : 0 ≤ 1 / Real.sqrt 3 := by positivity
  nlinarith

/-- `terdragonAlpha` is nonzero. -/
theorem terdragonAlpha_ne_zero : terdragonAlpha ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_terdragonAlpha]
  positivity

/-- `terdragonAlpha` satisfies `‖terdragonAlpha‖ < 1`. -/
theorem norm_terdragonAlpha_lt_one : ‖terdragonAlpha‖ < 1 := by
  rw [norm_terdragonAlpha]
  have hs : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact (div_lt_one (by positivity)).mpr hs

/-- `terdragonBeta = starRingEnd ℂ terdragonAlpha` satisfies `‖terdragonBeta‖ < 1`. -/
theorem norm_terdragonBeta_lt_one : ‖terdragonBeta‖ < 1 := by
  rw [terdragonBeta_def, Complex.norm_conj]
  exact norm_terdragonAlpha_lt_one

/-- `terdragonAngle = 2π / 3` satisfies `|terdragonAngle| = 2π · 1 / 3`. -/
theorem abs_terdragonAngle :
    |terdragonAngle| = 2 * Real.pi * (1 : ℕ) / (3 : ℕ) := by
  rw [terdragonAngle_def, abs_of_pos (by positivity)]
  push_cast
  ring

/-- `terdragonAngle = 2π / 3` satisfies `|terdragonAngle| ≤ π`. -/
theorem abs_terdragonAngle_le_pi : |terdragonAngle| ≤ Real.pi := by
  rw [terdragonAngle_def, abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- Each branch of the Terdragon IFS `\eqref{eq:IFS3}` is a contracting similarity of ratio
`1 / √3`. -/
theorem terdragonIFS_terdragon_isContractingSimilarity (i : Fin 3) :
    IsContractingSimilarity (1 / Real.sqrt 3)
      (terdragonIFS terdragonAlpha terdragonBeta terdragonAngle i) := by
  rw [← norm_terdragonAlpha]
  exact terdragonIFS_isContractingSimilarity terdragonAlpha_ne_zero
    norm_terdragonAlpha_lt_one terdragonBeta terdragonAngle i

/-- The Terdragon IFS `\eqref{eq:IFS3}` is hyperbolic on `ℂ`. -/
theorem terdragonIFS_terdragon_isHyperbolicIFS :
    IsHyperbolicIFS (terdragonIFS terdragonAlpha terdragonBeta terdragonAngle) :=
  terdragonIFS_isHyperbolicIFS norm_terdragonAlpha_lt_one terdragonBeta terdragonAngle

private lemma rotUnit_terdragonAngle :
    rotUnit terdragonAngle = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [rotUnit_def, terdragonAngle_def, Complex.exp_ofReal_mul_I, hsub,
    Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast
  ring

/-- For the classical Terdragon parameters $\alpha = \frac{1}{2} - \frac{\sqrt{3}i}{6}$,
$\beta = \overline{\alpha}$, $\theta = \frac{2\pi}{3}$, the sequence
$(1, e^{i\theta}, e^{i\theta}, \dots) \in W^3_\theta$ evaluates to $\beta \in
T_{1,\alpha,\beta,\theta}^{(0)}$, so $T_{1,\alpha,\beta,\theta}^{(0)}$ satisfies the exact
set-valued self-similarity equation. -/
theorem setHutchinsonOp_terdragonNormalizedZeroSet_terdragon :
    setHutchinsonOp (terdragonIFS terdragonAlpha terdragonBeta terdragonAngle)
      (terdragonNormalizedZeroSet terdragonAlpha terdragonBeta terdragonAngle) =
      terdragonNormalizedZeroSet terdragonAlpha terdragonBeta terdragonAngle := by
  let ω : ℂ := rotUnit terdragonAngle
  let δ : ℕ → ℂ := seqCons 1 (fun _ ↦ ω)
  have hω_ne : ω ≠ 0 := rotUnit_ne_zero terdragonAngle
  have hδ_trc : SatisfiesTRC terdragonAngle δ := by
    refine ⟨?_, ?_⟩
    · rintro (_ | n)
      · exact one_mem_revolvingAlphabet terdragonAngle
      · exact rotUnit_mem_revolvingAlphabet terdragonAngle
    · intro n m hadj
      have hlt_nm := hadj.1
      cases n with
      | zero =>
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => exact Or.inr (by simp [δ, ω])
          | succ k => exact absurd (hadj.2.2.2 1 (by omega) (by omega)) hω_ne
      | succ n' =>
        cases m with
        | zero => omega
        | succ m' =>
          rcases lt_trichotomy (n' + 1) m' with hlt | rfl | hgt
          · exact absurd (hadj.2.2.2 (n' + 2) (by omega) (by omega)) hω_ne
          · exact Or.inl rfl
          · omega
  have hb0 : binaryStaticSeq δ 0 = 0 := by
    simpa [δ, ω] using binaryStaticSeq_seqCons_one_rotUnit_mul (by decide) (by decide)
      abs_terdragonAngle abs_terdragonAngle_le_pi (fun _ _ _ ↦ rfl)
  have hb_const : ∀ n : ℕ, binaryStaticSeq (fun _ ↦ ω) n = 1 := by
    intro n
    have hadj : IsAdjacentNonzero (fun _ ↦ ω) n (n + 1) :=
      ⟨Nat.lt_succ_self n, hω_ne, hω_ne, fun k hk1 hk2 ↦ by omega⟩
    exact (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj).mpr rfl
  have hbeta_expr : terdragonBeta = 1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I := by
    rw [terdragonBeta_def, terdragonAlpha_def]
    simp [sub_eq_add_neg, map_ofNat]
  have hsub_alpha : 1 - terdragonAlpha = terdragonBeta := by
    rw [terdragonAlpha_def, hbeta_expr]
    ring
  have hbeta_ne : terdragonBeta ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hbeta_expr] at this
    norm_num at this
  have hprod_omega : terdragonAlpha * (1 + ω) = terdragonBeta := by
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [terdragonAlpha_def, hbeta_expr]
    change (1 / 2 - (Real.sqrt 3 / 6 : ℝ) * Complex.I) * (1 + rotUnit terdragonAngle) = _
    rw [rotUnit_terdragonAngle]
    push_cast
    ring_nf
    rw [hs, Complex.I_sq]
    ring
  have hseries_beta : terdragonSeries terdragonAlpha terdragonBeta δ = terdragonBeta := by
    rw [terdragonSeries_eq_add_tail norm_terdragonAlpha_lt_one norm_terdragonBeta_lt_one
      (norm_le_one_of_satisfiesTRC hδ_trc), hb0]
    have htail_val : terdragonSeries terdragonAlpha terdragonBeta (fun _ ↦ ω) = ω := by
      rw [terdragonSeries_def]
      simp_rw [hb_const, pow_one]
      have hterm : ∀ n : ℕ,
          ω * terdragonAlpha ^ (n + 1) * (terdragonBeta / terdragonAlpha) =
            (ω * terdragonBeta) * terdragonAlpha ^ n := by
        intro n
        rw [pow_succ', mul_comm terdragonAlpha (terdragonAlpha ^ n), mul_assoc ω,
          mul_assoc (terdragonAlpha ^ n), mul_div_cancel₀ _ terdragonAlpha_ne_zero]
        ring
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one norm_terdragonAlpha_lt_one,
        hsub_alpha]
      exact mul_inv_cancel_right₀ hbeta_ne ω
    simp only [δ, seqCons_zero, seqTail_seqCons, one_mul, pow_zero, mul_one, htail_val]
    linear_combination hprod_omega
  have hbeta_mem :
      terdragonBeta ∈
        terdragonNormalizedZeroSet terdragonAlpha terdragonBeta terdragonAngle :=
    ⟨δ, hδ_trc, isFirstNonzeroOne_seqCons_one _, hseries_beta⟩
  exact setHutchinsonOp_terdragonNormalizedZeroSet_eq_of_beta_mem
    terdragonAlpha_ne_zero norm_terdragonAlpha_lt_one norm_terdragonBeta_lt_one
    (by decide) (by decide) abs_terdragonAngle abs_terdragonAngle_le_pi hbeta_mem

/-- **Terdragon Attractor Identification** (Corollary 3.4 specialized to
$\alpha = 1/2 - (\sqrt{3}/6)i$, $\beta = \overline{\alpha}$, $\theta = 2\pi/3$): the closure of
$T_{1,\alpha,\beta,\theta}$ is the Terdragon attractor generated by `\eqref{eq:IFS3}`. -/
theorem closure_terdragonNormalizedSet_terdragon_eq_attractor :
    closure (terdragonNormalizedSet terdragonAlpha terdragonBeta terdragonAngle) =
      (terdragonIFS_terdragon_isHyperbolicIFS.attractor : Set ℂ) :=
  closure_terdragonNormalizedSet_eq_attractor terdragonAlpha_ne_zero
    norm_terdragonAlpha_lt_one norm_terdragonBeta_lt_one
    (by decide) (by decide) abs_terdragonAngle abs_terdragonAngle_le_pi

/-- Secondary Figure 4 rotation angle $\theta = \frac{\pi}{3}$ ($p = 6, q = 1$). -/
noncomputable def terdragonPiDivThreeAngle : ℝ :=
  Real.pi / 3

/-- Definitional unfolding of `terdragonPiDivThreeAngle`. -/
theorem terdragonPiDivThreeAngle_def : terdragonPiDivThreeAngle = Real.pi / 3 :=
  rfl

/-- **Figure 4 (right) Attractor Identification** (Corollary 3.4 specialized to
$\alpha = 1/2 - (\sqrt{3}/6)i$, $\beta = \overline{\alpha}$, $\theta = \pi/3$): the closure of
$T_{1,\alpha,\beta,\pi/3}$ equals the attractor of `terdragonIFS terdragonAlpha terdragonBeta
terdragonPiDivThreeAngle`. -/
theorem closure_terdragonNormalizedSet_terdragon_pi_div_three_eq_attractor :
    closure
        (terdragonNormalizedSet terdragonAlpha terdragonBeta terdragonPiDivThreeAngle) =
      ((terdragonIFS_isHyperbolicIFS norm_terdragonAlpha_lt_one terdragonBeta
        terdragonPiDivThreeAngle).attractor : Set ℂ) := by
  have habs : |terdragonPiDivThreeAngle| = 2 * Real.pi * (1 : ℕ) / (6 : ℕ) := by
    rw [terdragonPiDivThreeAngle_def, abs_of_pos (by positivity)]
    push_cast
    ring
  have habs_le : |terdragonPiDivThreeAngle| ≤ Real.pi := by
    rw [terdragonPiDivThreeAngle_def, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  exact closure_terdragonNormalizedSet_eq_attractor terdragonAlpha_ne_zero
    norm_terdragonAlpha_lt_one norm_terdragonBeta_lt_one
    (by decide) (by decide) habs habs_le

end Papers.arxiv_2106_10549
