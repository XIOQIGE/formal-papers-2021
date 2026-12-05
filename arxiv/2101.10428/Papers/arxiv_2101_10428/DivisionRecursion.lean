module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan L. Merzel, "A Linear Division-Based Recursion with Number Theoretic Applications",
arXiv:2101.10428 (v1, 2021-01-25), https://arxiv.org/abs/2101.10428. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.PNat.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dominated Convergence for Complex Series and Linear Division-Based Recursions

Formalizes Sections 1 and 2 (Remark 1 / Lemma 1 and Lemma 2) of Jonathan L. Merzel,
*A Linear Division-Based Recursion with Number Theoretic Applications* (`arXiv:2101.10428v1`):

- **Dominated convergence for complex series (Section 1 Remark)**: if $\sum_{i=1}^\infty a_i$
  converges absolutely in $\mathbb{C}$ and $f_i : \mathbb{N} \to \mathbb{C}$ are uniformly bounded
  with $\lim_{N \to \infty} f_i(N) = D$ independently of $i$, then
  $\lim_{N \to \infty} \sum_{i=1}^\infty a_i f_i(N) = D \sum_{i=1}^\infty a_i$.
- **Linear division-based recursion (Section 2 Lemma)**: if $F, G : \mathbb{N} \to \mathbb{C}$,
  $1 < m \in \mathbb{N}$, $|\beta| < m$, $F(0) = G(0) = 0$, $\lim_{N \to \infty} F(N) / N = D$, and
  $G(N) = \alpha F(\lfloor N / m \rfloor) + \beta G(\lfloor N / m \rfloor)$, then
  $\lim_{N \to \infty} G(N) / N = \frac{D \alpha}{m - \beta}$ (together with the real-valued
  specialization).

## Main declarations

- `Papers.«arxiv-2101.10428».summable_pnat_mul_of_bdd`: termwise summability of $a_i f_i(N)$ at each
  $N$.
- `Papers.«arxiv-2101.10428».tendsto_tsum_pnat_mul_of_tendsto_of_bdd`: dominated limit swap for
  $\sum_{i=1}^\infty a_i f_i(N)$.
- `Papers.«arxiv-2101.10428».linearDivisionRecursion_expand`: finite recursive expansion of
  $G(N) = \alpha F(\lfloor N / m \rfloor) + \beta G(\lfloor N / m \rfloor)$.
- `Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion`: complex-valued
  division-recursion asymptotic $\lim_{N \to \infty} G(N) / N = D \alpha / (m - \beta)$.
- `Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion_real`: real-valued
  specialization.
- `Papers.«arxiv-2101.10428».section2_proof_display_counterexample`: counterexample to the
  intermediate proof-step display `(*)` in `main.tex` lines 156–157.

## Source correspondence

- Section 1 Remark (`main.tex` lines 67–83): `Papers.«arxiv-2101.10428».summable_pnat_mul_of_bdd`,
  `Papers.«arxiv-2101.10428».tendsto_tsum_pnat_mul_of_tendsto_of_bdd`.
- Section 2 Lemma (`main.tex` lines 120–171):
  `Papers.«arxiv-2101.10428».linearDivisionRecursion_expand`,
  `Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion`,
  `Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion_real`.

## Formalization notes

- Display `(*)` in the proof of the Section 2 Lemma (`main.tex` lines 156–157) writes the
  remainder coefficient as $\alpha \beta^{j-1} / m^j$ rather than $\beta^j / m^j$; see
  `Papers.«arxiv-2101.10428».section2_proof_display_counterexample`, the repaired identity
  `Papers.«arxiv-2101.10428».linearDivisionRecursion_expand`, and
  `Papers/arxiv-2101.10428/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_10428

open Filter

open scoped Topology

/-- For an absolutely convergent complex series `∑' i : ℕ+, a i` and uniformly bounded functions
`f : ℕ+ → ℕ → ℂ`, the weighted series `fun i ↦ a i * f i N` is summable for every `N`. -/
theorem summable_pnat_mul_of_bdd {a : ℕ+ → ℂ} {f : ℕ+ → ℕ → ℂ}
    (ha : Summable (fun i ↦ ‖a i‖)) (hbdd : ∃ B : ℝ, ∀ (i : ℕ+) (N : ℕ), ‖f i N‖ ≤ B)
    (N : ℕ) : Summable (fun i : ℕ+ ↦ a i * f i N) := by
  obtain ⟨B, hB⟩ := hbdd
  refine Summable.of_norm_bounded (ha.mul_right B) (fun i ↦ ?_)
  calc ‖a i * f i N‖
      = ‖a i‖ * ‖f i N‖ := norm_mul _ _
    _ ≤ ‖a i‖ * B := mul_le_mul_of_nonneg_left (hB i N) (norm_nonneg _)

/-- Dominated convergence for complex infinite series: if `∑' i : ℕ+, ‖a i‖` converges,
`f i N → D` as `N → ∞` for each `i : ℕ+`, and the `f i` are uniformly bounded, then
`∑' i : ℕ+, a i * f i N → D * ∑' i : ℕ+, a i` as `N → ∞`. -/
theorem tendsto_tsum_pnat_mul_of_tendsto_of_bdd {a : ℕ+ → ℂ} {f : ℕ+ → ℕ → ℂ} {D : ℂ}
    (ha : Summable (fun i ↦ ‖a i‖))
    (hf : ∀ i : ℕ+, Tendsto (f i) atTop (𝓝 D))
    (hbdd : ∃ B : ℝ, ∀ (i : ℕ+) (N : ℕ), ‖f i N‖ ≤ B) :
    Tendsto (fun N : ℕ ↦ ∑' i : ℕ+, a i * f i N) atTop (𝓝 (D * ∑' i : ℕ+, a i)) := by
  obtain ⟨B, hB⟩ := hbdd
  have htsum : Tendsto (fun N : ℕ ↦ ∑' i : ℕ+, a i * f i N) atTop
      (𝓝 (∑' i : ℕ+, a i * D)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i : ℕ+ ↦ ‖a i‖ * B)
      (ha.mul_right B) (fun i ↦ (hf i).const_mul (a i)) ?_
    filter_upwards with N i
    calc ‖a i * f i N‖
        = ‖a i‖ * ‖f i N‖ := norm_mul _ _
      _ ≤ ‖a i‖ * B := mul_le_mul_of_nonneg_left (hB i N) (norm_nonneg _)
  have hlim : (∑' i : ℕ+, a i * D) = D * ∑' i : ℕ+, a i := by
    rw [tsum_mul_right, mul_comm]
  rwa [hlim] at htsum

/-- Finite recursive expansion of the linear division-based recursion
`G(N) = α * F(N / m) + β * G(N / m)`: for every `j : ℕ` and `N : ℕ`,
`G(N) = (∑ i ∈ Finset.Icc 1 j, α * β ^ (i - 1) * F(N / m ^ i)) + β ^ j * G(N / m ^ j)`. -/
theorem linearDivisionRecursion_expand {F G : ℕ → ℂ} {m : ℕ} {α β : ℂ}
    (hrec : ∀ N : ℕ, G N = α * F (N / m) + β * G (N / m)) (j N : ℕ) :
    G N = (∑ i ∈ Finset.Icc 1 j, α * β ^ (i - 1) * F (N / m ^ i)) +
      β ^ j * G (N / m ^ j) := by
  induction j generalizing N with
  | zero =>
    simp
  | succ j ih =>
    have hstep := hrec N
    have hrec_div := ih (N / m)
    have hsplit : Finset.Icc 1 (j + 1) = insert 1 (Finset.Icc 2 (j + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 (j + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hshift :
        ∑ i ∈ Finset.Icc 2 (j + 1), α * β ^ (i - 1) * F (N / m ^ i) =
          β * ∑ i ∈ Finset.Icc 1 j, α * β ^ (i - 1) * F (N / m / m ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hpow : k = (k - 1) + 1 := by omega
        rw [Nat.add_sub_cancel, Nat.div_div_eq_div_mul, ← pow_succ']
        have hβ_pow : β ^ k = β * β ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        rw [hβ_pow]
        ring
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, mul_one, pow_one,
      hshift]
    have hdiv_pow : N / m / m ^ j = N / m ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [hstep, hrec_div, hdiv_pow]
    ring

private lemma tendsto_pnat_ratio_helper {F : ℕ → ℂ} {D : ℂ} {m : ℕ} (hm : 1 < m)
    (hF : Tendsto (fun N : ℕ ↦ F N / (N : ℂ)) atTop (𝓝 D)) (i : ℕ+) :
    Tendsto (fun N : ℕ ↦ F (N / m ^ (i : ℕ)) / ((N : ℂ) / (m : ℂ) ^ (i : ℕ)))
      atTop (𝓝 D) := by
  have hm0 : 0 < m := by omega
  have hmi_pos : 0 < m ^ (i : ℕ) := pow_pos hm0 _
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ N / m ^ (i : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * m ^ (i : ℕ), fun N hN ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hmi_pos).mpr hN
  have hF_comp : Tendsto (fun N : ℕ ↦ F (N / m ^ (i : ℕ)) / ((N / m ^ (i : ℕ) : ℕ) : ℂ))
      atTop (𝓝 D) := hF.comp hdiv_atTop
  have hratio : Tendsto (fun N : ℕ ↦
      ((N / m ^ (i : ℕ) : ℕ) : ℂ) / ((N : ℂ) / (m : ℂ) ^ (i : ℕ))) atTop (𝓝 1) := by
    have hrew : ∀ᶠ N : ℕ in atTop,
        ((N / m ^ (i : ℕ) : ℕ) : ℂ) / ((N : ℂ) / (m : ℂ) ^ (i : ℕ)) =
          1 - (((N % m ^ (i : ℕ) : ℕ) : ℂ) / (N : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_mod : ((m ^ (i : ℕ) * (N / m ^ (i : ℕ)) + N % m ^ (i : ℕ) : ℕ) : ℂ) =
          (N : ℂ) := by
        rw [Nat.div_add_mod]
      push_cast at hdiv_mod
      have hmi_c : (m : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm0.ne')
      field_simp [hN_ne, hmi_c]
      linear_combination hdiv_mod
    have hrem : Tendsto (fun N : ℕ ↦ ((N % m ^ (i : ℕ) : ℕ) : ℂ) / (N : ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim0 : Tendsto (fun N : ℕ ↦ (m ^ (i : ℕ) : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (m ^ (i : ℕ) : ℝ)
      refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hlim0
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hmod : (N % m ^ (i : ℕ) : ℝ) ≤ (m ^ (i : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_lt N hmi_pos).le
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
        calc (N % m ^ (i : ℕ) : ℝ) / (N : ℝ)
            ≤ (m ^ (i : ℕ) : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hmod hNpos.le
          _ = (m ^ (i : ℕ) : ℝ) * (N : ℝ)⁻¹ := div_eq_mul_inv _ _
    have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub hrem
    rw [sub_zero] at hsub
    exact hsub.congr' (hrew.mono fun _ h ↦ h.symm)
  have hprod := hF_comp.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (m ^ (i : ℕ))] with N hN
  have hdiv_pos : 0 < N / m ^ (i : ℕ) := Nat.div_pos hN hmi_pos
  have hdiv_ne : ((N / m ^ (i : ℕ) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
  field_simp [hdiv_ne]

/-- **Linear division-based recursion asymptotic**: if `F, G : ℕ → ℂ`, `1 < m`, `‖β‖ < m`,
`F(0) = G(0) = 0`, `F(N) / N → D` as `N → ∞`, and `G(N) = α * F(N / m) + β * G(N / m)` for all
`N`, then `G(N) / N → D * α / (m - β)` as `N → ∞`. -/
theorem tendsto_div_self_of_linearDivisionRecursion {F G : ℕ → ℂ} {m : ℕ} {α β D : ℂ}
    (hm : 1 < m) (hF : Tendsto (fun N : ℕ ↦ F N / (N : ℂ)) atTop (𝓝 D))
    (hβ : ‖β‖ < (m : ℝ)) (hrec : ∀ N : ℕ, G N = α * F (N / m) + β * G (N / m))
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    Tendsto (fun N : ℕ ↦ G N / (N : ℂ)) atTop (𝓝 (D * α / ((m : ℂ) - β))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_c_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℕ+ → ℂ := fun i ↦ α * β ^ ((i : ℕ) - 1) / (m : ℂ) ^ (i : ℕ)
  let f : ℕ+ → ℕ → ℂ := fun i N ↦ F (N / m ^ (i : ℕ)) / ((N : ℂ) / (m : ℂ) ^ (i : ℕ))
  have hq_norm : ‖β / (m : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one hm_pos]
    exact hβ
  have ha_summable : Summable (fun i : ℕ+ ↦ ‖a i‖) := by
    have hgeom : Summable (fun k : ℕ ↦ ‖α / (m : ℂ)‖ * ‖β / (m : ℂ)‖ ^ k) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq_norm).mul_left _
    have hnat : Summable (fun k : ℕ ↦ ‖a (Equiv.pnatEquivNat.symm k)‖) := by
      refine hgeom.congr fun k ↦ ?_
      change ‖α / (m : ℂ)‖ * ‖β / (m : ℂ)‖ ^ k =
        ‖α * β ^ (k + 1 - 1) / (m : ℂ) ^ (k + 1)‖
      rw [Nat.add_sub_cancel, pow_succ', ← norm_pow, ← norm_mul]
      congr 1
      ring
    exact Equiv.pnatEquivNat.symm.summable_iff.mp hnat
  have ha_tsum : ∑' i : ℕ+, a i = α / ((m : ℂ) - β) := by
    have hgeom : ∑' k : ℕ, (α / (m : ℂ)) * (β / (m : ℂ)) ^ k =
        (α / (m : ℂ)) * (1 - β / (m : ℂ))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq_norm]
    have hnat : ∑' k : ℕ, a (Equiv.pnatEquivNat.symm k) =
        ∑' k : ℕ, (α / (m : ℂ)) * (β / (m : ℂ)) ^ k := by
      refine tsum_congr fun k ↦ ?_
      change α * β ^ (k + 1 - 1) / (m : ℂ) ^ (k + 1) = (α / (m : ℂ)) * (β / (m : ℂ)) ^ k
      rw [Nat.add_sub_cancel, pow_succ', div_pow]
      ring
    rw [← Equiv.pnatEquivNat.symm.tsum_eq a, hnat, hgeom]
    have hm_sub : (m : ℂ) - β ≠ 0 := by
      intro h0
      have hbm : β = (m : ℂ) := (sub_eq_zero.mp h0).symm
      rw [hbm, Complex.norm_natCast] at hβ
      exact lt_irrefl _ hβ
    field_simp [hm_c_ne, hm_sub]
  have hf_bdd : ∃ B : ℝ, ∀ (i : ℕ+) (N : ℕ), ‖f i N‖ ≤ B := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hF 1 zero_lt_one
    let M : ℝ := (∑ k ∈ Finset.range K, ‖F k / (k : ℂ)‖) + (‖D‖ + 1)
    have hM0 : 0 ≤ M :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by linarith [norm_nonneg D])
    have hM : ∀ q : ℕ, ‖F q / (q : ℂ)‖ ≤ M := by
      intro q
      by_cases hqK : q < K
      · have hle := Finset.single_le_sum (f := fun k ↦ ‖F k / (k : ℂ)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hqK)
        linarith [show 0 ≤ ‖D‖ + 1 by linarith [norm_nonneg D]]
      · have hdist : dist (F q / (q : ℂ)) D < 1 := hK q (not_lt.mp hqK)
        rw [dist_eq_norm] at hdist
        have htri : ‖F q / (q : ℂ)‖ ≤ ‖D‖ + 1 := by
          calc ‖F q / (q : ℂ)‖
              = ‖(F q / (q : ℂ) - D) + D‖ := by ring_nf
            _ ≤ ‖F q / (q : ℂ) - D‖ + ‖D‖ := norm_add_le _ _
            _ ≤ 1 + ‖D‖ := by linarith
            _ = ‖D‖ + 1 := add_comm _ _
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ‖F k / (k : ℂ)‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
    refine ⟨M, fun i N ↦ ?_⟩
    dsimp only [f]
    rcases eq_or_ne N 0 with rfl | hN
    · simp [hF0, hM0]
    · set q := N / m ^ (i : ℕ)
      rcases eq_or_ne q 0 with hq0 | hq_ne
      · simp [hq0, hF0, hM0]
      · have hq_le : (q : ℝ) ≤ (N : ℝ) / (m : ℝ) ^ (i : ℕ) := by
          rw [le_div_iff₀ (pow_pos hm_pos _)]
          exact_mod_cast Nat.div_mul_le_self N (m ^ (i : ℕ))
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq_ne)
        have hmi_r : (0 : ℝ) < (m : ℝ) ^ (i : ℕ) := pow_pos hm_pos _
        have hratio_le : (q : ℝ) / ((N : ℝ) / (m : ℝ) ^ (i : ℕ)) ≤ 1 :=
          (div_le_one (div_pos hN_pos hmi_r)).mpr hq_le
        have hrew : ‖F q / ((N : ℂ) / (m : ℂ) ^ (i : ℕ))‖ =
            ‖F q / (q : ℂ)‖ * ((q : ℝ) / ((N : ℝ) / (m : ℝ) ^ (i : ℕ))) := by
          rw [norm_div, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_pow, Complex.norm_natCast]
          have hq_ne_r : (q : ℝ) ≠ 0 := hq_pos.ne'
          field_simp [hq_ne_r]
        rw [hrew]
        calc ‖F q / (q : ℂ)‖ * ((q : ℝ) / ((N : ℝ) / (m : ℝ) ^ (i : ℕ)))
            ≤ M * 1 := mul_le_mul (hM q) hratio_le (by positivity) hM0
          _ = M := mul_one _
  have hmain := tendsto_tsum_pnat_mul_of_tendsto_of_bdd ha_summable
    (tendsto_pnat_ratio_helper hm hF) hf_bdd
  rw [ha_tsum, show D * (α / ((m : ℂ) - β)) = D * α / ((m : ℂ) - β) by ring] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨j, hj⟩ : ∃ j : ℕ, N < m ^ j := by
    refine ⟨N + 1, ?_⟩
    exact Nat.lt_pow_of_log_lt hm (by
      have hlog : Nat.log m N ≤ N := Nat.log_le_self m N
      omega)
  have hexp := linearDivisionRecursion_expand hrec j N
  have hj_div : N / m ^ j = 0 := Nat.div_eq_of_lt hj
  rw [hj_div, hG0, mul_zero, add_zero] at hexp
  have hfin_tsum : ∑' i : ℕ+, a i * f i N =
      ∑ i ∈ Finset.Icc 1 j, (α * β ^ (i - 1) * F (N / m ^ i)) / (N : ℂ) := by
    have hsupp : ∀ i : ℕ+, (j < (i : ℕ)) → a i * f i N = 0 := by
      intro i hi
      have hpow_lt : N < m ^ (i : ℕ) := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) hi.le)
      simp [f, Nat.div_eq_of_lt hpow_lt, hF0]
    let S : Finset ℕ+ := (Finset.Icc 1 j).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun x y h ↦ by
        ext; exact congrArg PNat.val h⟩
    rw [tsum_eq_sum (s := S) (fun i hi ↦ by
      refine hsupp i ?_
      by_contra hle
      push Not at hle
      apply hi
      simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨i, Finset.mem_Icc.mpr ⟨i.pos, hle⟩⟩, rfl⟩)]
    rw [Finset.sum_map]
    refine Finset.sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ by simp only [Finset.mem_attach] at hx; exact x.2)
      (fun x _ y _ hxy ↦ by ext; exact hxy)
      (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
      (fun x _ ↦ ?_)
    change a ⟨x.1, _⟩ * f ⟨x.1, _⟩ N = α * β ^ (x.1 - 1) * F (N / m ^ x.1) / (N : ℂ)
    dsimp only [a, f]
    simp only [PNat.mk_coe]
    have hm_pow_ne : (m : ℂ) ^ x.1 ≠ 0 := pow_ne_zero _ hm_c_ne
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_pow_ne, hN_ne]
  rw [hfin_tsum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hexp]

/-- Real-valued specialization of
`Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion`. -/
theorem tendsto_div_self_of_linearDivisionRecursion_real {F G : ℕ → ℝ} {m : ℕ} {α β D : ℝ}
    (hm : 1 < m) (hF : Tendsto (fun N : ℕ ↦ F N / (N : ℝ)) atTop (𝓝 D))
    (hβ : |β| < (m : ℝ)) (hrec : ∀ N : ℕ, G N = α * F (N / m) + β * G (N / m))
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    Tendsto (fun N : ℕ ↦ G N / (N : ℝ)) atTop (𝓝 (D * α / ((m : ℝ) - β))) := by
  have hFc : Tendsto (fun N : ℕ ↦ (F N : ℂ) / (N : ℂ)) atTop (𝓝 (D : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto D).comp hF
    simpa [Function.comp_def] using h
  have hβc : ‖(β : ℂ)‖ < (m : ℝ) := by simpa [Complex.norm_real] using hβ
  have hrecc : ∀ N : ℕ, (G N : ℂ) = (α : ℂ) * (F (N / m) : ℂ) + (β : ℂ) * (G (N / m) : ℂ) := by
    intro N
    exact_mod_cast hrec N
  have hc := tendsto_div_self_of_linearDivisionRecursion hm hFc hβc hrecc
    (by exact_mod_cast hF0) (by exact_mod_cast hG0)
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hlim_eq : ((D * α : ℝ) : ℂ) / ((m : ℂ) - (β : ℂ)) =
      (((D * α / ((m : ℝ) - β)) : ℝ) : ℂ) := by
    push_cast
    rfl
  simpa [Function.comp_def, ← Complex.ofReal_div, ← Complex.ofReal_mul, hlim_eq] using hre

private def counterexampleG : ℕ → ℂ
  | 0 => 0
  | n + 1 => 2 * (((n + 1) / 2 : ℕ) : ℂ) + 1 * counterexampleG ((n + 1) / 2)
decreasing_by omega

/-- Counterexample showing that replacing the remainder coefficient `β ^ j` by `α * β ^ (j - 1)`
in the finite division-recursion expansion fails under all standing hypotheses of the linear
division-based recursion lemma (`m = 2`, `α = 2`, `β = 1`, `D = 1`, `F(N) = N`, `j = 1`,
`N = 4`). -/
theorem section2_proof_display_counterexample :
    ∃ (F G : ℕ → ℂ) (m : ℕ) (α β D : ℂ) (j N : ℕ),
      1 < m ∧
        Tendsto (fun n : ℕ ↦ F n / (n : ℂ)) atTop (𝓝 D) ∧
        ‖β‖ < (m : ℝ) ∧
        (∀ n : ℕ, G n = α * F (n / m) + β * G (n / m)) ∧
        F 0 = 0 ∧
        G 0 = 0 ∧
        0 < j ∧
        0 < N ∧
        G N / (N : ℂ) ≠
          (∑ i ∈ Finset.Icc 1 j,
            (α * β ^ (i - 1) / (m : ℂ) ^ i) *
              (F (N / m ^ i) / ((N : ℂ) / (m : ℂ) ^ i))) +
            (α * β ^ (j - 1) / (m : ℂ) ^ j) *
              (G (N / m ^ j) / ((N : ℂ) / (m : ℂ) ^ j)) := by
  refine ⟨fun n ↦ (n : ℂ), counterexampleG, 2, 2, 1, 1, 1, 4, by decide, ?_, ?_, ?_,
    Nat.cast_zero, ?_, by decide, by decide, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hn_ne).symm
  · norm_num
  · intro n
    cases n with
    | zero => simp [counterexampleG]
    | succ k => simp [counterexampleG]
  · simp [counterexampleG]
  · have hg1 : counterexampleG 1 = 0 := by simp [counterexampleG]
    have hg2 : counterexampleG 2 = 2 := by simp [counterexampleG, hg1]
    have hg4 : counterexampleG 4 = 6 := by simp [counterexampleG, hg2]; norm_num
    norm_num [hg2, hg4]

end Papers.arxiv_2101_10428
