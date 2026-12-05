module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.JumpingNumbers
public import Papers.arxiv_2101_10462.MinkowskiAlgorithm
public import Papers.arxiv_2101_10462.StaircaseAlgorithm

import Mathlib.Analysis.Convex.Extreme

/-!
# Concrete Counterexamples and Source Discrepancy Witnesses

This module proves explicit, concrete counterexamples on `MvPolynomial (Fin d) ℚ` under standard
Lean axioms for edge-case omissions, side-condition gaps, and example/figure discrepancies in
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`).

## Main declarations

- `rem_2_4_counterexample_zero_pow`: `I = (x_0)` at `α = 0, n = 0` violates the `n ∈ ℕ` form of
  Remark 2.4 (`\label{eq:intclalt}`) when `n = 0` is permitted.
- `lem_3_2_counterexample_bot_zero`: `I = ⊥` at `r = 0` violates Lemma 3.2 (1)–(2) when
  `I = ⊥ ∧ n = 0` is not excluded.
- `ex_4_3_point_five_four_mem_minkowski`: for `I = (x y^5, x^2 y^2, x^4 y)`, the lattice point
  `(5, 4)` lies in `minkowskiGeneratorExponents I 4 3` (`C(I, 4/3) ∩ ℕ^2`), matching Figure
  `\label{fig:mink-alg-2}` while omitted from the displayed list in Example 4.3 (`main.tex:553`).
- `ex_4_10_fig_vs_text_discrepancy`: for `I = (y^3, y^2 z^5, x^2 y^2, x^2 z^3)`, `(3, 0, 3)` is
  not a minimal generator of `realPower I 1` whereas `(1, 1, 4)` is, witnessing the discrepancy in
  Example 4.10 / Figure `\label{fig:3dstaircase}`.
- `prop_5_2_counterexample_constant_seq`: for `I = (x_0)`, the constant sequence `t_n = 1` shows
  Proposition 5.2 (`\label{lem:I>r=I^t_n}`) requires strict inequality `r < t_n`.
- `ex_5_4_counterexample_bot_top`: `0` is not a jumping number of `⊥` or `⊤` (Example 5.4).
- `eq_5_1_counterexample_zero_scale`: for `I = (x_0)`, scaling `(5.1)` at `r = 0` fails.
- `prop_5_8_counterexample_bot_zero`: for `I = ⊥` with `A = !![1; 0]` and `c = ![1, 1]`, `α = 0`
  solves `(5.3)` at `r = 0` while `0` is not a jumping number and `0 • F_i = ∅` (Proposition 5.8).
- `thm_5_9_counterexamples_bot_top`: `⊥` and `⊤` admit no rational jumping numbers, and the vertex
  `0` of `NP(⊤)` has `gcd = 0` and yields no jumping number (Theorem 5.9).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Remark 2.4 (`\label{eq:intclalt}`), Lemma 3.2 (`\label{lem:rational=intclosed}`),
  Example 4.3 & Figure `\label{fig:mink-alg-2}` (lines 552–593), Example 4.10 & Figure
  `\label{fig:3dstaircase}` (lines 1152–1226), Proposition 5.2 (`\label{lem:I>r=I^t_n}`),
  Example 5.4 (line 1286), equation `(5.1)` (`\label{eq:A}`, line 1343), and Theorem 5.9
  (`\label{thm:jumpingrational}`, lines 1422–1465).

## Formalization notes

See `Papers/arxiv-2101.10462/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

section Helpers

private lemma linear_le_of_mem_newtonPolyhedron {d : ℕ}
    {S : Set (Fin d →₀ ℕ)} {w : Fin d → ℝ} {c : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hS : ∀ α ∈ S, c ≤ ∑ j : Fin d, w j * (α j : ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ newtonPolyhedron
      (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : ℚ)) '' S))) :
    c ≤ ∑ j : Fin d, w j * x j := by
  let H : Set (Fin d → ℝ) := {y : Fin d → ℝ | c ≤ ∑ j : Fin d, w j * y j}
  have hH_conv : Convex ℝ H := by
    intro y hy z hz a b ha hb hab
    change c ≤ ∑ j : Fin d, w j * ((a • y + b • z) j)
    have hsum : ∑ j : Fin d, w j * ((a • y + b • z) j) =
        a * (∑ j : Fin d, w j * y j) + b * (∑ j : Fin d, w j * z j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hsum]
    have h1 : a * c ≤ a * ∑ j : Fin d, w j * y j := mul_le_mul_of_nonneg_left hy ha
    have h2 : b * c ≤ b * ∑ j : Fin d, w j * z j := mul_le_mul_of_nonneg_left hz hb
    have hsum_c : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : expToReal '' (monomialUpperSet
      (Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : ℚ)) '' S)) :
        Set (Fin d →₀ ℕ)) ⊆ H := by
    rintro _ ⟨γ, hγ, rfl⟩
    change c ≤ ∑ j : Fin d, w j * (expToReal γ j)
    have hγ' : monomial γ (1 : ℚ) ∈
        Ideal.span ((fun α : Fin d →₀ ℕ ↦ monomial α (1 : ℚ)) '' S) :=
      mem_monomialUpperSet_iff.mp hγ
    rw [mem_ideal_span_monomial_image] at hγ'
    have hsupp : γ ∈ (monomial γ (1 : ℚ)).support := by
      classical
      rw [support_monomial]
      simp
    obtain ⟨α, hαS, hαγ⟩ := hγ' γ hsupp
    have hle : ∑ j : Fin d, w j * (α j : ℝ) ≤ ∑ j : Fin d, w j * expToReal γ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [expToReal_apply]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hαγ j)) (hw j)
    exact (hS α hαS).trans hle
  rw [newtonPolyhedron_def] at hx
  exact convexHull_min hsub hH_conv hx

private lemma span_X_zero_eq_span_monomial :
    (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) =
      Ideal.span ((fun α : Fin 1 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {Finsupp.single 0 1}) := by
  have hX : (X 0 : MvPolynomial (Fin 1) ℚ) = monomial (Finsupp.single 0 1) (1 : ℚ) := by
    rw [← pow_one (X 0 : MvPolynomial (Fin 1) ℚ), X_pow_eq_monomial]
  rw [Set.image_singleton, hX]

private lemma span_X_zero_ne_top :
    (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) :=
    htop ▸ Submodule.mem_top
  have hker : (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) ≤
      RingHom.ker (MvPolynomial.eval (0 : Fin 1 → ℚ)) := by
    rw [Ideal.span_le]
    intro f hf
    rw [Set.mem_singleton_iff.mp hf, SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_X,
      Pi.zero_apply]
  have h01 := hker h1
  rw [RingHom.mem_ker, map_one] at h01
  exact one_ne_zero h01

end Helpers

section Counterexamples

/-- Counterexample for the unqualified `n ∈ ℕ` integral-closure characterization when `n = 0` is
included: in `MvPolynomial (Fin 1) ℚ` with `I = Ideal.span {X 0}`, taking `α = 0` and `n = 0`
gives `1 ^ 0 ∈ I ^ 0` while `1 ∉ I.integralClosureIdeal`. -/
theorem rem_2_4_counterexample_zero_pow :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0}
    IsMonomialIdeal I ∧
      ∃ α : Fin 1 →₀ ℕ,
        (∃ n : ℕ, (monomial α (1 : ℚ)) ^ n ∈ I ^ n) ∧
          monomial α (1 : ℚ) ∉ I.integralClosureIdeal := by
  intro I
  have hI : IsMonomialIdeal I := by
    change IsMonomialIdeal (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ))
    rw [span_X_zero_eq_span_monomial]
    exact isMonomialIdeal_span_monomial_image _
  refine ⟨hI, 0, ⟨0, by simp⟩, fun hmem ↦ ?_⟩
  have h0_upper : (0 : Fin 1 →₀ ℕ) ∈
      (monomialUpperSet I.integralClosureIdeal : Set (Fin 1 →₀ ℕ)) :=
    mem_monomialUpperSet_iff.mpr hmem
  rw [← newtonPolyhedron_inter_nat_eq_monomialUpperSet_integralClosure hI] at h0_upper
  change expToReal (0 : Fin 1 →₀ ℕ) ∈ newtonPolyhedron I at h0_upper
  rw [map_zero] at h0_upper
  exact zero_notMem_newtonPolyhedron_of_ne_top span_X_zero_ne_top h0_upper

/-- Counterexample showing `I ≠ ⊥ ∨ n ≠ 0` (respectively `I ≠ ⊥ ∨ p ≠ 0`) is necessary for the
integral-closure and rational-power identities at exponent `0`: for `I = ⊥` in
`MvPolynomial (Fin 1) ℚ`, `realPower ⊥ 0 = ⊥` while `(⊥ ^ 0).integralClosureIdeal = ⊤` and
`rationalPower ⊥ 0 1 = ⊤`. -/
theorem lem_3_2_counterexample_bot_zero :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    IsMonomialIdeal I ∧
      realPower I ((0 : ℕ) : ℝ) ≠ (I ^ 0).integralClosureIdeal ∧
      realPower I (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ≠
        rationalPower I 0 (q := 1) (by omega) := by
  intro I
  refine ⟨isMonomialIdeal_bot, ?_, ?_⟩
  · rw [Nat.cast_zero, realPower_bot, pow_zero, Ideal.one_eq_top, Ideal.integralClosureIdeal_top]
    exact bot_ne_top
  · rw [Nat.cast_zero, zero_div, realPower_bot]
    have hrat :
        rationalPower (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) 0 (q := 1) (by omega) = ⊤ := by
      rw [Ideal.eq_top_iff_one, mem_rationalPower_iff]
      simp [Ideal.integralClosureIdeal_top]
    rw [hrat]
    exact bot_ne_top

/-- Witness for the Minkowski region discrepancy on `I = (X_0 X_1^5, X_0^2 X_1^2, X_0^4 X_1)` at
exponent `4 / 3`: the lattice point `(5, 4)` lies in `minkowskiGeneratorExponents I 4 3`. -/
theorem ex_4_3_point_five_four_mem_minkowski :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1}
    let exp54 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![5, 4]
    IsMonomialIdeal I ∧ exp54 ∈ minkowskiGeneratorExponents I 4 3 := by
  intro I exp54
  let e15 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 5]
  let e22 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2]
  let e41 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![4, 1]
  have hg1 : (X 0 * X 1 ^ 5 : MvPolynomial (Fin 2) ℚ) = monomial e15 (1 : ℚ) := by
    rw [← pow_one (X 0), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e15]
  have hg2 : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial e22 (1 : ℚ) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e22]
  have hg3 : (X 0 ^ 4 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial e41 (1 : ℚ) := by
    rw [← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e41]
  have hI_eq : I = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {e15, e22, e41}) := by
    dsimp only [I]
    rw [hg1, hg2, hg3]
    congr 1
    ext p
    simp
  have hI : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image _
  have hanti : IsAntichain (· ≤ ·) ({e15, e22, e41} : Set (Fin 2 →₀ ℕ)) := by
    intro a ha b hb hne hle
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hne rfl
    · have h1 := hle 1; simp [e15, e22] at h1
    · have h1 := hle 1; simp [e15, e41] at h1
    · have h0 := hle 0; simp [e22, e15] at h0
    · exact hne rfl
    · have h1 := hle 1; simp [e22, e41] at h1
    · have h0 := hle 0; simp [e41, e15] at h0
    · have h0 := hle 0; simp [e41, e22] at h0
    · exact hne rfl
  have hmin_eq : minimalMonomialExponents I = {e15, e22, e41} :=
    ((hI.eq_minimalMonomialExponents_iff).mpr ⟨hanti, hI_eq⟩).symm
  have he15_np : expToReal e15 ∈ newtonPolytope I :=
    expToReal_mem_newtonPolytope (hmin_eq ▸ Set.mem_insert _ _)
  have he41_np : expToReal e41 ∈ newtonPolytope I :=
    expToReal_mem_newtonPolytope (hmin_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  let y : Fin 2 → ℝ := (1 / 2 : ℝ) • expToReal e15 + (1 / 2 : ℝ) • expToReal e41
  have hy_np : y ∈ newtonPolytope I :=
    (convex_newtonPolytope I) he15_np he41_np (by norm_num) (by norm_num) (by norm_num)
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hu_simp : u ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [u], ?_⟩
    simp [u]
  refine ⟨hI, mem_minkowskiGeneratorExponents_iff.mpr ?_⟩
  rw [minkowskiRegion_def, Set.mem_add]
  refine ⟨((4 : ℝ) / (3 : ℝ)) • y, Set.mem_smul_set.mpr ⟨y, hy_np, rfl⟩,
    ((2 : ℝ) - 1 / (3 : ℝ)) • u, Set.mem_smul_set.mpr ⟨u, hu_simp, rfl⟩, ?_⟩
  ext i
  fin_cases i
  · simp [y, u, e15, e41, exp54]
    norm_num
  · simp [y, u, e15, e41, exp54]
    norm_num

/-- Witness for the minimal-generator discrepancy on `I = (X_1^3, X_1^2 X_2^5, X_0^2 X_1^2,
X_0^2 X_2^3)` in `MvPolynomial (Fin 3) ℚ` at `r = 1`: `(3, 0, 3)` is not a minimal monomial
generator of `realPower I 1`, whereas `(1, 1, 4)` is. -/
theorem ex_4_10_fig_vs_text_discrepancy :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {X 1 ^ 3, X 1 ^ 2 * X 2 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 3}
    let exp303 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 0, 3]
    let exp114 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 4]
    IsMonomialIdeal I ∧
      exp303 ∉ minimalMonomialFinset (realPower I 1) ∧
      exp114 ∈ minimalMonomialFinset (realPower I 1) := by
  intro I exp303 exp114
  let e030 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 3, 0]
  let e025 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2, 5]
  let e220 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 0]
  let e203 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0, 3]
  have hg1 : (X 1 ^ 3 : MvPolynomial (Fin 3) ℚ) = monomial e030 (1 : ℚ) := by
    rw [X_pow_eq_monomial]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e030]
  have hg2 : (X 1 ^ 2 * X 2 ^ 5 : MvPolynomial (Fin 3) ℚ) = monomial e025 (1 : ℚ) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e025]
  have hg3 : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = monomial e220 (1 : ℚ) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e220]
  have hg4 : (X 0 ^ 2 * X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) = monomial e203 (1 : ℚ) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    refine congrArg (fun α ↦ monomial α (1 : ℚ)) (Finsupp.ext fun i ↦ ?_)
    fin_cases i <;> simp [e203]
  let S : Set (Fin 3 →₀ ℕ) := {e030, e025, e220, e203}
  have hI_eq : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' S) := by
    dsimp only [I, S]
    rw [hg1, hg2, hg3, hg4]
    congr 1
    ext p
    simp
  have hI : IsMonomialIdeal I := hI_eq ▸ isMonomialIdeal_span_monomial_image S
  have he025_I : monomial e025 (1 : ℚ) ∈ I := by
    rw [hI_eq]
    exact Ideal.subset_span ⟨e025, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩
  have he203_I : monomial e203 (1 : ℚ) ∈ I := by
    rw [hI_eq]
    exact Ideal.subset_span ⟨e203, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ rfl)), rfl⟩
  have he203_np : expToReal e203 ∈ newtonPolyhedron I :=
    expToReal_mem_newtonPolyhedron (mem_monomialUpperSet_iff.mpr he203_I)
  have he025_np : expToReal e025 ∈ newtonPolyhedron I :=
    expToReal_mem_newtonPolyhedron (mem_monomialUpperSet_iff.mpr he025_I)
  refine ⟨hI, ?_, ?_⟩
  · intro h303
    rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff] at h303
    have he203_rp : e203 ∈ monomialUpperSet (realPower I 1) := by
      rw [mem_monomialUpperSet_realPower_iff_of_pos one_pos, one_smul]
      exact he203_np
    have hle_23 : e203 ≤ exp303 := by
      intro i
      fin_cases i <;> simp [e203, exp303]
    have hle_32 : exp303 ≤ e203 := h303.2 he203_rp hle_23
    have h0 := hle_32 0
    simp [exp303, e203] at h0
  · rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
    have he114_np : expToReal exp114 ∈ newtonPolyhedron I := by
      have hmid : expToReal exp114 =
          (1 / 2 : ℝ) • expToReal e025 + (1 / 2 : ℝ) • expToReal e203 := by
        ext i
        fin_cases i <;> simp [exp114, e025, e203]; norm_num
      rw [hmid]
      exact (convex_newtonPolyhedron I) he025_np he203_np
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(mem_monomialUpperSet_realPower_iff_of_pos one_pos).mpr
        (by simpa [one_smul] using he114_np), fun β hβ_rp hβ_le ↦ ?_⟩
    change β ∈ monomialUpperSet (realPower I 1) at hβ_rp
    rw [mem_monomialUpperSet_realPower_iff_of_pos one_pos, one_smul, hI_eq] at hβ_rp
    have hlin1 := linear_le_of_mem_newtonPolyhedron (w := ![1, 1, 0]) (c := 2)
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun α hα ↦ by
        rcases hα with rfl | rfl | rfl | rfl <;>
          simp [Fin.sum_univ_three, e030, e025, e220, e203]; norm_num)
      hβ_rp
    have hlin2 := linear_le_of_mem_newtonPolyhedron (w := ![6, 5, 1]) (c := 15)
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun α hα ↦ by
        rcases hα with rfl | rfl | rfl | rfl <;>
          simp [Fin.sum_univ_three, e030, e025, e220, e203] <;> norm_num)
      hβ_rp
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, expToReal_apply, one_mul, zero_mul, add_zero]
      at hlin1 hlin2
    have h0_le : β 0 ≤ 1 := by simpa [exp114] using hβ_le 0
    have h1_le : β 1 ≤ 1 := by simpa [exp114] using hβ_le 1
    have h2_le : β 2 ≤ 4 := by simpa [exp114] using hβ_le 2
    have hnat1 : 2 ≤ β 0 + β 1 := by exact_mod_cast hlin1
    have hnat2 : 15 ≤ 6 * β 0 + 5 * β 1 + β 2 := by exact_mod_cast hlin2
    have h0_ge : exp114 0 ≤ β 0 := by change 1 ≤ β 0; omega
    have h1_ge : exp114 1 ≤ β 1 := by change 1 ≤ β 1; omega
    have h2_ge : exp114 2 ≤ β 2 := by change 4 ≤ β 2; omega
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h0_ge
    · exact h1_ge
    · exact h2_ge

/-- Counterexample showing non-increasing convergence to `r` is insufficient without strict
inequality `r < t n`: for `I = Ideal.span {X 0}` in `MvPolynomial (Fin 1) ℚ` and `t n = 1`, `t`
is antitone, nonnegative, and tends to `1`, yet `realPower I (t n) ≠ realPowerGt I 1`. -/
theorem prop_5_2_counterexample_constant_seq :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0}
    let t : ℕ → ℝ := fun _ ↦ 1
    IsMonomialIdeal I ∧ Antitone t ∧ (∀ n, 0 ≤ t n) ∧
      Filter.Tendsto t Filter.atTop (nhds 1) ∧
      ∀ n, realPower I (t n) ≠ realPowerGt I 1 := by
  intro I t
  have hI : IsMonomialIdeal I := by
    change IsMonomialIdeal (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ))
    rw [span_X_zero_eq_span_monomial]
    exact isMonomialIdeal_span_monomial_image _
  refine ⟨hI, fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one, tendsto_const_nhds, fun n heq ↦ ?_⟩
  have hX_mem : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ) ∈ realPower I (t n) := by
    rw [monomial_one_mem_realPower_iff_of_pos one_pos, one_smul]
    refine expToReal_mem_newtonPolyhedron (mem_monomialUpperSet_iff.mpr ?_)
    have hX : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ) = X 0 := by
      rw [← pow_one (X 0 : MvPolynomial (Fin 1) ℚ), X_pow_eq_monomial]
    rw [hX]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [heq, monomial_one_mem_realPowerGt_iff zero_le_one] at hX_mem
  obtain ⟨s, hs_gt, x, hx_np, hxs⟩ := hX_mem
  change x ∈ newtonPolyhedron (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) at hx_np
  rw [span_X_zero_eq_span_monomial] at hx_np
  have hx0_ge : 1 ≤ x 0 := by
    have h := linear_le_of_mem_newtonPolyhedron (w := fun _ ↦ 1) (c := 1) (fun _ ↦ zero_le_one)
      (fun α hα ↦ by
        rw [Set.mem_singleton_iff.mp hα]
        simp)
      hx_np
    simpa using h
  have hxs0 := congrFun hxs 0
  simp only [Pi.smul_apply, smul_eq_mul, expToReal_apply, Finsupp.single_eq_same,
    Nat.cast_one] at hxs0
  nlinarith

/-- Counterexample showing `0` is not a jumping number for `⊥` or `⊤` in
`MvPolynomial (Fin 1) ℚ`. -/
theorem ex_5_4_counterexample_bot_top :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    let J : Ideal (MvPolynomial (Fin 1) ℚ) := ⊤
    IsMonomialIdeal I ∧ ¬ IsJumpingNumber I 0 ∧
      IsMonomialIdeal J ∧ ¬ IsJumpingNumber J 0 := by
  refine ⟨isMonomialIdeal_bot, ?_, isMonomialIdeal_top, ?_⟩
  · intro h
    rw [← mem_jumpingNumbers_iff, jumpingNumbers_bot] at h
    exact h
  · intro h
    rw [← mem_jumpingNumbers_iff, jumpingNumbers_top] at h
    exact h

/-- Counterexample showing the half-space scaling formula fails at `r = 0`: for
`I = Ideal.span {X 0}` in `MvPolynomial (Fin 1) ℚ` with `A = (1)` and `c = (1)`, `(A, c)` is a
nonnegative matrix presentation of `NP(I)`, yet `0 • NP(I) = {0}` differs from
`{x ∈ ℝ₊^1 | A x ≥ 0} = ℝ₊^1`. -/
theorem eq_5_1_counterexample_zero_scale :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0}
    let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of (fun _ _ : Fin 1 ↦ 1)
    let c : Fin 1 → ℕ := fun _ : Fin 1 ↦ 1
    IsMonomialIdeal I ∧ IsNonnegMatrixPresentation I A c ∧
      (0 : ℝ) • newtonPolyhedron I ≠
        {x ∈ nonnegOrthant 1 |
          ∀ i : Fin 1, (0 : ℝ) * (c i : ℝ) ≤ (fun j ↦ (A i j : ℝ)) ⬝ᵥ x} := by
  intro I A c
  have hI : IsMonomialIdeal I := by
    change IsMonomialIdeal (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ))
    rw [span_X_zero_eq_span_monomial]
    exact isMonomialIdeal_span_monomial_image _
  have hpres : IsNonnegMatrixPresentation I A c := by
    rw [isNonnegMatrixPresentation_iff]
    ext x
    constructor
    · intro hx
      refine ⟨newtonPolyhedron_subset_nonnegOrthant I hx, fun i ↦ ?_⟩
      fin_cases i
      change x ∈ newtonPolyhedron (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 1) ℚ)) at hx
      rw [span_X_zero_eq_span_monomial] at hx
      have hx0 := linear_le_of_mem_newtonPolyhedron (w := fun _ ↦ 1) (c := 1)
        (fun _ ↦ zero_le_one) (fun α hα ↦ by rw [Set.mem_singleton_iff.mp hα]; simp) hx
      simpa [A, c, dotProduct] using hx0
    · rintro ⟨_, hx⟩
      have hx0 : 1 ≤ x 0 := by simpa [A, c, dotProduct] using hx 0
      have h1_np : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ newtonPolyhedron I := by
        have hX : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ) ∈ I := by
          have heq : monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ) = X 0 := by
            rw [← pow_one (X 0 : MvPolynomial (Fin 1) ℚ), X_pow_eq_monomial]
          rw [heq]
          exact Ideal.subset_span (Set.mem_singleton _)
        have hexp := expToReal_mem_newtonPolyhedron (mem_monomialUpperSet_iff.mpr hX)
        convert hexp using 1
        ext i
        fin_cases i
        simp
      exact newtonPolyhedron_upward_closed h1_np fun i ↦ by fin_cases i; exact hx0
  refine ⟨hI, hpres, fun heq ↦ ?_⟩
  have h1_mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      {x ∈ nonnegOrthant 1 | ∀ i : Fin 1, (0 : ℝ) * (c i : ℝ) ≤ (fun j ↦ (A i j : ℝ)) ⬝ᵥ x} :=
    ⟨mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one, fun _ ↦ by simp [A, c, dotProduct]⟩
  rw [← heq] at h1_mem
  obtain ⟨y, _, hy⟩ := h1_mem
  have h01 := congrFun hy 0
  simp at h01

/-- Counterexample showing Proposition 5.8 (`\label{lem:jumpHalfSpaces}`, `\label{eq:jumpsystem}`,
`main.tex:1376-1391`) requires `I ≠ ⊥` and nonempty facets at `r = 0`: for `I = ⊥` in
`MvPolynomial (Fin 1) ℚ` with `A = !![1; 0]` and `c = ![1, 1]`, `(A, c)` is a nonnegative matrix
presentation of `NP(⊥) = ∅` with `0 • F_i = ∅` for all `i`, and `0` is not a jumping number of
`⊥`, yet `α = 0` solves system `(5.3)` for `i = 0` (`c 0 = 1 ≠ 0`). -/
theorem prop_5_8_counterexample_bot_zero :
    let I : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    let A : Matrix (Fin 2) (Fin 1) ℕ := !![1; 0]
    let c : Fin 2 → ℕ := ![1, 1]
    IsMonomialIdeal I ∧ IsNonnegMatrixPresentation I A c ∧
      ¬ IsJumpingNumber I 0 ∧
      (∀ i : Fin 2, c i ≠ 0 →
        ∀ α : Fin 1 →₀ ℕ, expToReal α ∉ (0 : ℝ) • newtonFacet A c i) ∧
      (∃ i : Fin 2, c i ≠ 0 ∧ ∃ α : Fin 1 →₀ ℕ,
        (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = (0 : ℝ) * (c i : ℝ) ∧
          ∀ j : Fin 2, j ≠ i →
            (0 : ℝ) * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α) := by
  intro I A c
  have hpres : IsNonnegMatrixPresentation I A c := by
    rw [isNonnegMatrixPresentation_iff, show I = ⊥ from rfl, newtonPolyhedron_bot]
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_sep_iff, false_iff, not_and]
    intro _ hAx
    have h1 := hAx 1
    simp [A, c, dotProduct] at h1
    norm_num at h1
  have hjump0 : ¬ IsJumpingNumber I 0 := by
    intro h
    rw [← mem_jumpingNumbers_iff, show I = ⊥ from rfl, jumpingNumbers_bot] at h
    exact h
  refine ⟨isMonomialIdeal_bot, hpres, hjump0, ?_, ?_⟩
  · rintro i _ α ⟨y, hy, _⟩
    have h1 := (mem_newtonFacet_iff.mp hy).2.2 1
    simp [A, c, dotProduct] at h1
    norm_num at h1
  · refine ⟨0, by simp [c], 0, ?_, fun j _ ↦ ?_⟩
    · simp [A, c, dotProduct]
    · simp [A, c, dotProduct]

/-- Counterexamples on `⊥` and `⊤` in `MvPolynomial (Fin 1) ℚ` showing that neither has any
rational jumping numbers, and that the origin is an extreme point of `NP(⊤)` with `gcd = 0` whose
reciprocal ratio is not a jumping number. -/
theorem thm_5_9_counterexamples_bot_top :
    let I_top : Ideal (MvPolynomial (Fin 1) ℚ) := ⊤
    let I_bot : Ideal (MvPolynomial (Fin 1) ℚ) := ⊥
    (∀ q : ℚ, ¬ IsJumpingNumber I_bot (q : ℝ)) ∧
      (∀ q : ℚ, ¬ IsJumpingNumber I_top (q : ℝ)) ∧
      (0 : Fin 1 → ℝ) ∈ Set.extremePoints ℝ (newtonPolyhedron I_top) ∧
      rowFinsetGcd (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 ∧
      ¬ IsJumpingNumber I_top ((1 : ℝ) / rowFinsetGcd (fun _ : Fin 1 ↦ (0 : ℕ))) := by
  intro I_top I_bot
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [← mem_jumpingNumbers_iff, jumpingNumbers_bot] at hq
    exact hq
  · intro q hq
    rw [← mem_jumpingNumbers_iff, jumpingNumbers_top] at hq
    exact hq
  · rw [newtonPolyhedron_top]
    refine ⟨zero_mem_nonnegOrthant 1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, _, hab⟩ := hseg
    have hab0 := congrFun hab 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hab0
    have hx1_nonneg : 0 ≤ x₁ 0 := mem_nonnegOrthant_iff.mp hx₁ 0
    have hx2_nonneg : 0 ≤ x₂ 0 := mem_nonnegOrthant_iff.mp hx₂ 0
    have ha0 : a * x₁ 0 = 0 := by nlinarith
    have hx1_0 : x₁ 0 = 0 := (mul_eq_zero.mp ha0).resolve_left ha.ne'
    ext i
    fin_cases i
    exact hx1_0
  · simp [rowFinsetGcd_def]
  · intro h
    rw [← mem_jumpingNumbers_iff, jumpingNumbers_top] at h
    exact h

end Counterexamples

end Papers.arxiv_2101_10462
