module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Rueda Zoca, "A characterisation of
   $L_1$-preduals in terms of extending Lipschitz maps", arXiv:2104.06738,
   https://arxiv.org/abs/2104.06738. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06738.BridgesAndWitnesses

import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Errata Counterexamples on $\ell_1^3(\mathbb{R})$ for Fixed-$\varepsilon$ Statements

This module provides standard Lean axioms compiling counterexamples witnessing the two errata in
Section 3
of Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz maps*
(`main.tex`, lines 252–306).

In the source paper, the $\varepsilon$-finite extension property is introduced for a given
$\varepsilon$, and Proposition 3.2 and Theorem 3.4 are literally phrased as
implications from "the $\varepsilon$-finite extension property" rather than from the
$\forall \varepsilon > 0$ almost finite extension property (which is what the proofs use).
When a single $\varepsilon > 0$ is fixed (here $\varepsilon = 2$), both literal fixed-$\varepsilon$
and existential-$\varepsilon$ statements fail on $X = \ell_1^3(\mathbb{R})$
(`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`):

1. By coordinatewise McShane--Whitney extension and summation across the `3` coordinates,
   $\ell_1^3(\mathbb{R})$ satisfies `HasEpsilonFiniteExtensionProperty.{0, v} _ 2` for every
   domain universe `v`.
2. Yet its bidual `StrongDual ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))` fails the
   `4`-to-`5`-point norm-preserving extension property (and hence fails the `0`-finite extension
   property), using the `5`-point cube-with-center metric space in `Fin 3 → ℝ`.
3. Moreover, $\ell_1^3(\mathbb{R})$ is *not* an $L_1$-predual (`¬ IsL1Predual _`), proved
   directly under standard Lean axioms via sign functionals in its dual and
   disjointness in $L_1(\mu)$.

## Main declarations

* `Papers.arxiv_2104_06738.piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two`:
  $\ell_1^3(\mathbb{R})$ satisfies `HasEpsilonFiniteExtensionProperty.{0, v} _ 2` for every domain
  universe `v`.
* `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasZeroFiniteFourPointExtensionProperty`:
  the bidual of $\ell_1^3(\mathbb{R})$ fails `HasZeroFiniteFourPointExtensionProperty.{0, v}` for
  every `v`.
* `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero`:
  the bidual of $\ell_1^3(\mathbb{R})$ fails `HasEpsilonFiniteExtensionProperty.{0, v} _ 0` for
  every `v`.
* `Papers.arxiv_2104_06738.piLp_one_fin3_not_isL1Predual`: proof (under standard Lean axioms)
  that $\ell_1^3(\mathbb{R})$ is not an $L_1$-predual.
* `Papers.arxiv_2104_06738.erratum_prop_bidual_fixed_epsilon_counterexample`: combined
  counterexample to the fixed-$\varepsilon$ reading of Proposition 3.2 at $\varepsilon = 2$.
* `Papers.arxiv_2104_06738.erratum_theo_condinece_fixed_epsilon_counterexample`:
  combined counterexample to the fixed-$\varepsilon$ reading of Theorem 3.4 at
  $\varepsilon = 2$.
* `Papers.arxiv_2104_06738.not_prop_bidual_existential_epsilon`: universal refutation of the
  existential-$\varepsilon$ reading of Proposition 3.2 across Banach spaces `X : Type`.
* `Papers.arxiv_2104_06738.not_theo_condinece_existential_epsilon`: universal refutation of the
  existential-$\varepsilon$ reading of Theorem 3.4 across Banach spaces `X : Type`.

## Source correspondence

* Proposition 3.2 (`main.tex` lines 258–260) —
  `Papers.arxiv_2104_06738.piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two`,
  `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasZeroFiniteFourPointExtensionProperty`,
  `Papers.arxiv_2104_06738.piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero`,
  `Papers.arxiv_2104_06738.erratum_prop_bidual_fixed_epsilon_counterexample`,
  `Papers.arxiv_2104_06738.not_prop_bidual_existential_epsilon`.
* Theorem 3.4 (`main.tex` lines 293–295) —
  `Papers.arxiv_2104_06738.piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two`,
  `Papers.arxiv_2104_06738.piLp_one_fin3_not_isL1Predual`,
  `Papers.arxiv_2104_06738.erratum_theo_condinece_fixed_epsilon_counterexample`,
  `Papers.arxiv_2104_06738.not_theo_condinece_existential_epsilon`.

## Implementation notes

* Fixed-$\varepsilon$ statement discrepancy in Proposition 3.2 (`main.tex` line 259) and
  Theorem 3.4 (`main.tex` line 294): both statements require the
  $\forall \varepsilon > 0$ property `HasAlmostFiniteExtensionProperty` (used in their proofs at
  lines 263 and 271) rather than `HasEpsilonFiniteExtensionProperty X ε` for a fixed `ε > 0`;
  at `ε = 2`, `PiLp 1 (fun _ : Fin 3 ↦ ℝ)` satisfies `HasEpsilonFiniteExtensionProperty.{0, v} _ 2`
  while both conclusions fail. See `README.md` (`## Formalization Notes`) for full details.
-/

public section

open MeasureTheory Metric Set
open scoped BigOperators Finset

universe v

namespace Papers.arxiv_2104_06738

open NormedSpace PaperLib.Analysis.Normed.L1Predual

section FivePointAndDualHelpers

private def fivePointVec : Fin 5 → (Fin 3 → ℝ)
  | 0 => ![1, -1, -1]
  | 1 => ![-1, 1, -1]
  | 2 => ![-1, -1, 1]
  | 3 => ![1, 1, 1]
  | 4 => ![0, 0, 0]

private lemma dist_fin3_eq {u v : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ k : Fin 3, |u k - v k| ≤ r) (hex : ∃ k : Fin 3, |u k - v k| = r) :
    dist u v = r := by
  rw [dist_eq_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun k ↦ ?_) ?_
  · simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle k
  · rcases hex with ⟨k, hk⟩
    calc r
      _ = ‖(u - v) k‖ := by simp only [Pi.sub_apply, Real.norm_eq_abs, hk]
      _ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) k

private lemma dist_fivePointVec_castSucc {i j : Fin 4} (hij : i ≠ j) :
    dist (fivePointVec i.castSucc) (fivePointVec j.castSucc) = 2 := by
  refine dist_fin3_eq (by norm_num) (fun k ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fivePointVec]
  · by_contra hno
    push Not at hno
    have h0 := hno 0
    have h1 := hno 1
    fin_cases i <;> fin_cases j <;> norm_num [fivePointVec] at *

private lemma dist_fivePointVec_four (i : Fin 4) :
    dist (fivePointVec 4) (fivePointVec i.castSucc) = 1 := by
  refine dist_fin3_eq zero_le_one (fun k ↦ ?_) ⟨0, ?_⟩
  · fin_cases i <;> fin_cases k <;> norm_num [fivePointVec]
  · fin_cases i <;> norm_num [fivePointVec]

private lemma fivePointVec_injective : Function.Injective fivePointVec := by
  intro i j hij
  by_contra hne
  have hd0 : dist (fivePointVec i) (fivePointVec j) = 0 := by simp [hij]
  have hdpos : 0 < dist (fivePointVec i) (fivePointVec j) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · have hij' : i' ≠ j' := fun h ↦ hne (congrArg Fin.castSucc h)
      rw [dist_fivePointVec_castSucc hij']
      norm_num
    · rw [dist_comm]
      change 0 < dist (fivePointVec 4) (fivePointVec i'.castSucc)
      rw [dist_fivePointVec_four i']
      exact zero_lt_one
    · change 0 < dist (fivePointVec 4) (fivePointVec j'.castSucc)
      rw [dist_fivePointVec_four j']
      exact zero_lt_one
    · exact absurd rfl hne
  linarith

private noncomputable def unitVec : Fin 3 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  | 0 => WithLp.toLp 1 ![1, 0, 0]
  | 1 => WithLp.toLp 1 ![0, 1, 0]
  | 2 => WithLp.toLp 1 ![0, 0, 1]

private lemma norm_unitVec (k : Fin 3) : ‖unitVec k‖ = 1 := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  fin_cases k <;> norm_num [unitVec]

private noncomputable def fourCornerVec : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
  | 0 => WithLp.toLp 1 ![1, 0, 0]
  | 1 => WithLp.toLp 1 ![0, 1, 0]
  | 2 => WithLp.toLp 1 ![0, 0, 1]
  | 3 => WithLp.toLp 1 ![1, 1, 1]

private lemma dist_fourCornerVec_le_two (i j : Fin 4) :
    dist (fourCornerVec i) (fourCornerVec j) ≤ 2 := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [fourCornerVec, Real.dist_eq]

private noncomputable def cubeDual (i : Fin 4) :
    StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ k : Fin 3, fivePointVec i.castSucc k * u.ofLp k
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring }
    1
    (fun u ↦ by
      have hle : |∑ k : Fin 3, fivePointVec i.castSucc k * u.ofLp k| ≤
          ∑ k : Fin 3, |fivePointVec i.castSucc k * u.ofLp k| :=
        Finset.abs_sum_le_sum_abs _ _
      have hcoord : ∀ k : Fin 3, |fivePointVec i.castSucc k| = 1 := by
        intro k
        fin_cases i <;> fin_cases k <;> norm_num [fivePointVec]
      have hsum : ∑ k : Fin 3, |fivePointVec i.castSucc k * u.ofLp k| = ‖u‖ := by
        rw [PiLp.norm_eq_of_L1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, hcoord k, one_mul, Real.norm_eq_abs]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        hle.trans_eq hsum)

private lemma cubeDual_apply (i : Fin 4) (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    cubeDual i u = ∑ k : Fin 3, fivePointVec i.castSucc k * u.ofLp k :=
  rfl

private lemma cubeDual_sum : cubeDual 0 + cubeDual 1 + cubeDual 2 + cubeDual 3 = 0 := by
  ext u
  simp only [add_apply, zero_apply, cubeDual_apply, Fin.sum_univ_three]
  norm_num [fivePointVec]
  ring

private lemma norm_cubeDual_le (i : Fin 4) : ‖cubeDual i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_cubeDual (i : Fin 4) : ‖cubeDual i‖ = 1 := by
  refine le_antisymm (norm_cubeDual_le i) ?_
  have hval : |cubeDual i (unitVec 0)| = 1 := by
    rw [cubeDual_apply, Fin.sum_univ_three]
    fin_cases i <;> norm_num [fivePointVec, unitVec]
  have hle := (cubeDual i).le_opNorm (unitVec 0)
  rwa [Real.norm_eq_abs, hval, norm_unitVec 0, mul_one] at hle

private lemma norm_cubeDual_add {i j : Fin 4} (hij : i ≠ j) :
    ‖cubeDual i + cubeDual j‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_cubeDual i, norm_cubeDual j]
    norm_num
  · have hex : ∃ k : Fin 3, |(cubeDual i + cubeDual j) (unitVec k)| = 2 := by
      by_contra hno
      push Not at hno
      have h0 := hno 0
      have h1 := hno 1
      have h2 := hno 2
      simp only [add_apply, cubeDual_apply, Fin.sum_univ_three] at h0 h1 h2
      fin_cases i <;> fin_cases j <;> norm_num [fivePointVec, unitVec] at *
    rcases hex with ⟨k, hk⟩
    have hle := (cubeDual i + cubeDual j).le_opNorm (unitVec k)
    rwa [Real.norm_eq_abs, hk, norm_unitVec k, mul_one] at hle

private lemma norm_cubeDual_sub {i j : Fin 4} (hij : i ≠ j) :
    ‖cubeDual i - cubeDual j‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_cubeDual i, norm_cubeDual j]
    norm_num
  · have hex : ∃ k : Fin 3, |(cubeDual i - cubeDual j) (unitVec k)| = 2 := by
      by_contra hno
      push Not at hno
      have h0 := hno 0
      have h1 := hno 1
      simp only [sub_apply, cubeDual_apply, Fin.sum_univ_three] at h0 h1
      fin_cases i <;> fin_cases j <;> norm_num [fivePointVec, unitVec] at *
    rcases hex with ⟨k, hk⟩
    have hle := (cubeDual i - cubeDual j).le_opNorm (unitVec k)
    rwa [Real.norm_eq_abs, hk, norm_unitVec k, mul_one] at hle

private lemma l1_integral_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (h : Lp ℝ 1 μ) (hh : 0 ≤ h) : L1.integral h = ‖h‖ := by
  have hh_ae : 0 ≤ᵐ[μ] h := (Lp.coeFn_nonneg h).mpr hh
  have hpos : Lp.posPart h = h := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_posPart h, hh_ae] with a ha hha
    rw [ha]
    exact max_eq_left hha
  have hneg : Lp.negPart h = 0 := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [Lp.coeFn_negPart_eq_max h, hh_ae, Lp.coeFn_zero ℝ 1 μ] with a ha hha h0
    rw [ha, h0, Pi.zero_apply]
    exact max_eq_right (neg_nonpos.mpr hha)
  rw [L1.integral_eq_norm_posPart_sub, hpos, hneg, norm_zero, sub_zero]

private lemma real_two_abs_sub_eq (x y : ℝ) :
    2 * (|x| + |y|) - |x + y| - |x - y| = 2 * min |x| |y| := by
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rcases abs_cases (x + y) with ⟨hxy, _⟩ | ⟨hxy, _⟩ <;>
    rcases abs_cases (x - y) with ⟨hxy', _⟩ | ⟨hxy', _⟩ <;>
    simp only [hx, hy, hxy, hxy', min_def] <;>
    split_ifs <;> linarith

end FivePointAndDualHelpers

section ErrataCounterexamples

/-- Standard Lean axioms positive witness: $\ell_1^3(\mathbb{R})$ (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`)
  satisfies
the `2`-finite extension property for every domain universe `v`, obtained by extending each of the
three coordinates sharply via McShane--Whitney extension. -/
theorem piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two :
    HasEpsilonFiniteExtensionProperty.{0, v} (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 2 := by
  intro M _ _ N f hf
  have hcoord_le : ∀ (i : Fin 3) (x y : N),
      dist ((f x).ofLp i) ((f y).ofLp i) ≤ Metric.lipschitzSeminorm f * dist x y := by
    intro i x y
    have hi : dist ((f x).ofLp i) ((f y).ofLp i) ≤ dist (f x) (f y) := by
      rw [PiLp.dist_eq_of_L1]
      exact Finset.single_le_sum (fun j _ ↦ dist_nonneg) (Finset.mem_univ i)
    exact hi.trans (Metric.dist_le_lipschitzSeminorm_mul_dist hf x y)
  have hcoord_lip : ∀ i : Fin 3, Metric.IsLipschitz (fun x : N ↦ (f x).ofLp i) := fun i ↦
    Metric.isLipschitz_iff_exists_real.mpr
      ⟨Metric.lipschitzSeminorm f, Metric.lipschitzSeminorm_nonneg f, hcoord_le i⟩
  have hcoord_semi : ∀ i : Fin 3,
      Metric.lipschitzSeminorm (fun x : N ↦ (f x).ofLp i) ≤ Metric.lipschitzSeminorm f :=
    fun i ↦ Metric.lipschitzSeminorm_le_of_forall (Metric.lipschitzSeminorm_nonneg f) (hcoord_le i)
  have hext : ∀ i : Fin 3, ∃ Fᵢ : M → ℝ,
      Metric.IsLipschitz Fᵢ ∧
      Metric.lipschitzSeminorm Fᵢ = Metric.lipschitzSeminorm (fun x : N ↦ (f x).ofLp i) ∧
      ∀ x : N, Fᵢ x = (f x).ofLp i :=
    fun i ↦ (hcoord_lip i).exists_extension_lipschitzSeminorm_eq
  choose Fcoord hFLip hFSemi hFExt using hext
  let F : M → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun m ↦ WithLp.toLp 1 (fun i ↦ Fcoord i m)
  have hF_bound :
      ∀ x y : M, dist (F x) (F y) ≤ (1 + 2) * Metric.lipschitzSeminorm f * dist x y := by
    intro x y
    rw [PiLp.dist_eq_of_L1]
    have hterm : ∀ i : Fin 3, dist (Fcoord i x) (Fcoord i y) ≤
        Metric.lipschitzSeminorm f * dist x y := by
      intro i
      have h1 := Metric.dist_le_lipschitzSeminorm_mul_dist (hFLip i) x y
      rw [hFSemi i] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hcoord_semi i) dist_nonneg)
    calc ∑ i : Fin 3, dist ((F x).ofLp i) ((F y).ofLp i)
      _ = ∑ i : Fin 3, dist (Fcoord i x) (Fcoord i y) := rfl
      _ ≤ ∑ _i : Fin 3, Metric.lipschitzSeminorm f * dist x y :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 + 2) * Metric.lipschitzSeminorm f * dist x y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hF_nonneg : 0 ≤ (1 + 2) * Metric.lipschitzSeminorm f :=
    mul_nonneg (by norm_num) (Metric.lipschitzSeminorm_nonneg f)
  refine ⟨F, Metric.isLipschitz_iff_exists_real.mpr ⟨_, hF_nonneg, hF_bound⟩, fun x ↦ ?_, ?_⟩
  · apply PiLp.ext
    intro i
    exact hFExt i x
  · exact Metric.lipschitzSeminorm_le_of_forall hF_nonneg hF_bound

/-- Standard Lean axioms negative witness: the bidual of $\ell_1^3(\mathbb{R})$ fails the
`4`-to-`5`-point norm-preserving extension property for every domain universe `v`. -/
theorem piLp_one_fin3_doubleDual_not_hasZeroFiniteFourPointExtensionProperty :
    ¬ HasZeroFiniteFourPointExtensionProperty.{0, v}
        (StrongDual ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))) := by
  rw [hasZeroFiniteFourPointExtensionProperty_univ_iff.{0, v, 0}]
  intro h
  let M₀ : Set (Fin 3 → ℝ) := range fivePointVec
  let eM : Fin 5 ≃ ↥M₀ := Equiv.ofInjective fivePointVec fivePointVec_injective
  let N₀ : Set ↥M₀ := range (fun i : Fin 4 ↦ eM i.castSucc)
  have hinjN : Function.Injective (fun i : Fin 4 ↦ eM i.castSucc) :=
    eM.injective.comp (Fin.castSucc_injective 4)
  let eN : Fin 4 ≃ ↥N₀ := Equiv.ofInjective (fun i : Fin 4 ↦ eM i.castSucc) hinjN
  have hNcard : N₀.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr eN.symm).trans (Nat.card_fin 4)
  have hMcard : Nat.card ↥M₀ = 5 := (Nat.card_congr eM.symm).trans (Nat.card_fin 5)
  let J := inclusionInDoubleDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))
  let f : ↥N₀ → StrongDual ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :=
    fun x ↦ J (fourCornerVec (eN.symm x))
  have hf_bound : ∀ x y : ↥N₀, dist (f x) (f y) ≤ 1 * dist x y := by
    intro x y
    obtain ⟨i, rfl⟩ := eN.surjective x
    obtain ⟨j, rfl⟩ := eN.surjective y
    simp only [f, eN.symm_apply_apply, one_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hdN : dist (eN i) (eN j) = 2 := by
        change dist (fivePointVec i.castSucc) (fivePointVec j.castSucc) = 2
        exact dist_fivePointVec_castSucc hij
      rw [hdN]
      simp only [dist_eq_norm, ← map_sub]
      exact (double_dual_bound ℝ _ _).trans (by
        rw [← dist_eq_norm]
        exact dist_fourCornerVec_le_two i j)
  have hfLip : Metric.IsLipschitz f :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, hf_bound⟩
  have hfSemi : Metric.lipschitzSeminorm f ≤ 1 :=
    Metric.lipschitzSeminorm_le_of_forall zero_le_one hf_bound
  obtain ⟨F, hFLip, hFExt, hFSemi⟩ := h ↥M₀ N₀ hNcard hMcard f hfLip
  let z := F (eM 4)
  have hz_dist : ∀ k : Fin 4, ‖z - J (fourCornerVec k)‖ ≤ 1 := by
    intro k
    have hFk : F (eM k.castSucc) = J (fourCornerVec k) := by
      have hco : ((eN k : ↥N₀) : ↥M₀) = eM k.castSucc :=
        congrArg Subtype.val (Equiv.ofInjective_apply _ hinjN k)
      have hval : f (eN k) = J (fourCornerVec k) := by
        simp only [f, eN.symm_apply_apply]
      rw [← hco, hFExt (eN k), hval]
    have hd1 : dist (eM 4) (eM k.castSucc) = 1 := dist_fivePointVec_four k
    calc ‖z - J (fourCornerVec k)‖
      _ = dist (F (eM 4)) (F (eM k.castSucc)) := by simp only [z, dist_eq_norm, hFk]
      _ ≤ Metric.lipschitzSeminorm F * dist (eM 4) (eM k.castSucc) :=
        Metric.dist_le_lipschitzSeminorm_mul_dist hFLip (eM 4) (eM k.castSucc)
      _ = Metric.lipschitzSeminorm f := by rw [hd1, mul_one, hFSemi]
      _ ≤ 1 := hfSemi
  have hz_eval : ∀ k : Fin 4, |z (cubeDual k) - cubeDual k (fourCornerVec k)| ≤ 1 := by
    intro k
    have h1 : |(z - J (fourCornerVec k)) (cubeDual k)| ≤
        ‖z - J (fourCornerVec k)‖ * ‖cubeDual k‖ := by
      simpa only [Real.norm_eq_abs] using (z - J (fourCornerVec k)).le_opNorm (cubeDual k)
    have h2 : (z - J (fourCornerVec k)) (cubeDual k) =
        z (cubeDual k) - cubeDual k (fourCornerVec k) := by
      simp [J]
    rw [← h2]
    exact h1.trans (by
      calc ‖z - J (fourCornerVec k)‖ * ‖cubeDual k‖
        _ ≤ 1 * 1 := mul_le_mul (hz_dist k) (norm_cubeDual_le k) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hw0 : cubeDual 0 (fourCornerVec 0) = 1 := by
    rw [cubeDual_apply, Fin.sum_univ_three]
    norm_num [fivePointVec, fourCornerVec]
  have hw1 : cubeDual 1 (fourCornerVec 1) = 1 := by
    rw [cubeDual_apply, Fin.sum_univ_three]
    norm_num [fivePointVec, fourCornerVec]
  have hw2 : cubeDual 2 (fourCornerVec 2) = 1 := by
    rw [cubeDual_apply, Fin.sum_univ_three]
    norm_num [fivePointVec, fourCornerVec]
  have hw3 : cubeDual 3 (fourCornerVec 3) = 3 := by
    rw [cubeDual_apply, Fin.sum_univ_three]
    norm_num [fivePointVec, fourCornerVec]
  have hz0 : 0 ≤ z (cubeDual 0) := by
    have h := hz_eval 0
    rw [hw0, abs_sub_le_iff] at h
    linarith
  have hz1 : 0 ≤ z (cubeDual 1) := by
    have h := hz_eval 1
    rw [hw1, abs_sub_le_iff] at h
    linarith
  have hz2 : 0 ≤ z (cubeDual 2) := by
    have h := hz_eval 2
    rw [hw2, abs_sub_le_iff] at h
    linarith
  have hz3 : 2 ≤ z (cubeDual 3) := by
    have h := hz_eval 3
    rw [hw3, abs_sub_le_iff] at h
    linarith
  have hzsum : z (cubeDual 0) + z (cubeDual 1) + z (cubeDual 2) + z (cubeDual 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, cubeDual_sum, map_zero]
  linarith

/-- Standard Lean axioms negative witness: the bidual of $\ell_1^3(\mathbb{R})$ fails the `0`-finite
extension property for every domain universe `v`. -/
theorem piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero :
    ¬ HasEpsilonFiniteExtensionProperty.{0, v}
        (StrongDual ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))) 0 :=
  mt HasEpsilonFiniteExtensionProperty.hasZeroFiniteFourPointExtensionProperty
    piLp_one_fin3_doubleDual_not_hasZeroFiniteFourPointExtensionProperty

/-- Standard Lean axioms negative witness (without using Lindenstrauss megatheorems):
  $\ell_1^3(\mathbb{R})$
is not an $L_1$-predual. -/
theorem piLp_one_fin3_not_isL1Predual : ¬ IsL1Predual (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
  rintro ⟨α, mα, μ, ⟨e⟩⟩
  let _ : MeasurableSpace α := mα
  let g : Fin 4 → Lp ℝ 1 μ := fun i ↦ e (cubeDual i)
  have hg_sum : g 0 + g 1 + g 2 + g 3 = 0 := by
    simp only [g, ← map_add, cubeDual_sum, map_zero]
  have hg_norm : ∀ i : Fin 4, ‖g i‖ = 1 := fun i ↦ by
    simpa only [g, e.norm_map] using norm_cubeDual i
  have hg_add_norm : ∀ {i j : Fin 4}, i ≠ j → ‖g i + g j‖ = 2 := fun hij ↦ by
    simpa only [g, ← map_add, e.norm_map] using norm_cubeDual_add hij
  have hg_sub_norm : ∀ {i j : Fin 4}, i ≠ j → ‖g i - g j‖ = 2 := fun hij ↦ by
    simpa only [g, ← map_sub, e.norm_map] using norm_cubeDual_sub hij
  have hpair_ae : ∀ {i j : Fin 4}, i ≠ j → ∀ᵐ a ∂μ, g i a = 0 ∨ g j a = 0 := by
    intro i j hij
    let H : Lp ℝ 1 μ := (2 : ℝ) • (|g i| + |g j|) - |g i + g j| - |g i - g j|
    have hH_ae : ∀ᵐ a ∂μ, H a =
        2 * (|g i a| + |g j a|) - |g i a + g j a| - |g i a - g j a| := by
      filter_upwards [Lp.coeFn_sub ((2 : ℝ) • (|g i| + |g j|) - |g i + g j|) |g i - g j|,
        Lp.coeFn_sub ((2 : ℝ) • (|g i| + |g j|)) |g i + g j|,
        Lp.coeFn_smul (2 : ℝ) (|g i| + |g j|),
        Lp.coeFn_add |g i| |g j|,
        Lp.coeFn_abs (g i), Lp.coeFn_abs (g j),
        Lp.coeFn_abs (g i + g j), Lp.coeFn_abs (g i - g j),
        Lp.coeFn_add (g i) (g j), Lp.coeFn_sub (g i) (g j)] with
        a hs1 hs2 hsm ha habsi habsj habsadd habssub hadd hsub
      simp only [H, hs1, hs2, hsm, ha, habsi, habsj, habsadd, habssub, hadd, hsub,
        Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hH_nonneg : 0 ≤ H := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [hH_ae] with a ha
      rw [Pi.zero_apply, ha, real_two_abs_sub_eq]
      exact mul_nonneg (by norm_num) (le_min (abs_nonneg _) (abs_nonneg _))
    have habs_nonneg : ∀ f : Lp ℝ 1 μ, 0 ≤ |f| := fun f ↦ by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_abs f] with a ha
      rw [Pi.zero_apply, ha]
      exact abs_nonneg _
    have hH_int : L1.integral H = 0 := by
      simp only [H, L1.integral_sub, L1.integral_smul, L1.integral_add,
        l1_integral_nonneg _ (habs_nonneg _), norm_abs_eq_norm,
        hg_norm i, hg_norm j, hg_add_norm hij, hg_sub_norm hij, smul_eq_mul]
      norm_num
    have hH_norm : ‖H‖ = 0 := by
      rw [← l1_integral_nonneg H hH_nonneg, hH_int]
    have hH_eq : H = 0 := norm_eq_zero.mp hH_norm
    have hH_zero_ae : H =ᵐ[μ] (0 : Lp ℝ 1 μ) := by rw [hH_eq]
    filter_upwards [hH_ae, hH_zero_ae, Lp.coeFn_zero ℝ 1 μ] with a ha hHz h0
    rw [hHz, h0, Pi.zero_apply] at ha
    have hmin0 : 2 * min |g i a| |g j a| = 0 := by
      rw [← real_two_abs_sub_eq, ← ha]
    have hmin : min |g i a| |g j a| = 0 := by linarith
    rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (abs_eq_zero.mp h1)
    · exact Or.inr (abs_eq_zero.mp h2)
  have hg_sum_ae : ∀ᵐ a ∂μ, g 0 a + g 1 a + g 2 a + g 3 a = 0 := by
    have h0_ae : g 0 + g 1 + g 2 + g 3 =ᵐ[μ] (0 : Lp ℝ 1 μ) := by rw [hg_sum]
    filter_upwards [h0_ae, Lp.coeFn_zero ℝ 1 μ,
      Lp.coeFn_add (g 0 + g 1 + g 2) (g 3),
      Lp.coeFn_add (g 0 + g 1) (g 2),
      Lp.coeFn_add (g 0) (g 1)] with a hsum h0 ha3 ha2 ha1
    rw [h0, Pi.zero_apply] at hsum
    rw [ha3, Pi.add_apply, ha2, Pi.add_apply, ha1, Pi.add_apply] at hsum
    exact hsum
  have hg0_ae : g 0 =ᵐ[μ] (0 : Lp ℝ 1 μ) := by
    filter_upwards [hpair_ae (by decide : (0 : Fin 4) ≠ 1),
      hpair_ae (by decide : (0 : Fin 4) ≠ 2),
      hpair_ae (by decide : (0 : Fin 4) ≠ 3),
      hg_sum_ae, Lp.coeFn_zero ℝ 1 μ] with a h01 h02 h03 hsum h0
    rw [h0, Pi.zero_apply]
    by_cases hg0 : g 0 a = 0
    · exact hg0
    · have hg1 : g 1 a = 0 := h01.resolve_left hg0
      have hg2 : g 2 a = 0 := h02.resolve_left hg0
      have hg3 : g 3 a = 0 := h03.resolve_left hg0
      linarith
  have hg0_eq : g 0 = 0 := Subtype.ext (AEEqFun.ext hg0_ae)
  have hnorm0 := hg_norm 0
  rw [hg0_eq, norm_zero] at hnorm0
  norm_num at hnorm0

/-- Combined standard Lean axioms erratum witness refuting the fixed-$\varepsilon$ reading of
Proposition 3.2 (`main.tex` line 259) at $\varepsilon = 2$ on
`PiLp 1 (fun _ : Fin 3 ↦ ℝ)` for every domain universe `v`. -/
theorem erratum_prop_bidual_fixed_epsilon_counterexample :
    HasEpsilonFiniteExtensionProperty.{0, v} (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 2 ∧
      ¬ HasEpsilonFiniteExtensionProperty.{0, v}
          (StrongDual ℝ (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))) 0 :=
  ⟨piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two,
    piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero⟩

/-- Combined standard Lean axioms erratum witness refuting the fixed-$\varepsilon$ reading of
Theorem 3.4 (`main.tex` line 294) at $\varepsilon = 2$ on
`PiLp 1 (fun _ : Fin 3 ↦ ℝ)` for every domain universe `v`. -/
theorem erratum_theo_condinece_fixed_epsilon_counterexample :
    HasEpsilonFiniteExtensionProperty.{0, v} (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 2 ∧
      ¬ IsL1Predual (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  ⟨piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two, piLp_one_fin3_not_isL1Predual⟩

/-- Standard Lean axioms universal refutation of the existential-$\varepsilon$ reading of
Proposition 3.2 (`main.tex` line 259) across Banach spaces `X : Type` for every domain
universe `v`. -/
theorem not_prop_bidual_existential_epsilon :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        (∃ ε : ℝ, 0 < ε ∧ HasEpsilonFiniteExtensionProperty.{0, v} X ε) →
          HasEpsilonFiniteExtensionProperty.{0, v} (StrongDual ℝ (StrongDual ℝ X)) 0) := by
  intro h
  exact piLp_one_fin3_doubleDual_not_hasEpsilonFiniteExtensionProperty_zero.{v}
    (h (PiLp 1 (fun _ : Fin 3 ↦ ℝ))
      ⟨2, two_pos, piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two.{v}⟩)

/-- Standard Lean axioms universal refutation of the existential-$\varepsilon$ reading of
Theorem 3.4 (`main.tex` line 294) across Banach spaces `X : Type` for every domain
universe `v`. -/
theorem not_theo_condinece_existential_epsilon :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        (∃ ε : ℝ, 0 < ε ∧ HasEpsilonFiniteExtensionProperty.{0, v} X ε) →
          IsL1Predual X) := by
  intro h
  exact piLp_one_fin3_not_isL1Predual
    (h (PiLp 1 (fun _ : Fin 3 ↦ ℝ))
      ⟨2, two_pos, piLp_one_fin3_hasEpsilonFiniteExtensionProperty_two.{v}⟩)

end ErrataCounterexamples

end Papers.arxiv_2104_06738
