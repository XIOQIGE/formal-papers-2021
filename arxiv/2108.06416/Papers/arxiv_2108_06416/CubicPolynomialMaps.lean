module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Polarization Continuity and Cubic Norm Bounds (`arXiv:2108.06416v8` §4)

Formalization of coefficient polarization continuity, joint continuity, Fréchet derivatives, and
Remark 11 (`\label{L4}`, `\label{est-cubica}`, `main.tex:987–1063`) for parametrized homogeneous
cubic polynomial families `H : ℝ → Fin n → MvPolynomial (Fin n) ℂ` under properties `(i)`–`(iii)`
(`\label{M_t}`, `main.tex:892–906`, where `SatisfiesPolyPropI` encodes `(i)` and
`SatisfiesPolyPropII` bundles `(ii)` and `(iii)`), together with the discrepancy counterexample
`lemma3_without_propI_counterexample` when `(i)` is omitted.

## Main declarations

* `Papers.arxiv_2108_06416.continuousOn_coeff_of_satisfiesPolyProp`:
  polarization continuity of all monomial coefficients of `H(t, ·)` on `[0, +∞)`.
* `Papers.arxiv_2108_06416.contDiff_evalPolyFamily`,
  `Papers.arxiv_2108_06416.contDiff_realify_evalPolyFamily`,
  `Papers.arxiv_2108_06416.continuousOn_uncurry_evalPolyFamily_of_satisfiesPolyProp`,
  `Papers.arxiv_2108_06416.continuousOn_uncurry_shiftedLinearCubicPoly`,
  `Papers.arxiv_2108_06416.continuousOn_uncurry_realify_shiftedLinearCubicPoly`:
  smoothness and joint continuity of the complex and realified polynomial families.
* `Papers.arxiv_2108_06416.fderiv_evalPolyFamily_eq_jacobiMatrixAt`,
  `Papers.arxiv_2108_06416.fderiv_shiftedLinearCubicPoly`,
  `Papers.arxiv_2108_06416.fderiv_realify_shiftedLinearCubicPoly`,
  `Papers.arxiv_2108_06416.continuousOn_fderiv_evalPolyFamily`,
  `Papers.arxiv_2108_06416.continuousOn_fderiv_realify_shiftedLinearCubicPoly`:
  complex and realified spatial Fréchet derivatives and joint continuity.
* `Papers.arxiv_2108_06416.degree_six_young_inequalities`,
  `Papers.arxiv_2108_06416.real_cubic_homogeneous_norm_bound`,
  `Papers.arxiv_2108_06416.exists_cubic_norm_bound`,
  `Papers.arxiv_2108_06416.exists_cubic_lipschitz_bound`,
  `Papers.arxiv_2108_06416.lemma3_without_propI_counterexample`:
  degree-6 Young estimates supporting Remark 11, cubic Euclidean norm and ball-Lipschitz bounds, and
  the discontinuity counterexample for `\label{L4}` without `(i)`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §4, lines 885–1063):
  `\label{M_t}` (`(i)`–`(iii)`, lines 892–906), `\label{N_t}` (lines 920–926), and Remark 11
  (`\label{L4}`, `\label{est-cubica}`, lines 987–1063).

## Formalization Notes

* In §4 (`main.tex:892–906`), `\label{M_t}` lists three properties for `M_t(x) = λ x + H(t, x)`:
  `(i)` continuity of `M` in `t` (`main.tex:901`, `SatisfiesPolyPropI`), `(ii)` nilpotency of
  `JH_t(x)` (`main.tex:903`), and `(iii)` each coordinate `(H_i)_t` being zero or homogeneous of
  degree `3` (`main.tex:905`); in `Defs.lean`, `SatisfiesPolyPropII` bundles `(ii)` and `(iii)`.
* Remark 11 (`\label{L4}`, `main.tex:987–1063`) states the cubic norm bound `\eqref{est-cubica}`
  (`|H(t, x)| ≤ C a(t) |x|^3`, `main.tex:990–992`) with continuous `a(t)` assuming only `(iii)`
  (`main.tex:988`), omitting time continuity `(i)` (`main.tex:901`). Its `%`-commented proof
  sketch (`main.tex:1003–1052`) is inactive in v8, leaving only the Young-inequality remark at
  `main.tex:998–1001`.
* `lemma3_without_propI_counterexample` (retaining the existing Lean identifier for downstream
  compatibility) exhibits families violating `\eqref{est-cubica}` for all `C > 0` and continuous
  `a` on `[0, +∞)` when `(i)` is omitted: `discontinuousCubicFin1` satisfies `(iii)` on `ℂ¹` and
  `lemma3CounterexampleH` satisfies both `(ii)` and `(iii)` (`SatisfiesPolyPropII`) on `ℂ²`.
  Adding `(i)` (`SatisfiesPolyPropI`) alongside `(iii)` (via `SatisfiesPolyPropII`) yields
  `exists_cubic_norm_bound`.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MvPolynomial Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Polarization and Continuity of Cubic Homogeneous Polynomial Families -/

section PolarizationAndContinuity

private lemma continuousOn_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (I : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHomogeneous_three_of_or_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p = 0 ∨ p.IsHomogeneous 3) : p.IsHomogeneous 3 :=
  hp.elim (fun h0 ↦ h0 ▸ isHomogeneous_zero σ R 3) id

private lemma exists_single_add_of_degree_succ {n k : ℕ} {d : Fin n →₀ ℕ}
    (hd : d.degree = k + 1) : ∃ (j : Fin n) (d' : Fin n →₀ ℕ),
      d = Finsupp.single j 1 + d' ∧ d'.degree = k := by
  have hd_ne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hd_ne
  have hj0 : d j ≠ 0 := by simpa using hj
  let d' : Fin n →₀ ℕ := d - Finsupp.single j 1
  have heq : d = Finsupp.single j 1 + d' := by
    ext i
    simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij; simp only [↓reduceIte]; omega
    · simp [hij]
  refine ⟨j, d', heq, ?_⟩
  have hdeg := congrArg Finsupp.degree heq
  rw [map_add, Finsupp.degree_single, hd] at hdeg
  omega

private lemma exists_triple_single_of_degree_three {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.degree = 3) : ∃ j k l : Fin n,
      m = Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1 := by
  obtain ⟨j, m₁, rfl, hm₁⟩ := exists_single_add_of_degree_succ hm
  obtain ⟨k, m₂, rfl, hm₂⟩ := exists_single_add_of_degree_succ hm₁
  obtain ⟨l, m₃, rfl, hm₃⟩ := exists_single_add_of_degree_succ hm₂
  rw [(Finsupp.degree_eq_zero_iff m₃).mp hm₃, add_zero, ← add_assoc]
  exact ⟨j, k, l, rfl⟩

private noncomputable def cubicMonomials (n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n × Fin n × Fin n)).image
    fun q ↦ Finsupp.single q.1 1 + Finsupp.single q.2.1 1 + Finsupp.single q.2.2 1

private lemma mem_cubicMonomials_iff {n : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ cubicMonomials n ↔ m.degree = 3 := by
  simp only [cubicMonomials, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨fun ⟨j, k, l, hm⟩ ↦ hm ▸ by simp [map_add], fun hm ↦ ?_⟩
  obtain ⟨j, k, l, rfl⟩ := exists_triple_single_of_degree_three hm
  exact ⟨j, k, l, rfl⟩

private lemma eq_sum_cubicMonomials {n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous 3) :
    p = ∑ m ∈ cubicMonomials n, monomial m (p.coeff m) := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_subset (fun m hm ↦ mem_cubicMonomials_iff.mpr ?_) fun m _ hm ↦ by
    rw [notMem_support_iff.mp hm, monomial_zero]
  by_contra hne
  exact (mem_support_iff.mp hm) (hp.coeff_eq_zero hne)

private lemma monomial_triple_single_eq {n : ℕ} {R : Type*} [CommSemiring R] (a b c : Fin n) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : R)) =
      X a * X b * X c := by
  rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

private lemma degree_three_cases {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 3) :
    (∃ j : Fin n, m = 3 • Finsupp.single j 1) ∨
      (∃ j k : Fin n, j ≠ k ∧ m = 2 • Finsupp.single j 1 + Finsupp.single k 1) ∨
      (∃ j k l : Fin n, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        m = Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1) := by
  obtain ⟨j, k, l, rfl⟩ := exists_triple_single_of_degree_three hm
  by_cases hjk : j = k
  · subst hjk
    by_cases hjl : j = l
    · subst hjl
      exact Or.inl ⟨j, by ext i; simp [Finsupp.single_apply]; split_ifs <;> omega⟩
    · exact Or.inr (Or.inl ⟨j, l, hjl, by rw [two_nsmul]⟩)
  · by_cases hjl : j = l
    · subst hjl; exact Or.inr (Or.inl ⟨j, k, hjk, by rw [two_nsmul, add_right_comm]⟩)
    · by_cases hkl : k = l
      · subst hkl
        exact Or.inr (Or.inl ⟨k, j, Ne.symm hjk, by rw [two_nsmul]; abel⟩)
      · exact Or.inr (Or.inr ⟨j, k, l, hjk, hjl, hkl, rfl⟩)

private lemma eq_of_degree_three_of_apply {n : ℕ} {d m : Fin n →₀ ℕ}
    (hd : d.degree = 3) (hm : m.degree = 3) (S : Finset (Fin n)) (hS : S.sum m = 3)
    (heq : ∀ i ∈ S, d i = m i) : d = m := by
  have hsum_d : S.sum d = 3 := by rw [Finset.sum_congr rfl heq, hS]
  ext i
  by_cases hi : i ∈ S
  · exact heq i hi
  · have h1 : (insert i S).sum d ≤ d.degree := by
      rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h2 : (insert i S).sum m ≤ m.degree := by
      rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hi, hsum_d, hd] at h1
    rw [Finset.sum_insert hi, hS, hm] at h2
    omega

private lemma pi_single_eq_natCast {n : ℕ} (r s : Fin n) :
    (Pi.single s (1 : ℂ) : Fin n → ℂ) r = ((Finsupp.single r (1 : ℕ) s : ℕ) : ℂ) := by
  by_cases h : r = s
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma finsupp_single_zero_or_one {n : ℕ} (r s : Fin n) :
    Finsupp.single r 1 s = 0 ∨ Finsupp.single r 1 s = 1 := by
  by_cases h : r = s
  · subst h; exact Or.inr (by simp)
  · exact Or.inl (by simp [h])

private lemma coeff_eq_of_monomial_one_eq {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous 3) (m : Fin n →₀ ℕ) (L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hmon : ∀ a b c : Fin n,
      (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ)).coeff m =
        L (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1)) :
    p.coeff m = L p := by
  conv_lhs => rw [eq_sum_cubicMonomials hp]
  conv_rhs => rw [eq_sum_cubicMonomials hp]
  rw [coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨a, b, c, rfl⟩ := exists_triple_single_of_degree_three (mem_cubicMonomials_iff.mp hd)
  let q := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  have hsc : monomial q (p.coeff q) = p.coeff q • monomial q (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  change (monomial q (p.coeff q)).coeff m = L (monomial q (p.coeff q))
  rw [hsc, coeff_smul, map_smul, smul_eq_mul, smul_eq_mul, hmon a b c]

private lemma coeff_three_smul_single_monomial {n : ℕ} (a b c j : Fin n) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ)).coeff
        (3 • Finsupp.single j 1) =
      MvPolynomial.eval (Pi.single j (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ)) := by
  let d := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  have hiff : d = 3 • Finsupp.single j 1 ↔
      Finsupp.single a 1 j + Finsupp.single b 1 j + Finsupp.single c 1 j = 3 :=
    ⟨fun h ↦ by change d j = 3; simp [h], fun hdj ↦ eq_of_degree_three_of_apply
      (by simp [d, map_add]) (by simp) {j} (by simp) fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]; simpa [d] using hdj⟩
  change (monomial d (1 : ℂ)).coeff (3 • Finsupp.single j 1) = _
  rw [coeff_monomial, if_congr hiff rfl rfl, monomial_triple_single_eq]
  simp only [map_mul, eval_X, pi_single_eq_natCast]
  rcases finsupp_single_zero_or_one a j with ha | ha <;>
  rcases finsupp_single_zero_or_one b j with hb | hb <;>
  rcases finsupp_single_zero_or_one c j with hc | hc <;>
    rw [ha, hb, hc] <;> norm_num

private lemma coeff_two_smul_single_add_monomial {n : ℕ} (a b c : Fin n) {j k : Fin n}
    (hjk : j ≠ k) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ)).coeff
        (2 • Finsupp.single j 1 + Finsupp.single k 1) =
      (1 / 2 : ℂ) *
        (MvPolynomial.eval (Pi.single j (1 : ℂ) + Pi.single k (1 : ℂ))
          (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) -
        MvPolynomial.eval (Pi.single j (1 : ℂ) - Pi.single k (1 : ℂ))
          (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1)) -
      MvPolynomial.eval (Pi.single k (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) := by
  let d := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  let m := 2 • Finsupp.single j 1 + Finsupp.single k 1
  have hiff : d = m ↔
      Finsupp.single a 1 j + Finsupp.single b 1 j + Finsupp.single c 1 j = 2 ∧
      Finsupp.single a 1 k + Finsupp.single b 1 k + Finsupp.single c 1 k = 1 :=
    ⟨fun h ↦ by change d j = 2 ∧ d k = 1; simp [h, m, hjk, Ne.symm hjk],
      fun ⟨hdj, hdk⟩ ↦ eq_of_degree_three_of_apply (by simp [d, map_add]) (by simp [m, map_add])
        {j, k} (by rw [Finset.sum_pair hjk]; simp [m, hjk, Ne.symm hjk]) fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hik
          · simpa [d, m, hjk] using hdj
          · rw [Finset.mem_singleton.mp hik]; simpa [d, m, Ne.symm hjk] using hdk⟩
  have htri : ∀ r : Fin n, (Finsupp.single r 1 j = 1 ∧ Finsupp.single r 1 k = 0) ∨
      (Finsupp.single r 1 j = 0 ∧ Finsupp.single r 1 k = 1) ∨
      (Finsupp.single r 1 j = 0 ∧ Finsupp.single r 1 k = 0) := fun r ↦ by
    by_cases hrj : r = j
    · subst hrj; exact Or.inl (by simp [hjk.symm])
    · by_cases hrk : r = k
      · subst hrk; exact Or.inr (Or.inl (by simp [hjk]))
      · exact Or.inr (Or.inr (by simp [Ne.symm hrj, Ne.symm hrk]))
  change (monomial d (1 : ℂ)).coeff m = _
  rw [coeff_monomial, if_congr hiff rfl rfl, monomial_triple_single_eq]
  simp only [map_mul, eval_X, Pi.add_apply, Pi.sub_apply, pi_single_eq_natCast]
  rcases htri a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
  rcases htri b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
  rcases htri c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
    rw [ha1, ha2, hb1, hb2, hc1, hc2] <;> norm_num

private lemma coeff_distinct_single_monomial {n : ℕ} (a b c : Fin n) {j k l : Fin n}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ)).coeff
        (Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1) =
      MvPolynomial.eval (Pi.single j (1 : ℂ) + Pi.single k (1 : ℂ) + Pi.single l (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) -
      MvPolynomial.eval (Pi.single j (1 : ℂ) + Pi.single k (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) -
      MvPolynomial.eval (Pi.single j (1 : ℂ) + Pi.single l (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) -
      MvPolynomial.eval (Pi.single k (1 : ℂ) + Pi.single l (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) +
      MvPolynomial.eval (Pi.single j (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) +
      MvPolynomial.eval (Pi.single k (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) +
      MvPolynomial.eval (Pi.single l (1 : ℂ))
        (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 1) := by
  let d := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  let m := Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1
  have hiff : d = m ↔
      Finsupp.single a 1 j + Finsupp.single b 1 j + Finsupp.single c 1 j = 1 ∧
      Finsupp.single a 1 k + Finsupp.single b 1 k + Finsupp.single c 1 k = 1 ∧
      Finsupp.single a 1 l + Finsupp.single b 1 l + Finsupp.single c 1 l = 1 :=
    ⟨fun h ↦ by
        change d j = 1 ∧ d k = 1 ∧ d l = 1
        simp [h, m, hjk, hjl, hkl, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl],
      fun ⟨hdj, hdk, hdl⟩ ↦ eq_of_degree_three_of_apply (by simp [d, map_add])
        (by simp [m, map_add]) {j, k, l}
        (by rw [Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl];
            simp [m, hjk, hjl, hkl, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl]) fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simpa [d, m, hjk, hjl] using hdj
          · rcases Finset.mem_insert.mp hi' with rfl | hi''
            · simpa [d, m, Ne.symm hjk, hkl] using hdk
            · rw [Finset.mem_singleton.mp hi'']; simpa [d, m, Ne.symm hjl, Ne.symm hkl] using hdl⟩
  have hquad : ∀ r : Fin n,
      (Finsupp.single r 1 j = 1 ∧ Finsupp.single r 1 k = 0 ∧ Finsupp.single r 1 l = 0) ∨
      (Finsupp.single r 1 j = 0 ∧ Finsupp.single r 1 k = 1 ∧ Finsupp.single r 1 l = 0) ∨
      (Finsupp.single r 1 j = 0 ∧ Finsupp.single r 1 k = 0 ∧ Finsupp.single r 1 l = 1) ∨
      (Finsupp.single r 1 j = 0 ∧ Finsupp.single r 1 k = 0 ∧ Finsupp.single r 1 l = 0) := fun r ↦ by
    by_cases hrj : r = j
    · subst hrj; exact Or.inl (by simp [hjk.symm, hjl.symm])
    · by_cases hrk : r = k
      · subst hrk; exact Or.inr (Or.inl (by simp [hjk, hkl.symm]))
      · by_cases hrl : r = l
        · subst hrl; exact Or.inr (Or.inr (Or.inl (by simp [hjl, hkl])))
        · exact Or.inr (Or.inr (Or.inr (by simp [Ne.symm hrj, Ne.symm hrk, Ne.symm hrl])))
  change (monomial d (1 : ℂ)).coeff m = _
  rw [coeff_monomial, if_congr hiff rfl rfl, monomial_triple_single_eq]
  simp only [map_mul, eval_X, Pi.add_apply, pi_single_eq_natCast]
  rcases hquad a with ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ <;>
  rcases hquad b with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
  rcases hquad c with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ <;>
    rw [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3] <;> norm_num

private lemma aeval_toLinearMap_eq_eval {n : ℕ} (z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval z).toLinearMap p = MvPolynomial.eval z p := by
  change MvPolynomial.aeval z p = MvPolynomial.eval z p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact congrArg (MvPolynomial.eval z) (MvPolynomial.map_id p)

private lemma continuousOn_eval_H_of_satisfiesPolyPropI {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (z : Fin n → ℂ) (i : Fin n) :
    ContinuousOn (fun t ↦ MvPolynomial.eval z (H t i)) (Ici 0) := by
  let zE : CEuc n := WithLp.toLp 2 z
  have h1 : ContinuousOn
      (fun t ↦ evalPolyFamily (shiftedLinearCubicPoly lam H) t zE i - (lam : ℂ) * z i) (Ici 0) :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (satisfiesPolyPropI_iff.mp hI zE)).sub continuousOn_const
  refine h1.congr fun t _ ↦ ?_
  dsimp only
  have heq := congrArg (fun w : CEuc n ↦ w i) (evalPolyFamily_shiftedLinearCubicPoly lam H t zE)
  change (evalPolyFamily (shiftedLinearCubicPoly lam H) t zE) i =
    (lam : ℂ) * zE i + (evalPolyFamily H t zE) i at heq
  rw [heq, evalPolyFamily_apply]
  have hzE : (fun j : Fin n ↦ zE j) = z := rfl
  rw [hzE, add_sub_cancel_left]

/-- Under `(i)` (`SatisfiesPolyPropI lam H`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII H`),
every monomial coefficient `t ↦ (H t i).coeff m` of `H` is continuous on `[0, +∞)`. -/
theorem continuousOn_coeff_of_satisfiesPolyProp {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) (i : Fin n) (m : Fin n →₀ ℕ) :
    ContinuousOn (fun t ↦ (H t i).coeff m) (Ici 0) := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  let evL (z : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ := (MvPolynomial.aeval z).toLinearMap
  have hev_cont : ∀ z : Fin n → ℂ, ContinuousOn (fun t ↦ evL z (H t i)) (Ici 0) :=
    fun z ↦ (continuousOn_eval_H_of_satisfiesPolyPropI hI z i).congr fun t _ ↦ by
      dsimp only [evL]; rw [aeval_toLinearMap_eq_eval]
  by_cases hm : m.degree = 3
  · rcases degree_three_cases hm with ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩ | ⟨j, k, l, hjk, hjl, hkl, rfl⟩
    · refine (hev_cont (Pi.single j 1)).congr fun t ht ↦
        coeff_eq_of_monomial_one_eq (isHomogeneous_three_of_or_zero ((hII' t ht).2 i)) _ _
          fun a b c ↦ ?_
      dsimp only [evL]; rw [aeval_toLinearMap_eq_eval]
      exact coeff_three_smul_single_monomial a b c j
    · let L₂ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
        (1 / 2 : ℂ) • (evL (Pi.single j 1 + Pi.single k 1) - evL (Pi.single j 1 - Pi.single k 1)) -
          evL (Pi.single k 1)
      have hc : ContinuousOn (fun t ↦ L₂ (H t i)) (Ici 0) :=
        (continuousOn_const.mul ((hev_cont _).sub (hev_cont _))).sub (hev_cont _)
      refine hc.congr fun t ht ↦
        coeff_eq_of_monomial_one_eq (isHomogeneous_three_of_or_zero ((hII' t ht).2 i)) _ L₂
          fun a b c ↦ ?_
      simp only [L₂, evL, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        aeval_toLinearMap_eq_eval]
      exact coeff_two_smul_single_add_monomial a b c hjk
    · let L₃ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ :=
        evL (Pi.single j 1 + Pi.single k 1 + Pi.single l 1) -
          evL (Pi.single j 1 + Pi.single k 1) - evL (Pi.single j 1 + Pi.single l 1) -
          evL (Pi.single k 1 + Pi.single l 1) + evL (Pi.single j 1) + evL (Pi.single k 1) +
          evL (Pi.single l 1)
      have hc : ContinuousOn (fun t ↦ L₃ (H t i)) (Ici 0) :=
        ((((((hev_cont _).sub (hev_cont _)).sub (hev_cont _)).sub (hev_cont _)).add
          (hev_cont _)).add (hev_cont _)).add (hev_cont _)
      refine hc.congr fun t ht ↦
        coeff_eq_of_monomial_one_eq (isHomogeneous_three_of_or_zero ((hII' t ht).2 i)) _ L₃
          fun a b c ↦ ?_
      simp only [L₃, evL, LinearMap.add_apply, LinearMap.sub_apply, aeval_toLinearMap_eq_eval]
      exact coeff_distinct_single_monomial a b c hjk hjl hkl
  · exact (continuousOn_const (c := (0 : ℂ))).congr fun t ht ↦
      (isHomogeneous_three_of_or_zero ((hII' t ht).2 i)).coeff_eq_zero hm

private lemma continuous_eval_fixed {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : CEuc n ↦ MvPolynomial.eval (WithLp.ofLp z) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => exact continuous_const.congr fun _ ↦ (eval_C r).symm
  | add p q hp hq => exact (hp.add hq).congr fun _ ↦ (map_add _ p q).symm
  | mul_X p j hp => exact (hp.mul (EuclideanSpace.proj j).continuous).congr fun _ ↦ by simp

/-- For any polynomial family `P` and fixed parameter `t`, the map `evalPolyFamily P t` on `ℂⁿ` is
smooth (`ContDiff ℂ ⊤`). -/
theorem contDiff_evalPolyFamily {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) :
    ContDiff ℂ ⊤ (evalPolyFamily P t) := by
  have heq : evalPolyFamily P t =
      (EuclideanSpace.equiv (Fin n) ℂ).symm ∘
        (fun x : Fin n → ℂ ↦ fun i ↦ MvPolynomial.eval x (P t i)) ∘
          (EuclideanSpace.equiv (Fin n) ℂ) := by
    ext z i; rw [evalPolyFamily_apply]; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℂ).symm.contDiff.comp
    (((TauCeti.analyticOnNhd_eval_family (P t)).contDiff).comp
      (EuclideanSpace.equiv (Fin n) ℂ).contDiff)

/-- For any polynomial family `P` and fixed parameter `t`, the realified map
`realifyFamily (evalPolyFamily P) t` on `ℝ²ⁿ` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_realify_evalPolyFamily {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) :
    ContDiff ℝ ⊤ (realifyFamily (evalPolyFamily P) t) := by
  have heq : realifyFamily (evalPolyFamily P) t =
      (complexToRealEuclidean n) ∘ evalPolyFamily P t ∘ (complexToRealEuclidean n).symm := by
    ext1 x; simp
  rw [heq]
  exact (complexToRealEuclidean n).contDiff.comp
    (((contDiff_evalPolyFamily P t).restrict_scalars ℝ).comp
      (complexToRealEuclidean n).symm.contDiff)

/-- Under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`),
`(t, z) ↦ evalPolyFamily H t z` is jointly continuous on `[0, +∞) × ℂⁿ`. -/
theorem continuousOn_uncurry_evalPolyFamily_of_satisfiesPolyProp {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ContinuousOn (Function.uncurry (evalPolyFamily H)) (Ici 0 ×ˢ univ) := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  have hmaps : MapsTo (Prod.fst : ℝ × CEuc n → ℝ) (Ici 0 ×ˢ univ) (Ici 0) := fun _ hq ↦ hq.1
  let G : ℝ × CEuc n → CEuc n := fun q ↦ WithLp.toLp 2 fun i ↦
    ∑ m ∈ cubicMonomials n, (H q.1 i).coeff m * MvPolynomial.eval (WithLp.ofLp q.2) (monomial m 1)
  have hG : ContinuousOn G (Ici 0 ×ˢ univ) := by
    refine (EuclideanSpace.equiv (Fin n) ℂ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ continuousOn_finset_sum' _ fun m _ ↦ ?_)
    have hc1 : ContinuousOn (fun q : ℝ × CEuc n ↦ (H q.1 i).coeff m) (Ici 0 ×ˢ univ) :=
      (continuousOn_coeff_of_satisfiesPolyProp hI hII i m).comp continuous_fst.continuousOn hmaps
    have hc2 : ContinuousOn (fun q : ℝ × CEuc n ↦
        MvPolynomial.eval (WithLp.ofLp q.2) (monomial m 1)) (Ici 0 ×ˢ univ) :=
      ((continuous_eval_fixed (monomial m 1)).comp continuous_snd).continuousOn
    exact hc1.mul hc2
  refine hG.congr fun q hq ↦ ?_
  ext i
  simp only [Function.uncurry, evalPolyFamily_apply, G]
  have hp := eq_sum_cubicMonomials (isHomogeneous_three_of_or_zero ((hII' q.1 hq.1).2 i))
  conv_lhs => rw [hp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm1 : monomial m ((H q.1 i).coeff m) = C ((H q.1 i).coeff m) * monomial m 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm1, map_mul, eval_C]

/-- Under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`),
`(t, z) ↦ evalPolyFamily (shiftedLinearCubicPoly lam H) t z` is jointly continuous on
`[0, +∞) × ℂⁿ`. -/
theorem continuousOn_uncurry_shiftedLinearCubicPoly {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ContinuousOn (Function.uncurry (evalPolyFamily (shiftedLinearCubicPoly lam H)))
      (Ici 0 ×ˢ univ) := by
  have hlin : ContinuousOn (fun q : ℝ × CEuc n ↦ (lam : ℂ) • q.2) (Ici 0 ×ˢ univ) :=
    (continuous_snd.const_smul (lam : ℂ)).continuousOn
  exact (hlin.add (continuousOn_uncurry_evalPolyFamily_of_satisfiesPolyProp hI hII)).congr
    fun q _ ↦ evalPolyFamily_shiftedLinearCubicPoly lam H q.1 q.2

/-- Under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`), the
realified family `(t, x) ↦ realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t x` is
jointly continuous on `[0, +∞) × ℝ²ⁿ`. -/
theorem continuousOn_uncurry_realify_shiftedLinearCubicPoly {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ContinuousOn (Function.uncurry (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))))
      (Ici 0 ×ˢ univ) := by
  let ψ : ℝ × Euc (2 * n) → ℝ × CEuc n :=
    fun q ↦ (q.1, (complexToRealEuclidean n).symm q.2)
  have hψ : Continuous ψ :=
    continuous_fst.prodMk ((complexToRealEuclidean n).symm.continuous.comp continuous_snd)
  have hmaps : MapsTo ψ (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) := fun _ hq ↦ ⟨hq.1, trivial⟩
  exact ((complexToRealEuclidean n).continuous.comp_continuousOn
    ((continuousOn_uncurry_shiftedLinearCubicPoly hI hII).comp hψ.continuousOn hmaps)).congr
    fun q _ ↦ by simp [Function.uncurry, ψ]

/-- Complex Fréchet derivative of `evalPolyFamily P t` at `z ∈ ℂⁿ`, identified with the continuous
linear operator of `TauCeti.jacobiMatrixAt (P t) z`. -/
theorem fderiv_evalPolyFamily_eq_jacobiMatrixAt {n : ℕ}
    (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (z : CEuc n) :
    fderiv ℂ (evalPolyFamily P t) z =
      (Matrix.toEuclideanLin
        (TauCeti.jacobiMatrixAt (P t) (WithLp.ofLp z))).toContinuousLinearMap := by
  have hd : ∀ i : Fin n,
      DifferentiableAt ℂ (fun y : CEuc n ↦ MvPolynomial.eval (WithLp.ofLp y) (P t i)) z :=
    fun i ↦ (((EuclideanSpace.proj i).contDiff.comp (contDiff_evalPolyFamily P t)
      |>.differentiable (by simp)).differentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  have heq : evalPolyFamily P t =
      (EuclideanSpace.equiv (Fin n) ℂ).symm ∘
        fun y : CEuc n ↦ fun i ↦ MvPolynomial.eval (WithLp.ofLp y) (P t i) := by
    ext y i; simp
  have hf : HasFDerivAt (evalPolyFamily P t)
      ((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          fderiv ℂ (fun y : CEuc n ↦ MvPolynomial.eval (WithLp.ofLp y) (P t i)) z))
      z := by
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℂ).symm.hasFDerivAt.comp z
      (hasFDerivAt_pi.mpr fun i ↦ (hd i).hasFDerivAt)
  rw [hf.fderiv]
  ext v i
  simp [MvPolynomial.fderiv_eval_euclidean_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Complex Fréchet derivative of `evalPolyFamily (shiftedLinearCubicPoly lam H) t` at `z`. -/
theorem fderiv_shiftedLinearCubicPoly {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (z : CEuc n) :
    fderiv ℂ (evalPolyFamily (shiftedLinearCubicPoly lam H) t) z =
      (lam : ℂ) • ContinuousLinearMap.id ℂ (CEuc n) + fderiv ℂ (evalPolyFamily H t) z := by
  have h1 : HasFDerivAt (fun w : CEuc n ↦ (lam : ℂ) • w)
      ((lam : ℂ) • ContinuousLinearMap.id ℂ (CEuc n)) z :=
    (hasFDerivAt_id z).const_smul (lam : ℂ)
  have h2 : HasFDerivAt (evalPolyFamily H t) (fderiv ℂ (evalPolyFamily H t) z) z :=
    ((contDiff_evalPolyFamily H t).differentiable (by simp)).differentiableAt.hasFDerivAt
  have heq : evalPolyFamily (shiftedLinearCubicPoly lam H) t =
      (fun w : CEuc n ↦ (lam : ℂ) • w) + evalPolyFamily H t :=
    funext (evalPolyFamily_shiftedLinearCubicPoly lam H t)
  rw [heq, (h1.add h2).fderiv]

/-- Real Fréchet derivative of `realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t`. -/
theorem fderiv_realify_shiftedLinearCubicPoly {n : ℕ} (lam : ℝ)
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) (x : Euc (2 * n)) :
    fderiv ℝ (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) t) x =
      lam • ContinuousLinearMap.id ℝ (Euc (2 * n)) +
        realifyCLM (fderiv ℂ (evalPolyFamily H t) ((complexToRealEuclidean n).symm x)) := by
  have hdiff : DifferentiableAt ℂ (evalPolyFamily (shiftedLinearCubicPoly lam H) t)
      ((complexToRealEuclidean n).symm x) :=
    ((contDiff_evalPolyFamily _ t).differentiable (by simp)).differentiableAt
  rw [fderiv_realifyFamily _ t x hdiff, fderiv_shiftedLinearCubicPoly, realifyCLM_add,
    realifyCLM_complexCast_smul_id]

/-- Under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`),
`(t, z) ↦ fderiv ℂ (evalPolyFamily H t) z` is jointly continuous on `[0, +∞) × ℂⁿ`. -/
theorem continuousOn_fderiv_evalPolyFamily {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ContinuousOn (fun q : ℝ × CEuc n ↦ fderiv ℂ (evalPolyFamily H q.1) q.2) (Ici 0 ×ˢ univ) := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  have hmaps : MapsTo (Prod.fst : ℝ × CEuc n → ℝ) (Ici 0 ×ˢ univ) (Ici 0) := fun _ hq ↦ hq.1
  let toCLM : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (CEuc n →L[ℂ] CEuc n) :=
    { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp [map_add]
      map_smul' := fun r M ↦ by ext v i; simp [map_smul] }
  let J : ℝ × CEuc n → Matrix (Fin n) (Fin n) ℂ := fun q ↦ Matrix.of fun i j ↦
    ∑ m ∈ cubicMonomials n,
      (H q.1 i).coeff m * MvPolynomial.eval (WithLp.ofLp q.2) (pderiv j (monomial m 1))
  have hJ : ContinuousOn J (Ici 0 ×ˢ univ) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      continuousOn_finset_sum' _ fun m _ ↦ ?_
    have hc1 : ContinuousOn (fun q : ℝ × CEuc n ↦ (H q.1 i).coeff m) (Ici 0 ×ˢ univ) :=
      (continuousOn_coeff_of_satisfiesPolyProp hI hII i m).comp continuous_fst.continuousOn hmaps
    have hc2 : ContinuousOn
        (fun q : ℝ × CEuc n ↦ MvPolynomial.eval (WithLp.ofLp q.2) (pderiv j (monomial m 1)))
        (Ici 0 ×ˢ univ) :=
      ((continuous_eval_fixed (pderiv j (monomial m 1))).comp continuous_snd).continuousOn
    exact hc1.mul hc2
  refine (toCLM.continuous_of_finiteDimensional.comp_continuousOn hJ).congr fun q hq ↦ ?_
  rw [fderiv_evalPolyFamily_eq_jacobiMatrixAt]
  have hmat : TauCeti.jacobiMatrixAt (H q.1) (WithLp.ofLp q.2) = J q := by
    ext i j
    simp only [TauCeti.jacobiMatrixAt_apply, J, Matrix.of_apply]
    have hp := eq_sum_cubicMonomials (isHomogeneous_three_of_or_zero ((hII' q.1 hq.1).2 i))
    conv_lhs => rw [hp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsc : monomial m ((H q.1 i).coeff m) = C ((H q.1 i).coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsc, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C]
  rw [hmat]; rfl

/-- Under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`), the
spatial Fréchet derivative of `realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H))` is
jointly continuous on `[0, +∞) × ℝ²ⁿ`. -/
theorem continuousOn_fderiv_realify_shiftedLinearCubicPoly {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ContinuousOn
      (fun q : ℝ × Euc (2 * n) ↦
        fderiv ℝ (realifyFamily (evalPolyFamily (shiftedLinearCubicPoly lam H)) q.1) q.2)
      (Ici 0 ×ˢ univ) := by
  let rLinear : (CEuc n →L[ℂ] CEuc n) →ₗᵢ[ℝ] Op (2 * n) :=
    { toFun := realifyCLM
      map_add' := realifyCLM_add
      map_smul' := fun r L ↦ by ext1 x; simp
      norm_map' := norm_realifyCLM }
  let ψ : ℝ × Euc (2 * n) → ℝ × CEuc n :=
    fun q ↦ (q.1, (complexToRealEuclidean n).symm q.2)
  have hψ : Continuous ψ :=
    continuous_fst.prodMk ((complexToRealEuclidean n).symm.continuous.comp continuous_snd)
  have hmaps : MapsTo ψ (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) := fun _ hq ↦ ⟨hq.1, trivial⟩
  have hcomp : ContinuousOn
      (fun q : ℝ × Euc (2 * n) ↦
        fderiv ℂ (evalPolyFamily H q.1) ((complexToRealEuclidean n).symm q.2))
      (Ici 0 ×ˢ univ) :=
    ((continuousOn_fderiv_evalPolyFamily hI hII).comp hψ.continuousOn hmaps).congr fun _ _ ↦ rfl
  exact (continuousOn_const.add (rLinear.continuous.comp_continuousOn hcomp)).congr
    fun q _ ↦ fderiv_realify_shiftedLinearCubicPoly lam H q.1 q.2

end PolarizationAndContinuity

/-! ### 2. Remark 11 Cubic Homogeneous Norm Bound (`\label{L4}`, `\label{est-cubica}`) -/

section CubicNormBound

/-- Four degree-6 Young inequalities supporting Remark 11 (`\label{L4}`, `main.tex:998–1001`). -/
theorem degree_six_young_inequalities (x y z : ℝ) :
    x ^ 3 * y ^ 3 ≤ (1 / 2 : ℝ) * (x ^ 6 + y ^ 6) ∧
    x ^ 4 * y * z ≤ (1 / 2 : ℝ) * (x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2) ∧
    x ^ 3 * y ^ 2 * z ≤ (1 / 2 : ℝ) * (x ^ 6 + y ^ 4 * z ^ 2) ∧
    x ^ 5 * y ≤ (5 / 6 : ℝ) * x ^ 6 + (1 / 6 : ℝ) * y ^ 6 := by
  refine ⟨by nlinarith [sq_nonneg (x ^ 3 - y ^ 3)], by nlinarith [sq_nonneg (x ^ 2 * (y - z))],
    by nlinarith [sq_nonneg (x ^ 3 - y ^ 2 * z)], ?_⟩
  have hyng := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 5 / 6) (w₂ := 1 / 6) (p₁ := |x| ^ 6) (p₂ := |y| ^ 6)
    (by norm_num) (by norm_num) (by positivity) (by positivity) (by norm_num)
  have hx5 : (|x| ^ 6) ^ (5 / 6 : ℝ) = |x| ^ 5 := by
    rw [← Real.rpow_natCast |x| 6, ← Real.rpow_mul (abs_nonneg x)]; norm_num
  have hy1 : (|y| ^ 6) ^ (1 / 6 : ℝ) = |y| := by
    rw [← Real.rpow_natCast |y| 6, ← Real.rpow_mul (abs_nonneg y)]; norm_num
  have habs6x : |x| ^ 6 = x ^ 6 := by
    calc |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      _ = (x ^ 2) ^ 3 := by rw [sq_abs]
      _ = x ^ 6 := by ring
  have habs6y : |y| ^ 6 = y ^ 6 := by
    calc |y| ^ 6 = (|y| ^ 2) ^ 3 := by ring
      _ = (y ^ 2) ^ 3 := by rw [sq_abs]
      _ = y ^ 6 := by ring
  rw [hx5, hy1, habs6x, habs6y] at hyng
  calc x ^ 5 * y ≤ |x ^ 5 * y| := le_abs_self _
    _ = |x| ^ 5 * |y| := by rw [abs_mul, abs_pow]
    _ ≤ (5 / 6 : ℝ) * x ^ 6 + (1 / 6 : ℝ) * y ^ 6 := hyng

private lemma norm_eval_monomial_le_pow_three {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {m : Fin n →₀ ℕ} (hm : m ∈ cubicMonomials n) (z : EuclideanSpace 𝕜 (Fin n)) :
    ‖MvPolynomial.eval (WithLp.ofLp z) (monomial m (1 : 𝕜))‖ ≤ ‖z‖ ^ 3 := by
  obtain ⟨j, k, l, rfl⟩ := exists_triple_single_of_degree_three (mem_cubicMonomials_iff.mp hm)
  rw [monomial_triple_single_eq, map_mul, map_mul, eval_X, eval_X, eval_X, norm_mul, norm_mul,
    pow_three, ← mul_assoc]
  exact mul_le_mul
    (mul_le_mul (PiLp.norm_apply_le z j) (PiLp.norm_apply_le z k) (norm_nonneg _) (norm_nonneg z))
    (PiLp.norm_apply_le z l) (norm_nonneg _) (mul_nonneg (norm_nonneg z) (norm_nonneg z))

private lemma norm_piLp_le_sum {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (w : EuclideanSpace 𝕜 (Fin n)) :
    ‖w‖ ≤ ∑ i : Fin n, ‖w i‖ := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖w i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg w) hsum_nonneg, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- Real homogeneous degree-3 polynomial Euclidean norm bound (Remark 11, `\label{L4}`,
`\eqref{est-cubica}`, `main.tex:987–992`): for any family `H : ℝ → Fin n → MvPolynomial (Fin n) ℝ`
whose coordinates on `[0, +∞)` are zero or homogeneous of degree `3` with continuous monomial
coefficients, there exist `C > 0` and nonnegative `a` continuous on `[0, +∞)` such that
`‖H(t, x)‖ ≤ C a(t) ‖x‖³`. -/
theorem real_cubic_homogeneous_norm_bound {n : ℕ}
    (H : ℝ → Fin n → MvPolynomial (Fin n) ℝ)
    (hH_hom : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, H t i = 0 ∨ (H t i).IsHomogeneous 3)
    (hH_cont : ∀ (i : Fin n) (m : Fin n →₀ ℕ), ContinuousOn (fun t ↦ (H t i).coeff m) (Ici 0)) :
    ∃ (C : ℝ) (a : ℝ → ℝ), 0 < C ∧ ContinuousOn a (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Euc n,
        ‖WithLp.toLp 2 (fun i ↦ MvPolynomial.eval (WithLp.ofLp x) (H t i))‖ ≤
          C * a t * ‖x‖ ^ 3 := by
  refine ⟨1, fun t ↦ ∑ i : Fin n, ∑ m ∈ cubicMonomials n, ‖(H t i).coeff m‖, zero_lt_one,
    continuousOn_finset_sum' _ fun i _ ↦ continuousOn_finset_sum' _ fun m _ ↦ (hH_cont i m).norm,
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun t ht x ↦ ?_⟩
  rw [one_mul, Finset.sum_mul]
  refine (norm_piLp_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  change ‖MvPolynomial.eval (WithLp.ofLp x) (H t i)‖ ≤
    (∑ m ∈ cubicMonomials n, ‖(H t i).coeff m‖) * ‖x‖ ^ 3
  have hp := eq_sum_cubicMonomials (isHomogeneous_three_of_or_zero (hH_hom t ht i))
  conv_lhs => rw [hp]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hm1 : monomial m ((H t i).coeff m) = C ((H t i).coeff m) * monomial m 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm1, map_mul, eval_C, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_eval_monomial_le_pow_three hm x) (norm_nonneg _)

/-- Cubic Euclidean norm estimate (Remark 11, `\label{L4}`, `\eqref{est-cubica}`,
`main.tex:987–992`): under `(i)` (`SatisfiesPolyPropI`) and `(ii)`–`(iii)`
(`SatisfiesPolyPropII`), there exist `C > 0` and a nonnegative function `a` continuous on
`[0, +∞)` such that `‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3` on `ℂⁿ` and
`‖realifyFamily (evalPolyFamily H) t x‖ ≤ C * a t * ‖x‖ ^ 3` on `ℝ²ⁿ` for all `t ≥ 0`. -/
theorem exists_cubic_norm_bound {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ∃ (C : ℝ) (a : ℝ → ℝ), 0 < C ∧ ContinuousOn a (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : CEuc n, ‖evalPolyFamily H t z‖ ≤ C * a t * ‖z‖ ^ 3) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : Euc (2 * n),
        ‖realifyFamily (evalPolyFamily H) t x‖ ≤ C * a t * ‖x‖ ^ 3) := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  let a : ℝ → ℝ := fun t ↦ ∑ i : Fin n, ∑ m ∈ cubicMonomials n, ‖(H t i).coeff m‖
  have ha_cont : ContinuousOn a (Ici 0) :=
    continuousOn_finset_sum' _ fun i _ ↦ continuousOn_finset_sum' _ fun m _ ↦
      (continuousOn_coeff_of_satisfiesPolyProp hI hII i m).norm
  have ha_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbnd : ∀ t : ℝ, 0 ≤ t → ∀ z : CEuc n, ‖evalPolyFamily H t z‖ ≤ 1 * a t * ‖z‖ ^ 3 := by
    intro t ht z
    rw [one_mul, Finset.sum_mul]
    refine (norm_piLp_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [evalPolyFamily_apply]
    have hp := eq_sum_cubicMonomials (isHomogeneous_three_of_or_zero ((hII' t ht).2 i))
    conv_lhs => rw [hp]
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : monomial m ((H t i).coeff m) = C ((H t i).coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hm1, map_mul, eval_C, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_eval_monomial_le_pow_three hm z) (norm_nonneg _)
  refine ⟨1, a, zero_lt_one, ha_cont, ha_nonneg, hbnd, fun t ht x ↦ ?_⟩
  rw [realifyFamily_apply, LinearIsometryEquiv.norm_map]
  exact (hbnd t ht ((complexToRealEuclidean n).symm x)).trans_eq
    (by rw [LinearIsometryEquiv.norm_map])

/-- Continuous ball-Lipschitz bound for homogeneous cubic families `H` under `(i)`
(`SatisfiesPolyPropI`) and `(ii)`–`(iii)` (`SatisfiesPolyPropII`). -/
theorem exists_cubic_lipschitz_bound {n : ℕ} {lam : ℝ}
    {H : ℝ → Fin n → MvPolynomial (Fin n) ℂ} (hI : SatisfiesPolyPropI lam H)
    (hII : SatisfiesPolyPropII H) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ a t) ∧
      ∀ (t R : ℝ), 0 ≤ t → 0 ≤ R → ∀ z₁ z₂ : CEuc n, ‖z₁‖ ≤ R → ‖z₂‖ ≤ R →
        ‖evalPolyFamily H t z₁ - evalPolyFamily H t z₂‖ ≤ (3 * R ^ 2 * a t) * ‖z₁ - z₂‖ := by
  have hII' := satisfiesPolyPropII_iff.mp hII
  let a : ℝ → ℝ := fun t ↦ ∑ i : Fin n, ∑ m ∈ cubicMonomials n, ‖(H t i).coeff m‖
  refine ⟨a, continuousOn_finset_sum' _ fun i _ ↦ continuousOn_finset_sum' _ fun m _ ↦
      (continuousOn_coeff_of_satisfiesPolyProp hI hII i m).norm,
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun t R ht hR z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hmon : ∀ m ∈ cubicMonomials n,
      ‖MvPolynomial.eval (WithLp.ofLp z₁) (monomial m (1 : ℂ)) -
        MvPolynomial.eval (WithLp.ofLp z₂) (monomial m (1 : ℂ))‖ ≤ 3 * R ^ 2 * ‖z₁ - z₂‖ := by
    intro m hm
    obtain ⟨j, k, l, rfl⟩ := exists_triple_single_of_degree_three (mem_cubicMonomials_iff.mp hm)
    simp only [monomial_triple_single_eq, map_mul, eval_X]
    have htel : (z₁ j * z₁ k * z₁ l : ℂ) - z₂ j * z₂ k * z₂ l =
        (z₁ j - z₂ j) * z₁ k * z₁ l + z₂ j * (z₁ k - z₂ k) * z₁ l +
          z₂ j * z₂ k * (z₁ l - z₂ l) := by ring
    change ‖(z₁ j * z₁ k * z₁ l : ℂ) - z₂ j * z₂ k * z₂ l‖ ≤ 3 * R ^ 2 * ‖z₁ - z₂‖
    rw [htel]
    have hc1 : ∀ r : Fin n, ‖z₁ r‖ ≤ R := fun r ↦ (PiLp.norm_apply_le z₁ r).trans hz₁
    have hc2 : ∀ r : Fin n, ‖z₂ r‖ ≤ R := fun r ↦ (PiLp.norm_apply_le z₂ r).trans hz₂
    have hd : ∀ r : Fin n, ‖z₁ r - z₂ r‖ ≤ ‖z₁ - z₂‖ := fun r ↦ PiLp.norm_apply_le (z₁ - z₂) r
    have ht1 : ‖(z₁ j - z₂ j) * z₁ k * z₁ l‖ ≤ R ^ 2 * ‖z₁ - z₂‖ := by
      rw [norm_mul, norm_mul]
      calc ‖z₁ j - z₂ j‖ * ‖z₁ k‖ * ‖z₁ l‖
          ≤ (‖z₁ - z₂‖ * R) * R := mul_le_mul
            (mul_le_mul (hd j) (hc1 k) (norm_nonneg _) (norm_nonneg _))
            (hc1 l) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hR)
        _ = R ^ 2 * ‖z₁ - z₂‖ := by ring
    have ht2 : ‖z₂ j * (z₁ k - z₂ k) * z₁ l‖ ≤ R ^ 2 * ‖z₁ - z₂‖ := by
      rw [norm_mul, norm_mul]
      calc ‖z₂ j‖ * ‖z₁ k - z₂ k‖ * ‖z₁ l‖
          ≤ (R * ‖z₁ - z₂‖) * R := mul_le_mul
            (mul_le_mul (hc2 j) (hd k) (norm_nonneg _) hR)
            (hc1 l) (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))
        _ = R ^ 2 * ‖z₁ - z₂‖ := by ring
    have ht3 : ‖z₂ j * z₂ k * (z₁ l - z₂ l)‖ ≤ R ^ 2 * ‖z₁ - z₂‖ := by
      rw [norm_mul, norm_mul]
      calc ‖z₂ j‖ * ‖z₂ k‖ * ‖z₁ l - z₂ l‖
          ≤ (R * R) * ‖z₁ - z₂‖ := mul_le_mul
            (mul_le_mul (hc2 j) (hc2 k) (norm_nonneg _) hR)
            (hd l) (norm_nonneg _) (mul_nonneg hR hR)
        _ = R ^ 2 * ‖z₁ - z₂‖ := by ring
    calc ‖(z₁ j - z₂ j) * z₁ k * z₁ l + z₂ j * (z₁ k - z₂ k) * z₁ l +
            z₂ j * z₂ k * (z₁ l - z₂ l)‖
        ≤ (‖(z₁ j - z₂ j) * z₁ k * z₁ l‖ + ‖z₂ j * (z₁ k - z₂ k) * z₁ l‖) +
            ‖z₂ j * z₂ k * (z₁ l - z₂ l)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 3 * R ^ 2 * ‖z₁ - z₂‖ := by linarith
  calc ‖evalPolyFamily H t z₁ - evalPolyFamily H t z₂‖
      ≤ ∑ i : Fin n, ‖(evalPolyFamily H t z₁ - evalPolyFamily H t z₂) i‖ := norm_piLp_le_sum _
    _ = ∑ i : Fin n, ‖MvPolynomial.eval (WithLp.ofLp z₁) (H t i) -
          MvPolynomial.eval (WithLp.ofLp z₂) (H t i)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
    _ ≤ ∑ i : Fin n, (∑ m ∈ cubicMonomials n, ‖(H t i).coeff m‖) * (3 * R ^ 2 * ‖z₁ - z₂‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hp := eq_sum_cubicMonomials (isHomogeneous_three_of_or_zero ((hII' t ht).2 i))
        conv_lhs => rw [hp]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have hm1 : monomial m ((H t i).coeff m) = C ((H t i).coeff m) * monomial m 1 := by
          rw [C_mul_monomial, mul_one]
        rw [hm1, map_mul, map_mul, eval_C, eval_C, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hmon m hm) (norm_nonneg _)
    _ = (3 * R ^ 2 * a t) * ‖z₁ - z₂‖ := by dsimp only [a]; rw [← Finset.sum_mul]; ring

/-- One-dimensional homogeneous degree-3 discontinuity family `H(t)(X₀) = (t - 1)⁻¹ X₀³` (`0` at
`t = 1`). -/
noncomputable def discontinuousCubicFin1 (t : ℝ) : Fin 1 → MvPolynomial (Fin 1) ℂ :=
  ![C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 0 ^ 3]

theorem discontinuousCubicFin1_def (t : ℝ) :
    discontinuousCubicFin1 t =
      ![C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 0 ^ 3] := by rfl

@[simp, grind =] theorem discontinuousCubicFin1_apply_zero (t : ℝ) :
    discontinuousCubicFin1 t 0 =
      C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 0 ^ 3 := by rfl

/-- Two-dimensional nilpotent homogeneous degree-3 discontinuity family
`H(t)(X₀, X₁) = ((t - 1)⁻¹ X₁³, 0)` (`0` at `t = 1`), satisfying `(ii)` and `(iii)`
(`SatisfiesPolyPropII`) while violating `(i)` (`SatisfiesPolyPropI`). -/
noncomputable def lemma3CounterexampleH (t : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 1 ^ 3, 0]

theorem lemma3CounterexampleH_def (t : ℝ) :
    lemma3CounterexampleH t =
      ![C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 1 ^ 3, 0] := by rfl

@[simp, grind =] theorem lemma3CounterexampleH_apply_zero (t : ℝ) :
    lemma3CounterexampleH t 0 =
      C (((if t = 1 then (0 : ℝ) else (t - 1)⁻¹) : ℝ) : ℂ) * X 1 ^ 3 := by rfl

@[simp, grind =] theorem lemma3CounterexampleH_apply_one (t : ℝ) :
    lemma3CounterexampleH t 1 = 0 := by rfl

/-- Discrepancy counterexample for Remark 11 (`\label{L4}`, `\eqref{est-cubica}`,
`main.tex:987–992`, which omits `(i)` at `main.tex:901`):
1. On `ℂ¹`, `discontinuousCubicFin1` satisfies `(iii)` (`main.tex:905, 988`, zero or homogeneous
   of degree `3` at every `t ≥ 0`), yet admits no `C > 0` and `a` continuous on `[0, +∞)`
   bounding `‖H(t, z)‖ ≤ C a(t) ‖z‖³`.
2. On `ℂ²`, `lemma3CounterexampleH` satisfies both `(ii)` and `(iii)` (`SatisfiesPolyPropII`,
   nilpotent Jacobian and degree-3 homogeneity at every `t ≥ 0`), yet admits no `C > 0` and
   `a` continuous on `[0, +∞)` bounding `‖H(t, z)‖ ≤ C a(t) ‖z‖³`. -/
theorem lemma3_without_propI_counterexample :
    ((∀ t : ℝ, 0 ≤ t → ∀ i : Fin 1,
        discontinuousCubicFin1 t i = 0 ∨ (discontinuousCubicFin1 t i).IsHomogeneous 3) ∧
      ¬ ∃ (C : ℝ) (a : ℝ → ℝ), 0 < C ∧ ContinuousOn a (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ z : CEuc 1,
          ‖evalPolyFamily discontinuousCubicFin1 t z‖ ≤ C * a t * ‖z‖ ^ 3) ∧
    (SatisfiesPolyPropII lemma3CounterexampleH ∧
      ¬ ∃ (C : ℝ) (a : ℝ → ℝ), 0 < C ∧ ContinuousOn a (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ z : CEuc 2,
          ‖evalPolyFamily lemma3CounterexampleH t z‖ ≤ C * a t * ‖z‖ ^ 3) := by
  have hno_bound : ∀ {n : ℕ} (P : ℝ → Fin n → MvPolynomial (Fin n) ℂ) (z₀ : CEuc n),
      ‖z₀‖ = 1 → (∀ t : ℝ, t ≠ 1 → (t - 1)⁻¹ ≤ ‖evalPolyFamily P t z₀‖) →
      ¬ ∃ (C : ℝ) (a : ℝ → ℝ), 0 < C ∧ ContinuousOn a (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ z : CEuc n, ‖evalPolyFamily P t z‖ ≤ C * a t * ‖z‖ ^ 3 := by
    intro n P z₀ hz₀ hinv ⟨C, a, hC, ha, hbnd⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 2 ⊆ Ici 0))
    let B : ℝ := max (C * max M 0) 1 + 1
    have hB_pos : 1 < B := by dsimp [B]; linarith [le_max_right (C * max M 0) 1]
    let t : ℝ := 1 + B⁻¹
    have ht_mem : t ∈ Icc (0 : ℝ) 2 := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      have hinv_le : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB_pos.le
      dsimp [t]; linarith
    have ht_ne : t ≠ 1 := by
      have hpos : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans hB_pos)
      dsimp [t]; linarith
    have h1 : B ≤ ‖evalPolyFamily P t z₀‖ := by
      have hsub : (t - 1)⁻¹ = B := by dsimp [t]; rw [add_sub_cancel_left, inv_inv]
      rw [← hsub]; exact hinv t ht_ne
    have h2 : ‖evalPolyFamily P t z₀‖ ≤ C * max M 0 := by
      have hbt := hbnd t ht_mem.1 z₀
      rw [hz₀, one_pow, mul_one] at hbt
      have haM : a t ≤ max M 0 :=
        (le_abs_self (a t)).trans ((hM t ht_mem).trans (le_max_left M 0))
      exact hbt.trans (mul_le_mul_of_nonneg_left haM hC.le)
    have hlt : C * max M 0 < B := by dsimp [B]; linarith [le_max_left (C * max M 0) 1]
    linarith
  refine ⟨⟨fun t _ i ↦ ?_, ?_⟩, ⟨satisfiesPolyPropII_iff.mpr fun t _ ↦ ⟨fun z ↦ ?_, fun i ↦ ?_⟩,
    ?_⟩⟩
  · fin_cases i; exact Or.inr (isHomogeneous_C_mul_X_pow _ 0 3)
  · refine hno_bound discontinuousCubicFin1 (WithLp.toLp 2 ![1]) ?_ fun t ht ↦ ?_
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    · have hle :=
        PiLp.norm_apply_le (evalPolyFamily discontinuousCubicFin1 t (WithLp.toLp 2 ![1])) 0
      have hev : evalPolyFamily discontinuousCubicFin1 t (WithLp.toLp 2 ![1]) 0 =
          (((t - 1)⁻¹ : ℝ) : ℂ) := by simp [ht]
      rw [hev, Complex.norm_real, Real.norm_eq_abs] at hle
      exact (le_abs_self (t - 1)⁻¹).trans hle
  · refine ⟨2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply]
  · fin_cases i
    · exact Or.inr (isHomogeneous_C_mul_X_pow _ 1 3)
    · exact Or.inl rfl
  · refine hno_bound lemma3CounterexampleH (WithLp.toLp 2 ![0, 1]) ?_ fun t ht ↦ ?_
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    · have hle :=
        PiLp.norm_apply_le (evalPolyFamily lemma3CounterexampleH t (WithLp.toLp 2 ![0, 1])) 0
      have hev : evalPolyFamily lemma3CounterexampleH t (WithLp.toLp 2 ![0, 1]) 0 =
          (((t - 1)⁻¹ : ℝ) : ℂ) := by simp [ht]
      rw [hev, Complex.norm_real, Real.norm_eq_abs] at hle
      exact (le_abs_self (t - 1)⁻¹).trans hle

end CubicNormBound

end Papers.arxiv_2108_06416
