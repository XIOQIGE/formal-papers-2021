module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Santilli, Daniele Taufer,
   "First-degree prime ideals of composite extensions", arXiv:2111.04660,
   https://arxiv.org/abs/2111.04660, DOI: https://doi.org/10.1515/jmc-2024-0036. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Minpoly.Resultant

import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Polynomial Resultants and Additive Resultant Elimination

Formalization of the resultant preliminaries of Giordano Santilli and Daniele Taufer,
*First-degree prime ideals of composite extensions* (`arXiv:2111.04660v3`,
`main.tex`, lines 118–244).

This module bridges the row-shifted `(m + n) × (m + n)` Sylvester matrix presentation of the
paper to Mathlib's column-oriented `Polynomial.sylvester` and `Polynomial.resultant`, establishes
the split root-difference and root-evaluation product formulas together with the common-root
vanishing criterion in field extensions, connects point evaluation of `Polynomial.addResultant`
to `f.resultant (g.comp (C y - X))`, proves the split factorization, exact degree, monicity, and
pairwise-sum root annihilation of `f.addResultant g`, and resolves the symmetry identities for
`Polynomial.addResultant`.

## Main declarations

* `sylvesterRowShifted`, `sylvesterRowShifted_def`, `sylvesterRowShifted_apply`,
  `det_sylvesterRowShifted_eq_resultant`: row-shifted `(m + n) × (m + n)` Sylvester matrix of `f`
  and `g` at degree bounds `(n, m)` and equality of its determinant with `f.resultant g n m`.
* `resultant_eq_prod_roots_sub_of_split`: split root-difference product formula
  `R(f, g) = a_n^m b_m^n ∏_i ∏_j (α_i - β_j)` over a field extension.
* `resultant_eq_zero_iff_exists_common_root`: vanishing of `f.resultant g n m` (when
  `f.coeff n * g.coeff m ≠ 0`) if and only if `f` and `g` share a root in some field extension.
* `resultant_eq_prod_aeval_of_split`: split evaluation-product formulas
  `R(f, g) = a_n^m ∏_i g(α_i)` and `R(f, g) = (-1)^{n m} b_m^n ∏_j f(β_j)`.
* `eval_addResultant`: specialization `(f.addResultant g).eval y =
  f.resultant (g.comp (C y - X))` over any commutative ring.
* `addResultant_map_eq_prod_of_split`, `degree_and_monic_and_aeval_addResultant`: split
  factorization, exact degree `n * m`, monicity preservation, and root-sum annihilation
  `(f.addResultant g)(α_i + β_j) = 0`.
* `resultant_comp_C_X_sub_X_left`, `addResultant_comm`,
  `not_forall_neg_one_pow_mul_addResultant_eq_comm`: swap-sign identity for `R(g(y - x), f(x))`,
  exact commutativity `g.addResultant f = f.addResultant g`, and counterexample to the spurious
  `(-1)^{n m}` factor between `R_{f, g}` and `R_{g, f}`.

## Source correspondence

* `main.tex` (lines 118–244):
  * Row-shifted Sylvester matrix definition (`main.tex:122–141`): `sylvesterRowShifted`,
    `sylvesterRowShifted_def`, `sylvesterRowShifted_apply`, `det_sylvesterRowShifted_eq_resultant`.
  * Proposition 2.2 (`main.tex:149–160`): `resultant_eq_prod_roots_sub_of_split`.
  * Corollary 2.3 (`main.tex:164–167`):
    `resultant_eq_zero_iff_exists_common_root`.
  * Corollary 2.4 (`main.tex:171–177`): `resultant_eq_prod_aeval_of_split` (stated
    without the redundant hypothesis `a_n b_m ≠ 0`, strictly generalizing Corollary 2.4).
  * Notation 2.5 (`main.tex:183–190`): `Polynomial.addResultant` (imported from
    `PaperLib.FieldTheory.Minpoly.Resultant`), `eval_addResultant`.
  * Proposition 2.6 (`main.tex:192–211`): `addResultant_map_eq_prod_of_split`,
    `degree_and_monic_and_aeval_addResultant`.
  * Remark 2.7 (`main.tex:237–244`): `resultant_comp_C_X_sub_X_left`, `addResultant_comm`,
    `not_forall_neg_one_pow_mul_addResultant_eq_comm`.

## Formalization Notes

* `main.tex`, lines 237–244 (Remark 2.7, `arXiv:2111.04660v3`): the remark
  displays the chained identity `R(g(y - x), f(x)) = (-1)^{n m} R_{f, g}(y) = R_{g, f}(y)`. While
  the first equality `R(g(y - x), f(x)) = (-1)^{n m} R_{f, g}(y)` holds universally
  (`resultant_comp_C_X_sub_X_left`), the second equality `(-1)^{n m} R_{f, g}(y) = R_{g, f}(y)`
  omits the compensating `(-1)^{n m}` factor arising from the variable reflection `x ↦ y - x`.
  For `f(x) = x - 1` and `g(x) = x - 2` over `ℚ` (`n = m = 1`), `R_{f, g}(y) = R_{g, f}(y) =
  y - 3`, whereas `(-1)^{1 · 1} R_{f, g}(y) = 3 - y ≠ y - 3`
  (`not_forall_neg_one_pow_mul_addResultant_eq_comm`). The sharp identity over any commutative
  ring is `g.addResultant f = f.addResultant g` (`addResultant_comm`).
-/

public section

namespace Papers.arxiv_2111_04660

open Polynomial

/-! ### Row-Shifted Sylvester Matrix and Resultant Bridge -/

section SylvesterRowShifted

variable {R : Type*} [Semiring R]

/-- The row-shifted `(m + n) × (m + n)` Sylvester matrix of `f, g : R[X]` at degree bounds
`(n, m)`: its first `m` rows list the coefficients `f.coeff n, …, f.coeff 0` shifted right by
`0, …, m - 1` positions, and its remaining `n` rows list `g.coeff m, …, g.coeff 0` shifted right
by `0, …, n - 1` positions. -/
def sylvesterRowShifted (f g : R[X]) (n m : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun (i j : Fin (m + n)) ↦
    if (i : ℕ) < m then
      if (i : ℕ) ≤ j ∧ (j : ℕ) ≤ i + n then f.coeff (n - (j - i)) else 0
    else
      if (i : ℕ) - m ≤ j ∧ (j : ℕ) ≤ ((i : ℕ) - m) + m then
        g.coeff (m - (j - ((i : ℕ) - m)))
      else 0

/-- Definitional matrix presentation of `sylvesterRowShifted`. -/
theorem sylvesterRowShifted_def (f g : R[X]) (n m : ℕ) :
    sylvesterRowShifted f g n m =
      Matrix.of fun (i j : Fin (m + n)) ↦
        if (i : ℕ) < m then
          if (i : ℕ) ≤ j ∧ (j : ℕ) ≤ i + n then f.coeff (n - (j - i)) else 0
        else
          if (i : ℕ) - m ≤ j ∧ (j : ℕ) ≤ ((i : ℕ) - m) + m then
            g.coeff (m - (j - ((i : ℕ) - m)))
          else 0 :=
  (rfl)

/-- Entrywise evaluation formula for `sylvesterRowShifted`. -/
@[simp, grind =]
theorem sylvesterRowShifted_apply (f g : R[X]) (n m : ℕ) (i j : Fin (m + n)) :
    sylvesterRowShifted f g n m i j =
      if (i : ℕ) < m then
        if (i : ℕ) ≤ j ∧ (j : ℕ) ≤ i + n then f.coeff (n - (j - i)) else 0
      else
        if (i : ℕ) - m ≤ j ∧ (j : ℕ) ≤ ((i : ℕ) - m) + m then
          g.coeff (m - (j - ((i : ℕ) - m)))
        else 0 := by
  rw [sylvesterRowShifted_def, Matrix.of_apply]

private theorem reindex_transpose_submatrix_revPerm_sylvesterRowShifted
    (f g : R[X]) (n m : ℕ) :
    (((sylvesterRowShifted f g n m).submatrix Fin.revPerm Fin.revPerm).transpose).reindex
        (finCongr (add_comm m n)) (finCongr (add_comm m n)) =
      sylvester f g n m := by
  ext a b
  have ha : (a : ℕ) < n + m := a.isLt
  have hb : (b : ℕ) < n + m := b.isLt
  simp only [Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Matrix.transpose_apply, Fin.revPerm_apply, sylvesterRowShifted_apply, Fin.val_rev,
    Fin.val_cast]
  by_cases hbn : (b : ℕ) < n
  · rw [sylvester_apply_of_lt f g a b hbn, ite_eq_right (by omega)]
    by_cases hab : (b : ℕ) ≤ a ∧ (a : ℕ) ≤ b + m
    · rw [ite_eq_left hab, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hab, ite_eq_right (by omega)]
  · rw [sylvester_apply_of_le f g a b (by omega), ite_eq_left (by omega)]
    by_cases hab : (b : ℕ) ≤ a + n ∧ (a : ℕ) ≤ b
    · rw [ite_eq_left hab, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right hab, ite_eq_right (by omega)]

end SylvesterRowShifted

section SylvesterRowShiftedDet

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the determinant of the row-shifted Sylvester matrix
`sylvesterRowShifted f g n m` equals `f.resultant g n m`. -/
theorem det_sylvesterRowShifted_eq_resultant (f g : R[X]) (n m : ℕ) :
    (sylvesterRowShifted f g n m).det = f.resultant g n m := by
  rw [resultant, ← reindex_transpose_submatrix_revPerm_sylvesterRowShifted f g n m,
    Matrix.det_reindex_self, Matrix.det_transpose]
  have hsub :
      (sylvesterRowShifted f g n m).submatrix Fin.revPerm Fin.revPerm =
        (sylvesterRowShifted f g n m).reindex Fin.revPerm Fin.revPerm := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hsub, Matrix.det_reindex_self]

end SylvesterRowShiftedDet

/-! ### Split Resultant Formulas and Common-Root Criterion -/

section SplitResultant

private theorem resultant_prod_X_sub_C_left {R : Type*} [CommRing R] {n m : ℕ}
    (α : Fin n → R) {g : R[X]} (hg : g.natDegree ≤ m) :
    (∏ i : Fin n, (X - C (α i))).resultant g n m = ∏ i : Fin n, g.eval (α i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hdeg_prod : (∏ i : Fin n, (X - C (α i.castSucc))).natDegree ≤ n := by
      refine (natDegree_prod_le Finset.univ fun i : Fin n ↦ X - C (α i.castSucc)).trans ?_
      calc
        ∑ i : Fin n, (X - C (α i.castSucc)).natDegree ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum (f := fun i : Fin n ↦ (X - C (α i.castSucc)).natDegree)
            (g := fun _ ↦ 1) fun i _ ↦ natDegree_X_sub_C_le _
        _ = n := by simp
    rw [resultant_mul_left_of_natDegree_le hdeg_prod (natDegree_X_sub_C_le _) hg,
      ih (fun i ↦ α i.castSucc), resultant_X_sub_C_left g m (α (Fin.last n)) hg]

/-- If `f, g : k[X]` have degrees at most `n` and `m` and split over a field extension `L / k` as
`f = a_n ∏_{i < n} (X - α_i)` and `g = b_m ∏_{j < m} (X - β_j)`, then the image of
`f.resultant g n m` in `L` equals `a_n^m b_m^n ∏_i ∏_j (α_i - β_j)`. -/
theorem resultant_eq_prod_roots_sub_of_split {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : k[X]} {n m : ℕ} (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ m)
    {α : Fin n → L} {β : Fin m → L}
    (hf_split :
      f.map (algebraMap k L) = C (algebraMap k L (f.coeff n)) * ∏ i : Fin n, (X - C (α i)))
    (hg_split :
      g.map (algebraMap k L) = C (algebraMap k L (g.coeff m)) * ∏ j : Fin m, (X - C (β j))) :
    algebraMap k L (f.resultant g n m) =
      algebraMap k L (f.coeff n) ^ m * algebraMap k L (g.coeff m) ^ n *
        ∏ i : Fin n, ∏ j : Fin m, (α i - β j) := by
  by_cases ha : f.coeff n = 0
  · have hf0 : f = 0 := by
      apply Polynomial.map_injective (algebraMap k L) (algebraMap k L).injective
      simpa [ha] using hf_split
    subst hf0
    rw [coeff_zero, map_zero, resultant_zero_left, map_mul, map_pow, map_zero, map_pow]
    cases m <;> simp
  · by_cases hb : g.coeff m = 0
    · have hg0 : g = 0 := by
        apply Polynomial.map_injective (algebraMap k L) (algebraMap k L).injective
        simpa [hb] using hg_split
      subst hg0
      rw [coeff_zero, map_zero, resultant_zero_right, map_mul, map_pow, map_zero, map_pow]
      cases n <;> simp
    · let ι := algebraMap k L
      have haL : ι (f.coeff n) ≠ 0 := fun h ↦ ha (ι.injective (h.trans (map_zero ι).symm))
      have hbL : ι (g.coeff m) ≠ 0 := fun h ↦ hb (ι.injective (h.trans (map_zero ι).symm))
      have hn : f.natDegree = n := le_antisymm hf_deg (le_natDegree_of_ne_zero ha)
      have hm : g.natDegree = m := le_antisymm hg_deg (le_natDegree_of_ne_zero hb)
      have hf_map_deg : (f.map ι).natDegree = n := by
        have hP_deg : (∏ i : Fin n, (X - C (α i))).natDegree = n := by
          rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
          simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        rw [hf_split, natDegree_C_mul haL, hP_deg]
      have hg_map_deg : (g.map ι).natDegree = m := by
        have hQ_deg : (∏ j : Fin m, (X - C (β j))).natDegree = m := by
          rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
          simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        rw [hg_split, natDegree_C_mul hbL, hQ_deg]
      have hlhs : ι (f.resultant g n m) = (f.map ι).resultant (g.map ι) n m := by
        conv_lhs => rw [← hn, ← hm]
        rw [← resultant_map_of_natDegree_eq ι (natDegree_map_eq_of_injective ι.injective f)
          (natDegree_map_eq_of_injective ι.injective g)]
        change (f.map ι).resultant (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = _
        rw [hf_map_deg, hg_map_deg]
      change ι (f.resultant g n m) = _
      rw [hlhs, hf_split, resultant_C_mul_left, resultant_prod_X_sub_C_left α hg_map_deg.le]
      have heval : ∀ i : Fin n,
          (g.map ι).eval (α i) = ι (g.coeff m) * ∏ j : Fin m, (α i - β j) := by
        intro i
        rw [hg_split, eval_mul, eval_C, eval_prod]
        simp [ι]
      simp_rw [heval]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc]

/-- For polynomials `f, g : k[X]` of degrees at most `n` and `m` over a field `k` with
`f.coeff n * g.coeff m ≠ 0`, the resultant `f.resultant g n m` vanishes if and only if `f` and `g`
have a common root in some field extension `L` of `k` in the same universe. -/
theorem resultant_eq_zero_iff_exists_common_root.{u} {k : Type u} [Field k] {f g : k[X]}
    {n m : ℕ} (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ m)
    (hlead : f.coeff n * g.coeff m ≠ 0) :
    f.resultant g n m = 0 ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (x : L), aeval x f = 0 ∧ aeval x g = 0 := by
  have ha : f.coeff n ≠ 0 := left_ne_zero_of_mul hlead
  have hb : g.coeff m ≠ 0 := right_ne_zero_of_mul hlead
  have hf0 : f ≠ 0 := fun h ↦ ha (by simp [h])
  have hn : f.natDegree = n := le_antisymm hf_deg (le_natDegree_of_ne_zero ha)
  have hm : g.natDegree = m := le_antisymm hg_deg (le_natDegree_of_ne_zero hb)
  rw [← hn, ← hm, resultant_eq_zero_iff, and_iff_right (Or.inl hf0)]
  refine ⟨fun hnot_cop ↦ ?_, fun ⟨L, _, _, x, hxf, hxg⟩ hcop ↦ ?_⟩
  · classical
    let d := EuclideanDomain.gcd f g
    have hd_ne : d ≠ 0 := fun hd ↦ hf0 ((EuclideanDomain.gcd_eq_zero_iff.mp hd).1)
    have hd_not_unit : ¬ IsUnit d := by
      intro hunit
      obtain ⟨r, hr⟩ := hunit
      refine hnot_cop ⟨r⁻¹ * EuclideanDomain.gcdA f g, r⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
      calc
        r⁻¹ * EuclideanDomain.gcdA f g * f + r⁻¹ * EuclideanDomain.gcdB f g * g
          = ↑r⁻¹ * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
        _ = ↑r⁻¹ * d := by rw [← EuclideanDomain.gcd_eq_gcd_ab f g]
        _ = ↑r⁻¹ * ↑r := by rw [← hr]
        _ = 1 := Units.inv_mul r
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_not_unit hd_ne
    have hpf : p ∣ f := dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_left f g)
    have hpg : p ∣ g := dvd_trans hp_dvd (EuclideanDomain.gcd_dvd_right f g)
    have : Fact (Irreducible p) := ⟨hp_irr⟩
    refine ⟨AdjoinRoot p, inferInstance, inferInstance, AdjoinRoot.root p, ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := hpf
      simp [map_mul, AdjoinRoot.aeval_eq]
    · obtain ⟨q, rfl⟩ := hpg
      simp [map_mul, AdjoinRoot.aeval_eq]
  · obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (aeval x) huv
    simp only [map_add, map_mul, map_one, hxf, hxg, mul_zero, add_zero] at h1
    exact zero_ne_one h1

/-- If `f, g : k[X]` have degrees at most `n` and `m` and split over a field extension `L / k` as
`f = a_n ∏_{i < n} (X - α_i)` and `g = b_m ∏_{j < m} (X - β_j)`, then the image of
`f.resultant g n m` in `L` equals both `a_n^m ∏_i g(α_i)` and `(-1)^{n m} b_m^n ∏_j f(β_j)`. -/
theorem resultant_eq_prod_aeval_of_split {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : k[X]} {n m : ℕ} (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ m)
    {α : Fin n → L} {β : Fin m → L}
    (hf_split :
      f.map (algebraMap k L) = C (algebraMap k L (f.coeff n)) * ∏ i : Fin n, (X - C (α i)))
    (hg_split :
      g.map (algebraMap k L) = C (algebraMap k L (g.coeff m)) * ∏ j : Fin m, (X - C (β j))) :
    algebraMap k L (f.resultant g n m) =
        algebraMap k L (f.coeff n) ^ m * ∏ i : Fin n, aeval (α i) g ∧
      algebraMap k L (f.resultant g n m) =
        (-1 : L) ^ (n * m) * algebraMap k L (g.coeff m) ^ n * ∏ j : Fin m, aeval (β j) f := by
  have hres := resultant_eq_prod_roots_sub_of_split hf_deg hg_deg hf_split hg_split
  refine ⟨?_, ?_⟩
  · have hgi : ∀ i : Fin n,
        aeval (α i) g = algebraMap k L (g.coeff m) * ∏ j : Fin m, (α i - β j) := by
      intro i
      rw [← eval_map_algebraMap, hg_split, eval_mul, eval_C, eval_prod]
      simp
    simp_rw [hgi]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, hres]
  · have hfj : ∀ j : Fin m,
        aeval (β j) f =
          algebraMap k L (f.coeff n) * ((-1 : L) ^ n * ∏ i : Fin n, (α i - β j)) := by
      intro j
      rw [← eval_map_algebraMap, hf_split, eval_mul, eval_C, eval_prod]
      congr 1
      have hsub : ∀ i : Fin n, eval (β j) (X - C (α i)) = (-1 : L) * (α i - β j) := fun i ↦ by
        rw [eval_sub, eval_X, eval_C]
        ring
      simp_rw [hsub]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hfj]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Finset.prod_comm, hres]
    calc
      algebraMap k L (f.coeff n) ^ m * algebraMap k L (g.coeff m) ^ n *
          ∏ x : Fin n, ∏ y : Fin m, (α x - β y)
        = ((-1 : L) ^ (n * m) * (-1 : L) ^ (n * m)) * algebraMap k L (f.coeff n) ^ m *
            algebraMap k L (g.coeff m) ^ n * ∏ x : Fin n, ∏ y : Fin m, (α x - β y) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1 : L) ^ (n * m) * algebraMap k L (g.coeff m) ^ n *
            (algebraMap k L (f.coeff n) ^ m *
              ((-1 : L) ^ (n * m) * ∏ x : Fin n, ∏ y : Fin m, (α x - β y))) := by
          ring

end SplitResultant

/-! ### Specialization, Factorization, and Symmetry of `addResultant` -/

section AddResultant

private theorem comp_C_sub_X_involutive {R : Type*} [CommRing R] (h : R[X]) (y : R) :
    (h.comp (C y - X)).comp (C y - X) = h := by
  rw [comp_assoc]
  have hlin : (C y - X : R[X]).comp (C y - X) = X := by
    rw [sub_comp, C_comp, X_comp, sub_sub_cancel]
  rw [hlin, comp_X]

private theorem natDegree_comp_C_sub_X_le {R : Type*} [CommRing R] (h : R[X]) (y : R) :
    (h.comp (C y - X)).natDegree ≤ h.natDegree := by
  have hlin : (C y - X : R[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ natDegree_X_le)
    rw [natDegree_C]
    exact Nat.zero_le 1
  calc
    (h.comp (C y - X)).natDegree ≤ h.natDegree * (C y - X).natDegree := natDegree_comp_le
    _ ≤ h.natDegree * 1 := Nat.mul_le_mul_left _ hlin
    _ = h.natDegree := mul_one _

private theorem natDegree_comp_C_sub_X {R : Type*} [CommRing R] (h : R[X]) (y : R) :
    (h.comp (C y - X)).natDegree = h.natDegree := by
  apply le_antisymm (natDegree_comp_C_sub_X_le h y)
  calc
    h.natDegree = ((h.comp (C y - X)).comp (C y - X)).natDegree := by
      rw [comp_C_sub_X_involutive]
    _ ≤ (h.comp (C y - X)).natDegree := natDegree_comp_C_sub_X_le _ y

/-- Evaluating `f.addResultant g` at `y : R` yields the resultant of `f` and `g(y - X)`. -/
theorem eval_addResultant {R : Type*} [CommRing R] (f g : R[X]) (y : R) :
    (f.addResultant g).eval y = f.resultant (g.comp (C y - X)) := by
  have hevC : (evalRingHom y).comp C = RingHom.id R := RingHom.ext fun r ↦ by simp
  have hf_map : (f.map C).map (evalRingHom y) = f := by
    rw [Polynomial.map_map, hevC, Polynomial.map_id]
  have hg_map : (((g.map C).comp (C X - X) : R[X][X]).map (evalRingHom y)) =
      g.comp (C y - X) := by
    rw [Polynomial.map_comp, Polynomial.map_map, hevC, Polynomial.map_id, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, coe_evalRingHom, eval_X]
  rw [addResultant_def, ← coe_evalRingHom, ← resultant_map_map, hf_map, hg_map,
    ← natDegree_comp_C_sub_X g y]

/-- If `f, g : k[X]` have exact degrees `n` and `m` and split over `L / k` with roots `α` and `β`,
then `(f.addResultant g).map (algebraMap k L)` factors into linear factors `X - C (α i + β j)`
scaled by `f.leadingCoeff ^ m * g.leadingCoeff ^ n`. -/
theorem addResultant_map_eq_prod_of_split {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : k[X]} {n m : ℕ} (hf_deg : f.degree = n) (hg_deg : g.degree = m)
    {α : Fin n → L} {β : Fin m → L}
    (hf_split :
      f.map (algebraMap k L) = C (algebraMap k L f.leadingCoeff) * ∏ i : Fin n, (X - C (α i)))
    (hg_split :
      g.map (algebraMap k L) = C (algebraMap k L g.leadingCoeff) * ∏ j : Fin m, (X - C (β j))) :
    (f.addResultant g).map (algebraMap k L) =
      C (algebraMap k L (f.leadingCoeff ^ m * g.leadingCoeff ^ n)) *
        ∏ i : Fin n, ∏ j : Fin m, (X - C (α i + β j)) := by
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by rw [hf_deg]; exact WithBot.natCast_ne_bot n)
  have hg0 : g ≠ 0 := degree_ne_bot.mp (by rw [hg_deg]; exact WithBot.natCast_ne_bot m)
  have hn : f.natDegree = n := natDegree_eq_of_degree_eq_some hf_deg
  have hm : g.natDegree = m := natDegree_eq_of_degree_eq_some hg_deg
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hb : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  let f₁ : k[X] := C f.leadingCoeff⁻¹ * f
  let g₁ : k[X] := C g.leadingCoeff⁻¹ * g
  have hf₁_monic : f₁.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero ha), coeff_C_mul, ← leadingCoeff,
      inv_mul_cancel₀ ha]
  have hg₁_monic : g₁.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hb), coeff_C_mul, ← leadingCoeff,
      inv_mul_cancel₀ hb]
  have hf₁_deg : f₁.natDegree = n := by rw [natDegree_C_mul (inv_ne_zero ha), hn]
  have hg₁_deg : g₁.natDegree = m := by rw [natDegree_C_mul (inv_ne_zero hb), hm]
  have hf_eq : f = C f.leadingCoeff * f₁ := by
    simp [f₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha]
  have hg_eq : g = C g.leadingCoeff * g₁ := by
    simp [g₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hb]
  have hscale : f.addResultant g =
      C (f.leadingCoeff ^ m * g.leadingCoeff ^ n) * f₁.addResultant g₁ := by
    have hfC : f.map (C : k →+* k[X]) = C (C f.leadingCoeff) * f₁.map C := by
      conv_lhs => rw [hf_eq]
      rw [Polynomial.map_mul, Polynomial.map_C]
    have hgC : ((g.map C).comp (C X - X) : k[X][X]) =
        C (C g.leadingCoeff) * ((g₁.map C).comp (C X - X)) := by
      conv_lhs => rw [hg_eq]
      rw [Polynomial.map_mul, Polynomial.map_C, mul_comp, C_comp]
    rw [addResultant_def, addResultant_def, hn, hm, hf₁_deg, hg₁_deg, hfC, hgC,
      resultant_C_mul_left, resultant_C_mul_right, ← mul_assoc, ← C_pow, ← C_pow, ← C_mul]
  let ι := algebraMap k L
  have haL : ι f.leadingCoeff ≠ 0 := fun h ↦ ha (ι.injective (h.trans (map_zero ι).symm))
  have hbL : ι g.leadingCoeff ≠ 0 := fun h ↦ hb (ι.injective (h.trans (map_zero ι).symm))
  have hf₁_map : f₁.map ι = ∏ i : Fin n, (X - C (α i)) := by
    dsimp only [f₁, ι]
    rw [Polynomial.map_mul, Polynomial.map_C, hf_split, ← mul_assoc, ← C_mul, map_inv₀,
      inv_mul_cancel₀ haL, C_1, one_mul]
  have hg₁_map : g₁.map ι = ∏ j : Fin m, (X - C (β j)) := by
    dsimp only [g₁, ι]
    rw [Polynomial.map_mul, Polynomial.map_C, hg_split, ← mul_assoc, ← C_mul, map_inv₀,
      inv_mul_cancel₀ hbL, C_1, one_mul]
  let s : Multiset L := (Finset.univ : Finset (Fin n)).val.map α
  let t : Multiset L := (Finset.univ : Finset (Fin m)).val.map β
  have hf₁_ms : f₁.map ι = (s.map fun r ↦ X - C r).prod := by
    rw [hf₁_map, Finset.prod, Multiset.map_map]; rfl
  have hg₁_ms : g₁.map ι = (t.map fun r ↦ X - C r).prod := by
    rw [hg₁_map, Finset.prod, Multiset.map_map]; rfl
  have hf₁_splits : (f₁.map ι).Splits := by
    rw [hf₁_ms]
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Splits.X_sub_C r
  have hg₁_splits : (g₁.map ι).Splits := by
    rw [hg₁_ms]
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Splits.X_sub_C r
  have hf₁_roots : (f₁.map ι).roots = s := by rw [hf₁_ms, roots_multiset_prod_X_sub_C]
  have hg₁_roots : (g₁.map ι).roots = t := by rw [hg₁_ms, roots_multiset_prod_X_sub_C]
  rw [hscale, Polynomial.map_mul, Polynomial.map_C, map_addResultant hf₁_monic hg₁_monic ι,
    addResultant_eq_prod_roots (hf₁_monic.map ι) (hg₁_monic.map ι) hf₁_splits hg₁_splits,
    hf₁_roots, hg₁_roots]
  congr 1
  simp only [s, t, Finset.prod, Multiset.map_map]
  rfl

/-- If `f, g : k[X]` have exact degrees `n` and `m` and split over `L / k` with roots `α` and `β`,
then `f.addResultant g` has exact degree `n * m`, is monic whenever `f` and `g` are both monic,
and vanishes at every pairwise sum `α i + β j`. -/
theorem degree_and_monic_and_aeval_addResultant {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : k[X]} {n m : ℕ} (hf_deg : f.degree = n) (hg_deg : g.degree = m)
    {α : Fin n → L} {β : Fin m → L}
    (hf_split :
      f.map (algebraMap k L) = C (algebraMap k L f.leadingCoeff) * ∏ i : Fin n, (X - C (α i)))
    (hg_split :
      g.map (algebraMap k L) = C (algebraMap k L g.leadingCoeff) * ∏ j : Fin m, (X - C (β j))) :
    (f.addResultant g).degree = ↑(n * m) ∧
      (f.Monic → g.Monic → (f.addResultant g).Monic) ∧
      ∀ (i : Fin n) (j : Fin m), aeval (α i + β j) (f.addResultant g) = 0 := by
  have hprod := addResultant_map_eq_prod_of_split hf_deg hg_deg hf_split hg_split
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by rw [hf_deg]; exact WithBot.natCast_ne_bot n)
  have hg0 : g ≠ 0 := degree_ne_bot.mp (by rw [hg_deg]; exact WithBot.natCast_ne_bot m)
  have hc : algebraMap k L (f.leadingCoeff ^ m * g.leadingCoeff ^ n) ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero m (leadingCoeff_ne_zero.mpr hf0))
      (pow_ne_zero n (leadingCoeff_ne_zero.mpr hg0))
      ((algebraMap k L).injective (h.trans (map_zero _).symm))
  refine ⟨?_, fun hf hg ↦ hf.addResultant hg, fun i j ↦ ?_⟩
  · have hP_monic : (∏ i : Fin n, ∏ j : Fin m, (X - C (α i + β j))).Monic :=
      monic_prod_of_monic _ _ fun i _ ↦ monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hP_deg : (∏ i : Fin n, ∏ j : Fin m, (X - C (α i + β j))).natDegree = n * m := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦
        monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
      have hinner : ∀ i : Fin n, (∏ j : Fin m, (X - C (α i + β j))).natDegree = m := by
        intro i
        rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← degree_map_eq_of_injective (algebraMap k L).injective (f.addResultant g), hprod,
      degree_C_mul hc, degree_eq_natDegree hP_monic.ne_zero, hP_deg]
  · rw [← eval_map_algebraMap, hprod, eval_mul, eval_prod]
    have hzero_i :
        (∏ b : Fin m, (X - C (α i + β b))).eval (α i + β j) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero_i, mul_zero]

/-- Swapping the order of arguments in the resultant defining `addResultant` multiplies the
polynomial by `(-1) ^ (f.natDegree * g.natDegree)`. -/
theorem resultant_comp_C_X_sub_X_left {R : Type*} [CommRing R] (f g : R[X]) :
    resultant ((g.map C).comp (C X - X) : R[X][X]) (f.map C) g.natDegree f.natDegree =
      (-1 : R[X]) ^ (f.natDegree * g.natDegree) * f.addResultant g := by
  rw [resultant_comm, mul_comm g.natDegree f.natDegree, ← addResultant_def]

private theorem scaleRoots_neg_one_eq_C_pow_mul_comp_neg_X {S : Type*} [CommRing S] (p : S[X]) :
    p.scaleRoots (-1) = C ((-1 : S) ^ p.natDegree) * p.comp (-X) := by
  ext k
  rw [coeff_scaleRoots, coeff_C_mul]
  have hnegX : (-X : S[X]) = C (-1 : S) * X := by simp
  have hcomp : p.comp (-X) =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * (-1 : S) ^ i) * X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comp, C_comp, X_pow_comp, hnegX, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  rw [hcomp, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    calc
      p.coeff k * (-1 : S) ^ (p.natDegree - k)
        = p.coeff k * ((-1 : S) ^ (p.natDegree - k) * ((-1 : S) ^ k * (-1 : S) ^ k)) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : S) ^ ((p.natDegree - k) + k) * (p.coeff k * (-1 : S) ^ k) := by
          rw [pow_add]; ring
      _ = (-1 : S) ^ p.natDegree * (p.coeff k * (-1 : S) ^ k) := by
          rw [Nat.sub_add_cancel hk]
  · rw [Finset.sum_ite_eq, ite_eq_right (fun h ↦ hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk), zero_mul, mul_zero]

/-- Over any commutative ring `R`, `Polynomial.addResultant` is symmetric:
`g.addResultant f = f.addResultant g`. -/
theorem addResultant_comm {R : Type*} [CommRing R] (f g : R[X]) :
    g.addResultant f = f.addResultant g := by
  let a : R[X] := X
  let F : R[X][X] := f.map C
  let G : R[X][X] := g.map C
  have hF_deg : F.natDegree = f.natDegree := natDegree_map_eq_of_injective C_injective f
  have hG_deg : G.natDegree = g.natDegree := natDegree_map_eq_of_injective C_injective g
  have hGc_deg : (G.comp (C a - X)).natDegree = g.natDegree :=
    (natDegree_comp_C_sub_X G a).trans hG_deg
  have hFneg_deg : (F.comp (-X)).natDegree = f.natDegree := by
    simpa [a] using (natDegree_comp_C_sub_X F 0).trans hF_deg
  have hGc_neg : (G.comp (C a - X)).comp (-X) = G.taylor a := by
    rw [taylor_apply, comp_assoc]
    congr 1
    rw [sub_comp, C_comp, X_comp, sub_neg_eq_add, add_comm]
  have hscale := resultant_scaleRoots F (G.comp (C a - X)) (-1 : R[X])
  rw [natDegree_scaleRoots, natDegree_scaleRoots, hF_deg, hGc_deg,
    scaleRoots_neg_one_eq_C_pow_mul_comp_neg_X F,
    scaleRoots_neg_one_eq_C_pow_mul_comp_neg_X (G.comp (C a - X)),
    hF_deg, hGc_deg, resultant_C_mul_left, resultant_C_mul_right, ← pow_mul, ← pow_mul,
    mul_comm g.natDegree f.natDegree, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul, hGc_neg] at hscale
  have htaylor_F : (F.comp (-X)).taylor (-a) = F.comp (C a - X) := by
    rw [taylor_apply, comp_assoc]
    congr 1
    rw [neg_comp, X_comp, map_neg, neg_add_rev, neg_neg, sub_eq_add_neg]
  have htaylor_G : (G.taylor a).taylor (-a) = G := by
    rw [taylor_apply, taylor_apply, comp_assoc]
    have hlin : (X + C a).comp (X + C (-a)) = (X : R[X][X]) := by
      rw [add_comp, X_comp, C_comp, map_neg, add_assoc, neg_add_cancel, add_zero]
    rw [hlin, comp_X]
  have htaylor := resultant_taylor (F.comp (-X)) (G.taylor a) (-a)
  rw [natDegree_taylor, natDegree_taylor, hFneg_deg, natDegree_taylor, hG_deg, htaylor_F,
    htaylor_G] at htaylor
  rw [addResultant_def, addResultant_def]
  change resultant G (F.comp (C a - X)) g.natDegree f.natDegree =
    resultant F (G.comp (C a - X)) f.natDegree g.natDegree
  have hcomm : resultant (F.comp (C a - X)) G f.natDegree g.natDegree =
      (-1 : R[X]) ^ (f.natDegree * g.natDegree) *
        resultant G (F.comp (C a - X)) g.natDegree f.natDegree :=
    resultant_comm _ _ _ _
  calc
    resultant G (F.comp (C a - X)) g.natDegree f.natDegree
      = (-1 : R[X]) ^ (f.natDegree * g.natDegree) *
          ((-1 : R[X]) ^ (f.natDegree * g.natDegree) *
            resultant G (F.comp (C a - X)) g.natDegree f.natDegree) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R[X]) ^ (f.natDegree * g.natDegree) *
          resultant (F.comp (C a - X)) G f.natDegree g.natDegree := by
        rw [← hcomm]
    _ = (-1 : R[X]) ^ (f.natDegree * g.natDegree) *
          resultant (F.comp (-X)) (G.taylor a) f.natDegree g.natDegree := by
        rw [← htaylor]
    _ = resultant F (G.comp (C a - X)) f.natDegree g.natDegree := by
        rw [hscale, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Counterexample to the sign-slipped identity `(-1)^{n m} R_{f, g}(y) = R_{g, f}(y)` over `ℚ[X]`,
witnessed by `f = X - 1` and `g = X - 2`. -/
theorem not_forall_neg_one_pow_mul_addResultant_eq_comm :
    ¬ ∀ (f g : ℚ[X]),
      (-1 : ℚ[X]) ^ (f.natDegree * g.natDegree) * f.addResultant g = g.addResultant f := by
  intro h
  have h12 := h (X - C 1) (X - C 2)
  rw [addResultant_comm (X - C 1 : ℚ[X]) (X - C 2), natDegree_X_sub_C, natDegree_X_sub_C] at h12
  have hev := congrArg (eval (0 : ℚ)) h12
  have hdeg2 : ((X - C 2 : ℚ[X]).comp (C 0 - X)).natDegree ≤ 1 :=
    (natDegree_comp_C_sub_X (X - C 2 : ℚ[X]) 0).trans_le (natDegree_X_sub_C_le 2)
  simp only [mul_one, pow_one, neg_one_mul, eval_neg, eval_addResultant] at hev
  rw [natDegree_X_sub_C, natDegree_comp_C_sub_X, natDegree_X_sub_C,
    resultant_X_sub_C_left _ 1 1 hdeg2] at hev
  simp only [eval_comp, eval_sub, eval_C, eval_X] at hev
  norm_num at hev

end AddResultant

end Papers.arxiv_2111_04660

end
