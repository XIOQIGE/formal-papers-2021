module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi, "Linear complementary dual
code-based Multi-secret sharing scheme", arXiv:2112.05469 (v1), https://arxiv.org/abs/2112.05469.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2112_05469.Examples
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Security Analysis, Information Rate, and Scheme Comparison

This module formalizes Section 5 and Section 6 (including Table 1) of Haradhan Ghosh, Sanjit
Bhowmick, Pramod Kumar Maurya, and Satya Bagchi, *"Linear complementary dual code-based
Multi-secret sharing scheme"* (`arXiv:2112.05469v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2112_05469.trueBasisExtensionCount`,
  `Papers.arxiv_2112_05469.trueBasisExtensionCount_def`,
  `Papers.arxiv_2112_05469.paperBasisExtensionCount`,
  `Papers.arxiv_2112_05469.paperBasisExtensionCount_def`: exact unordered basis-extension count
  over a finite field versus the Section 5.1 formula `X(k, t)`.
* `Papers.arxiv_2112_05469.card_ordered_basis_extensions`,
  `Papers.arxiv_2112_05469.factorial_mul_card_unordered_basis_extensions`,
  `Papers.arxiv_2112_05469.card_unordered_basis_extensions`,
  `Papers.arxiv_2112_05469.card_complementary_share_choices`,
  `Papers.arxiv_2112_05469.trueBasisExtensionCount_lt_paperBasisExtensionCount`,
  `Papers.arxiv_2112_05469.paperBasisExtensionCount_counterexample`: exact ordered and unordered
  basis-extension counts, complementary share realizations, and strict overcounting comparison and
  counterexample for `X(k, t)`.
* `Papers.arxiv_2112_05469.scheme_not_perfect`,
  `Papers.arxiv_2112_05469.ex2_nonperfect_one_share`,
  `Papers.arxiv_2112_05469.ex2_nonperfect_four_shares`: non-perfectness showing that `t < k`
  linearly independent participants are unauthorized yet shrink the consistent secret space,
  together with concrete counterexamples from Example 2 (`64 < 256` for `t = 1` and `2 < 256` for
  `t = 4`).
* `Papers.arxiv_2112_05469.infoRate`, `Papers.arxiv_2112_05469.infoRate_def`,
  `Papers.arxiv_2112_05469.infoRate_nonneg`, `Papers.arxiv_2112_05469.infoRate_lt_one`,
  `Papers.arxiv_2112_05469.infoRate_strictMono`,
  `Papers.arxiv_2112_05469.tendsto_infoRate_atTop`,
  `Papers.arxiv_2112_05469.card_secretSpace_eq`, `Papers.arxiv_2112_05469.card_share_eq`,
  `Papers.arxiv_2112_05469.card_secretSpace_lt_card_share`: information rate `n / (n + 2)`
  converging to `1` as `n → ∞`, while `|R^n| < |Share R n|` for finite `n`.
* `Papers.arxiv_2112_05469.card_code_eq_pow`,
  `Papers.arxiv_2112_05469.card_secretSpace_gt_card_code`,
  `Papers.arxiv_2112_05469.card_GL_localRing`,
  `Papers.arxiv_2112_05469.exactLocalCoalitionCount`,
  `Papers.arxiv_2112_05469.exactLocalCoalitionCount_def`,
  `Papers.arxiv_2112_05469.fieldCoalitionCount`,
  `Papers.arxiv_2112_05469.fieldCoalitionCount_def`,
  `Papers.arxiv_2112_05469.paperLocalCoalitionCount`,
  `Papers.arxiv_2112_05469.paperLocalCoalitionCount_def`,
  `Papers.arxiv_2112_05469.card_coalitions_localRing`,
  `Papers.arxiv_2112_05469.card_coalitions_field`,
  `Papers.arxiv_2112_05469.card_localRing_eq_mul`,
  `Papers.arxiv_2112_05469.paperLocalCoalitionCount_counterexample`,
  `Papers.arxiv_2112_05469.exactLocalCoalitionCount_lt_paperLocalCoalitionCount`,
  `Papers.arxiv_2112_05469.coalitionCount_field_lt_localRing`: participant and secret space sizes,
  cardinality of `GL_k(R)` over a finite commutative local ring, exact coalition counts over local
  rings and finite fields, comparison with Table 1, and counterexample over `ZMod 4`.

## Source correspondence

* `main.tex` (`arXiv:2112.05469v1`):
  * Abstract & Section 2.1 (perfectness): `scheme_not_perfect`, `ex2_nonperfect_one_share`,
    `ex2_nonperfect_four_shares`.
  * Section 5.1 (basis-extension security analysis): `trueBasisExtensionCount`,
    `paperBasisExtensionCount`, `card_ordered_basis_extensions`,
    `card_unordered_basis_extensions`, `card_complementary_share_choices`,
    `trueBasisExtensionCount_lt_paperBasisExtensionCount`,
    `paperBasisExtensionCount_counterexample`, `scheme_not_perfect`.
  * Section 5.2 (information theoretic efficiency): `infoRate`, `infoRate_nonneg`,
    `infoRate_lt_one`, `infoRate_strictMono`, `tendsto_infoRate_atTop`, `card_secretSpace_eq`,
    `card_share_eq`, `card_secretSpace_lt_card_share`.
  * Section 6 & Table 1 (comparison of schemes): `card_code_eq_pow`,
    `card_secretSpace_gt_card_code`, `card_GL_localRing`, `exactLocalCoalitionCount`,
    `fieldCoalitionCount`, `paperLocalCoalitionCount`, `card_coalitions_localRing`,
    `card_coalitions_field`, `card_localRing_eq_mul`,
    `paperLocalCoalitionCount_counterexample`,
    `exactLocalCoalitionCount_lt_paperLocalCoalitionCount`, `coalitionCount_field_lt_localRing`.

## Formalization Notes

* In `arXiv:2112.05469v1`, Section 5.1 states that the number of ways to extend a basis of `V_t`
  (`dim V_t = t`) to a basis of `C` (`dim C = k`) over `F_q` is
  `X(k, t) = (∏_{i=0}^{k-1} (q^k - q^i)) / ((k - t)! * ∏_{i=0}^{t-1} (q^t - q^i))`. The true
  count of unordered basis extensions (`(k - t)`-element subsets spanning a complement of `V_t`) is
  `(∏_{i=t}^{k-1} (q^k - q^i)) / (k - t)!`; the formula `X(k, t)` replaces the denominator factor
  `∏_{i=0}^{t-1} (q^k - q^i)` by `∏_{i=0}^{t-1} (q^t - q^i)` and strictly overcounts for all
  `2 ≤ q`, `0 < t < k` (`trueBasisExtensionCount_lt_paperBasisExtensionCount`, giving `6` vs `2`
  at `q = 2, k = 2, t = 1`).
* The Abstract and Section 5.2/6/7 describe the scheme as "perfect" and "ideal" ("all the schemes
  in Table 1 are ideal because the size of each secret is equal to the size of any shares"). Even
  for `t = 1 < k` linearly independent participants, knowing `(c_i, x_i, y_i)` restricts the
  consistent secrets to at most `|R|^(n - t) < |R|^n` (`scheme_not_perfect`; in Example 2, `1`
  share leaves `64 < 256` secrets and `4 < 5` shares leave `2 < 256` secrets), so the scheme is
  not perfect; moreover `|R^n| = |R|^n < |R|^(n + 2) = |Share R n|` for every finite `n`
  (`card_secretSpace_lt_card_share`), so the scheme is asymptotically rather than strictly ideal.
* Table 1 in Section 6 lists the number of `k`-coalitions over a finite commutative local ring `R`
  of cardinality `r` as `(∏_{i=0}^{k-1} (r^k - r^i)) / k!`. Over a non-field local ring `R` with
  maximal ideal `m` (`|m| ≥ 2`) and residue field `K` (`|K| = q₀`), the true coalition count is
  `|GL_k(R)| / k! = (|m|^(k^2) * ∏_{i=0}^{k-1} (q₀^k - q₀^i)) / k!` (`card_coalitions_localRing`),
  `exactLocalCoalitionCount_lt_paperLocalCoalitionCount`, witnessing `2 ≠ 3` for `n = k = 1` over
  `ZMod 4` and `48` vs `90` at `k = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05469

open scoped Matrix Nat

/-! ### 1. Basis-extension combinatorics and complementary share choices (Section 5.1) -/

section BasisExtensions

/-- True number of unordered extensions of a `t`-dimensional subspace basis to a basis of a
`k`-dimensional vector space over a finite field of order `q`. -/
def trueBasisExtensionCount (q k t : ℕ) : ℕ :=
  (∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i)) / (k - t)!

/-- Definitional characterization of `trueBasisExtensionCount`. -/
theorem trueBasisExtensionCount_def (q k t : ℕ) :
    trueBasisExtensionCount q k t = (∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i)) / (k - t)! :=
  rfl

/-- The Section 5.1 formula `X(k, t)` claimed in `arXiv:2112.05469v1` for the number of basis
extensions over a finite field of order `q`. -/
def paperBasisExtensionCount (q k t : ℕ) : ℕ :=
  (∏ i ∈ Finset.range k, (q ^ k - q ^ i)) / ((k - t)! * ∏ i ∈ Finset.range t, (q ^ t - q ^ i))

/-- Definitional characterization of `paperBasisExtensionCount`. -/
theorem paperBasisExtensionCount_def (q k t : ℕ) :
    paperBasisExtensionCount q k t =
      (∏ i ∈ Finset.range k, (q ^ k - q ^ i)) /
        ((k - t)! * ∏ i ∈ Finset.range t, (q ^ t - q ^ i)) :=
  rfl

private lemma linearIndependent_sumElim_iff_mkQ {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {t m : ℕ} {v : Fin t → V} (hv : LinearIndependent F v) (w : Fin m → V) :
    LinearIndependent F (Sum.elim v w) ↔
      LinearIndependent F (fun j ↦ (Submodule.span F (Set.range v)).mkQ (w j)) := by
  let V_t := Submodule.span F (Set.range v)
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro c hc
    have hker : ∑ j : Fin m, c j • w j ∈ LinearMap.ker V_t.mkQ := by
      rw [LinearMap.mem_ker, map_sum]
      simpa only [map_smul] using hc
    rw [Submodule.ker_mkQ] at hker
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hker
    have hsum : ∑ u : Fin t ⊕ Fin m,
        Sum.elim a (fun j ↦ -c j) u • Sum.elim v w u = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, ha, add_neg_cancel]
    intro j
    have hj := h (Sum.elim a (fun j ↦ -c j)) hsum (Sum.inr j)
    simp only [Sum.elim_inr, neg_eq_zero] at hj
    exact hj
  · intro hw
    rw [Fintype.linearIndependent_iff] at hv hw ⊢
    intro g hg
    have hg' : (∑ i : Fin t, g (Sum.inl i) • v i) + (∑ j : Fin m, g (Sum.inr j) • w j) = 0 := by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
    have hq : ∑ j : Fin m, g (Sum.inr j) • V_t.mkQ (w j) = 0 := by
      have h0 := congrArg V_t.mkQ hg'
      rw [map_add, map_sum, map_sum, map_zero] at h0
      have hv0 : ∑ i : Fin t, V_t.mkQ (g (Sum.inl i) • v i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hvi : V_t.mkQ (v i) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨i, rfl⟩
        rw [map_smul, hvi, smul_zero]
      rw [hv0, zero_add] at h0
      simpa only [map_smul] using h0
    have hright : ∀ j : Fin m, g (Sum.inr j) = 0 := hw _ hq
    have hleft_sum : ∑ i : Fin t, g (Sum.inl i) • v i = 0 := by
      simpa only [hright, zero_smul, Finset.sum_const_zero, add_zero] using hg'
    have hleft : ∀ i : Fin t, g (Sum.inl i) = 0 := hv _ hleft_sum
    rintro (i | j)
    · exact hleft i
    · exact hright j

private lemma nat_card_linearIndependent_quot {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {t : ℕ} (ht : t ≤ Module.finrank F V)
    {v : Fin t → V} (hv : LinearIndependent F v) :
    let V_t := Submodule.span F (Set.range v)
    Nat.card { u : Fin (Module.finrank F V - t) → V ⧸ V_t // LinearIndependent F u } =
      ∏ j : Fin (Module.finrank F V - t),
        (Fintype.card F ^ (Module.finrank F V - t) - Fintype.card F ^ (j : ℕ)) := by
  intro V_t
  have _ : Finite (V ⧸ V_t) := Finite.of_surjective V_t.mkQ (Submodule.mkQ_surjective V_t)
  have _ : Module.Finite F V := Module.Finite.of_finite
  have hsum := Submodule.finrank_quotient_add_finrank V_t
  have hVt : Module.finrank F V_t = t := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hqdim : Module.finrank F (V ⧸ V_t) = Module.finrank F V - t := by
    omega
  simpa only [hqdim] using card_linearIndependent (K := F) (V := V ⧸ V_t) (le_of_eq hqdim.symm)

/-- Number of ordered `(k - t)`-tuples extending a linearly independent `t`-tuple to a basis of a
`k`-dimensional vector space over a finite field of order `q`. -/
theorem card_ordered_basis_extensions {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] {t : ℕ} (ht : t ≤ Module.finrank F V) {v : Fin t → V}
    (hv : LinearIndependent F v) :
    let k := Module.finrank F V
    let q := Fintype.card F
    Nat.card { w : Fin (k - t) → V // LinearIndependent F (Sum.elim v w) } =
      ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i) := by
  classical
  intro k q
  let V_t := Submodule.span F (Set.range v)
  obtain ⟨sec, hsec⟩ := V_t.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective V_t))
  have hsec_apply : ∀ y : V ⧸ V_t, V_t.mkQ (sec y) = y := fun y ↦
    DFunLike.congr_fun hsec y
  have hmk_zero : ∀ z : V_t, V_t.mkQ (z : V) = 0 := fun z ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact z.2
  let e : { w : Fin (k - t) → V // LinearIndependent F (Sum.elim v w) } ≃
      { u : Fin (k - t) → V ⧸ V_t // LinearIndependent F u } × (Fin (k - t) → V_t) :=
    { toFun := fun w ↦
        (⟨fun j ↦ V_t.mkQ (w.1 j), (linearIndependent_sumElim_iff_mkQ hv w.1).mp w.2⟩,
          fun j ↦ ⟨w.1 j - sec (V_t.mkQ (w.1 j)), by
            have hker : w.1 j - sec (V_t.mkQ (w.1 j)) ∈ LinearMap.ker V_t.mkQ := by
              rw [LinearMap.mem_ker, map_sub, hsec_apply, sub_self]
            rwa [Submodule.ker_mkQ] at hker⟩)
      invFun := fun ⟨u, z⟩ ↦
        ⟨fun j ↦ sec (u.1 j) + (z j : V), (linearIndependent_sumElim_iff_mkQ hv _).mpr (by
          have hu : (fun j ↦ V_t.mkQ (sec (u.1 j) + (z j : V))) = u.1 := by
            ext j
            rw [map_add, hsec_apply, hmk_zero, add_zero]
          rw [hu]
          exact u.2)⟩
      left_inv := fun w ↦ by ext j; simp
      right_inv := fun ⟨u, z⟩ ↦ by
        apply Prod.ext
        · ext j
          change V_t.mkQ (sec (u.1 j) + (z j : V)) = u.1 j
          rw [map_add, hsec_apply, hmk_zero, add_zero]
        · ext j
          change (sec (u.1 j) + (z j : V)) - sec (V_t.mkQ (sec (u.1 j) + (z j : V))) = (z j : V)
          rw [map_add, hsec_apply, hmk_zero, add_zero, add_sub_cancel_left] }
  have _ : Fintype V_t := Fintype.ofFinite V_t
  have hVt_card : Nat.card V_t = q ^ t := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V_t),
      finrank_span_eq_card hv, Fintype.card_fin]
  have hprod_card :
      Nat.card { w : Fin (k - t) → V // LinearIndependent F (Sum.elim v w) } =
        (∏ j : Fin (k - t), (q ^ (k - t) - q ^ (j : ℕ))) * (q ^ t) ^ (k - t) := by
    rw [Nat.card_congr e, Nat.card_prod, nat_card_linearIndependent_quot ht hv, Nat.card_fun,
      Nat.card_fin, hVt_card]
  rw [hprod_card]
  have hpow_const : (q ^ t) ^ (k - t) = ∏ _j : Fin (k - t), q ^ t := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow_const, ← Finset.prod_mul_distrib]
  have hmul_eq : ∀ j : Fin (k - t), (q ^ (k - t) - q ^ (j : ℕ)) * q ^ t = q ^ k - q ^ (t + j) := by
    intro j
    rw [Nat.sub_mul, ← pow_add, ← pow_add, Nat.sub_add_cancel ht, add_comm (j : ℕ) t]
  rw [Finset.prod_congr rfl fun j _ ↦ hmul_eq j]
  refine Finset.prod_bij (fun j _ ↦ t + (j : ℕ)) (fun j _ ↦ by simp; omega)
    (fun j₁ j₂ _ _ h ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun j _ ↦ rfl)
  rw [Finset.mem_Ico] at hi
  exact ⟨⟨i - t, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private lemma isCompl_span_of_linearIndependent_sumElim {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] {t m : ℕ}
    (htm : t + m = Module.finrank F V) {v : Fin t → V} {w : Fin m → V}
    (h : LinearIndependent F (Sum.elim v w)) :
    IsCompl (Submodule.span F (Set.range v)) (Submodule.span F (Set.range w)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx1
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx2
    have hsum : ∑ u : Fin t ⊕ Fin m,
        Sum.elim a (fun j ↦ -b j) u • Sum.elim v w u = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, ha, hb,
        add_neg_cancel]
    have ha0 : ∀ i, a i = 0 := fun i ↦ by
      have hi := (Fintype.linearIndependent_iff.mp h) _ hsum (Sum.inl i)
      simpa only [Sum.elim_inl] using hi
    rw [← ha]
    simp [ha0]
  · have hrange : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
      ext x
      exact ⟨fun ⟨u, hu⟩ ↦ by cases u with | inl i => exact Or.inl ⟨i, hu⟩ | inr j =>
        exact Or.inr ⟨j, hu⟩, fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩)
          fun ⟨j, hj⟩ ↦ ⟨Sum.inr j, hj⟩⟩
    rw [← Submodule.span_union, ← hrange]
    exact Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card h, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, htm])

private noncomputable def canonFinsetEquiv {α : Type*} {m : ℕ} (S : Finset α) (hS : S.card = m) :
    Fin m ≃ S :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm

private lemma canonFinsetEquiv_symm_eq {α : Type*} {m : ℕ} {S' S : Finset α}
    {hS' : S'.card = m} {hS : S.card = m} (hEq : S' = S) {x : S'} {y : S}
    (hxy : (x : α) = (y : α)) :
    (canonFinsetEquiv S' hS').symm x = (canonFinsetEquiv S hS).symm y := by
  subst hEq
  congr 1
  exact Subtype.ext hxy

/-- Factorial identity for unordered basis extensions: `(k - t)!` times the number of
`(k - t)`-element subsets spanning a complement of `span F (range v)` equals
`∏ i ∈ Ico t k, (q^k - q^i)`. -/
theorem factorial_mul_card_unordered_basis_extensions {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {t : ℕ} (ht : t ≤ Module.finrank F V)
    {v : Fin t → V} (hv : LinearIndependent F v) :
    let k := Module.finrank F V
    let q := Fintype.card F
    (k - t)! * Nat.card { S : Finset V //
      S.card = k - t ∧ IsCompl (Submodule.span F (Set.range v)) (Submodule.span F (S : Set V)) } =
      ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i) := by
  classical
  intro k q
  let V_t := Submodule.span F (Set.range v)
  have _ : Module.Finite F V := Module.Finite.of_finite
  have hVt_dim : Module.finrank F V_t = t := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  let ExtSet := { S : Finset V // S.card = k - t ∧ IsCompl V_t (Submodule.span F (S : Set V)) }
  let e : { w : Fin (k - t) → V // LinearIndependent F (Sum.elim v w) } ≃
      ExtSet × Equiv.Perm (Fin (k - t)) :=
    { toFun := fun ⟨w, hw⟩ ↦
        have hw_inj : Function.Injective w :=
          (hw.comp Sum.inr Sum.inr_injective).injective
        let S : Finset V := Finset.univ.image w
        have hS_card : S.card = k - t := by
          rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
        have hS_range : (S : Set V) = Set.range w := by
          ext x
          simp [S]
        have hS_compl : IsCompl V_t (Submodule.span F (S : Set V)) := by
          rw [hS_range]
          exact isCompl_span_of_linearIndependent_sumElim (Nat.add_sub_cancel' ht) hw
        let ew : Fin (k - t) ≃ S :=
          { toFun := fun j ↦ ⟨w j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
            invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
            left_inv := fun j ↦ hw_inj
              (Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_image_of_mem w (Finset.mem_univ j)))).2
            right_inv := fun x ↦ Subtype.ext
              (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
        (⟨S, hS_card, hS_compl⟩, ew.trans (canonFinsetEquiv S hS_card).symm)
      invFun := fun ⟨⟨S, hS_card, hS_compl⟩, σ⟩ ↦
        let b : Fin (k - t) ≃ S := canonFinsetEquiv S hS_card
        let w : Fin (k - t) → V := fun j ↦ (b (σ j) : V)
        have hrange : Set.range w = (S : Set V) := by
          ext x
          constructor
          · rintro ⟨j, rfl⟩
            exact (b (σ j)).2
          · intro hx
            refine ⟨σ.symm (b.symm ⟨x, hx⟩), ?_⟩
            simp [w]
        have hW_dim : Module.finrank F (Submodule.span F (Set.range w)) = k - t := by
          have hdim := Submodule.finrank_sup_add_finrank_inf_eq V_t (Submodule.span F (Set.range w))
          have hsup : V_t ⊔ Submodule.span F (Set.range w) = ⊤ := by
            rw [hrange]
            exact hS_compl.sup_eq_top
          have hinf : V_t ⊓ Submodule.span F (Set.range w) = ⊥ := by
            rw [hrange]
            exact hS_compl.inf_eq_bot
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hVt_dim] at hdim
          omega
        have hw_li : LinearIndependent F w := by
          rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hW_dim, Fintype.card_fin]
        have hdisj : Disjoint V_t (Submodule.span F (Set.range w)) := by
          rw [hrange]
          exact hS_compl.disjoint
        have hsum_li : LinearIndependent F (Sum.elim v w) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' :
              (∑ i : Fin t, g (Sum.inl i) • v i) + (∑ j : Fin (k - t), g (Sum.inr j) • w j) =
                0 := by
            simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
          have hmem1 : ∑ i : Fin t, g (Sum.inl i) • v i ∈ V_t :=
            Submodule.sum_mem V_t fun i _ ↦ V_t.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          have hmem2 : ∑ j : Fin (k - t), g (Sum.inr j) • w j ∈
              Submodule.span F (Set.range w) :=
            Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have heq : ∑ i : Fin t, g (Sum.inl i) • v i = -∑ j : Fin (k - t), g (Sum.inr j) • w j :=
            eq_neg_of_add_eq_zero_left hg'
          have hmem_neg : ∑ i : Fin t, g (Sum.inl i) • v i ∈ Submodule.span F (Set.range w) := by
            rw [heq]
            exact Submodule.neg_mem _ hmem2
          have hz1 : ∑ i : Fin t, g (Sum.inl i) • v i = 0 :=
            (Submodule.mem_bot F).mp (hdisj.le_bot ⟨hmem1, hmem_neg⟩)
          have hz2 : ∑ j : Fin (k - t), g (Sum.inr j) • w j = 0 := by
            rw [hz1, zero_add] at hg'
            exact hg'
          rintro (i | j)
          · exact Fintype.linearIndependent_iff.mp hv _ hz1 i
          · exact Fintype.linearIndependent_iff.mp hw_li _ hz2 j
        ⟨w, hsum_li⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        ext j
        dsimp only
        rw [Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
      right_inv := fun ⟨⟨S, hS_card, hS_compl⟩, σ⟩ ↦ by
        let b : Fin (k - t) ≃ S := canonFinsetEquiv S hS_card
        let w : Fin (k - t) → V := fun j ↦ (b (σ j) : V)
        have hS_eq : Finset.univ.image w = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (b (σ j)).2,
            fun hx ↦ ⟨σ.symm (b.symm ⟨x, hx⟩), by simp [w]⟩⟩
        apply Prod.ext
        · exact Subtype.ext hS_eq
        · ext j
          rw [Equiv.trans_apply, canonFinsetEquiv_symm_eq (hS := hS_card) hS_eq rfl,
            b.symm_apply_apply] }
  have hperm : Nat.card (Equiv.Perm (Fin (k - t))) = (k - t)! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcard : Nat.card ExtSet * (k - t)! = ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i) := by
    rw [← hperm, ← Nat.card_prod, ← Nat.card_congr e]
    exact card_ordered_basis_extensions ht hv
  rw [mul_comm]
  exact hcard

/-- Exact number of unordered `(k - t)`-element extensions of a linearly independent `t`-tuple to
a basis of a `k`-dimensional vector space over a finite field of order `q`. -/
theorem card_unordered_basis_extensions {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] {t : ℕ} (ht : t ≤ Module.finrank F V) {v : Fin t → V}
    (hv : LinearIndependent F v) :
    let k := Module.finrank F V
    let q := Fintype.card F
    Nat.card { S : Finset V //
      S.card = k - t ∧ IsCompl (Submodule.span F (Set.range v)) (Submodule.span F (S : Set V)) } =
      trueBasisExtensionCount q k t := by
  intro k q
  rw [trueBasisExtensionCount_def, ← factorial_mul_card_unordered_basis_extensions ht hv,
    Nat.mul_div_right _ (Nat.factorial_pos (k - t))]

/-- Number of share choices `(Nat.card R) ^ (k - t)` on a complementary `(k - t)`-tuple, and
realizability of every target evaluation vector `u : Fin (k - t) → R` by a secret `s'` agreeing
with `s` on the first `t` participants when `(v, w)` gives `k` linearly independent codewords. -/
theorem card_complementary_share_choices {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n k t : ℕ} (ht : t ≤ k) (hkn : n - k ≤ k) (G : Matrix (Fin k) (Fin n) R)
    (H : Matrix (Fin (n - k)) (Fin n) R) (s : Fin n → R) (v : Fin t → Fin k → R)
    (w : Fin (k - t) → Fin k → R)
    (hInd : LinearIndependent R
      (Sum.elim (fun i ↦ (distributeShare hkn G H s (v i)).codeword)
        (fun j ↦ (distributeShare hkn G H s (w j)).codeword))) :
    Nat.card (Fin (k - t) → R) = (Nat.card R) ^ (k - t) ∧
      ∀ u : Fin (k - t) → R, ∃ s' : Fin n → R,
        (∀ i, (distributeShare hkn G H s' (v i)).codeEval =
          (distributeShare hkn G H s (v i)).codeEval) ∧
        (∀ j, (distributeShare hkn G H s' (w j)).codeEval = u j) := by
  refine ⟨by rw [Nat.card_fun, Nat.card_fin], fun u ↦ ?_⟩
  let e : Fin t ⊕ Fin (k - t) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' ht))
  let l : Fin k → Fin k → R := fun a ↦ Sum.elim v w (e.symm a)
  let A₁ : Matrix (Fin k) (Fin n) R :=
    Matrix.of (fun a ↦ (distributeShare hkn G H s (l a)).codeword)
  have hA₁_li : LinearIndependent R A₁.row := by
    have hrow_eq : A₁.row =
        Sum.elim (fun i ↦ (distributeShare hkn G H s (v i)).codeword)
          (fun j ↦ (distributeShare hkn G H s (w j)).codeword) ∘ e.symm := by
      ext a c
      dsimp only [A₁, Matrix.row_apply, Matrix.of_apply, Function.comp_apply, l]
      cases e.symm a <;> rfl
    rw [hrow_eq]
    exact hInd.comp e.symm e.symm.injective
  have hA₁_rank : IsFullRowRank A₁ := (isFullRowRank_iff_linearIndependent_row A₁).mpr hA₁_li
  obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one A₁).mp hA₁_rank
  let rhs : Fin k → R := fun a ↦
    Sum.elim (fun i ↦ (distributeShare hkn G H s (v i)).codeEval) u (e.symm a)
  refine ⟨B *ᵥ rhs, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := congrFun (show A₁ *ᵥ (B *ᵥ rhs) = rhs by
        rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]) (e (Sum.inl i))
    have hrow : (A₁ *ᵥ (B *ᵥ rhs)) (e (Sum.inl i)) =
        (distributeShare hkn G H (B *ᵥ rhs) (v i)).codeEval := by
      simp only [Matrix.mulVec, dotProduct, A₁, Matrix.of_apply, distributeShare_codeword,
        distributeShare_codeEval, l, e.symm_apply_apply, Sum.elim_inl]
    rw [hrow] at hi
    simpa [rhs, e.symm_apply_apply] using hi
  · have hj := congrFun (show A₁ *ᵥ (B *ᵥ rhs) = rhs by
        rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]) (e (Sum.inr j))
    have hrow : (A₁ *ᵥ (B *ᵥ rhs)) (e (Sum.inr j)) =
        (distributeShare hkn G H (B *ᵥ rhs) (w j)).codeEval := by
      simp only [Matrix.mulVec, dotProduct, A₁, Matrix.of_apply, distributeShare_codeword,
        distributeShare_codeEval, l, e.symm_apply_apply, Sum.elim_inr]
    rw [hrow] at hj
    simpa [rhs, e.symm_apply_apply] using hj

private lemma add_one_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ (j + 1) - 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma factorial_le_prod_Ico_sub_pow {q t k : ℕ} (hq : 2 ≤ q) (htk : t ≤ k) :
    (k - t)! ≤ ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i) := by
  have hfac : (k - t)! = ∏ j ∈ Finset.range (k - t), (j + 1) := by
    have : ∀ m : ℕ, m ! = ∏ j ∈ Finset.range m, (j + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
    exact this (k - t)
  rw [hfac]
  have hprod_eq : ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i) =
      ∏ j ∈ Finset.range (k - t), (q ^ k - q ^ (k - 1 - j)) := by
    refine Finset.prod_bij (fun i _ ↦ k - 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hi₁ hi₂; omega
    · rw [Finset.mem_range] at hj
      exact ⟨k - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hi
      rw [show k - 1 - (k - 1 - i) = i by omega]
  rw [hprod_eq]
  refine Finset.prod_le_prod fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hk_eq : k = (k - 1 - j) + (j + 1) := by omega
  have hpow_ge : 2 ^ (j + 1) ≤ q ^ (j + 1) := Nat.pow_le_pow_left hq _
  have hbase_ge : 1 ≤ q ^ (k - 1 - j) := Nat.one_le_pow _ _ (by omega)
  have hfactor : q ^ (j + 1) - 1 ≤ q ^ k - q ^ (k - 1 - j) := by
    rw [show q ^ k - q ^ (k - 1 - j) = q ^ (k - 1 - j) * (q ^ (j + 1) - 1) by
      nth_rw 1 [hk_eq]
      rw [pow_add, Nat.mul_sub, mul_one]]
    exact Nat.le_mul_of_pos_left _ hbase_ge
  exact (add_one_le_two_pow j).trans ((Nat.sub_le_sub_right hpow_ge 1).trans hfactor)

/-- The Section 5.1 formula `paperBasisExtensionCount q k t` strictly exceeds the true
basis-extension count `trueBasisExtensionCount q k t` whenever `2 ≤ q` and `0 < t < k`. -/
theorem trueBasisExtensionCount_lt_paperBasisExtensionCount {q k t : ℕ} (hq : 2 ≤ q) (ht0 : 0 < t)
    (htk : t < k) :
    trueBasisExtensionCount q k t < paperBasisExtensionCount q k t := by
  rw [trueBasisExtensionCount_def, paperBasisExtensionCount_def]
  set A := ∏ i ∈ Finset.Ico t k, (q ^ k - q ^ i)
  set B := ∏ i ∈ Finset.range t, (q ^ k - q ^ i)
  set D := ∏ i ∈ Finset.range t, (q ^ t - q ^ i)
  set m := (k - t)!
  have hm_pos : 0 < m := Nat.factorial_pos (k - t)
  have hD_pos : 0 < D := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq hi)
  have hm_le_A : m ≤ A := factorial_le_prod_Ico_sub_pow hq htk.le
  have h2D_le_B : 2 * D ≤ B := by
    have hfactor : ∀ i ∈ Finset.range t, 2 * (q ^ t - q ^ i) ≤ q ^ k - q ^ i := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hqi_le : q ^ i ≤ q ^ t := Nat.pow_le_pow_right (by omega) hi.le
      have hqt_le : 2 * q ^ t ≤ q ^ k := by
        calc
          2 * q ^ t ≤ q * q ^ t := Nat.mul_le_mul_right _ hq
          _ = q ^ (t + 1) := by rw [pow_succ']
          _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) htk
      have hsub : 2 * (q ^ t - q ^ i) + 2 * q ^ i = 2 * q ^ t := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hqi_le]
      omega
    have hprod_le : 2 ^ t * D ≤ B := by
      have hconst : 2 ^ t * D = ∏ i ∈ Finset.range t, (2 * (q ^ t - q ^ i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hconst]
      exact Finset.prod_le_prod hfactor
    have h2_le : 2 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht0
    exact (Nat.mul_le_mul_right D h2_le).trans hprod_le
  have hBA : ∏ i ∈ Finset.range k, (q ^ k - q ^ i) = B * A :=
    (Finset.prod_range_mul_prod_Ico (fun i ↦ q ^ k - q ^ i) htk.le).symm
  rw [hBA]
  have hu_pos : 1 ≤ A / m := Nat.div_pos hm_le_A hm_pos
  have hum_le : (A / m) * m ≤ A := Nat.div_mul_le_self A m
  have hmul_le : (A / m + 1) * (m * D) ≤ B * A := by
    calc
      (A / m + 1) * (m * D) ≤ (2 * (A / m)) * (m * D) := by
          exact Nat.mul_le_mul_right _ (by omega)
      _ = ((A / m) * m) * (2 * D) := by ring
      _ ≤ A * B := Nat.mul_le_mul hum_le h2D_le_B
      _ = B * A := mul_comm A B
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hm_pos hD_pos)).mpr hmul_le

/-- Concrete counterexample showing `trueBasisExtensionCount 2 2 1 = 2` whereas the paper's
formula gives `paperBasisExtensionCount 2 2 1 = 6`. -/
theorem paperBasisExtensionCount_counterexample :
    trueBasisExtensionCount 2 2 1 = 2 ∧ paperBasisExtensionCount 2 2 1 = 6 := by
  constructor <;>
    simp [trueBasisExtensionCount_def, paperBasisExtensionCount_def, Finset.prod_range_succ]

end BasisExtensions

/-! ### 2. Non-perfectness and Example 2 counterexamples (Abstract, Section 2.1, Section 5.1) -/

section NonPerfectness

/-- **Non-perfectness of the LCD multi-secret sharing scheme**: over any nontrivial finite
commutative local ring `R`, `t` participants (`1 ≤ t < k`) with linearly independent codewords are
unauthorized (`∉ schemeAuthorizedSets k ...`), yet their `codeEval` shares alone narrow the secret
space from `|R|^n` to `|R|^(n - t)`, and their full shares narrow it to at most
`|R|^(n - t) < |R|^n`. -/
theorem scheme_not_perfect {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n k t : ℕ} (hkn : n - k ≤ k) (G : Matrix (Fin k) (Fin n) R)
    (H : Matrix (Fin (n - k)) (Fin n) R) (s : Fin n → R) (ht1 : 1 ≤ t) (htk : t < k)
    (l : Fin t → Fin k → R)
    (hInd : LinearIndependent R (fun i ↦ (distributeShare hkn G H s (l i)).codeword)) :
    Nat.card { s' : Fin n → R // ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
        (distributeShare hkn G H s (l i)).codeEval } = (Nat.card R) ^ (n - t) ∧
      Nat.card { s' : Fin n → R // ∀ i, distributeShare hkn G H s' (l i) =
        distributeShare hkn G H s (l i) } ≤ (Nat.card R) ^ (n - t) ∧
      (Nat.card R) ^ (n - t) < Nat.card (Fin n → R) ∧
      (Set.univ : Set (Fin t)) ∉
        schemeAuthorizedSets k (fun i ↦ (distributeShare hkn G H s (l i)).codeword) := by
  classical
  let M : Matrix (Fin t) (Fin n) R :=
    Matrix.of (fun i ↦ (distributeShare hkn G H s (l i)).codeword)
  have hM_rank : IsFullRowRank M := (isFullRowRank_iff_linearIndependent_row M).mpr hInd
  obtain ⟨T, hT_det⟩ := (isFullRowRank_iff_exists_submatrix_isUnit_det M).mp hM_rank
  have htn : t ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective T T.injective
  let K := { j : Fin n // j ∉ Set.range T }
  let e : Fin t ⊕ K ≃ Fin n :=
    { toFun := Sum.elim T Subtype.val
      invFun := fun j ↦
        if hj : j ∈ Set.range T then Sum.inl hj.choose else Sum.inr ⟨j, hj⟩
      left_inv := by
        rintro (i | ⟨j, hj⟩)
        · simp only [Sum.elim_inl, Set.mem_range, exists_apply_eq_apply, ↓reduceDIte]
          exact congrArg Sum.inl (T.injective (Set.mem_range.mpr ⟨i, rfl⟩).choose_spec)
        · simp only [Sum.elim_inr, hj, ↓reduceDIte]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ Set.range T
        · simp only [hj, ↓reduceDIte, Sum.elim_inl]
          exact hj.choose_spec
        · simp only [hj, ↓reduceDIte, Sum.elim_inr] }
  have hK_card : Nat.card K = n - t := by
    have hsum : Fintype.card (Fin t) + Fintype.card K = Fintype.card (Fin n) := by
      rw [← Fintype.card_sum, Fintype.card_congr e]
    rw [Fintype.card_fin, Fintype.card_fin] at hsum
    rw [Nat.card_eq_fintype_card]
    omega
  let M_T : Matrix (Fin t) (Fin t) R := M.submatrix id T
  let shiftEquiv : { s' : Fin n → R // ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
      (distributeShare hkn G H s (l i)).codeEval } ≃ { z : Fin n → R // M *ᵥ z = 0 } :=
    { toFun := fun ⟨s', hs'⟩ ↦ ⟨s' - s, by
        ext i
        have hi := hs' i
        simp only [distributeShare_codeEval] at hi
        change (M *ᵥ (s' - s)) i = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        change (l i ᵥ* G) ⬝ᵥ s' - (l i ᵥ* G) ⬝ᵥ s = 0
        rw [hi, sub_self]⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨s + z, fun i ↦ by
        have hi := congrFun hz i
        change (M *ᵥ z) i = 0 at hi
        change (l i ᵥ* G) ⬝ᵥ (s + z) = (l i ᵥ* G) ⬝ᵥ s
        rw [dotProduct_add, show (l i ᵥ* G) ⬝ᵥ z = (M *ᵥ z) i from rfl, hi, add_zero]⟩
      left_inv := fun ⟨s', _⟩ ↦ Subtype.ext (add_sub_cancel s s')
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_left s z) }
  let bFun (f : K → R) : Fin t → R := fun r ↦ ∑ j : K, M r j.1 * f j
  have hmul_split : ∀ (z : Fin n → R) (r : Fin t),
      (M *ᵥ z) r = (M_T *ᵥ (fun i ↦ z (T i))) r + bFun (fun j ↦ z j.1) r := fun z r ↦ by
    calc
      (M *ᵥ z) r = ∑ j : Fin n, M r j * z j := rfl
      _ = ∑ u : Fin t ⊕ K, M r (e u) * z (e u) := (Equiv.sum_comp e _).symm
      _ = (∑ i : Fin t, M r (T i) * z (T i)) + (∑ j : K, M r j.1 * z j.1) :=
          Fintype.sum_sum_type _
      _ = (M_T *ᵥ (fun i ↦ z (T i))) r + bFun (fun j ↦ z j.1) r := rfl
  let kerEquiv : { z : Fin n → R // M *ᵥ z = 0 } ≃ (K → R) :=
    { toFun := fun ⟨z, _⟩ j ↦ z j.1
      invFun := fun f ↦
        let z_T : Fin t → R := -(M_T⁻¹ *ᵥ bFun f)
        let z : Fin n → R := Sum.elim z_T f ∘ e.symm
        ⟨z, by
          ext r
          rw [hmul_split]
          have hzT : (fun i ↦ z (T i)) = z_T := by
            ext i
            change Sum.elim z_T f (e.symm (e (Sum.inl i))) = z_T i
            rw [e.symm_apply_apply, Sum.elim_inl]
          have hzf : (fun j : K ↦ z j.1) = f := by
            ext j
            change Sum.elim z_T f (e.symm (e (Sum.inr j))) = f j
            rw [e.symm_apply_apply, Sum.elim_inr]
          rw [hzT, hzf]
          dsimp only [z_T]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT_det,
            Matrix.one_mulVec, Pi.neg_apply, neg_add_cancel]
          rfl⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        ext j
        obtain ⟨u, rfl⟩ := e.surjective j
        rcases u with i | k'
        · have hr : M_T *ᵥ (fun i ↦ z (T i)) + bFun (fun j ↦ z j.1) = 0 := by
            ext r; rw [Pi.add_apply, ← hmul_split z r]; exact congrFun hz r
          have hzT : (fun i ↦ z (T i)) = -(M_T⁻¹ *ᵥ bFun (fun j ↦ z j.1)) := by
            have h1 := eq_neg_of_add_eq_zero_left hr
            calc
              (fun i ↦ z (T i)) = (1 : Matrix (Fin t) (Fin t) R) *ᵥ (fun i ↦ z (T i)) :=
                  (Matrix.one_mulVec _).symm
              _ = (M_T⁻¹ * M_T) *ᵥ (fun i ↦ z (T i)) := by rw [Matrix.nonsing_inv_mul _ hT_det]
              _ = M_T⁻¹ *ᵥ (M_T *ᵥ (fun i ↦ z (T i))) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = -(M_T⁻¹ *ᵥ bFun (fun j ↦ z j.1)) := by rw [h1, Matrix.mulVec_neg]
          change (Sum.elim (-(M_T⁻¹ *ᵥ bFun fun j ↦ z j.1)) fun j ↦ z j.1)
            (e.symm (e (Sum.inl i))) = z (T i)
          rw [e.symm_apply_apply, Sum.elim_inl, ← hzT]
        · change (Sum.elim _ fun j ↦ z j.1) (e.symm (e (Sum.inr k'))) = z k'.1
          rw [e.symm_apply_apply, Sum.elim_inr]
      right_inv := fun f ↦ by
        ext j; change (Sum.elim _ f) (e.symm (e (Sum.inr j))) = f j
        rw [e.symm_apply_apply, Sum.elim_inr] }
  have hcard_eval :
      Nat.card { s' : Fin n → R // ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
        (distributeShare hkn G H s (l i)).codeEval } = (Nat.card R) ^ (n - t) := by
    rw [Nat.card_congr (shiftEquiv.trans kerEquiv), Nat.card_fun, hK_card]
  refine ⟨hcard_eval, ?_, ?_, ?_⟩
  · let inj : { s' : Fin n → R // ∀ i, distributeShare hkn G H s' (l i) =
        distributeShare hkn G H s (l i) } →
        { s' : Fin n → R // ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
          (distributeShare hkn G H s (l i)).codeEval } :=
      fun ⟨s', hs'⟩ ↦ ⟨s', fun i ↦ congrArg Share.codeEval (hs' i)⟩
    have hinj : Function.Injective inj := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (fun p : { s' : Fin n → R //
        ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
          (distributeShare hkn G H s (l i)).codeEval } ↦ p.1) h)
    calc
      Nat.card { s' : Fin n → R // ∀ i, distributeShare hkn G H s' (l i) =
          distributeShare hkn G H s (l i) } ≤
        Nat.card { s' : Fin n → R // ∀ i, (distributeShare hkn G H s' (l i)).codeEval =
          (distributeShare hkn G H s (l i)).codeEval } := Nat.card_le_card_of_injective inj hinj
      _ = (Nat.card R) ^ (n - t) := hcard_eval
  · rw [Nat.card_fun, Nat.card_fin]
    exact Nat.pow_lt_pow_right Finite.one_lt_card (by omega)
  · intro hauth
    obtain ⟨p, _, hp_li⟩ := (mem_schemeAuthorizedSets_iff k _ Set.univ).mp hauth
    obtain ⟨j₁, j₂, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt p (by simpa only [Fintype.card_fin] using htk)
    exact hne (hp_li.injective (congrArg (fun x ↦ (distributeShare hkn G H s (l x)).codeword) heq))

private lemma ex2_p1_codeword_eq :
    ex2L 0 ᵥ* ex2G = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  ext j; fin_cases j <;> decide

private lemma ex2_p1_dualword_eq :
    truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 0) ᵥ* ex2H = ![0, 1, 0, 0, 1, 1, 0, 0] := by
  ext j; fin_cases j <;> decide

private lemma ex2_p1_share_iff (s' : Fin 8 → ZMod 2) :
    distributeShare (by decide : 8 - 5 ≤ 5) ex2G ex2H s' (ex2L 0) =
      distributeShare (by decide : 8 - 5 ≤ 5) ex2G ex2H ex2Secret (ex2L 0) ↔
      s' 0 = 1 ∧ s' 1 + s' 4 + s' 5 = 1 := by
  have hc0 : (ex2L 0 ᵥ* ex2G) ⬝ᵥ s' = s' 0 := by
    rw [ex2_p1_codeword_eq]
    simp [dotProduct, Fin.sum_univ_eight]
  have hd0 : (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 0) ᵥ* ex2H) ⬝ᵥ s' =
      s' 1 + s' 4 + s' 5 := by
    rw [ex2_p1_dualword_eq]
    simp [dotProduct, Fin.sum_univ_eight, add_assoc]
  have hcS : (ex2L 0 ᵥ* ex2G) ⬝ᵥ ex2Secret = 1 := by decide
  have hdS : (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 0) ᵥ* ex2H) ⬝ᵥ ex2Secret = 1 := by decide
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg Share.codeEval h
      simpa only [distributeShare_codeEval, hc0, hcS] using h1
    · have h2 := congrArg Share.dualEval h
      simpa only [distributeShare_dualEval, hd0, hdS] using h2
  · rintro ⟨h1, h2⟩
    refine Share.ext rfl ?_ ?_
    · simpa only [distributeShare_codeEval, hc0, hcS] using h1
    · simpa only [distributeShare_dualEval, hd0, hdS] using h2

/-- Concrete Example 2 non-perfectness counterexample for `t = 1 < 5`: the single participant
`P_1`'s share already narrows the consistent secrets to `64 < 256`. -/
theorem ex2_nonperfect_one_share :
    let hkn : 8 - 5 ≤ 5 := by decide
    Nat.card { s' : Fin 8 → ZMod 2 //
      distributeShare hkn ex2G ex2H s' (ex2L 0) =
        distributeShare hkn ex2G ex2H ex2Secret (ex2L 0) } = 64 ∧
      64 < Nat.card (Fin 8 → ZMod 2) := by
  intro hkn
  let e : { s' : Fin 8 → ZMod 2 //
      distributeShare hkn ex2G ex2H s' (ex2L 0) =
        distributeShare hkn ex2G ex2H ex2Secret (ex2L 0) } ≃ (Fin 6 → ZMod 2) :=
    { toFun := fun ⟨s', _⟩ ↦ ![s' 2, s' 3, s' 4, s' 5, s' 6, s' 7]
      invFun := fun v ↦
        ⟨![1, 1 + v 2 + v 3, v 0, v 1, v 2, v 3, v 4, v 5], (ex2_p1_share_iff _).mpr ⟨rfl, by
          change (1 + v 2 + v 3) + v 2 + v 3 = 1
          have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
          calc
            (1 + v 2 + v 3) + v 2 + v 3 = 1 + (v 2 + v 2) + (v 3 + v 3) := by ring
            _ = 1 := by rw [h2 (v 2), h2 (v 3), add_zero, add_zero]⟩⟩
      left_inv := fun ⟨s', hs'⟩ ↦ by
        obtain ⟨hs0, hs1⟩ := (ex2_p1_share_iff s').mp hs'
        have hs1' : s' 1 = 1 + s' 4 + s' 5 := by
          have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
          calc
            s' 1 = s' 1 + (s' 4 + s' 4) + (s' 5 + s' 5) := by
                rw [h2 (s' 4), h2 (s' 5), add_zero, add_zero]
            _ = (s' 1 + s' 4 + s' 5) + s' 4 + s' 5 := by ring
            _ = 1 + s' 4 + s' 5 := by rw [hs1]
        ext j
        fin_cases j
        · exact hs0.symm
        · exact hs1'.symm
        all_goals rfl
      right_inv := fun v ↦ by
        ext j
        fin_cases j <;> rfl }
  have hcard :
      Nat.card { s' : Fin 8 → ZMod 2 //
        distributeShare hkn ex2G ex2H s' (ex2L 0) =
          distributeShare hkn ex2G ex2H ex2Secret (ex2L 0) } = 64 := by
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    norm_num
  have hfull : Nat.card (Fin 8 → ZMod 2) = 256 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    norm_num
  exact ⟨hcard, by omega⟩

private lemma ex2_four_shares_iff (s' : Fin 8 → ZMod 2) :
    (∀ i : Fin 4,
      distributeShare (by decide : 8 - 5 ≤ 5) ex2G ex2H s' (ex2L (Fin.castLE (by decide) i)) =
        distributeShare (by decide : 8 - 5 ≤ 5) ex2G ex2H ex2Secret
          (ex2L (Fin.castLE (by decide) i))) ↔
      s' = ![1, 1, 0, 0, 0, 0, 0, 0] ∨ s' = ![1, 0, 0, 0, 0, 1, 0, 0] := by
  have hc1 : (ex2L 1 ᵥ* ex2G) ⬝ᵥ s' = s' 1 + s' 5 := by
    rw [show ex2L 1 ᵥ* ex2G = ![0, 1, 0, 0, 0, 1, 0, 0] by ext j; fin_cases j <;> decide]
    simp [dotProduct, Fin.sum_univ_eight]
  have hd1 : (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 1) ᵥ* ex2H) ⬝ᵥ s' =
      s' 2 + s' 3 + s' 4 + s' 6 := by
    rw [show truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 1) ᵥ* ex2H =
      ![0, 0, 1, 1, 1, 0, 1, 0] by ext j; fin_cases j <;> decide]
    simp [dotProduct, Fin.sum_univ_eight, add_assoc]
  have hc2 : (ex2L 2 ᵥ* ex2G) ⬝ᵥ s' = s' 2 + s' 6 + s' 7 := by
    rw [show ex2L 2 ᵥ* ex2G = ![0, 0, 1, 0, 0, 0, 1, 1] by ext j; fin_cases j <;> decide]
    simp [dotProduct, Fin.sum_univ_eight, add_assoc]
  have hd2 : (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 2) ᵥ* ex2H) ⬝ᵥ s' =
      s' 2 + s' 4 + s' 7 := by
    rw [show truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 2) ᵥ* ex2H =
      ![0, 0, 1, 0, 1, 0, 0, 1] by ext j; fin_cases j <;> decide]
    simp [dotProduct, Fin.sum_univ_eight, add_assoc]
  have hc3 : (ex2L 3 ᵥ* ex2G) ⬝ᵥ s' = s' 3 + s' 6 := by
    rw [show ex2L 3 ᵥ* ex2G = ![0, 0, 0, 1, 0, 0, 1, 0] by ext j; fin_cases j <;> decide]
    simp [dotProduct, Fin.sum_univ_eight]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    rw [show Fin.castLE (by decide : 4 ≤ 10) 0 = 0 from rfl] at h0
    rw [show Fin.castLE (by decide : 4 ≤ 10) 1 = 1 from rfl] at h1
    rw [show Fin.castLE (by decide : 4 ≤ 10) 2 = 2 from rfl] at h2
    rw [show Fin.castLE (by decide : 4 ≤ 10) 3 = 3 from rfl] at h3
    obtain ⟨hs0, he0⟩ := (ex2_p1_share_iff s').mp h0
    have hs15 : s' 1 + s' 5 = 1 := by
      simpa only [distributeShare_codeEval, hc1,
        show (ex2L 1 ᵥ* ex2G) ⬝ᵥ ex2Secret = 1 by decide] using congrArg Share.codeEval h1
    have hd1_eq : s' 2 + s' 3 + s' 4 + s' 6 = 0 := by
      simpa only [distributeShare_dualEval, hd1,
        show (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 1) ᵥ* ex2H) ⬝ᵥ ex2Secret = 0 by
          decide] using congrArg Share.dualEval h1
    have hc2_eq : s' 2 + s' 6 + s' 7 = 0 := by
      simpa only [distributeShare_codeEval, hc2,
        show (ex2L 2 ᵥ* ex2G) ⬝ᵥ ex2Secret = 0 by decide] using congrArg Share.codeEval h2
    have hd2_eq : s' 2 + s' 4 + s' 7 = 0 := by
      simpa only [distributeShare_dualEval, hd2,
        show (truncatePrefix (by decide : 8 - 5 ≤ 5) (ex2L 2) ᵥ* ex2H) ⬝ᵥ ex2Secret = 0 by
          decide] using congrArg Share.dualEval h2
    have hc3_eq : s' 3 + s' 6 = 0 := by
      simpa only [distributeShare_codeEval, hc3,
        show (ex2L 3 ᵥ* ex2G) ⬝ᵥ ex2Secret = 0 by decide] using congrArg Share.codeEval h3
    have hs4 : s' 4 = 0 := by
      simpa using show (s' 1 + s' 4 + s' 5) - (s' 1 + s' 5) = 1 - 1 by rw [he0, hs15]
    have hs2 : s' 2 = 0 := by
      have heq : s' 2 + s' 4 + (s' 3 + s' 6) = 0 := by
        calc
          s' 2 + s' 4 + (s' 3 + s' 6) = s' 2 + s' 3 + s' 4 + s' 6 := by ring
          _ = 0 := hd1_eq
      rwa [hs4, hc3_eq, add_zero, add_zero] at heq
    have hs7 : s' 7 = 0 := by simpa [hs2, hs4] using hd2_eq
    have hs6 : s' 6 = 0 := by simpa [hs2, hs7] using hc2_eq
    have hs3 : s' 3 = 0 := by simpa [hs6] using hc3_eq
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x <;> [left; right] <;> rfl
    rcases hz2 (s' 5) with h5 | h5
    · have hs1 : s' 1 = 1 := by simpa [h5] using hs15
      left; ext j; fin_cases j <;> simp [hs0, hs1, hs2, hs3, hs4, h5, hs6, hs7]
    · have hs1 : s' 1 = 0 := by
        have ha : s' 1 + 1 = 1 := by simpa [h5] using hs15
        rcases hz2 (s' 1) with h1v | h1v <;> simp_all
      right; ext j; fin_cases j <;> simp [hs0, hs1, hs2, hs3, hs4, h5, hs6, hs7]
  · rintro (rfl | rfl) i <;> fin_cases i <;>
      exact Share.ext (by ext j; fin_cases j <;> decide) (by decide) (by decide)

/-- Concrete Example 2 non-perfectness counterexample for `t = 4 < 5`: the four participants
`P_1, P_2, P_3, P_4` narrow the consistent secrets to exactly `![1, 1, 0, 0, 0, 0, 0, 0]` and
`![1, 0, 0, 0, 0, 1, 0, 0]`, giving `2 < 256` secrets. -/
theorem ex2_nonperfect_four_shares :
    let hkn : 8 - 5 ≤ 5 := by decide
    (∀ s' : Fin 8 → ZMod 2,
      (∀ i : Fin 4, distributeShare hkn ex2G ex2H s' (ex2L (Fin.castLE (by decide) i)) =
        distributeShare hkn ex2G ex2H ex2Secret (ex2L (Fin.castLE (by decide) i))) ↔
        s' = ![1, 1, 0, 0, 0, 0, 0, 0] ∨ s' = ![1, 0, 0, 0, 0, 1, 0, 0]) ∧
      Nat.card { s' : Fin 8 → ZMod 2 //
        ∀ i : Fin 4, distributeShare hkn ex2G ex2H s' (ex2L (Fin.castLE (by decide) i)) =
          distributeShare hkn ex2G ex2H ex2Secret (ex2L (Fin.castLE (by decide) i)) } = 2 ∧
      Nat.card (Fin 8 → ZMod 2) = 256 ∧ 2 < Nat.card (Fin 8 → ZMod 2) := by
  intro hkn
  have hne : (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ZMod 2) ≠ ![1, 0, 0, 0, 0, 1, 0, 0] := by
    intro h
    have h1 := congrFun h 1
    exact absurd h1 (by decide)
  let e : { s' : Fin 8 → ZMod 2 //
      ∀ i : Fin 4, distributeShare hkn ex2G ex2H s' (ex2L (Fin.castLE (by decide) i)) =
        distributeShare hkn ex2G ex2H ex2Secret (ex2L (Fin.castLE (by decide) i)) } ≃ Bool :=
    { toFun := fun ⟨s', _⟩ ↦ decide (s' = ![1, 1, 0, 0, 0, 0, 0, 0])
      invFun := fun b ↦
        if b then ⟨![1, 1, 0, 0, 0, 0, 0, 0], (ex2_four_shares_iff _).mpr (Or.inl rfl)⟩
        else ⟨![1, 0, 0, 0, 0, 1, 0, 0], (ex2_four_shares_iff _).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨s', hs'⟩ ↦ by
        rcases (ex2_four_shares_iff s').mp hs' with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by
        cases b
        · simp [hne.symm]
        · simp }
  have hcard : Nat.card { s' : Fin 8 → ZMod 2 //
      ∀ i : Fin 4, distributeShare hkn ex2G ex2H s' (ex2L (Fin.castLE (by decide) i)) =
        distributeShare hkn ex2G ex2H ex2Secret (ex2L (Fin.castLE (by decide) i)) } = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hfull : Nat.card (Fin 8 → ZMod 2) = 256 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    norm_num
  exact ⟨ex2_four_shares_iff, hcard, hfull, by omega⟩

end NonPerfectness

/-! ### 3. Information theoretic efficiency (Section 5.2) -/

section InformationRate

/-- Information rate `ρ(n) = n / (n + 2)` of the LCD multi-secret sharing scheme of code length
`n`. -/
noncomputable def infoRate (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2)

/-- Definitional characterization of `infoRate`. -/
theorem infoRate_def (n : ℕ) :
    infoRate n = (n : ℝ) / ((n : ℝ) + 2) :=
  rfl

/-- The information rate is always non-negative. -/
theorem infoRate_nonneg (n : ℕ) : 0 ≤ infoRate n := by
  rw [infoRate_def]
  positivity

/-- The information rate is strictly less than `1` for every finite code length `n`. -/
theorem infoRate_lt_one (n : ℕ) : infoRate n < 1 := by
  rw [infoRate_def, div_lt_one (by positivity)]
  linarith

/-- The information rate is strictly increasing in the code length `n`. -/
theorem infoRate_strictMono : StrictMono infoRate := by
  intro a b hab
  rw [infoRate_def, infoRate_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

/-- As the code length `n → ∞`, the information rate `infoRate n` converges to `1`. -/
theorem tendsto_infoRate_atTop : Filter.Tendsto infoRate Filter.atTop (nhds 1) := by
  have h : infoRate = fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2) := funext infoRate_def
  rw [h]
  exact tendsto_natCast_div_add_atTop (2 : ℝ)

/-- Cardinality of the secret space `Fin n → R` over a type `R`. -/
theorem card_secretSpace_eq {R : Type*} (n : ℕ) :
    Nat.card (Fin n → R) = (Nat.card R) ^ n := by
  rw [Nat.card_fun, Nat.card_fin]

/-- Cardinality of the participant share space `Share R n` over a type `R`. -/
theorem card_share_eq {R : Type*} (n : ℕ) :
    Nat.card (Share R n) = (Nat.card R) ^ (n + 2) := by
  let e : Share R n ≃ (Fin n → R) × R × R :=
    { toFun := fun s ↦ (s.codeword, s.codeEval, s.dualEval)
      invFun := fun p ↦ Share.mk p.1 p.2.1 p.2.2
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_secretSpace_eq, ← sq, ← pow_add]

/-- Over any nontrivial finite ring `R`, the secret space is strictly smaller than the share space
for every finite code length `n`, showing the scheme is not strictly ideal. -/
theorem card_secretSpace_lt_card_share {R : Type*} [Finite R] [Nontrivial R] (n : ℕ) :
    Nat.card (Fin n → R) < Nat.card (Share R n) := by
  rw [card_secretSpace_eq, card_share_eq]
  exact Nat.pow_lt_pow_right Finite.one_lt_card (by omega)

end InformationRate

/-! ### 4. Scheme comparison, `GL_k(R)`, and exact coalition counts (Section 6, Table 1) -/

section Comparison

/-- Cardinality of a code `C` admitting a full-row-rank `k × n` generator matrix `G` over a
commutative local ring `R`. -/
theorem card_code_eq_pow {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    (hG : IsGenMatrix C G) (hG_rank : IsFullRowRank G) :
    Nat.card C = (Nat.card R) ^ k := by
  obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one G).mp hG_rank
  let e : C ≃ (Fin k → R) :=
    { toFun := fun c ↦ c.1 ᵥ* B
      invFun := fun a ↦ ⟨a ᵥ* G, (isGenMatrix_def C G).mp hG ▸ mem_rowCode_iff.mpr ⟨a, rfl⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        obtain ⟨a, rfl⟩ := mem_rowCode_iff.mp ((isGenMatrix_def C G).mp hG ▸ hc)
        exact Subtype.ext (by dsimp only; rw [Matrix.vecMul_vecMul a G B, hB, Matrix.vecMul_one])
      right_inv := fun a ↦ by
        dsimp only
        rw [Matrix.vecMul_vecMul a G B, hB, Matrix.vecMul_one] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- For `k < n` over a nontrivial finite ring `R`, the secret space `R^n` strictly exceeds `|R|^k`.
-/
theorem card_secretSpace_gt_card_code {R : Type*} [Finite R] [Nontrivial R] {k n : ℕ}
    (hkn : k < n) :
    (Nat.card R) ^ k < (Nat.card R) ^ n :=
  Nat.pow_lt_pow_right Finite.one_lt_card hkn

/-- Exact cardinality of `GL (Fin k) R` over a finite commutative local ring `R` in terms of the
maximal ideal and residue field. -/
theorem card_GL_localRing {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] (k : ℕ) :
    Nat.card (GL (Fin k) R) =
      Nat.card (IsLocalRing.maximalIdeal R) ^ (k ^ 2) *
        ∏ i : Fin k,
          (Nat.card (IsLocalRing.ResidueField R) ^ k -
            Nat.card (IsLocalRing.ResidueField R) ^ (i : ℕ)) := by
  classical
  let res := IsLocalRing.residue R
  let Φ : GL (Fin k) R →* GL (Fin k) (IsLocalRing.ResidueField R) :=
    Matrix.GeneralLinearGroup.map res
  have hΦ_surj : Function.Surjective Φ := by
    intro ubar
    choose A hA using fun i j ↦ IsLocalRing.residue_surjective
      ((ubar : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)) i j)
    have hA_map : (Matrix.of A).map res =
        (ubar : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)) := by
      ext i j
      exact hA i j
    have hdet_bar : (ubar : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp ubar.isUnit |>.ne_zero
    have hdet_A : IsUnit (Matrix.of A).det := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      have hdet_map : res (Matrix.of A).det = ((Matrix.of A).map res).det := by
        rw [RingHom.map_det]
        rfl
      rw [hdet_map, hA_map]
      exact hdet_bar
    have hA_unit : IsUnit (Matrix.of A) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_A
    refine ⟨hA_unit.unit, ?_⟩
    ext i j
    simp only [Φ, Matrix.GeneralLinearGroup.map_apply, IsUnit.unit_spec]
    exact hA i j
  have hker_equiv : Φ.ker ≃ Matrix (Fin k) (Fin k) (IsLocalRing.maximalIdeal R) :=
    { toFun := fun ⟨u, hu⟩ ↦ Matrix.of fun i j ↦
        ⟨((u : Matrix (Fin k) (Fin k) R) - 1) i j, by
          rw [← IsLocalRing.residue_eq_zero_iff]
          have h1 : Φ u = 1 := hu
          have hij := congrFun (congrFun (congrArg (fun g : GL (Fin k) (IsLocalRing.ResidueField R)
            ↦ (g : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R))) h1) i) j
          simp only [Φ, Matrix.GeneralLinearGroup.map_apply,
            Matrix.GeneralLinearGroup.coe_one] at hij
          change res ((u : Matrix _ _ _) i j - (1 : Matrix (Fin k) (Fin k) R) i j) = 0
          rw [map_sub, hij]
          have hones : res ((1 : Matrix (Fin k) (Fin k) R) i j) =
              (1 : Matrix (Fin k) (Fin k) (IsLocalRing.ResidueField R)) i j := by
            simp only [Matrix.one_apply]; split_ifs <;> simp
          rw [hones, sub_self]⟩
      invFun := fun M ↦
        let A : Matrix (Fin k) (Fin k) R := 1 + M.map Subtype.val
        have hA_map : A.map res = 1 := by
          ext i j
          have hm : res (M i j : R) = 0 :=
            (IsLocalRing.residue_eq_zero_iff (M i j : R)).mpr (M i j).2
          simp only [A, Matrix.map_apply, Matrix.add_apply, map_add, hm, add_zero, Matrix.one_apply]
          split_ifs <;> simp
        have hA_det : IsUnit A.det := by
          rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
          have hdet_map : res A.det = (A.map res).det := by rw [RingHom.map_det]; rfl
          rw [hdet_map, hA_map, Matrix.det_one]; exact one_ne_zero
        ⟨((Matrix.isUnit_iff_isUnit_det _).mpr hA_det).unit, by
          ext i j
          simp only [Φ, Matrix.GeneralLinearGroup.map_apply, IsUnit.unit_spec,
            Matrix.GeneralLinearGroup.coe_one]
          exact congrFun (congrFun hA_map i) j⟩
      left_inv := fun ⟨u, _⟩ ↦ by ext i j; simp [IsUnit.unit_spec]
      right_inv := fun M ↦ by ext i j; simp [IsUnit.unit_spec] }
  have hker_card : Nat.card Φ.ker = Nat.card (IsLocalRing.maximalIdeal R) ^ (k ^ 2) := by
    rw [Nat.card_congr hker_equiv, Matrix.card_matrix, Nat.card_fin, ← sq]
  have _ : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective res IsLocalRing.residue_surjective
  have _ : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have hquot_card :
      Nat.card (GL (Fin k) R ⧸ Φ.ker) =
        ∏ i : Fin k,
          (Nat.card (IsLocalRing.ResidueField R) ^ k -
            Nat.card (IsLocalRing.ResidueField R) ^ (i : ℕ)) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv,
      Matrix.card_GL_field (𝔽 := IsLocalRing.ResidueField R) k, Nat.card_eq_fintype_card]
  have hmul : Nat.card Φ.ker * Φ.ker.index = Nat.card (GL (Fin k) R) :=
    Subgroup.card_mul_index Φ.ker
  rw [← hmul, Subgroup.index_eq_card, hker_card, hquot_card]

/-- Exact number of `k`-element linearly independent coalitions in a code of rank `k` over a finite
commutative local ring with maximal ideal of order `m` and residue field of order `q₀`. -/
def exactLocalCoalitionCount (m q₀ k : ℕ) : ℕ :=
  (m ^ (k ^ 2) * ∏ i : Fin k, (q₀ ^ k - q₀ ^ (i : ℕ))) / k !

/-- Definitional characterization of `exactLocalCoalitionCount`. -/
theorem exactLocalCoalitionCount_def (m q₀ k : ℕ) :
    exactLocalCoalitionCount m q₀ k = (m ^ (k ^ 2) * ∏ i : Fin k, (q₀ ^ k - q₀ ^ (i : ℕ))) / k ! :=
  rfl

/-- Number of `k`-element linearly independent coalitions in a code of dimension `k` over a finite
field of order `q`. -/
def fieldCoalitionCount (q k : ℕ) : ℕ :=
  (∏ i : Fin k, (q ^ k - q ^ (i : ℕ))) / k !

/-- Definitional characterization of `fieldCoalitionCount`. -/
theorem fieldCoalitionCount_def (q k : ℕ) :
    fieldCoalitionCount q k = (∏ i : Fin k, (q ^ k - q ^ (i : ℕ))) / k ! :=
  rfl

/-- Table 1 coalition-count formula claimed in `arXiv:2112.05469v1` over a finite commutative
local ring of cardinality `r`. -/
def paperLocalCoalitionCount (r k : ℕ) : ℕ :=
  (∏ i : Fin k, (r ^ k - r ^ (i : ℕ))) / k !

/-- Definitional characterization of `paperLocalCoalitionCount`. -/
theorem paperLocalCoalitionCount_def (r k : ℕ) :
    paperLocalCoalitionCount r k = (∏ i : Fin k, (r ^ k - r ^ (i : ℕ))) / k ! :=
  rfl

/-- Exact count of `k`-element linearly independent coalitions in a code `C` with full-row-rank
generator matrix `G` over a nontrivial finite commutative local ring `R`. -/
private lemma gl_mul_gen_fullRowRank {R : Type*} [CommRing R] [IsLocalRing R] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) R} (hG_rank : IsFullRowRank G) (U : GL (Fin k) R) :
    IsFullRowRank ((U : Matrix (Fin k) (Fin k) R) * G) := by
  obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one G).mp hG_rank
  refine (isFullRowRank_iff_exists_mul_eq_one _).mpr
    ⟨B * ((U⁻¹ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R), ?_⟩
  calc
    ((U : Matrix (Fin k) (Fin k) R) * G) *
        (B * ((U⁻¹ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R)) =
        (U : Matrix (Fin k) (Fin k) R) * (G * B) *
          ((U⁻¹ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R) := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin k) (Fin k) R) *
        ((U⁻¹ : GL (Fin k) R) : Matrix (Fin k) (Fin k) R) := by rw [hB, Matrix.mul_one]
    _ = 1 := by simp

/-- Exact count of `k`-element linearly independent coalitions in a code `C` with full-row-rank
generator matrix `G` over a finite commutative local ring `R`. -/
theorem card_coalitions_localRing {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {k n : ℕ} {C : TauCeti.LinearCode R (Fin n)} {G : Matrix (Fin k) (Fin n) R}
    (hG : IsGenMatrix C G) (hG_rank : IsFullRowRank G) :
    k ! * Nat.card { S : Finset C //
        S.card = k ∧ LinearIndependent R (fun x : S ↦ (x.1 : Fin n → R)) } =
      Nat.card (GL (Fin k) R) ∧
      Nat.card { S : Finset C //
          S.card = k ∧ LinearIndependent R (fun x : S ↦ (x.1 : Fin n → R)) } =
        exactLocalCoalitionCount (Nat.card (IsLocalRing.maximalIdeal R))
          (Nat.card (IsLocalRing.ResidueField R)) k := by
  classical
  obtain ⟨B, hB⟩ := (isFullRowRank_iff_exists_mul_eq_one G).mp hG_rank
  let Coalitions :=
    { S : Finset C // S.card = k ∧ LinearIndependent R (fun x : S ↦ (x.1 : Fin n → R)) }
  let toPair : GL (Fin k) R → Coalitions × Equiv.Perm (Fin k) := fun U ↦
    let A₁ : Matrix (Fin k) (Fin n) R := (U : Matrix (Fin k) (Fin k) R) * G
    have hA₁_mem : ∀ i, A₁.row i ∈ C := fun i ↦ by
      rw [← (isGenMatrix_def C G).mp hG]
      exact mem_rowCode_iff.mpr ⟨(U : Matrix (Fin k) (Fin k) R).row i, rfl⟩
    have hA₁_li : LinearIndependent R A₁.row :=
      (isFullRowRank_iff_linearIndependent_row A₁).mp (gl_mul_gen_fullRowRank hG_rank U)
    let f : Fin k → C := fun i ↦ ⟨A₁.row i, hA₁_mem i⟩
    have hf_inj : Function.Injective f := fun _ _ hij ↦
      hA₁_li.injective (congrArg Subtype.val hij)
    let S : Finset C := Finset.univ.image f
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    let ef : Fin k ≃ S :=
      { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
        left_inv := fun i ↦ hf_inj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
    have hS_li : LinearIndependent R (fun x : S ↦ (x.1 : Fin n → R)) := by
      have hrow_ef : (fun x : S ↦ (x.1 : Fin n → R)) = A₁.row ∘ ef.symm := by
        ext x j
        exact (congrArg (fun y : S ↦ (y.1 : Fin n → R) j) (ef.apply_symm_apply x)).symm
      rw [hrow_ef]
      exact hA₁_li.comp ef.symm ef.symm.injective
    (⟨S, hS_card, hS_li⟩, ef.trans (canonFinsetEquiv S hS_card).symm)
  let ofPair (p : Coalitions × Equiv.Perm (Fin k)) :
      { U : GL (Fin k) R // (U : Matrix (Fin k) (Fin k) R) * G =
        Matrix.of fun i ↦ (((canonFinsetEquiv p.1.1 p.1.2.1) (p.2 i)).1 : Fin n → R) } :=
    let b : Fin k ≃ p.1.1 := canonFinsetEquiv p.1.1 p.1.2.1
    let A₁ : Matrix (Fin k) (Fin n) R := Matrix.of fun i ↦ ((b (p.2 i)).1 : Fin n → R)
    have hA₁_mem : ∀ i, A₁.row i ∈ C := fun i ↦ (b (p.2 i)).1.2
    have hA₁_li : LinearIndependent R A₁.row := by
      change LinearIndependent R ((fun x : p.1.1 ↦ (x.1 : Fin n → R)) ∘ (p.2.trans b))
      exact p.1.2.2.comp _ (p.2.trans b).injective
    have hA₁_rank : IsFullRowRank A₁ := (isFullRowRank_iff_linearIndependent_row A₁).mpr hA₁_li
    let hex := hG.isUnit_leftFactor_of_isFullRowRank hG_rank hA₁_mem hA₁_rank
    ⟨(Classical.choose_spec hex).1.2.unit, by
      simpa [IsUnit.unit_spec] using (Classical.choose_spec hex).1.1⟩
  let e : GL (Fin k) R ≃ Coalitions × Equiv.Perm (Fin k) :=
    { toFun := toPair
      invFun := fun p ↦ (ofPair p).1
      left_inv := fun U ↦ by
        have hmul_eq : ((ofPair (toPair U)).1 : Matrix (Fin k) (Fin k) R) * G =
            (U : Matrix (Fin k) (Fin k) R) * G := by
          rw [(ofPair (toPair U)).2]
          ext i j; dsimp only [toPair, Matrix.of_apply, Equiv.trans_apply]
          rw [Equiv.apply_symm_apply]; rfl
        apply Units.ext
        calc
          ((ofPair (toPair U)).1 : Matrix (Fin k) (Fin k) R) =
              ((ofPair (toPair U)).1 : Matrix (Fin k) (Fin k) R) * (G * B) := by
              rw [hB, Matrix.mul_one]
          _ = (((ofPair (toPair U)).1 : Matrix (Fin k) (Fin k) R) * G) * B :=
              (Matrix.mul_assoc _ _ _).symm
          _ = ((U : Matrix (Fin k) (Fin k) R) * G) * B := by rw [hmul_eq]
          _ = (U : Matrix (Fin k) (Fin k) R) * (G * B) := Matrix.mul_assoc _ _ _
          _ = (U : Matrix (Fin k) (Fin k) R) := by rw [hB, Matrix.mul_one]
      right_inv := fun ⟨⟨S, hS_card, hS_li⟩, σ⟩ ↦ by
        let p : Coalitions × Equiv.Perm (Fin k) := (⟨S, hS_card, hS_li⟩, σ)
        let U : GL (Fin k) R := (ofPair p).1
        let b : Fin k ≃ S := canonFinsetEquiv S hS_card
        let A₁ : Matrix (Fin k) (Fin n) R := Matrix.of fun i ↦ ((b (σ i)).1 : Fin n → R)
        have hUG : (U : Matrix (Fin k) (Fin k) R) * G = A₁ := (ofPair p).2
        let f' : Fin k → C := fun i ↦ ⟨((U : Matrix (Fin k) (Fin k) R) * G).row i,
          hUG ▸ (b (σ i)).1.2⟩
        have hS_eq : (toPair U).1.1 = S := by
          change Finset.univ.image f' = S
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (by
            have hrow : f' i = (b (σ i)).1 := Subtype.ext (congrFun (congrArg Matrix.row hUG) i)
            rw [hrow]; exact (b (σ i)).2), fun hx ↦ ⟨σ.symm (b.symm ⟨x, hx⟩), Subtype.ext ?_⟩⟩
          have hrow := congrFun (congrArg Matrix.row hUG) (σ.symm (b.symm ⟨x, hx⟩))
          simpa [f', b, A₁] using hrow
        apply Prod.ext
        · exact Subtype.ext hS_eq
        · refine Equiv.ext fun i ↦ ?_
          dsimp only [toPair]; rw [Equiv.trans_apply]
          have hf'_eq : f' i = (b (σ i)).1 := Subtype.ext (congrFun (congrArg Matrix.row hUG) i)
          have hsym := canonFinsetEquiv_symm_eq (hS' := (toPair U).1.2.1) (hS := hS_card) hS_eq
            (x := ⟨f' i, Finset.mem_image_of_mem f' (Finset.mem_univ i)⟩) (y := b (σ i)) hf'_eq
          exact hsym.trans (b.symm_apply_apply (σ i)) }
  have hmul : k ! * Nat.card Coalitions = Nat.card (GL (Fin k) R) := by
    have hperm : Nat.card (Equiv.Perm (Fin k)) = k ! := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [Nat.card_congr e, Nat.card_prod, hperm, mul_comm]
  refine ⟨hmul, ?_⟩
  rw [exactLocalCoalitionCount_def, ← card_GL_localRing k, ← hmul,
    Nat.mul_div_right _ (Nat.factorial_pos k)]

/-- Specialization of `card_coalitions_localRing` to a finite field `F`: the maximal ideal has
order `1` and the residue field has order `Fintype.card F`, recovering Table 1's `𝔽_q` formula. -/
theorem card_coalitions_field {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : IsGenMatrix C G) (hG_rank : IsFullRowRank G) :
    Nat.card { S : Finset C //
        S.card = k ∧ LinearIndependent F (fun x : S ↦ (x.1 : Fin n → F)) } =
      fieldCoalitionCount (Fintype.card F) k := by
  have hm : Nat.card (IsLocalRing.maximalIdeal F) = 1 := by
    have hbot : IsLocalRing.maximalIdeal F = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    rw [hbot]
    exact Nat.card_unique
  have hres : Nat.card (IsLocalRing.ResidueField F) = Fintype.card F := by
    have hinj : Function.Injective (IsLocalRing.residue F) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.maximalIdeal_eq_bot] at ha
      exact ha
    let e : F ≃ IsLocalRing.ResidueField F :=
      Equiv.ofBijective (IsLocalRing.residue F) ⟨hinj, IsLocalRing.residue_surjective⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcoal := (card_coalitions_localRing hG hG_rank).2
  rw [hm, hres, exactLocalCoalitionCount_def, one_pow, one_mul, ← fieldCoalitionCount_def] at hcoal
  exact hcoal

/-- For any commutative local ring `R`, `|R| = |m| * |K|` where `m` is the maximal ideal and `K`
is the residue field. -/
theorem card_localRing_eq_mul {R : Type*} [CommRing R] [IsLocalRing R] :
    Nat.card R = Nat.card (IsLocalRing.maximalIdeal R) * Nat.card (IsLocalRing.ResidueField R) := by
  have hq := Submodule.card_eq_card_quotient_mul_card
    (IsLocalRing.maximalIdeal R : Submodule R R)
  have hres : Nat.card (R ⧸ (IsLocalRing.maximalIdeal R : Submodule R R)) =
      Nat.card (IsLocalRing.ResidueField R) := by
    let res := IsLocalRing.residue R
    have hker : RingHom.ker res = IsLocalRing.maximalIdeal R := by
      ext x
      rw [RingHom.mem_ker]
      exact IsLocalRing.residue_eq_zero_iff x
    let e : (R ⧸ (IsLocalRing.maximalIdeal R : Submodule R R)) ≃ IsLocalRing.ResidueField R :=
      (Submodule.quotEquivOfEq (IsLocalRing.maximalIdeal R : Submodule R R)
        (RingHom.ker res : Ideal R) hker.symm).toEquiv.trans
        (RingHom.quotientKerEquivOfSurjective (f := res) IsLocalRing.residue_surjective).toEquiv
    exact Nat.card_congr e
  rw [hq, hres]

section ZMod4Counterexample

private local instance instIsLocalRingZModFour : IsLocalRing (ZMod 4) :=
  zmod_prime_pow_isLocalRing 2 2 (by decide)

/-- Counterexample showing that Table 1's local-ring coalition formula strictly overcounts:
`paperLocalCoalitionCount 4 1 = 3` whereas `exactLocalCoalitionCount 2 2 1 = 2` (and `90` vs `48`
at `k = 2`), directly witnessed by `ZMod 4` with `G = 1` where only `{1}` and `{3}` are linearly
independent `1`-element coalitions. -/
theorem paperLocalCoalitionCount_counterexample :
    paperLocalCoalitionCount 4 1 = 3 ∧ exactLocalCoalitionCount 2 2 1 = 2 ∧
      paperLocalCoalitionCount 4 2 = 90 ∧ exactLocalCoalitionCount 2 2 2 = 48 ∧
      Nat.card { S : Finset ↥(rowCode (1 : Matrix (Fin 1) (Fin 1) (ZMod 4))) //
        S.card = 1 ∧ LinearIndependent (ZMod 4) (fun x : S ↦ (x.1 : Fin 1 → ZMod 4)) } = 2 ∧
      Nat.card { S : Finset ↥(rowCode (1 : Matrix (Fin 1) (Fin 1) (ZMod 4))) //
        S.card = 1 ∧ LinearIndependent (ZMod 4) (fun x : S ↦ (x.1 : Fin 1 → ZMod 4)) } ≠
          paperLocalCoalitionCount 4 1 := by
  have h1 : paperLocalCoalitionCount 4 1 = 3 := by simp [paperLocalCoalitionCount_def]
  have h2 : exactLocalCoalitionCount 2 2 1 = 2 := by simp [exactLocalCoalitionCount_def]
  have h3 : paperLocalCoalitionCount 4 2 = 90 := by
    simp [paperLocalCoalitionCount_def, Fin.prod_univ_two]
  have h4 : exactLocalCoalitionCount 2 2 2 = 48 := by
    simp [exactLocalCoalitionCount_def, Fin.prod_univ_two]
  have hm : Nat.card (IsLocalRing.maximalIdeal (ZMod 4)) = 2 := by
    have hmem : ∀ x : ZMod 4, x ∈ IsLocalRing.maximalIdeal (ZMod 4) ↔ x = 0 ∨ x = 2 := fun x ↦ by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      fin_cases x
      · change ¬IsUnit (0 : ZMod 4) ↔ (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2; simp
      · change ¬IsUnit (1 : ZMod 4) ↔ (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2
        simp only [isUnit_one, not_true_eq_false, false_iff, not_or]; decide
      · change ¬IsUnit (2 : ZMod 4) ↔ (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2
        have hnu : ¬ IsUnit (2 : ZMod 4) := fun hu ↦ by
          obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
          have h0 : (2 : ZMod 4) = 0 := by
            calc
              (2 : ZMod 4) = 1 * 2 := (one_mul _).symm
              _ = (2 * v) * 2 := by rw [hv]
              _ = v * (2 * 2) := by ring
              _ = 0 := by rw [show (2 : ZMod 4) * 2 = 0 by decide, mul_zero]
          exact absurd h0 (by decide)
        simp [hnu]
      · change ¬IsUnit (3 : ZMod 4) ↔ (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2
        have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
        simp only [hu, not_true_eq_false, false_iff, not_or]; decide
    let e : IsLocalRing.maximalIdeal (ZMod 4) ≃ Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x = 0)
        invFun := fun b ↦
          if b then ⟨0, (hmem 0).mpr (Or.inl rfl)⟩ else ⟨2, (hmem 2).mpr (Or.inr rfl)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases (hmem x).mp hx with rfl | rfl
          · simp
          · simp only [show decide ((2 : ZMod 4) = 0) = false by decide, Bool.false_eq_true,
              ↓reduceIte]
        right_inv := fun b ↦ by
          cases b
          · simp [show decide ((2 : ZMod 4) = 0) = false by decide]
          · simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hres : Nat.card (IsLocalRing.ResidueField (ZMod 4)) = 2 := by
    have hmul := card_localRing_eq_mul (R := ZMod 4)
    rw [Nat.card_zmod, hm] at hmul
    omega
  let G : Matrix (Fin 1) (Fin 1) (ZMod 4) := 1
  have hG : IsGenMatrix (rowCode G) G := (isGenMatrix_def _ _).mpr rfl
  have hG_rank : IsFullRowRank G := (isFullRowRank_iff_exists_mul_eq_one G).mpr ⟨1, by simp [G]⟩
  have hcoal := (card_coalitions_localRing hG hG_rank).2
  rw [hm, hres, h2] at hcoal
  exact ⟨h1, h2, h3, h4, hcoal, by rw [hcoal, h1]; decide⟩

end ZMod4Counterexample

private lemma k_le_pow_sub_one {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) : k ≤ m ^ k - 1 := by
  have h1 : k + 1 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
  have h2 : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm k
  omega

/-- The exact local-ring coalition count `exactLocalCoalitionCount m q₀ k` is strictly smaller than
Table 1's formula `paperLocalCoalitionCount (m * q₀) k` whenever `2 ≤ m`, `2 ≤ q₀`, and `1 ≤ k`. -/
theorem exactLocalCoalitionCount_lt_paperLocalCoalitionCount {m q₀ k : ℕ} (hm : 2 ≤ m)
    (hq : 2 ≤ q₀) (hk : 1 ≤ k) :
    exactLocalCoalitionCount m q₀ k < paperLocalCoalitionCount (m * q₀) k := by
  rw [exactLocalCoalitionCount_def, paperLocalCoalitionCount_def]
  let a : Fin k → ℕ := fun i ↦ m ^ k * (q₀ ^ k - q₀ ^ (i : ℕ))
  let b : Fin k → ℕ := fun i ↦ (m * q₀) ^ k - (m * q₀) ^ (i : ℕ)
  have hnum_lhs : m ^ (k ^ 2) * ∏ i : Fin k, (q₀ ^ k - q₀ ^ (i : ℕ)) = ∏ i : Fin k, a i := by
    have hm_prod : m ^ (k ^ 2) = ∏ _i : Fin k, m ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
    rw [hm_prod, ← Finset.prod_mul_distrib]
  rw [hnum_lhs]
  have hab : ∀ i : Fin k, a i ≤ b i := fun i ↦ by
    have hmi : m ^ (i : ℕ) ≤ m ^ k := Nat.pow_le_pow_right (by omega) i.isLt.le
    have hmul : (m * q₀) ^ (i : ℕ) ≤ m ^ k * q₀ ^ (i : ℕ) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ hmi
    dsimp only [a, b]
    rw [Nat.mul_sub, ← mul_pow]
    exact Nat.sub_le_sub_left hmul _
  let i₀ : Fin k := ⟨0, hk⟩
  have hsplit_a : ∏ i : Fin k, a i = a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀)).symm
  have hsplit_b : ∏ i : Fin k, b i = b i₀ * ∏ i ∈ Finset.univ.erase i₀, b i :=
    (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀)).symm
  have hb₀ : b i₀ = a i₀ + (m ^ k - 1) := by
    have hm_pos : 1 ≤ m ^ k := Nat.one_le_pow _ _ (by omega)
    have hmq_le : m ^ k ≤ (m * q₀) ^ k := by
      rw [mul_pow]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    dsimp only [a, b, i₀]; simp only [pow_zero, Nat.mul_sub, mul_one, ← mul_pow]; omega
  have hfac_erase : (k - 1)! ≤ ∏ i ∈ Finset.univ.erase i₀, a i := by
    have hle_k : ∀ i ∈ Finset.univ.erase i₀, k ≤ a i := fun i _ ↦
      ((k_le_pow_sub_one hm hk).trans (Nat.sub_le _ _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)))
    have hcard_erase : (Finset.univ.erase i₀).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hfac_pow : (k - 1)! ≤ k ^ (k - 1) := by
      have hle_gen : ∀ j ≤ k - 1, j ! ≤ k ^ j := fun j hj ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact hle_gen (k - 1) le_rfl
    calc
      (k - 1)! ≤ k ^ (k - 1) := hfac_pow
      _ = ∏ _i ∈ Finset.univ.erase i₀, k := by rw [Finset.prod_const, hcard_erase]
      _ ≤ ∏ i ∈ Finset.univ.erase i₀, a i := Finset.prod_le_prod hle_k
  have hfac_add : ∏ i : Fin k, a i + k ! ≤ ∏ i : Fin k, b i := by
    have hk_fac : k ! = k * (k - 1)! := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.factorial_succ]
    calc
      ∏ i : Fin k, a i + k ! = a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i + k * (k - 1)! := by
        rw [hsplit_a, hk_fac]
      _ ≤ a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i +
          (m ^ k - 1) * ∏ i ∈ Finset.univ.erase i₀, a i :=
        Nat.add_le_add_left (Nat.mul_le_mul (k_le_pow_sub_one hm hk) hfac_erase) _
      _ = (a i₀ + (m ^ k - 1)) * ∏ i ∈ Finset.univ.erase i₀, a i := by rw [add_mul]
      _ ≤ b i₀ * ∏ i ∈ Finset.univ.erase i₀, b i := by
        rw [hb₀]; exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ ↦ hab i)
      _ = ∏ i : Fin k, b i := hsplit_b.symm
  calc
    (∏ i : Fin k, a i) / k ! < (∏ i : Fin k, a i) / k ! + 1 := Nat.lt_succ_self _
    _ = (∏ i : Fin k, a i + k !) / k ! := (Nat.add_div_right _ (Nat.factorial_pos k)).symm
    _ ≤ (∏ i : Fin k, b i) / k ! := Nat.div_le_div_right hfac_add

/-- When `2 ≤ m`, `2 ≤ q₀`, and `1 ≤ k`, a code of rank `k` over a local ring with maximal ideal
of order `m` and residue field of order `q₀` strictly exceeds the field count over `𝔽_{q₀}` (and
remains strictly below the Table 1 overcount at `m * q₀`). -/
theorem coalitionCount_field_lt_localRing {m q₀ k : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q₀) (hk : 1 ≤ k) :
    fieldCoalitionCount q₀ k < exactLocalCoalitionCount m q₀ k ∧
      exactLocalCoalitionCount m q₀ k < paperLocalCoalitionCount (m * q₀) k := by
  refine ⟨?_, exactLocalCoalitionCount_lt_paperLocalCoalitionCount hm hq hk⟩
  rw [fieldCoalitionCount_def, exactLocalCoalitionCount_def]
  set P := ∏ i : Fin k, (q₀ ^ k - q₀ ^ (i : ℕ))
  have hm_ge : 2 ≤ m ^ (k ^ 2) := by
    calc
      2 ≤ m := hm
      _ = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (k ^ 2) := Nat.pow_le_pow_right (by omega) (by rw [sq]; exact Nat.mul_pos hk hk)
  have hfac_le_P : k ! ≤ P := by
    have hIco : ∏ i ∈ Finset.Ico 0 k, (q₀ ^ k - q₀ ^ i) = P := by
      rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range (fun i ↦ q₀ ^ k - q₀ ^ i) k]
    rw [← hIco]
    simpa only [Nat.sub_zero] using factorial_le_prod_Ico_sub_pow hq (Nat.zero_le k)
  have hadd : P + k ! ≤ m ^ (k ^ 2) * P := by
    calc
      P + k ! ≤ P + P := Nat.add_le_add_left hfac_le_P P
      _ = 2 * P := (two_mul P).symm
      _ ≤ m ^ (k ^ 2) * P := Nat.mul_le_mul_right P hm_ge
  calc
    P / k ! < P / k ! + 1 := Nat.lt_succ_self _
    _ = (P + k !) / k ! := (Nat.add_div_right P (Nat.factorial_pos k)).symm
    _ ≤ (m ^ (k ^ 2) * P) / k ! := Nat.div_le_div_right hadd

end Comparison

end Papers.arxiv_2112_05469
