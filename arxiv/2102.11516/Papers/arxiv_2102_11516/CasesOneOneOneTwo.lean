module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11516.MatrixCert

import PaperLib.RingTheory.Depth.Grade
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Fröberg's Conjecture on $\mathbb{P}^1 \times \mathbb{P}^1$: Cases 1–4

Proves Cases 1–4 of Section 2 (`main.tex`, `lines 147–158`) in
`k[x₀, x₁, y₀, y₁]`:
1. **Case 1 (CI & non-CI obstructions)**: `case_one_ci_le_two`, `case_one_ci_pure_le_four`,
   `case_one_ci_three_mixed`, `not_isWeaklyRegular_of_all_left_pos`,
   `not_isWeaklyRegular_of_all_right_pos`, and `coeff_one_three_froberg_one_one_three`.
2. **Case 2 (`(1, 1)^r`)**: `case_two_one_one`.
3. **Case 3 (Mixed `(1, 1)` and `(1, 2)`)**: `case_three_one_one_one_two` and `case_three_mixed`.
4. **Case 4 (`(1, 2)^q`)**: `case_four_one_two`.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 2 (`lines 147–158`).
-/

public section

namespace Papers.arxiv_2102_11516

open GradedAlgebra MvPolynomial MvPowerSeries RingTheory.Sequence TauCeti.GradedAlgebra

/-! ### 1. Case 1: Complete intersections and sharpness obstructions -/

section CaseOneCompleteIntersections

private theorem coeff_monomial_one_mul {σ k : Type*} [CommSemiring k]
    (s m : σ →₀ ℕ) (p : MvPolynomial σ k) :
    (MvPolynomial.monomial s (1 : k) * p).coeff (s + m) = p.coeff m := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (s, m)]
  · simp [MvPolynomial.coeff_monomial]
  · rintro ⟨a, b⟩ hab hne; have hsum := Finset.mem_antidiagonal.1 hab
    have ha : a ≠ s := fun has ↦ hne (Prod.ext has (add_left_cancel (has ▸ hsum)))
    simp [MvPolynomial.coeff_monomial, ha.symm]
  · exact fun h ↦ (h (Finset.mem_antidiagonal.2 rfl)).elim

/-- Any tuple of monomials with pairwise disjoint variable supports forms a weakly regular
sequence in `MvPolynomial σ k`. -/
theorem isWeaklyRegular_monomial_of_pairwise_disjoint {σ k : Type*} [CommRing k]
    {r : ℕ} (e : Fin r → (σ →₀ ℕ))
    (hdisj : Pairwise fun i j ↦ Disjoint (e i).support (e j).support) :
    IsWeaklyRegular (MvPolynomial σ k)
      (List.ofFn fun l : Fin r ↦ MvPolynomial.monomial (e l) (1 : k)) := by
  classical
  rw [isWeaklyRegular_iff_Fin]; intro j; have hj : j.1 < r := by simpa using j.2
  rw [Ideal.smul_eq_mul, Ideal.mul_top]; simp only [Fin.getElem_fin, List.getElem_ofFn]
  let I := Ideal.ofList
    ((List.ofFn fun l : Fin r ↦ MvPolynomial.monomial (e l) (1 : k)).take j.1)
  change IsSMulRegular (MvPolynomial σ k ⧸ I) (MvPolynomial.monomial (e ⟨j.1, hj⟩) (1 : k))
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro p hp
  let S : Set (σ →₀ ℕ) := {s | ∃ i : Fin r, i.1 < j.1 ∧ s = e i}
  have hI_eq : I = Ideal.span ((fun s ↦ MvPolynomial.monomial s (1 : k)) '' S) := by
    change Ideal.span {x | x ∈ (List.ofFn fun l : Fin r ↦
      MvPolynomial.monomial (e l) (1 : k)).take j.1} = _
    congr 1; ext q; simp only [Set.mem_ofPred_eq, Set.mem_image, S, List.mem_iff_getElem]
    constructor
    · rintro ⟨idx, hidx, rfl⟩; have hlt : idx < j.1 := lt_of_lt_of_le hidx (by simp)
      exact ⟨e ⟨idx, hlt.trans hj⟩, ⟨⟨idx, hlt.trans hj⟩, hlt, rfl⟩,
        by rw [List.getElem_take, List.getElem_ofFn]⟩
    · rintro ⟨_, ⟨i, hij, rfl⟩, rfl⟩
      exact ⟨i.1, by simp [hij, i.2], by rw [List.getElem_take, List.getElem_ofFn]⟩
  rw [hI_eq, MvPolynomial.mem_ideal_span_monomial_image] at hp ⊢; intro m hm
  have hmem_mul : e ⟨j.1, hj⟩ + m ∈
      ((MvPolynomial.monomial (e ⟨j.1, hj⟩) (1 : k)) • p).support := by
    rw [smul_eq_mul, MvPolynomial.mem_support_iff, coeff_monomial_one_mul]
    exact MvPolynomial.mem_support_iff.1 hm
  obtain ⟨_, ⟨i, hij, rfl⟩, hle⟩ := hp _ hmem_mul; refine ⟨e i, ⟨i, hij, rfl⟩, fun v ↦ ?_⟩
  if hv : v ∈ (e i).support then
    have hne : i ≠ ⟨j.1, hj⟩ := fun h ↦ by have : i.1 = j.1 := congrArg Fin.val h; omega
    have hv0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 (hdisj hne) hv)
    simpa [Finsupp.coe_add, Pi.add_apply, hv0] using hle v
  else rw [Finsupp.notMem_support_iff.1 hv]; exact Nat.zero_le _

private theorem p1p1GenericHilbertSeries_eq_frobergSeries_of_monomials
    (k : Type*) [Field k] [Infinite k] {r : ℕ} {d : Fin r → (Fin 2 →₀ ℕ)}
    (e : Fin r → ((Fin 2 ⊕ Fin 2) →₀ ℕ))
    (hw : ∀ l, Finsupp.weight p1p1Weights (e l) = d l)
    (hdisj : Pairwise fun i j ↦ Disjoint (e i).support (e j).support) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d :=
  genericHilbertSeries_eq_frobergSeries_of_exists_isWeaklyRegular p1p1Weights_single
    (fun l ↦ ⟨MvPolynomial.monomial (e l) (1 : k),
      isWeightedHomogeneous_monomial p1p1Weights (e l) (1 : k) (hw l)⟩)
    (isWeaklyRegular_monomial_of_pairwise_disjoint e hdisj)

private theorem weight_p1p1_single_inl (i : Fin 2) (a : ℕ) :
    Finsupp.weight p1p1Weights (Finsupp.single (Sum.inl i) a) = bideg a 0 := by
  ext v; fin_cases v <;> simp [Finsupp.weight_apply, p1p1Weights_inl]

private theorem weight_p1p1_single_inr (j : Fin 2) (b : ℕ) :
    Finsupp.weight p1p1Weights (Finsupp.single (Sum.inr j) b) = bideg 0 b := by
  ext v; fin_cases v <;> simp [Finsupp.weight_apply, p1p1Weights_inr]

private theorem weight_p1p1_pair (i j : Fin 2) (a b : ℕ) :
    Finsupp.weight p1p1Weights
        (Finsupp.single (Sum.inl i) a + Finsupp.single (Sum.inr j) b) = bideg a b := by
  rw [map_add, weight_p1p1_single_inl, weight_p1p1_single_inr, bideg_add, add_zero, zero_add]

private theorem support_pair_subset {α : Type*} [DecidableEq α] (x y : α) (a b : ℕ) :
    (Finsupp.single x a + Finsupp.single y b).support ⊆ {x, y} :=
  Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
    (Finsupp.support_single_subset.trans (by simp)))

private theorem disjoint_single_of_ne {α : Type*} {x y : α} (h : x ≠ y) (a b : ℕ) :
    Disjoint (Finsupp.single x a).support (Finsupp.single y b).support :=
  Finset.disjoint_of_subset_left Finsupp.support_single_subset
    (Finset.disjoint_of_subset_right Finsupp.support_single_subset
      (Finset.disjoint_singleton.2 h))

private theorem disjoint_single_pair {α : Type*} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (a b c : ℕ) :
    Disjoint (Finsupp.single x a).support (Finsupp.single y b + Finsupp.single z c).support := by
  classical
  exact Finset.disjoint_of_subset_left Finsupp.support_single_subset
    (Finset.disjoint_of_subset_right (support_pair_subset y z b c) (by simp [hxy, hxz]))

/-- **Case 1 (`r ≤ 2`)**: for at most two forms of arbitrary bidegrees on `P^1 × P^1`, generic
forms form a complete intersection and attain the Fröberg Hilbert series. -/
theorem case_one_ci_le_two (k : Type*) [Field k] [Infinite k] {r : ℕ} (hr : r ≤ 2)
    (d : Fin r → (Fin 2 →₀ ℕ)) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  classical
  let e : Fin r → ((Fin 2 ⊕ Fin 2) →₀ ℕ) := fun l ↦
    Finsupp.single (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) (d l 0) +
      Finsupp.single (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) (d l 1)
  refine p1p1GenericHilbertSeries_eq_frobergSeries_of_monomials k e
    (fun l ↦ by rw [weight_p1p1_pair, ← eq_bideg]) fun i j hij ↦ ?_
  refine Finset.disjoint_of_subset_left (support_pair_subset _ _ _ _)
    (Finset.disjoint_of_subset_right (support_pair_subset _ _ _ _) ?_)
  rw [Finset.disjoint_iff_ne]; rintro a ha b hb rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp_all [Fin.ext_iff]

/-- **Case 1 (pure-variable complete intersections, `r ≤ 4`)**: any pure-variable family
(`∀ l, d l 0 = 0 ∨ d l 1 = 0`) with at most 2 left forms (`d l 0 > 0`) and at most 2 right forms
(`d l 1 > 0`) attains the Fröberg Hilbert series. -/
theorem case_one_ci_pure_le_four (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (d : Fin r → (Fin 2 →₀ ℕ)) (hpure : ∀ l, d l 0 = 0 ∨ d l 1 = 0)
    (hx : (Finset.univ.filter fun l ↦ 0 < d l 0).card ≤ 2)
    (hy : (Finset.univ.filter fun l ↦ 0 < d l 1).card ≤ 2) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  classical
  let sx := Finset.univ.filter fun l : Fin r ↦ 0 < d l 0
  let sy := Finset.univ.filter fun l : Fin r ↦ 0 < d l 1
  let e : Fin r → ((Fin 2 ⊕ Fin 2) →₀ ℕ) := fun l ↦
    if hlx : l ∈ sx then let idx := (sx.orderIsoOfFin rfl).symm ⟨l, hlx⟩
      Finsupp.single (Sum.inl ⟨idx.1, lt_of_lt_of_le idx.2 hx⟩) (d l 0)
    else if hly : l ∈ sy then let idx := (sy.orderIsoOfFin rfl).symm ⟨l, hly⟩
      Finsupp.single (Sum.inr ⟨idx.1, lt_of_lt_of_le idx.2 hy⟩) (d l 1)
    else 0
  have hzero : ∀ {s : Finset (Fin r)} {c : Fin 2},
      s = Finset.univ.filter (fun l ↦ 0 < d l c) → ∀ {l}, l ∉ s → d l c = 0 := fun hs _ hl ↦
    Nat.eq_zero_of_not_pos fun hp ↦ hl (hs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
  refine p1p1GenericHilbertSeries_eq_frobergSeries_of_monomials k e ?_ ?_
  · intro l; dsimp only [e]; split_ifs with hlx hly
    · rw [weight_p1p1_single_inl,
        ← (hpure l).resolve_left (Nat.ne_of_gt (Finset.mem_filter.1 hlx).2), ← eq_bideg]
    · rw [weight_p1p1_single_inr, ← hzero rfl hlx, ← eq_bideg]
    · rw [map_zero, eq_bideg (d l), hzero rfl hlx, hzero rfl hly, bideg_zero_zero]
  · intro i j hij; dsimp only [e]
    by_cases hix : i ∈ sx <;> by_cases hjx : j ∈ sx <;> simp only [hix, hjx, ↓reduceDIte]
    · refine disjoint_single_of_ne (fun h ↦ hij ?_) _ _
      have hc : ((sx.orderIsoOfFin rfl).symm ⟨i, hix⟩).1 =
          ((sx.orderIsoOfFin rfl).symm ⟨j, hjx⟩).1 := by simpa using h
      exact congrArg Subtype.val ((sx.orderIsoOfFin rfl).symm.injective (Fin.ext hc))
    · split_ifs with hjy <;> [exact disjoint_single_of_ne Sum.inl_ne_inr _ _; simp]
    · split_ifs with hiy <;> [exact disjoint_single_of_ne Sum.inr_ne_inl _ _; simp]
    · by_cases hiy : i ∈ sy <;> by_cases hjy : j ∈ sy <;>
        simp only [hiy, hjy, ↓reduceDIte] <;> [skip; simp; simp; simp]
      refine disjoint_single_of_ne (fun h ↦ hij ?_) _ _
      have hc : ((sy.orderIsoOfFin rfl).symm ⟨i, hiy⟩).1 =
          ((sy.orderIsoOfFin rfl).symm ⟨j, hjy⟩).1 := by simpa using h
      exact congrArg Subtype.val ((sy.orderIsoOfFin rfl).symm.injective (Fin.ext hc))

/-- **Case 1 (`r = 3` mixed complete intersection)**: one pure-`x` form (`d i₀ 1 = 0`), one
pure-`y` form (`d i₁ 0 = 0`, `i₁ ≠ i₀`), and one arbitrary form realize a complete intersection
and attain the Fröberg Hilbert series. -/
theorem case_one_ci_three_mixed (k : Type*) [Field k] [Infinite k]
    (d : Fin 3 → (Fin 2 →₀ ℕ)) (i₀ i₁ : Fin 3) (hne : i₀ ≠ i₁)
    (hi₀ : d i₀ 1 = 0) (hi₁ : d i₁ 0 = 0) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  classical
  let e : Fin 3 → ((Fin 2 ⊕ Fin 2) →₀ ℕ) := fun l ↦
    if l = i₀ then Finsupp.single (Sum.inl 0) (d l 0)
    else if l = i₁ then Finsupp.single (Sum.inr 0) (d l 1)
    else Finsupp.single (Sum.inl 1) (d l 0) + Finsupp.single (Sum.inr 1) (d l 1)
  refine p1p1GenericHilbertSeries_eq_frobergSeries_of_monomials k e ?_ ?_
  · intro l; dsimp only [e]; split_ifs with hl0 hl1
    · subst hl0; rw [weight_p1p1_single_inl, ← hi₀, ← eq_bideg]
    · subst hl1; rw [weight_p1p1_single_inr, ← hi₁, ← eq_bideg]
    · rw [weight_p1p1_pair, ← eq_bideg]
  · intro i j hij; dsimp only [e]
    by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
    · exact absurd (hi0.trans hj0.symm) hij
    · simp only [hi0, hj0, ↓reduceIte]; split_ifs <;>
        [exact disjoint_single_of_ne (by decide) _ _;
         exact disjoint_single_pair (by decide) (by decide) _ _ _]
    · simp only [hi0, hj0, ↓reduceIte]; split_ifs <;>
        [exact disjoint_single_of_ne (by decide) _ _;
         exact (disjoint_single_pair (by decide) (by decide) _ _ _).symm]
    · by_cases hi1 : i = i₁ <;> by_cases hj1 : j = i₁
      · exact absurd (hi1.trans hj1.symm) hij
      · simp only [hj0, hi1, hj1, hne.symm, ↓reduceIte]
        exact disjoint_single_pair (by decide) (by decide) _ _ _
      · simp only [hi0, hi1, hj1, hne.symm, ↓reduceIte]
        exact (disjoint_single_pair (by decide) (by decide) _ _ _).symm
      · exact absurd
          (by fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all) hij

private theorem depth_span_pair_X_eq_two {k : Type*} {σ : Type} [Field k]
    (a b : σ) (hab : a ≠ b) :
    (Ideal.span ({MvPolynomial.X a, MvPolynomial.X b} : Set (MvPolynomial σ k))).depth
      (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) = 2 := by
  let S := MvPolynomial σ k; let xa : S := MvPolynomial.X a; let xb : S := MvPolynomial.X b
  let J : Ideal S := Ideal.span {xa, xb}
  have hreg : IsWeaklyRegular S [xa, xb] := by
    simpa [xa, xb] using MvPolynomial.isWeaklyRegular_map_X (R := k) [a, b] (by simp [hab])
  rw [← J.depth_add_length_eq_depth_of_isWeaklyRegular (ModuleCat.of S S) [xa, xb] hreg
    (fun r hr ↦ Ideal.subset_span (by simpa using hr))]
  have hofList : Ideal.ofList ([xa, xb] : List S) = J := by
    rw [Ideal.ofList]; congr 1; ext p; simp
  have h0 : J.depth (ModuleCat.of S (S ⧸ Ideal.ofList [xa, xb] • (⊤ : Submodule S S))) = 0 := by
    rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk (1 : S), ?_, ?_⟩
    · rw [Submodule.mem_torsionBySet_iff]; rintro ⟨r, hrJ⟩; dsimp only
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hofList]
      exact Submodule.smul_mem_smul hrJ Submodule.mem_top
    · rw [Ne, Submodule.Quotient.mk_eq_zero, hofList, Ideal.smul_eq_mul, Ideal.mul_top]; intro h1J
      have hle : J ≤ RingHom.ker (MvPolynomial.eval (0 : σ → k)) := Ideal.span_le.2
        (by rintro _ (rfl | rfl) <;> simp [xa, xb, S, SetLike.mem_coe, RingHom.mem_ker,
          MvPolynomial.constantCoeff_X])
      have h10 : MvPolynomial.eval (0 : σ → k) 1 = 0 := hle h1J; simp at h10
  rw [h0, zero_add]; rfl

private theorem mem_span_pair_X_of_weight_pos {k : Type*} [Field k]
    {a b : Fin 2 ⊕ Fin 2} {p : MvPolynomial (Fin 2 ⊕ Fin 2) k} {δ : Fin 2 →₀ ℕ}
    (hp : IsWeightedHomogeneous p1p1Weights p δ)
    (hcoord : ∀ m : (Fin 2 ⊕ Fin 2) →₀ ℕ, Finsupp.weight p1p1Weights m = δ → 0 < m a + m b) :
    p ∈ Ideal.span
      ({MvPolynomial.X a, MvPolynomial.X b} : Set (MvPolynomial (Fin 2 ⊕ Fin 2) k)) := by
  let J : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k) :=
    Ideal.span {MvPolynomial.X a, MvPolynomial.X b}
  rw [p.as_sum]; refine Ideal.sum_mem J fun m hm ↦ ?_
  have hpos := hcoord m (hp (MvPolynomial.mem_support_iff.1 hm))
  have hv : ∀ v, 0 < m v → MvPolynomial.X v ∣ MvPolynomial.monomial m (p.coeff m) := fun v hv ↦
    ⟨MvPolynomial.monomial (m - Finsupp.single v 1) (p.coeff m), by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hv)]⟩
  rcases (by omega : 0 < m a ∨ 0 < m b) with h | h <;>
    [obtain ⟨q, hq⟩ := hv a h; obtain ⟨q, hq⟩ := hv b h] <;>
    (rw [hq]; exact Ideal.mul_mem_right q J (Ideal.subset_span (by simp)))

private theorem not_isWeaklyRegular_of_coord_pos (k : Type*) [Field k] {r : ℕ} (hr : 3 ≤ r)
    (c : Fin 2) {d : Fin r → (Fin 2 →₀ ℕ)} (hpos : ∀ l, 0 < d l c)
    (f : WeightedFormTuple k p1p1Weights d) :
    ¬ IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k)
      (List.ofFn fun l : Fin r ↦ (f l : MvPolynomial (Fin 2 ⊕ Fin 2) k)) := by
  intro hreg; let S := MvPolynomial (Fin 2 ⊕ Fin 2) k
  let varOf : Fin 2 → Fin 2 ⊕ Fin 2 := Fin.cases Sum.inl (fun _ ↦ Sum.inr) c
  let J : Ideal S := Ideal.span {MvPolynomial.X (varOf 0), MvPolynomial.X (varOf 1)}
  have hne : varOf 0 ≠ varOf 1 := by fin_cases c <;> decide
  have hmem : ∀ p ∈ (List.ofFn fun l : Fin r ↦ (f l : S)), p ∈ J := by
    intro p hp; obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    refine mem_span_pair_X_of_weight_pos (f l).2 fun m hm ↦ ?_
    have hc : (Finsupp.weight p1p1Weights m) c = d l c := congrArg (fun g : Fin 2 →₀ ℕ ↦ g c) hm
    have hsum : (Finsupp.weight p1p1Weights m) c = m (varOf 0) + m (varOf 1) := by
      fin_cases c <;> simp [varOf, Finsupp.weight_apply, Finsupp.sum_fintype, p1p1Weights_def]
    rw [← hsum, hc]; exact hpos l
  have hle := J.length_le_depth_of_isWeaklyRegular (ModuleCat.of S S) _ hreg hmem
  rw [List.length_ofFn, depth_span_pair_X_eq_two (k := k) (varOf 0) (varOf 1) hne] at hle
  exact absurd ((Nat.cast_le.2 hr).trans hle : (3 : ℕ∞) ≤ 2) (by decide)

/-- **Non-CI obstruction (all left-degrees positive)**: no `r ≥ 3` bihomogeneous forms with
`d l 0 > 0` for every `l` can form a weakly regular sequence in `k[x₀, x₁, y₀, y₁]`, because
`(x₀, x₁)` has grade `2`. -/
theorem not_isWeaklyRegular_of_all_left_pos (k : Type*) [Field k] {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → (Fin 2 →₀ ℕ)} (hpos : ∀ l, 0 < d l 0)
    (f : WeightedFormTuple k p1p1Weights d) :
    ¬ IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k)
      (List.ofFn fun l : Fin r ↦ (f l : MvPolynomial (Fin 2 ⊕ Fin 2) k)) :=
  not_isWeaklyRegular_of_coord_pos k hr 0 hpos f

/-- **Non-CI obstruction (all right-degrees positive)**: no `r ≥ 3` bihomogeneous forms with
`d l 1 > 0` for every `l` can form a weakly regular sequence in `k[x₀, x₁, y₀, y₁]`, because
`(y₀, y₁)` has grade `2`. -/
theorem not_isWeaklyRegular_of_all_right_pos (k : Type*) [Field k] {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → (Fin 2 →₀ ℕ)} (hpos : ∀ l, 0 < d l 1)
    (f : WeightedFormTuple k p1p1Weights d) :
    ¬ IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k)
      (List.ofFn fun l : Fin r ↦ (f l : MvPolynomial (Fin 2 ⊕ Fin 2) k)) :=
  not_isWeaklyRegular_of_coord_pos k hr 1 hpos f

end CaseOneCompleteIntersections

/-! ### 2. `P^1 × P^1` Hilbert series coefficients and ray upper bounds -/

section P1P1Helpers

private theorem coeff_multiHilbertSeries_p1p1 (k : Type*) [Field k] (a b : ℕ) :
    MvPowerSeries.coeff (bideg a b)
        (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights)) =
      ((a + 1 : ℤ) * (b + 1 : ℤ)) := by
  rw [coeff_multiHilbertSeries, finrank_weightedHomogeneousSubmodule]
  let e : Fin (a + 1) × Fin (b + 1) ≃
      {x : (Fin 2 ⊕ Fin 2) →₀ ℕ // Finsupp.weight p1p1Weights x = bideg a b} :=
    { toFun := fun p ↦ ⟨p1p1Exp p.1.1 (a - p.1.1) p.2.1 (b - p.2.1), by
        rw [p1p1Exp_weight, Nat.add_sub_cancel' (Nat.le_of_lt_succ p.1.2),
          Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2.2)]⟩
      invFun := fun x ↦
        have h0 : x.1 (Sum.inl 0) + x.1 (Sum.inl 1) = a := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, p1p1Weights_def] using
            congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) x.2
        have h1 : x.1 (Sum.inr 0) + x.1 (Sum.inr 1) = b := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, p1p1Weights_def] using
            congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) x.2
        (⟨x.1 (Sum.inl 0), by omega⟩, ⟨x.1 (Sum.inr 0), by omega⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp [p1p1Exp_def]
      right_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, _, j, _, rfl⟩ := eq_p1p1Exp_of_weight hx; apply Subtype.ext
        simp only [show p1p1Exp i (a - i) j (b - j) (Sum.inl 0) = i by simp [p1p1Exp_def],
          show p1p1Exp i (a - i) j (b - j) (Sum.inr 0) = j by simp [p1p1Exp_def]] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_fin]; push_cast; rfl

private theorem coeff_mul_one_sub_monomial (Q : MvPowerSeries (Fin 2) ℤ) (d e a b : ℕ) :
    MvPowerSeries.coeff (bideg a b)
        (Q * (1 - MvPowerSeries.monomial (bideg d e) (1 : ℤ))) =
      if d ≤ a ∧ e ≤ b then
        MvPowerSeries.coeff (bideg a b) Q - MvPowerSeries.coeff (bideg (a - d) (b - e)) Q
      else MvPowerSeries.coeff (bideg a b) Q := by
  classical
  rw [mul_sub, mul_one, map_sub, mul_comm Q, MvPowerSeries.coeff_monomial_mul]
  simp only [bideg_le_iff, bideg_sub, one_mul]; split_ifs <;> ring

/-- Sharpness obstruction at `(1, 3)` for three `(1, 1)`-forms on `P^1 × P^1`: the untruncated
Fröberg product has coefficient `-1` in bidegree `(1, 3)`. -/
theorem coeff_one_three_froberg_one_one_three (k : Type*) [Field k] :
    MvPowerSeries.coeff (bideg 1 3)
      (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights) *
        (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) ^ 3) = -1 := by
  rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one, ← mul_assoc, ← mul_assoc]
  simp only [coeff_mul_one_sub_monomial, coeff_multiHilbertSeries_p1p1]; norm_num

private theorem coeff_mul_one_sub_monomial_pow_of_not_le (Q : MvPowerSeries (Fin 2) ℤ)
    {δ α : Fin 2 →₀ ℕ} (hnot : ¬ δ ≤ α) (n : ℕ) :
    MvPowerSeries.coeff α (Q * (1 - MvPowerSeries.monomial δ (1 : ℤ)) ^ n) =
      MvPowerSeries.coeff α Q := by
  induction n with | zero => simp | succ n ih =>
    have hnot' : ¬ (δ 0 ≤ α 0 ∧ δ 1 ≤ α 1) := by
      rw [← bideg_le_iff, ← eq_bideg δ, ← eq_bideg α]; exact hnot
    rw [pow_succ, ← mul_assoc]
    conv_lhs => rw [eq_bideg α, eq_bideg δ, coeff_mul_one_sub_monomial]
    simp only [hnot', ↓reduceIte, ← eq_bideg α, ← eq_bideg δ]; exact ih

private theorem coeff_bideg_right_mul_one_sub_pow (Q : MvPowerSeries (Fin 2) ℤ)
    {e : ℕ} (he : 1 ≤ e) (n a : ℕ) :
    MvPowerSeries.coeff (bideg a e)
        (Q * (1 - MvPowerSeries.monomial (bideg 1 e) (1 : ℤ)) ^ n) =
      MvPowerSeries.coeff (bideg a e) Q -
        if 1 ≤ a then (n : ℤ) * MvPowerSeries.coeff (bideg (a - 1) 0) Q else 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_sub_monomial, ih]
    if ha : 1 ≤ a then
      have h0 := coeff_mul_one_sub_monomial_pow_of_not_le Q
        (show ¬ bideg 1 e ≤ bideg (a - 1) 0 by simp [show ¬ e ≤ 0 by omega]) n
      simp only [ha, le_refl, and_self, ↓reduceIte, Nat.sub_self, h0]; push_cast; ring
    else simp [ha]

private theorem coeff_bideg_one_left_mul_one_sub_pow (Q : MvPowerSeries (Fin 2) ℤ) (e n b : ℕ) :
    MvPowerSeries.coeff (bideg 1 b)
        (Q * (1 - MvPowerSeries.monomial (bideg 1 e) (1 : ℤ)) ^ n) =
      MvPowerSeries.coeff (bideg 1 b) Q -
        if e ≤ b then (n : ℤ) * MvPowerSeries.coeff (bideg 0 (b - e)) Q else 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul_one_sub_monomial, ih]
    if hb : e ≤ b then
      have h0 := coeff_mul_one_sub_monomial_pow_of_not_le Q
        (show ¬ bideg 1 e ≤ bideg 0 (b - e) by simp) n
      simp only [le_rfl, hb, and_self, ↓reduceIte, Nat.sub_self, h0]; push_cast; ring
    else simp [hb]

private theorem coeff_mul_prod_one_sub_of_not_le (Q : MvPowerSeries (Fin 2) ℤ)
    {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) {α : Fin 2 →₀ ℕ} (hnot : ∀ l, ¬ d l ≤ α) :
    MvPowerSeries.coeff α (Q * ∏ l : Fin r, (1 - MvPowerSeries.monomial (d l) (1 : ℤ))) =
      MvPowerSeries.coeff α Q := by
  induction r with | zero => simp | succ r ih =>
    have hnot_last : ¬ (d (Fin.last r) 0 ≤ α 0 ∧ d (Fin.last r) 1 ≤ α 1) := by
      rw [← bideg_le_iff, ← eq_bideg, ← eq_bideg]; exact hnot (Fin.last r)
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    conv_lhs => rw [eq_bideg α, eq_bideg (d (Fin.last r)), coeff_mul_one_sub_monomial]
    simp only [hnot_last, ↓reduceIte, ← eq_bideg α]
    exact ih (d ∘ Fin.castSucc) (fun l ↦ hnot l.castSucc)

private theorem p1p1FrobergSeries_eq (k : Type*) [Field k] {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) :
    p1p1FrobergSeries k d = posPrefix
      (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights) *
        ∏ l : Fin r, (1 - MvPowerSeries.monomial (d l) (1 : ℤ))) :=
  frobergSeries_def k p1p1Weights d

private theorem coeff_hilbertSeries_eq_frobergSeries_of_forall_not_le
    (k : Type*) [Field k] {r : ℕ} {d : Fin r → (Fin 2 →₀ ℕ)}
    (f : WeightedFormTuple k p1p1Weights d) {α : Fin 2 →₀ ℕ} (hnot : ∀ l, ¬ d l ≤ α) :
    MvPowerSeries.coeff α (hilbertSeriesOfTuple k p1p1Weights d f) =
      MvPowerSeries.coeff α (p1p1FrobergSeries k d) := by
  rw [coeff_hilbertSeriesOfTuple_of_forall_not_le f hnot, p1p1FrobergSeries_eq]
  have hmem : α ∈ posPrefixSupport
      (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights) *
        ∏ l : Fin r, (1 - MvPowerSeries.monomial (d l) (1 : ℤ))) := by
    rw [mem_posPrefixSupport_iff]; intro β hβα
    rw [coeff_mul_prod_one_sub_of_not_le _ d (fun l hdl ↦ hnot l (hdl.trans hβα)),
      eq_bideg β, coeff_multiHilbertSeries_p1p1]; positivity
  rw [coeff_posPrefix_of_mem hmem, coeff_mul_prod_one_sub_of_not_le _ d hnot]

private theorem finrank_quotientPiece_le_of_ideal_le {ι σ k : Type*} [Field k]
    {w : σ → (ι →₀ ℕ)} {I J : Ideal (MvPolynomial σ k)} (hIJ : I ≤ J) (α : ι →₀ ℕ)
    [Module.Finite k (quotientPiece (weightedHomogeneousSubmodule k w) I α)] :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) J α) ≤
      Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) I α) := by
  let g : MvPolynomial σ k ⧸ I →ₗ[k] MvPolynomial σ k ⧸ J :=
    { toFun := Ideal.Quotient.factor hIJ, map_add' := fun x y ↦ map_add _ x y,
      map_smul' := fun c x ↦ by rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
  have hmap : (quotientPiece (weightedHomogeneousSubmodule k w) I α).map g =
      quotientPiece (weightedHomogeneousSubmodule k w) J α := by
    rw [quotientPiece_def, quotientPiece_def, ← Submodule.map_comp]; congr 1
  rw [← hmap]; exact Submodule.finrank_map_le g _

private theorem finrank_quotientPiece_eq_zero_of_mono (k : Type*) [Field k]
    {I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k)} {a₀ b₀ a b : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (h0 : Module.finrank k
      (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg a₀ b₀)) ≤ 0) :
    Module.finrank k
      (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg a b)) = 0 := by
  have _ := moduleFinite_weightedHomogeneousSubmodule_of_ne_zero (k := k)
    p1p1Weights_ne_zero (bideg a₀ b₀)
  have _ := TauCeti.GradedAlgebra.finite_quotientPiece
    (weightedHomogeneousSubmodule k p1p1Weights) I (bideg a₀ b₀)
  have hbot0 : quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg a₀ b₀) = ⊥ :=
    Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero h0)
  rw [quotientPiece_eq_bot_of_le_of_weights_single (k := k)
    p1p1Weights_single hbot0 ((bideg_le_iff a₀ b₀ a b).2 ⟨ha, hb⟩), finrank_bot]

private theorem dotSparseInt_eq (sp : List (ℕ × ℤ)) (v : List ℤ) :
    dotSparseInt sp v = sp.foldl (fun acc p ↦ acc + p.2 * v.getD p.1 0) 0 := (rfl)

private theorem checkSparseIntCert_eq (nCols : ℕ) (freeIdxs pivIdxs : List ℕ)
    (rels B : List (List (ℕ × ℤ))) (d : ℤ) :
    checkSparseIntCert nCols freeIdxs pivIdxs rels B d =
      (freeIdxs.all (· < nCols) && pivIdxs.all (· < nCols) &&
        (List.range nCols).all (fun i ↦ freeIdxs.contains i || pivIdxs.contains i) &&
        rels.all (fun row ↦ row.all fun p ↦ p.1 < nCols) && (B.length == pivIdxs.length) &&
        B.all (fun row ↦ row.all fun p ↦ p.1 < rels.length) &&
        let Mcols := pivIdxs.map fun c ↦ rels.map fun row ↦
          row.foldl (fun acc p ↦ if p.1 == c then acc + p.2 else acc) 0
        (List.range B.length).all fun i ↦ (List.range Mcols.length).all fun j ↦
          dotSparseInt (B.getD i []) (Mcols.getD j []) == (if i == j then d else 0)) := (rfl)

private theorem p1p1RelsCore_eq (a b : ℕ) (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) :
    p1p1RelsCore a b fs = fs.flatMap fun f ↦
      if f.1 ≤ a ∧ f.2.1 ≤ b then
        (List.range (a - f.1 + 1)).flatMap fun i₀ ↦ (List.range (b - f.2.1 + 1)).map fun j₀ ↦
          f.2.2.filterMap fun t ↦ if t.1.1 ≤ f.1 ∧ t.1.2 ≤ f.2.1 then
            some ((i₀ + t.1.1) * (b + 1) + (j₀ + t.1.2), t.2) else none
      else [] := (rfl)

private theorem checkSparseIntCert_of_parts {nCols : ℕ}
    {freeIdxs pivIdxs : List ℕ} {rels B : List (List (ℕ × ℤ))}
    (hfree : ∀ i ∈ freeIdxs, i < nCols) (hpiv : ∀ i ∈ pivIdxs, i < nCols)
    (hcov : ∀ i < nCols, i ∈ freeIdxs ∨ i ∈ pivIdxs)
    (hrels : ∀ row ∈ rels, ∀ p ∈ row, p.1 < nCols)
    (hlen : B.length = pivIdxs.length) (hB : ∀ row ∈ B, ∀ p ∈ row, p.1 < rels.length)
    (hmat : ∀ (i : ℕ) (hi : i < B.length) (j : ℕ) (hj : j < pivIdxs.length),
      dotSparseInt B[i] (rels.map fun row ↦
        row.foldl (fun acc p ↦ if p.1 == pivIdxs[j] then acc + p.2 else acc) 0) =
      if i = j then 1 else 0) :
    checkSparseIntCert nCols freeIdxs pivIdxs rels B 1 = true := by
  rw [checkSparseIntCert_eq]; repeat rw [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨List.all_eq_true.2 fun i hi ↦ decide_eq_true (hfree i hi),
    List.all_eq_true.2 fun i hi ↦ decide_eq_true (hpiv i hi)⟩,
    List.all_eq_true.2 fun i hi ↦ (Bool.or_eq_true _ _).mpr <| (hcov i (List.mem_range.1 hi)).elim
      (fun h ↦ Or.inl (List.contains_iff_mem.2 h)) (fun h ↦ Or.inr (List.contains_iff_mem.2 h))⟩,
    List.all_eq_true.2 fun row hr ↦ List.all_eq_true.2 fun p hp ↦
      decide_eq_true (hrels row hr p hp)⟩, beq_iff_eq.2 hlen⟩,
    List.all_eq_true.2 fun row hr ↦ List.all_eq_true.2 fun p hp ↦
      decide_eq_true (hB row hr p hp)⟩,
    List.all_eq_true.2 fun i hi ↦ List.all_eq_true.2 fun j hj ↦ ?_⟩
  have hiB : i < B.length := List.mem_range.1 hi
  have hjp : j < pivIdxs.length := by simpa using List.mem_range.1 hj
  have hBi : B.getD i [] = B[i] := by simp [List.getD_eq_getElem?_getD, hiB]
  have hcol : (pivIdxs.map fun c ↦ rels.map fun row ↦
      row.foldl (fun acc p ↦ if p.1 == c then acc + p.2 else acc) 0).getD j [] =
      rels.map fun row ↦ row.foldl (fun acc p ↦ if p.1 == pivIdxs[j] then acc + p.2 else acc) 0 :=
    by simp [List.getD_eq_getElem?_getD, hjp]
  rw [beq_iff_eq, hBi, hcol, hmat i hiB j hjp]
  by_cases hij : i = j <;> simp [hij, beq_false_of_ne]

private theorem checkSparseIntCert_of_diag {nCols : ℕ}
    {freeIdxs pivIdxs : List ℕ} {rels : List (List (ℕ × ℤ))}
    (hfree : ∀ i ∈ freeIdxs, i < nCols) (hpiv : ∀ i ∈ pivIdxs, i < nCols)
    (hcov : ∀ i < nCols, i ∈ freeIdxs ∨ i ∈ pivIdxs)
    (hrels : ∀ row ∈ rels, ∀ p ∈ row, p.1 < nCols) (hlen : pivIdxs.length = rels.length)
    (hdiag : ∀ (i : ℕ) (hi : i < rels.length) (j : ℕ) (hj : j < pivIdxs.length),
      (rels[i].foldl (fun acc p ↦ if p.1 == pivIdxs[j] then acc + p.2 else acc) 0) =
        if i = j then 1 else 0) :
    checkSparseIntCert nCols freeIdxs pivIdxs rels
      ((List.range pivIdxs.length).map fun i ↦ [(i, 1)]) 1 = true := by
  refine checkSparseIntCert_of_parts hfree hpiv hcov hrels (by simp) ?_ ?_
  · intro row hrow p hp; obtain ⟨r, hr, rfl⟩ := (by simpa using hrow)
    rw [List.mem_singleton.1 hp]; omega
  · intro i hi j hj; have hi' : i < pivIdxs.length := by simpa using hi
    rw [dotSparseInt_eq]
    simp only [List.getElem_map, List.getElem_range, List.foldl_cons, List.foldl_nil, zero_add,
      one_mul, List.getD_eq_getElem?_getD, List.getElem?_map, hlen ▸ hi',
      List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
    exact hdiag i (hlen ▸ hi') j hj

private theorem getElem_append2 {α : Type*} (l₁ l₂ : List α) {n i : ℕ}
    (h₁ : l₁.length = n) (hi : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂)[i] = if h : i < n then l₁[i]'(h₁ ▸ h)
      else l₂[i - n]'(by simp only [List.length_append] at hi; omega) := by
  split_ifs with h <;> [exact List.getElem_append_left (h₁ ▸ h);
    simp only [List.getElem_append_right (by omega : l₁.length ≤ i), h₁]]

private theorem getElem_append3 {α : Type*} (l₁ l₂ l₃ : List α) {n i : ℕ}
    (h₁ : l₁.length = n) (h₂ : l₂.length = n) (hi : i < (l₁ ++ l₂ ++ l₃).length) :
    (l₁ ++ l₂ ++ l₃)[i] = if h1 : i < n then l₁[i]'(h₁ ▸ h1)
      else if h2 : i < 2 * n then l₂[i - n]'(by omega)
      else l₃[i - 2 * n]'(by simp only [List.length_append] at hi; omega) := by
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp [h₁, h₂]; omega), List.getElem_append_left (h₁ ▸ h1)]
  · rw [List.getElem_append_left (by simp [h₁, h₂]; omega),
      List.getElem_append_right (by omega : l₁.length ≤ i)]; simp [h₁]
  · rw [List.getElem_append_right (by simp [h₁, h₂]; omega)]
    simp [h₁, h₂, show i - (n + n) = i - 2 * n by omega]

private theorem flatMap_singleton_fn {α β : Type*} (l : List α) (g : α → β) :
    l.flatMap (fun x ↦ [g x]) = l.map g := by
  induction l with | nil => rfl | cons x xs ih => simp [ih]

private theorem p1p1RelsCore_one_append (a : ℕ)
    (head tail : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (htail : ∀ f ∈ tail, 2 ≤ f.2.1) :
    p1p1RelsCore a 1 (head ++ tail) = p1p1RelsCore a 1 head := by
  have h0 : p1p1RelsCore a 1 tail = [] := by
    induction tail with | nil => rfl | cons f fs ih =>
      have hf : ¬ (f.1 ≤ a ∧ f.2.1 ≤ 1) := by have := htail f (by simp); omega
      rw [p1p1RelsCore_eq, List.flatMap_cons]; simp only [hf, ↓reduceIte, List.nil_append]
      rw [← p1p1RelsCore_eq]; exact ih (fun g hg ↦ htail g (by simp [hg]))
  rw [p1p1RelsCore_eq, List.flatMap_append, ← p1p1RelsCore_eq, ← p1p1RelsCore_eq, h0,
    List.append_nil]

private theorem p1p1RelsCore_one_singleton (a : ℕ) (ha : 1 ≤ a) (terms : List ((ℕ × ℕ) × ℤ)) :
    p1p1RelsCore a 1 [(1, 1, terms)] = (List.range a).map fun i₀ ↦ terms.filterMap fun t ↦
      if t.1.1 ≤ 1 ∧ t.1.2 ≤ 1 then some ((i₀ + t.1.1) * 2 + t.1.2, t.2) else none := by
  rw [p1p1RelsCore_eq]; simp only [ha, le_refl, and_self, ↓reduceIte, show a - 1 + 1 = a by omega,
    Nat.sub_self, zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range_one,
    List.map_cons, List.map_nil]; exact flatMap_singleton_fn _ _

private theorem finrank_ray_one_diag_range (k : Type*) [Field k] {a : ℕ}
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (freeIdxs : List ℕ) (pfn : ℕ → ℕ)
    (rfn : ℕ → List (ℕ × ℤ)) (hrels : p1p1RelsCore a 1 fs = (List.range a).map rfn)
    (hfree : ∀ i ∈ freeIdxs, i < (a + 1) * 2) (hpiv : ∀ q < a, pfn q < (a + 1) * 2)
    (hcov : ∀ c < (a + 1) * 2, c ∈ freeIdxs ∨ ∃ q < a, pfn q = c)
    (hrcol : ∀ q < a, ∀ p ∈ rfn q, p.1 < (a + 1) * 2) (hdiag : ∀ i < a, ∀ j < a,
      (rfn i).foldl (fun acc p ↦ if p.1 == pfn j then acc + p.2 else acc) 0 =
        if i = j then 1 else 0) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (p1p1TupleOfList k fs)) (bideg a 1)) ≤ freeIdxs.length := by
  let pivIdxs : List ℕ := (List.range a).map pfn
  refine finrank_p1p1_quotientPiece_le_of_sparseCert a 1 fs freeIdxs pivIdxs
    ((List.range pivIdxs.length).map fun i ↦ [(i, 1)]) (d := 1) (by norm_num) ?_
  rw [hrels]; refine checkSparseIntCert_of_diag hfree ?_ ?_ ?_ (by simp [pivIdxs]) ?_
  · intro i hi; simp only [pivIdxs, List.mem_map, List.mem_range] at hi
    obtain ⟨q, hq, rfl⟩ := hi; have := hpiv q hq; omega
  · intro c hc; rcases hcov c (by omega) with h | ⟨q, hq, rfl⟩
    exacts [Or.inl h, Or.inr (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)]
  · intro row hrow p hp; simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨q, hq, rfl⟩ := hrow; have := hrcol q hq p hp; omega
  · intro i hi j hj; simp only [pivIdxs, List.getElem_map, List.getElem_range]
    exact hdiag i (by simpa using hi) j (by simpa [pivIdxs] using hj)

private theorem finrank_ray_one_of_two_one_one (k : Type*) [Field k]
    (tail : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (htail : ∀ f ∈ tail, 2 ≤ f.2.1)
    {a : ℕ} (ha : 1 ≤ a) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (p1p1TupleOfList k
        ([(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)])] ++ tail))) (bideg a 1)) ≤ 2 := by
  let fs := [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)])] ++ tail
  let freeIdxs : List ℕ := [1, 2 * a]
  let pivIdxs : List ℕ :=
    ((List.range a).map fun i ↦ 2 * i + 3) ++ ((List.range a).map fun i ↦ 2 * i)
  refine (finrank_p1p1_quotientPiece_le_of_sparseCert a 1 fs freeIdxs pivIdxs
    ((List.range pivIdxs.length).map fun i ↦ [(i, 1)]) (d := 1) (by norm_num) ?_).trans_eq
    (by simp [freeIdxs])
  have hrels_eq : p1p1RelsCore a 1 fs = ((List.range a).map fun i₀ ↦ [(2 * i₀ + 3, 1)]) ++
      ((List.range a).map fun i₀ ↦ [(2 * i₀, 1)]) := by
    change p1p1RelsCore a 1 ([(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)])] ++ tail) = _
    rw [p1p1RelsCore_one_append a _ tail htail]
    have hcons : p1p1RelsCore a 1 [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)])] =
        p1p1RelsCore a 1 [(1, 1, [((1, 1), 1)])] ++ p1p1RelsCore a 1 [(1, 1, [((0, 0), 1)])] := by
      simp only [p1p1RelsCore_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hcons, p1p1RelsCore_one_singleton a ha, p1p1RelsCore_one_singleton a ha]
    congr 1 <;> refine List.map_congr_left fun i₀ _ ↦ by
      simp only [List.filterMap_cons, List.filterMap_nil, Nat.zero_le, Nat.le_refl, and_self,
        ↓reduceIte, show (i₀ + 1) * 2 + 1 = 2 * i₀ + 3 by omega,
        show (i₀ + 0) * 2 + 0 = 2 * i₀ by omega]
  rw [hrels_eq]; refine checkSparseIntCert_of_diag ?_ ?_ ?_ ?_ (by simp [pivIdxs]) ?_
  · intro i hi; rcases by simpa [freeIdxs] using hi with rfl | rfl <;> omega
  · intro i hi; simp only [pivIdxs, List.mem_append, List.mem_map, List.mem_range] at hi
    rcases hi with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> omega
  · intro c hc; rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod
    · if hqa : c / 2 = a then exact Or.inl (by rw [show c = 2 * a by omega]; simp [freeIdxs])
      else exact Or.inr (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨c / 2, List.mem_range.2 (by omega), by omega⟩)))
    · if hq0 : c / 2 = 0 then exact Or.inl (by rw [show c = 1 by omega]; simp [freeIdxs])
      else exact Or.inr (List.mem_append.2 (Or.inl
        (List.mem_map.2 ⟨c / 2 - 1, List.mem_range.2 (by omega), by omega⟩)))
  · intro row hrow p hp; simp only [List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> rw [List.mem_singleton.1 hp] <;> omega
  · intro i hi j hj
    have hpiv : pivIdxs[j] = if j < a then 2 * j + 3 else 2 * (j - a) := by
      dsimp only [pivIdxs]; rw [getElem_append2 _ _ (n := a) (by simp) hj]; split_ifs <;> simp
    rw [getElem_append2 _ _ (n := a) (by simp) hi, hpiv]
    split_ifs <;> simp only [List.getElem_map, List.getElem_range, List.foldl_cons,
      List.foldl_nil, zero_add, beq_iff_eq] <;> split_ifs <;> omega

private theorem finrank_ray_one_of_one_one_sum (k : Type*) [Field k]
    (tail : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (htail : ∀ f ∈ tail, 2 ≤ f.2.1)
    {a : ℕ} (ha : 1 ≤ a) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (p1p1TupleOfList k
        ([(1, 1, [((0, 0), 1), ((1, 1), 1)])] ++ tail))) (bideg a 1)) ≤ a + 2 := by
  let fs := [(1, 1, [((0, 0), 1), ((1, 1), 1)])] ++ tail
  let freeIdxs : List ℕ := [2 * a] ++ (List.range (a + 1)).map fun i ↦ 2 * i + 1
  refine (finrank_ray_one_diag_range k fs freeIdxs (fun i ↦ 2 * i)
      (fun i₀ ↦ [(2 * i₀, 1), (2 * i₀ + 3, 1)]) ?_ ?_ (fun q _ ↦ by omega) ?_ ?_ ?_).trans_eq
    (by simp [freeIdxs])
  · change p1p1RelsCore a 1 ([(1, 1, [((0, 0), 1), ((1, 1), 1)])] ++ tail) = _
    rw [p1p1RelsCore_one_append a _ tail htail, p1p1RelsCore_one_singleton a ha]
    refine List.map_congr_left fun i₀ _ ↦ by simp only [List.filterMap_cons, List.filterMap_nil,
      Nat.zero_le, Nat.le_refl, and_self, ↓reduceIte, show (i₀ + 0) * 2 + 0 = 2 * i₀ by omega,
      show (i₀ + 1) * 2 + 1 = 2 * i₀ + 3 by omega]
  · intro i hi; rcases by simpa [freeIdxs] using hi with rfl | ⟨q, _, rfl⟩ <;> omega
  · intro c hc; rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod
    · if hqa : c / 2 = a then exact Or.inl (by rw [show c = 2 * a by omega]; simp [freeIdxs])
      else exact Or.inr ⟨c / 2, by omega, by omega⟩
    · exact Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨c / 2, List.mem_range.2 (by omega), by omega⟩)))
  · intro q _ p hp; rcases by simpa using hp with rfl | rfl <;> omega
  · intro i _ j _; simp only [List.foldl_cons, List.foldl_nil, zero_add, beq_iff_eq]
    split_ifs <;> omega

private theorem finrank_ray_one_of_x0y0 (k : Type*) [Field k]
    (tail : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (htail : ∀ f ∈ tail, 2 ≤ f.2.1)
    {a : ℕ} (ha : 1 ≤ a) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (p1p1TupleOfList k ([(1, 1, [((1, 1), 1)])] ++ tail))) (bideg a 1)) ≤
      a + 2 := by
  let fs := [(1, 1, [((1, 1), 1)])] ++ tail
  let freeIdxs : List ℕ := [1] ++ (List.range (a + 1)).map fun i ↦ 2 * i
  refine (finrank_ray_one_diag_range k fs freeIdxs (fun i ↦ 2 * i + 3)
      (fun i₀ ↦ [(2 * i₀ + 3, 1)]) ?_ ?_ (fun q _ ↦ by omega) ?_ ?_ ?_).trans_eq
    (by simp [freeIdxs])
  · change p1p1RelsCore a 1 ([(1, 1, [((1, 1), 1)])] ++ tail) = _
    rw [p1p1RelsCore_one_append a _ tail htail, p1p1RelsCore_one_singleton a ha]
    refine List.map_congr_left fun i₀ _ ↦ by simp only [List.filterMap_cons, List.filterMap_nil,
      Nat.le_refl, and_self, ↓reduceIte, show (i₀ + 1) * 2 + 1 = 2 * i₀ + 3 by omega]
  · intro i hi; rcases by simpa [freeIdxs] using hi with rfl | ⟨q, _, rfl⟩ <;> omega
  · intro c hc; rcases Nat.mod_two_eq_zero_or_one c with hmod | hmod
    · exact Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨c / 2, List.mem_range.2 (by omega), by omega⟩)))
    · if hq0 : c / 2 = 0 then exact Or.inl (by rw [show c = 1 by omega]; simp [freeIdxs])
      else exact Or.inr ⟨c / 2 - 1, by omega, by omega⟩
  · intro q _ p hp; rw [List.mem_singleton.1 hp]; omega
  · intro i _ j _; simp only [List.foldl_cons, List.foldl_nil, zero_add, beq_iff_eq]
    split_ifs <;> omega

private theorem dotSparseInt_foldl_eq (sp : List (ℕ × ℤ)) (v : List ℤ) :
    dotSparseInt sp v = (sp.map fun p ↦ p.2 * v.getD p.1 0).sum := by
  have hgen : ∀ acc : ℤ, sp.foldl (fun s p ↦ s + p.2 * v.getD p.1 0) acc =
      acc + (sp.map fun p ↦ p.2 * v.getD p.1 0).sum := fun acc ↦ by
    induction sp generalizing acc with | nil => simp | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [dotSparseInt_eq]; simpa using hgen 0

end P1P1Helpers

/-! ### 3. Embedded sparse certificates for Cases 2, 3, and 4 -/

section SparseCerts

private noncomputable abbrev p1p1Dim (k : Type*) [Field k]
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (a b : ℕ) : ℕ :=
  Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
    (idealOfTuple (p1p1TupleOfList k fs)) (bideg a b))

private theorem p1p1Cert {k : Type*} [Field k] (a b : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (free piv : List ℕ) (B : List (List (ℕ × ℤ)))
    (hcert : checkSparseIntCert ((a + 1) * (b + 1)) free piv
      (p1p1RelsCore a b fs) B 1 = true) :
    p1p1Dim k fs a b ≤ free.length :=
  finrank_p1p1_quotientPiece_le_of_sparseCert a b fs free piv B (d := 1) (by norm_num) hcert

private def c11_r3Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)]), (1, 1, [((0, 1), 1), ((1, 0), 1)])]

private theorem c11_r3_dim_1_1 {k : Type*} [Field k] : p1p1Dim k c11_r3Forms 1 1 ≤ 1 :=
  p1p1Cert 1 1 c11_r3Forms [2] [0, 1, 3] [[(1, 1)], [(2, 1)], [(0, 1)]] (by decide)
private theorem c11_r3_dim_1_2 {k : Type*} [Field k] : p1p1Dim k c11_r3Forms 1 2 ≤ 0 :=
  p1p1Cert 1 2 c11_r3Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(3, 1)], [(0, -1), (5, 1)], [(3, -1), (4, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem c11_r3_dim_2_1 {k : Type*} [Field k] : p1p1Dim k c11_r3Forms 2 1 ≤ 0 :=
  p1p1Cert 2 1 c11_r3Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(3, -1), (4, 1)], [(3, 1)], [(0, 1)], [(0, -1), (5, 1)], [(1, 1)]] (by decide)

private def p3_q1Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)]), (1, 1, [((0, 1), 1), ((1, 0), 1)]),
    (1, 2, [((0, 2), 1), ((1, 0), 1)])]

private theorem p3_q1_dim_1_1 {k : Type*} [Field k] : p1p1Dim k p3_q1Forms 1 1 ≤ 1 :=
  p1p1Cert 1 1 p3_q1Forms [2] [0, 1, 3] [[(1, 1)], [(2, 1)], [(0, 1)]] (by decide)
private theorem p3_q1_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p3_q1Forms 1 2 ≤ 0 :=
  p1p1Cert 1 2 p3_q1Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(3, 1)], [(0, -1), (5, 1)], [(3, -1), (4, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p3_q1_dim_2_1 {k : Type*} [Field k] : p1p1Dim k p3_q1Forms 2 1 ≤ 0 :=
  p1p1Cert 2 1 p3_q1Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(3, -1), (4, 1)], [(3, 1)], [(0, 1)], [(0, -1), (5, 1)], [(1, 1)]] (by decide)

private def p2_q1Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)]),
    (1, 2, [((0, 2), 1), ((1, 0), 1), ((1, 1), 1)])]

private theorem p2_q1_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p2_q1Forms 1 2 ≤ 1 :=
  p1p1Cert 1 2 p2_q1Forms [3] [0, 1, 2, 4, 5]
    [[(2, 1)], [(3, 1)], [(0, -1), (4, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p2_q1_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p2_q1Forms 1 3 ≤ 0 :=
  p1p1Cert 1 3 p2_q1Forms [] [0, 1, 2, 3, 4, 5, 6, 7]
    [[(3, 1)], [(4, 1)], [(5, 1)], [(0, -1), (1, -1), (7, 1)], [(0, -1), (5, -1), (6, 1)],
      [(0, 1)], [(1, 1)], [(2, 1)]] (by decide)
private theorem p2_q1_dim_2_2 {k : Type*} [Field k] : p1p1Dim k p2_q1Forms 2 2 ≤ 0 :=
  p1p1Cert 2 2 p2_q1Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [[(4, 1)], [(5, 1)], [(0, -1), (6, -1), (8, 1)], [(6, 1)], [(0, 1)], [(1, 1)],
      [(1, -1), (2, -1), (9, 1)], [(2, 1)], [(3, 1)]] (by decide)

private def p2_q2Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 1, [((0, 0), 1)]), (1, 2, [((0, 2), 1), ((1, 1), 1)]),
    (1, 2, [((0, 1), 1), ((1, 0), 1)])]

private theorem p2_q2_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p2_q2Forms 1 2 ≤ 0 :=
  p1p1Cert 1 2 p2_q2Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(3, 1)], [(0, -1), (4, 1)], [(3, -1), (5, 1)], [(0, 1)], [(1, 1)]] (by decide)

private def p1_q2Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((0, 0), 1), ((1, 1), 1)]),
    (1, 2, [((0, 0), 1), ((0, 1), -1), ((0, 2), 1), ((1, 1), -1), ((1, 2), -1)]),
    (1, 2, [((0, 0), -1), ((0, 1), -1), ((0, 2), -1), ((1, 0), 1), ((1, 1), 1), ((1, 2), -1)])]

private theorem p1_q2_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 1 2 ≤ 2 :=
  p1p1Cert 1 2 p1_q2Forms [4, 5] [0, 1, 2, 3]
    [[(0, 1)], [(1, 1)], [(0, -1), (1, 1), (2, 1)], [(1, 2), (2, 1), (3, 1)]] (by decide)
private theorem p1_q2_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 1 3 ≤ 1 :=
  p1p1Cert 1 3 p1_q2Forms [6] [0, 1, 2, 3, 4, 5, 7]
    [[(0, 1), (2, -2), (4, -1), (6, -1)], [(1, 1)],
      [(0, -1), (1, 1), (2, 4), (3, 1), (4, 2), (6, 2)], [(1, -1), (2, 1), (4, 1)],
      [(1, 2), (3, 1), (5, 1)], [(2, 2), (4, 1), (6, 1)],
      [(0, 1), (1, -1), (2, -3), (3, -1), (4, -2), (6, -2)]] (by decide)
private theorem p1_q2_dim_1_4 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 1 4 ≤ 0 :=
  p1p1Cert 1 4 p1_q2Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    [[(0, 1), (2, -2), (5, -1), (8, -1)], [(1, 1), (3, -2), (6, -1), (9, -1)],
      [(0, -1), (1, 1), (2, 4), (4, 1), (5, 2), (8, 2)],
      [(1, -1), (2, 1), (3, 4), (5, 1), (6, 2), (9, 2)],
      [(0, 2), (1, -2), (2, -7), (3, 1), (4, -2), (5, -4), (6, 1), (8, -4)],
      [(1, 2), (4, 1), (7, 1)], [(2, 2), (5, 1), (8, 1)], [(3, 2), (6, 1), (9, 1)],
      [(0, 1), (1, -1), (2, -3), (4, -1), (5, -2), (8, -2)],
      [(1, 1), (2, -1), (3, -3), (5, -1), (6, -2), (9, -2)]] (by decide)
private theorem p1_q2_dim_2_2 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 2 2 ≤ 1 :=
  p1p1Cert 2 2 p1_q2Forms [8] [0, 1, 2, 3, 4, 5, 6, 7]
    [[(0, 1), (3, -1)], [(1, 5), (2, -1), (3, -1), (4, 2), (5, -1), (6, 2)],
      [(0, -1), (1, 1), (3, 2), (4, 1)], [(1, 2), (4, 1), (6, 1)], [(3, 1)],
      [(1, -4), (2, 1), (3, 1), (4, -2), (5, 1), (6, -2)], [(3, 2), (5, 1), (7, 1)],
      [(1, -2), (2, 1), (4, -1), (6, -1)]] (by decide)
private theorem p1_q2_dim_2_3 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 2 3 ≤ 0 :=
  p1p1Cert 2 3 p1_q2Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [[(0, 1), (2, -2), (7, -1), (11, -1)], [(1, 5), (3, -1), (4, -1), (6, 2), (8, -1), (10, 2)],
      [(0, -1), (1, 1), (2, 4), (6, 1), (7, 2), (11, 2)],
      [(1, -9), (2, 1), (3, 2), (4, 2), (6, -4), (7, 1), (8, 2), (10, -4)],
      [(1, 2), (6, 1), (10, 1)], [(2, 2), (7, 1), (11, 1)],
      [(1, -4), (3, 1), (4, 1), (6, -2), (8, 1), (10, -2)],
      [(0, 1), (1, -1), (2, -3), (6, -1), (7, -2), (11, -2)], [(4, 2), (8, 1), (12, 1)],
      [(1, -2), (3, 1), (6, -1), (10, -1)], [(2, -2), (4, 1), (7, -1), (11, -1)],
      [(1, 4), (3, -1), (4, -1), (5, 1), (6, 2), (8, -1), (10, 2)]] (by decide)
private theorem p1_q2_dim_3_2 {k : Type*} [Field k] : p1p1Dim k p1_q2Forms 3 2 ≤ 0 :=
  p1p1Cert 3 2 p1_q2Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [[(0, 1), (3, -5), (4, 1), (5, 1), (7, -2), (8, 1), (10, -2)],
      [(1, 5), (2, -1), (3, -1), (6, 2), (7, -1), (9, 2)],
      [(0, -1), (1, 1), (3, 10), (4, -2), (5, -2), (6, 1), (7, 4), (8, -2), (10, 4)],
      [(1, 2), (6, 1), (9, 1)], [(3, 5), (4, -1), (5, -1), (7, 2), (8, -1), (10, 2)],
      [(1, -4), (2, 1), (3, 1), (6, -2), (7, 1), (9, -2)], [(3, 2), (7, 1), (10, 1)],
      [(1, -2), (2, 1), (6, -1), (9, -1)],
      [(3, -4), (4, 1), (5, 1), (7, -2), (8, 1), (10, -2)], [(5, 2), (8, 1), (11, 1)],
      [(3, -2), (4, 1), (7, -1), (10, -1)], [(1, 2), (2, -1), (5, 1), (6, 1), (9, 1)]] (by decide)

private def p1_q3Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 2, [((0, 0), 1)]), (1, 2, [((0, 2), 1), ((1, 0), 1)]),
    (1, 2, [((0, 1), 1), ((1, 2), 1)])]

private theorem p1_q3_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p1_q3Forms 1 2 ≤ 1 :=
  p1p1Cert 1 2 p1_q3Forms [3] [0, 1, 2, 4, 5]
    [[(2, 1)], [(1, -1), (4, 1)], [(3, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p1_q3_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p1_q3Forms 1 3 ≤ 0 :=
  p1p1Cert 1 3 p1_q3Forms [] [0, 1, 2, 3, 4, 5, 6, 7]
    [[(3, 1)], [(4, 1)], [(2, -1), (8, 1)], [(0, -1), (6, 1)],
      [(2, 1), (5, 1), (8, -1)], [(0, 1)], [(1, 1)], [(2, 1)]] (by decide)
private theorem p1_q3_dim_2_2 {k : Type*} [Field k] : p1p1Dim k p1_q3Forms 2 2 ≤ 0 :=
  p1p1Cert 2 2 p1_q3Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [[(4, 1)], [(1, -1), (8, 1)], [(5, -1), (6, 1)], [(5, 1)], [(0, 1)], [(1, 1)],
      [(1, -1), (7, 1)], [(2, 1)], [(3, 1)]] (by decide)

private def p1_q4Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 1, [((1, 1), 1)]), (1, 2, [((0, 0), 1)]), (1, 2, [((1, 0), 1)]),
    (1, 2, [((0, 2), 1)]), (1, 2, [((0, 1), 1)])]

private theorem p1_q4_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p1_q4Forms 1 2 ≤ 0 :=
  p1p1Cert 1 2 p1_q4Forms [] [0, 1, 2, 3, 4, 5]
    [[(2, 1)], [(5, 1)], [(4, 1)], [(3, 1)], [(0, 1)], [(1, 1)]] (by decide)

private def p0_q3Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 2, [((1, 2), 1)]), (1, 2, [((0, 0), 1)]),
    (1, 2, [((0, 2), 1), ((1, 0), 1), ((1, 1), 1)])]

private theorem p0_q3_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p0_q3Forms 1 3 ≤ 2 :=
  p1p1Cert 1 3 p0_q3Forms [4, 5] [0, 1, 2, 3, 6, 7]
    [[(2, 1)], [(3, 1)], [(4, 1)], [(0, -1), (5, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p0_q3_dim_1_4 {k : Type*} [Field k] : p1p1Dim k p0_q3Forms 1 4 ≤ 1 :=
  p1p1Cert 1 4 p0_q3Forms [6] [0, 1, 2, 3, 4, 5, 7, 8, 9]
    [[(3, 1)], [(4, 1)], [(5, 1)], [(0, -1), (7, 1)], [(0, -1), (1, -1), (8, 1)],
      [(5, -1), (6, 1)], [(0, 1)], [(1, 1)], [(2, 1)]] (by decide)
private theorem p0_q3_dim_1_5 {k : Type*} [Field k] : p1p1Dim k p0_q3Forms 1 5 ≤ 0 :=
  p1p1Cert 1 5 p0_q3Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [[(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(0, -1), (1, -1), (10, 1)],
      [(1, -1), (2, -1), (11, 1)], [(0, 1), (6, -1), (7, 1), (8, 1), (9, -1)],
      [(0, -1), (7, -1), (9, 1)], [(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]] (by decide)
private theorem p0_q3_dim_2_3 {k : Type*} [Field k] : p1p1Dim k p0_q3Forms 2 3 ≤ 0 :=
  p1p1Cert 2 3 p0_q3Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [[(4, 1)], [(5, 1)], [(6, -1), (7, -1), (8, 1)], [(0, -1), (7, -1), (9, 1)], [(6, 1)],
      [(7, 1)], [(0, 1)], [(1, 1)], [(0, -1), (1, 1), (2, 1), (10, 1), (11, -1)],
      [(1, -1), (2, -1), (11, 1)], [(2, 1)], [(3, 1)]] (by decide)

private def p0_q4Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 2, [((1, 2), 1)]), (1, 2, [((0, 0), 1)]),
    (1, 2, [((0, 2), 1), ((1, 0), 1), ((1, 1), 1), ((1, 2), 1)]),
    (1, 2, [((0, 0), 1), ((0, 1), 1), ((1, 1), 1), ((1, 2), 1)])]

private theorem p0_q4_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p0_q4Forms 1 2 ≤ 2 :=
  p1p1Cert 1 2 p0_q4Forms [3, 4] [0, 1, 2, 5]
    [[(1, 1)], [(0, -1), (1, -1), (3, 1)], [(0, -1), (2, 1)], [(0, 1)]] (by decide)
private theorem p0_q4_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p0_q4Forms 1 3 ≤ 0 :=
  p1p1Cert 1 3 p0_q4Forms [] [0, 1, 2, 3, 4, 5, 6, 7]
    [[(2, 1)], [(3, 1)], [(0, -1), (1, -1), (3, -1), (7, 1)],
      [(1, -1), (2, 1), (3, 1), (5, 1), (6, -1)],
      [(0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (6, -1), (7, -1)],
      [(0, -1), (2, -1), (3, -1), (6, 1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p0_q4_dim_2_2 {k : Type*} [Field k] : p1p1Dim k p0_q4Forms 2 2 ≤ 1 :=
  p1p1Cert 2 2 p0_q4Forms [7] [0, 1, 2, 3, 4, 5, 6, 8]
    [[(2, 1)], [(0, -1), (1, 1), (2, -1), (3, 1), (6, 1), (7, -1)],
      [(0, -1), (1, 1), (4, 1), (7, -1)], [(3, 1)], [(1, -1), (3, -1), (7, 1)], [(0, 1)],
      [(0, -1), (1, -1), (5, 1)], [(1, 1)]] (by decide)
private theorem p0_q4_dim_3_2 {k : Type*} [Field k] : p1p1Dim k p0_q4Forms 3 2 ≤ 0 :=
  p1p1Cert 3 2 p0_q4Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    [[(3, 1)], [(0, -2), (3, -1), (4, 1), (5, -1), (7, 1), (9, 1), (10, -1)],
      [(0, -2), (5, -1), (6, 1), (7, 1), (10, -1)], [(4, 1)],
      [(0, 1), (4, -1), (5, 1), (7, -1), (10, 1)], [(0, 1)], [(5, 1)],
      [(0, -1), (1, -1), (5, -1), (7, 1)], [(1, 1)],
      [(0, -1), (1, -2), (7, 1), (8, 1), (11, -1)], [(0, 1), (1, 1), (2, -1), (7, -1), (11, 1)],
      [(2, 1)]] (by decide)

private def p0_q5Forms : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)) :=
  [(1, 2, [((1, 2), 1)]), (1, 2, [((0, 0), 1)]), (1, 2, [((0, 1), 1), ((1, 0), 1)]),
    (1, 2, [((0, 2), 1), ((1, 1), 1)]), (1, 2, [((0, 2), 1), ((1, 0), 1)])]

private theorem p0_q5_dim_1_2 {k : Type*} [Field k] : p1p1Dim k p0_q5Forms 1 2 ≤ 1 :=
  p1p1Cert 1 2 p0_q5Forms [4] [0, 1, 2, 3, 5]
    [[(1, 1)], [(2, 1), (3, 1), (4, -1)], [(3, 1)], [(3, -1), (4, 1)], [(0, 1)]] (by decide)
private theorem p0_q5_dim_1_3 {k : Type*} [Field k] : p1p1Dim k p0_q5Forms 1 3 ≤ 0 :=
  p1p1Cert 1 3 p0_q5Forms [] [0, 1, 2, 3, 4, 5, 6, 7]
    [[(2, 1)], [(3, 1)], [(3, 1), (4, -1), (8, 1)], [(0, -1), (7, 1)],
      [(3, -1), (4, 1)], [(3, -1), (4, 1), (5, 1), (8, -1)], [(0, 1)], [(1, 1)]] (by decide)
private theorem p0_q5_dim_2_2 {k : Type*} [Field k] : p1p1Dim k p0_q5Forms 2 2 ≤ 0 :=
  p1p1Cert 2 2 p0_q5Forms [] [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [[(2, 1)], [(3, -1), (4, 1)], [(3, -1), (8, 1)], [(3, 1)],
      [(3, 1), (6, 1), (8, -1)], [(0, 1)], [(3, -1), (5, 1), (6, -1), (8, 1)],
      [(0, -1), (7, 1)], [(1, 1)]] (by decide)

private theorem finrank_ray_two_of_p0_q3 (k : Type*) [Field k] {a : ℕ} (ha : 1 ≤ a) :
    p1p1Dim k p0_q3Forms a 2 ≤ 3 := by
  let freeIdxs : List ℕ := [1, 2, 3 * a]
  let pivIdxs : List ℕ := ((List.range a).map fun i ↦ 3 * i + 5) ++
    ((List.range a).map fun i ↦ 3 * i) ++ ((List.range a).map fun i ↦ 3 * i + 4)
  let B : List (List (ℕ × ℤ)) := ((List.range a).map fun i ↦ [(i, 1)]) ++
    ((List.range a).map fun i ↦ [(a + i, 1)]) ++ ((List.range a).map fun i ↦ [(2 * a + i, 1)] ++
      (if 0 < i then [(i - 1, -1)] else []) ++ (if i + 1 < a then [(a + i + 1, -1)] else []))
  refine (finrank_p1p1_quotientPiece_le_of_sparseCert a 2 p0_q3Forms freeIdxs pivIdxs B
    (d := 1) (by norm_num) ?_).trans_eq rfl
  let rels : List (List (ℕ × ℤ)) := ((List.range a).map fun i₀ ↦ [(3 * i₀ + 5, 1)]) ++
    ((List.range a).map fun i₀ ↦ [(3 * i₀, 1)]) ++
    ((List.range a).map fun i₀ ↦ [(3 * i₀ + 2, 1), (3 * i₀ + 3, 1), (3 * i₀ + 4, 1)])
  have hrels_eq : p1p1RelsCore a 2 p0_q3Forms = rels := by
    rw [p1p1RelsCore_eq]; simp only [p0_q3Forms, rels, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ha, le_refl, and_self, ↓reduceIte, show a - 1 + 1 = a by omega,
      Nat.sub_self, zero_add, List.range_one, List.map_cons, List.map_nil, List.filterMap_cons,
      List.filterMap_nil, Nat.zero_le, show (1 : ℕ) ≤ 2 by decide, add_zero, flatMap_singleton_fn,
      List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;>
      (refine List.map_congr_left fun i₀ _ ↦ ?_
       simp only [List.cons.injEq, Prod.mk.injEq, and_true]; omega)
  rw [hrels_eq]
  refine checkSparseIntCert_of_parts ?_ ?_ ?_ ?_ (by simp [B, pivIdxs]) ?_ ?_
  · intro i hi; rcases by simpa [freeIdxs] using hi with rfl | rfl | rfl <;> omega
  · intro i hi; simp only [pivIdxs, List.mem_append, List.mem_map, List.mem_range] at hi
    rcases hi with (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩ <;> omega
  · intro c hc; rcases (by omega : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2) with h0 | h1 | h2
    · if hqa : c / 3 = a then exact Or.inl (by rw [show c = 3 * a by omega]; simp [freeIdxs])
      else exact Or.inr (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨c / 3, List.mem_range.2 (by omega), by omega⟩)))))
    · if hq0 : c / 3 = 0 then exact Or.inl (by rw [show c = 1 by omega]; simp [freeIdxs])
      else exact Or.inr (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨c / 3 - 1, List.mem_range.2 (by omega), by omega⟩)))
    · if hq0 : c / 3 = 0 then exact Or.inl (by rw [show c = 2 by omega]; simp [freeIdxs])
      else exact Or.inr (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
        (List.mem_map.2 ⟨c / 3 - 1, List.mem_range.2 (by omega), by omega⟩)))))
  · intro row hrow p hp; simp only [rels, List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩ <;>
      [rw [List.mem_singleton.1 hp]; rw [List.mem_singleton.1 hp];
       rcases by simpa using hp with rfl | rfl | rfl] <;> omega
  · intro row hrow p hp; have hlen : rels.length = 3 * a := by simp [rels]; omega
    rw [hlen]; simp only [B, List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with (⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨q, _, rfl⟩ <;>
      [rw [List.mem_singleton.1 hp]; rw [List.mem_singleton.1 hp];
       (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
         List.mem_ite_nil_right] at hp; rcases hp with (rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩)] <;> omega
  · intro i hi j hj; rw [dotSparseInt_foldl_eq]
    have hlen_rels : rels.length = 3 * a := by simp [rels]; omega
    have hi3 : i < 3 * a := by
      simp only [B, List.length_append, List.length_map, List.length_range] at hi; omega
    have hj3 : j < 3 * a := by
      simp only [pivIdxs, List.length_append, List.length_map, List.length_range] at hj; omega
    let col : List ℤ := rels.map fun row ↦
      row.foldl (fun acc p ↦ if p.1 == pivIdxs[j] then acc + p.2 else acc) 0
    change (B[i].map fun p ↦ p.2 * col.getD p.1 0).sum = if i = j then 1 else 0
    have hpiv : pivIdxs[j] =
        if j < a then 3 * j + 5 else if j < 2 * a then 3 * (j - a) else 3 * (j - 2 * a) + 4 := by
      dsimp only [pivIdxs]; rw [getElem_append3 _ _ _ (n := a) (by simp) (by simp) hj]
      split_ifs <;> simp
    have hrels_at : ∀ r (hr : r < 3 * a), rels[r]'(hlen_rels ▸ hr) =
        if r < a then [(3 * r + 5, 1)] else if r < 2 * a then [(3 * (r - a), 1)]
        else [(3 * (r - 2 * a) + 2, 1), (3 * (r - 2 * a) + 3, 1), (3 * (r - 2 * a) + 4, 1)] :=
      fun r hr ↦ by
        dsimp only [rels]; rw [getElem_append3 _ _ _ (n := a) (by simp) (by simp)
          (by rw [hlen_rels]; omega)]
        split_ifs <;> simp
    have hcol_at : ∀ r (hr : r < 3 * a), col.getD r 0 = (rels[r]'(hlen_rels ▸ hr)).foldl
        (fun acc p ↦ if p.1 == pivIdxs[j] then acc + p.2 else acc) 0 := fun r hr ↦ by
      simp [col, List.getD_eq_getElem?_getD, hlen_rels ▸ hr]
    have hcol_b0 : ∀ r < a, col.getD r 0 = if 3 * r + 5 = pivIdxs[j] then 1 else 0 :=
      fun r hr ↦ by rw [hcol_at r (by omega), hrels_at r (by omega)]; simp [hr]
    have hcol_b1 : ∀ r < a, col.getD (a + r) 0 = if 3 * r = pivIdxs[j] then 1 else 0 :=
      fun r hr ↦ by
        rw [hcol_at (a + r) (by omega), hrels_at (a + r) (by omega)]
        simp [show ¬ a + r < a by omega, show a + r < 2 * a by omega, show a + r - a = r by omega]
    have hcol_b2 : ∀ r < a, col.getD (2 * a + r) 0 = (if 3 * r + 2 = pivIdxs[j] then 1 else 0) +
        (if 3 * r + 3 = pivIdxs[j] then 1 else 0) + (if 3 * r + 4 = pivIdxs[j] then 1 else 0) :=
      fun r hr ↦ by
        rw [hcol_at (2 * a + r) (by omega), hrels_at (2 * a + r) (by omega)]
        simp only [show ¬ 2 * a + r < a by omega, show ¬ 2 * a + r < 2 * a by omega, ↓reduceIte,
          show 2 * a + r - 2 * a = r by omega, List.foldl_cons, List.foldl_nil, zero_add,
          beq_iff_eq]; split_ifs <;> omega
    if hi1 : i < a then
      rw [show B[i] = [(i, 1)] by
        dsimp only [B]; rw [getElem_append3 _ _ _ (n := a) (by simp) (by simp) hi]; simp [hi1]]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      rw [hcol_b0 i hi1, hpiv]; split_ifs <;> omega
    else if hi2 : i < 2 * a then
      rw [show B[i] = [(i, 1)] by
        dsimp only [B]; rw [getElem_append3 _ _ _ (n := a) (by simp) (by simp) hi]
        simp only [hi1, hi2, ↓reduceDIte, List.getElem_map, List.getElem_range]
        congr 1; exact Prod.ext (by omega) rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      rw [show i = a + (i - a) by omega, hcol_b1 (i - a) (by omega), hpiv]; split_ifs <;> omega
    else
      let k₀ := i - 2 * a; have hk₀ : k₀ < a := by omega
      have hBi : B[i] = [(2 * a + k₀, 1)] ++ (if 0 < k₀ then [(k₀ - 1, -1)] else []) ++
          (if k₀ + 1 < a then [(a + k₀ + 1, -1)] else []) := by
        dsimp only [B, k₀]; rw [getElem_append3 _ _ _ (n := a) (by simp) (by simp) hi]
        simp only [hi1, hi2, ↓reduceDIte, List.getElem_map, List.getElem_range]
      have hite : ∀ (P : Prop) [Decidable P] (idx : ℕ),
          ((if P then [(idx, (-1 : ℤ))] else []).map fun p ↦ p.2 * col.getD p.1 0).sum =
          if P then -(col.getD idx 0) else 0 := fun P _ idx ↦ by split_ifs <;> simp
      rw [hBi]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, one_mul, hite, hcol_b2 k₀ hk₀]
      by_cases hk1 : 0 < k₀ <;> by_cases hk2 : k₀ + 1 < a <;> simp only [hk1, hk2, ↓reduceIte]
      · rw [hcol_b0 (k₀ - 1) (by omega), show a + k₀ + 1 = a + (k₀ + 1) by omega,
          hcol_b1 (k₀ + 1) hk2, hpiv]; split_ifs <;> omega
      · rw [hcol_b0 (k₀ - 1) (by omega), hpiv]; split_ifs <;> omega
      · rw [show a + k₀ + 1 = a + (k₀ + 1) by omega, hcol_b1 (k₀ + 1) hk2, hpiv]
        split_ifs <;> omega
      · rw [hpiv]; split_ifs <;> omega

end SparseCerts

/-! ### 4. Cases 2, 3, and 4: `(1, 1)` and `(1, 2)` families -/

section CasesTwoThreeFour

private noncomputable def p1p1MixRaw (k : Type*) [Field k] (p q : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights) *
    (1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) ^ p *
    (1 - MvPowerSeries.monomial (bideg 1 2) (1 : ℤ)) ^ q

private theorem p1p1FrobergSeries_append (k : Type*) [Field k] (p q : ℕ) :
    p1p1FrobergSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)) =
      posPrefix (p1p1MixRaw k p q) := by
  dsimp only [p1p1MixRaw]; rw [p1p1FrobergSeries_eq, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_assoc]

private theorem coeff_p1p1MixRaw_bideg_right_one (k : Type*) [Field k] (p q : ℕ)
    {a : ℕ} (ha : 1 ≤ a) :
    MvPowerSeries.coeff (bideg a 1) (p1p1MixRaw k p q) = ((a : ℤ) + 1) * 2 - (p : ℤ) * a := by
  dsimp only [p1p1MixRaw]
  rw [coeff_mul_one_sub_monomial_pow_of_not_le _ (by simp : ¬ bideg 1 2 ≤ bideg a 1),
    coeff_bideg_right_mul_one_sub_pow _ le_rfl p a]
  simp only [ha, ↓reduceIte, coeff_multiHilbertSeries_p1p1, Nat.cast_sub ha, Nat.cast_one]; ring

private theorem coeff_p1p1MixRaw_one_left (k : Type*) [Field k] (p q : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    MvPowerSeries.coeff (bideg 1 b) (p1p1MixRaw k p q) =
      2 * ((b : ℤ) + 1) - (p : ℤ) * b - (q : ℤ) * (b - 1) := by
  dsimp only [p1p1MixRaw]
  rw [coeff_bideg_one_left_mul_one_sub_pow _ 2 q b,
    coeff_mul_one_sub_monomial_pow_of_not_le _ (by simp : ¬ bideg 1 1 ≤ bideg 0 (b - 2)),
    coeff_bideg_one_left_mul_one_sub_pow _ 1 p b]
  have hb1 : 1 ≤ b := by omega
  simp only [hb, hb1, ↓reduceIte, coeff_multiHilbertSeries_p1p1,
    Nat.cast_sub hb, Nat.cast_sub hb1, Nat.cast_one, Nat.cast_ofNat]; ring

private theorem coeff_p1p1MixRaw_zero_right_two (k : Type*) [Field k] (q : ℕ)
    {a : ℕ} (ha : 1 ≤ a) :
    MvPowerSeries.coeff (bideg a 2) (p1p1MixRaw k 0 q) = ((a : ℤ) + 1) * 3 - (q : ℤ) * a := by
  dsimp only [p1p1MixRaw]
  rw [pow_zero, mul_one, coeff_bideg_right_mul_one_sub_pow _ (by omega) q a]
  simp only [ha, ↓reduceIte, coeff_multiHilbertSeries_p1p1, Nat.cast_sub ha, Nat.cast_one]; ring

private theorem coeff_p1p1MixRaw_zero_left_or_right (k : Type*) [Field k] (p q a b : ℕ)
    (h0 : a = 0 ∨ b = 0) :
    0 < MvPowerSeries.coeff (bideg a b) (p1p1MixRaw k p q) := by
  have hnot1 : ¬ bideg 1 1 ≤ bideg a b := by rcases h0 with rfl | rfl <;> simp
  have hnot2 : ¬ bideg 1 2 ≤ bideg a b := by rcases h0 with rfl | rfl <;> simp
  dsimp only [p1p1MixRaw]; rw [coeff_mul_one_sub_monomial_pow_of_not_le _ hnot2,
    coeff_mul_one_sub_monomial_pow_of_not_le _ hnot1, coeff_multiHilbertSeries_p1p1]; positivity

private theorem coeff_posPrefix_p1p1MixRaw_of_pos (k : Type*) [Field k] {p q a b : ℕ}
    (hpos : ∀ a' b', 1 ≤ a' → 1 ≤ b' → a' ≤ a → b' ≤ b →
      0 < MvPowerSeries.coeff (bideg a' b') (p1p1MixRaw k p q)) :
    MvPowerSeries.coeff (bideg a b) (posPrefix (p1p1MixRaw k p q)) =
      MvPowerSeries.coeff (bideg a b) (p1p1MixRaw k p q) := by
  refine coeff_posPrefix_of_mem ((mem_posPrefixSupport_iff _ _).2 fun β hβ ↦ ?_)
  rw [eq_bideg β] at hβ ⊢; obtain ⟨ha, hb⟩ := (bideg_le_iff _ _ _ _).1 hβ
  by_cases h0 : β 0 = 0 ∨ β 1 = 0
  · exact coeff_p1p1MixRaw_zero_left_or_right k p q _ _ h0
  · push Not at h0; exact hpos _ _ (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2) ha hb

private theorem coeff_posPrefix_bideg_one (k : Type*) [Field k] {p q a : ℕ}
    (hp : p ≤ 2) (ha : 1 ≤ a) :
    MvPowerSeries.coeff (bideg a 1) (posPrefix (p1p1MixRaw k p q)) =
      ((a : ℤ) + 1) * 2 - (p : ℤ) * a := by
  rw [← coeff_p1p1MixRaw_bideg_right_one k p q ha]
  refine coeff_posPrefix_p1p1MixRaw_of_pos k fun a' b' ha' hb' _ hb1 ↦ ?_
  rw [show b' = 1 by omega, coeff_p1p1MixRaw_bideg_right_one k p q ha']; nlinarith

private theorem lp1 {k : Type*} [Field k] {p q b n : ℕ}
    {fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))} (hc : p ≤ 3 ∧ 2 ≤ b ∧ 2 * p + q < 6 ∧ 0 < n)
    (hn : (n : ℤ) = 2 * ((b : ℤ) + 1) - (p : ℤ) * b - (q : ℤ) * (b - 1))
    (hdim : p1p1Dim k fs 1 b ≤ n) :
    (p1p1Dim k fs 1 b : ℤ) ≤
      MvPowerSeries.coeff (bideg 1 b) (posPrefix (p1p1MixRaw k p q)) ∨
    p1p1Dim k fs 1 b = 0 := by
  obtain ⟨hp, hb, h2, hn0⟩ := hc
  have hcf : MvPowerSeries.coeff (bideg 1 b) (posPrefix (p1p1MixRaw k p q)) =
      2 * ((b : ℤ) + 1) - (p : ℤ) * b - (q : ℤ) * (b - 1) := by
    rw [← coeff_p1p1MixRaw_one_left k p q hb]
    refine coeff_posPrefix_p1p1MixRaw_of_pos k fun a' b' ha' hb' _ hb_le ↦ ?_
    rw [show a' = 1 by omega]; by_cases hb1 : b' = 1
    · subst hb1; rw [coeff_p1p1MixRaw_bideg_right_one k p q le_rfl]; omega
    · rw [coeff_p1p1MixRaw_one_left k p q (by omega)]
      if h2' : b' = 2 then subst h2'; omega
      else
        have hid : ((b : ℤ) - 2) * (2 * ((b' : ℤ) + 1) - p * b' - q * (b' - 1)) =
            ((b : ℤ) - b') * (6 - 2 * p - q) +
              ((b' : ℤ) - 2) * (2 * ((b : ℤ) + 1) - p * b - q * (b - 1)) := by ring
        have hb'3 : (3 : ℤ) ≤ b' := by omega
        have hb'le : (b' : ℤ) ≤ b := Int.ofNat_le.2 hb_le
        have h6 : (6 : ℤ) - 2 * p - q ≥ 1 := by omega
        have hn_pos : 0 < 2 * ((b : ℤ) + 1) - p * b - q * (b - 1) := by rw [← hn]; omega
        nlinarith
  exact Or.inl (by rw [hcf, ← hn]; exact Int.ofNat_le.2 hdim)

private theorem lray {k : Type*} [Field k] {p q a n : ℕ}
    {fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))} (hp : p ≤ 2) (ha : 1 ≤ a)
    (hray : p1p1Dim k fs a 1 ≤ n) (hle : n ≤ (a + 1) * 2 - p * a) :
    (p1p1Dim k fs a 1 : ℤ) ≤
      MvPowerSeries.coeff (bideg a 1) (posPrefix (p1p1MixRaw k p q)) ∨ p1p1Dim k fs a 1 = 0 := by
  rw [coeff_posPrefix_bideg_one k hp ha]
  have h : p1p1Dim k fs a 1 ≤ (a + 1) * 2 - p * a := hray.trans hle
  zify [show p * a ≤ (a + 1) * 2 by nlinarith] at h; exact Or.inl h

private theorem d0 {k : Type*} [Field k] {p q a₀ b₀ a b : ℕ}
    {fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (h0 : p1p1Dim k fs a₀ b₀ ≤ 0) :
    (p1p1Dim k fs a b : ℤ) ≤
      MvPowerSeries.coeff (bideg a b) (posPrefix (p1p1MixRaw k p q)) ∨ p1p1Dim k fs a b = 0 :=
  Or.inr (finrank_quotientPiece_eq_zero_of_mono k ha hb h0)

private theorem append_bideg_eq (p q : ℕ) (l : Fin (p + q)) :
    Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2) l =
      bideg 1 (if l.1 < p then 1 else 2) := by
  by_cases hl : l.1 < p
  · rw [show l = Fin.castAdd q ⟨l.1, hl⟩ from Fin.ext rfl, Fin.append_left]; simp [hl]
  · rw [show l = Fin.natAdd p ⟨l.1 - p, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]; simp

private noncomputable def tupleFromListPad (k : Type*) [Field k] (p q : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ)))
    (hdeg : ∀ i (hi : i < fs.length), fs[i].1 = 1 ∧ fs[i].2.1 = if i < p then 1 else 2) :
    WeightedFormTuple k p1p1Weights
      (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)) := fun l ↦
  if hl : l.1 < fs.length then
    ⟨(p1p1TupleOfList k fs ⟨l.1, hl⟩ : MvPolynomial (Fin 2 ⊕ Fin 2) k), by
      have hp := (p1p1TupleOfList k fs ⟨l.1, hl⟩).2; rw [append_bideg_eq]
      rwa [show bideg 1 (if l.1 < p then 1 else 2) = bideg fs[l.1].1 fs[l.1].2.1
        from by rw [(hdeg l.1 hl).1, (hdeg l.1 hl).2]]⟩
  else ⟨0, isWeightedHomogeneous_zero _ _ _⟩

private theorem finrank_tupleFromListPad_le (k : Type*) [Field k] (p q : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (hlen : fs.length ≤ p + q)
    (hdeg : ∀ i (hi : i < fs.length), fs[i].1 = 1 ∧ fs[i].2.1 = if i < p then 1 else 2)
    (a b : ℕ) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple (tupleFromListPad k p q fs hdeg)) (bideg a b)) ≤ p1p1Dim k fs a b := by
  have _ := moduleFinite_weightedHomogeneousSubmodule_of_ne_zero (k := k)
    p1p1Weights_ne_zero (bideg a b)
  have _ := TauCeti.GradedAlgebra.finite_quotientPiece
    (weightedHomogeneousSubmodule k p1p1Weights) (idealOfTuple (p1p1TupleOfList k fs)) (bideg a b)
  refine finrank_quotientPiece_le_of_ideal_le ?_ (bideg a b)
  rw [idealOfTuple_def, idealOfTuple_def, Ideal.span_le]; rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨⟨i.1, lt_of_lt_of_le i.2 hlen⟩, by
    simp only [tupleFromListPad, i.2, ↓reduceDIte]⟩

private theorem termwiseLE_pad_of_cases (k : Type*) [Field k] (p q : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (hlen : fs.length ≤ p + q)
    (hdeg : ∀ i (hi : i < fs.length), fs[i].1 = 1 ∧ fs[i].2.1 = if i < p then 1 else 2)
    (hpos : ∀ a b, 1 ≤ a → 1 ≤ b → (p = 0 → 2 ≤ b) → (p1p1Dim k fs a b : ℤ) ≤
      MvPowerSeries.coeff (bideg a b) (posPrefix (p1p1MixRaw k p q)) ∨ p1p1Dim k fs a b = 0) :
    ∃ f₀ : WeightedFormTuple k p1p1Weights
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)),
      TermwiseLE (hilbertSeriesOfTuple k p1p1Weights _ f₀) (p1p1FrobergSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2))) := by
  refine ⟨tupleFromListPad k p q fs hdeg, ?_⟩
  rw [p1p1FrobergSeries_append, termwiseLE_iff]; intro α
  by_cases h0 : α 0 = 0 ∨ α 1 = 0 ∨ (p = 0 ∧ α 1 = 1)
  · have heq := coeff_hilbertSeries_eq_frobergSeries_of_forall_not_le k
        (tupleFromListPad k p q fs hdeg) (α := α) fun l ↦ by
      rw [eq_bideg α, append_bideg_eq, bideg_le_iff]
      rcases h0 with ha0 | hb0 | ⟨hp0, hb1⟩ <;> split_ifs <;> omega
    rw [p1p1FrobergSeries_append] at heq; exact le_of_eq heq
  · push Not at h0; rw [eq_bideg α, coeff_hilbertSeriesOfTuple]
    have hle := finrank_tupleFromListPad_le k p q fs hlen hdeg (α 0) (α 1)
    rcases hpos (α 0) (α 1) (Nat.pos_of_ne_zero h0.1) (Nat.pos_of_ne_zero h0.2.1)
        (fun hp0 ↦ by have := h0.2.2 hp0; omega) with h | h
    · exact le_trans (Int.ofNat_le.2 hle) h
    · rw [Nat.eq_zero_of_le_zero (hle.trans_eq h), Nat.cast_zero]
      exact coeff_posPrefix_nonneg _ _

private theorem exists_termwiseLE_kill_box (k : Type*) [Field k] {p q b₀ : ℕ}
    (hm : 2 * (b₀ + 1) ≤ p + q)
    (hdeg : ∀ l : Fin (p + q), l.1 < 2 * (b₀ + 1) →
      Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2) l = bideg 1 b₀)
    (h0 : ∀ α : Fin 2 →₀ ℕ, (α 0 < 1 ∨ α 1 < b₀) →
      ∀ l, ¬ Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2) l ≤ α) :
    ∃ f₀ : WeightedFormTuple k p1p1Weights
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)),
      TermwiseLE (hilbertSeriesOfTuple k p1p1Weights _ f₀) (p1p1FrobergSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2))) := by
  let m := b₀ + 1
  let f₀ : WeightedFormTuple k p1p1Weights
      (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)) := fun l ↦
    if hl : l.1 < 2 * m then ⟨MvPolynomial.monomial
        (p1p1Exp (l.1 / m) (1 - l.1 / m) (l.1 % m) (b₀ - l.1 % m)) (1 : k),
      isWeightedHomogeneous_monomial _ _ _ (by
        have hdiv : l.1 / m < 2 := Nat.div_lt_of_lt_mul (by dsimp only [m] at hl ⊢; omega)
        have hmod : l.1 % m < m := Nat.mod_lt l.1 (Nat.succ_pos b₀)
        rw [hdeg l hl, p1p1Exp_weight, show l.1 / m + (1 - l.1 / m) = 1 by omega,
          show l.1 % m + (b₀ - l.1 % m) = b₀ by dsimp only [m] at hmod ⊢; omega])⟩
    else ⟨0, isWeightedHomogeneous_zero _ _ _⟩
  refine ⟨f₀, ?_⟩
  have hbot : quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (idealOfTuple f₀) (bideg 1 b₀) = ⊥ := quotientPiece_eq_bot_of_forall_mem fun e he ↦ by
    obtain ⟨i, hi, j, hj, rfl⟩ := eq_p1p1Exp_of_weight he
    have hmi : m * i ≤ m := (Nat.mul_le_mul_left m hi).trans_eq (mul_one m)
    have hlt : m * i + j < 2 * m := by dsimp only [m] at hmi ⊢; omega
    have hj_lt : j < m := by dsimp only [m]; omega
    rw [idealOfTuple_def]; exact Ideal.subset_span ⟨⟨m * i + j, by omega⟩, by
      dsimp only [f₀]; simp [hlt, show (m * i + j) / m = i by
        rw [Nat.mul_add_div (Nat.succ_pos b₀), Nat.div_eq_of_lt hj_lt, add_zero],
        show (m * i + j) % m = j by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]]⟩
  rw [p1p1FrobergSeries_append, termwiseLE_iff]; intro α
  by_cases hlt : α 0 < 1 ∨ α 1 < b₀
  · have heq := coeff_hilbertSeries_eq_frobergSeries_of_forall_not_le k f₀ (h0 α hlt)
    rw [p1p1FrobergSeries_append] at heq; exact le_of_eq heq
  · push Not at hlt
    have hbotα := quotientPiece_eq_bot_of_le_of_weights_single (k := k)
      p1p1Weights_single hbot ((bideg_le_iff 1 b₀ (α 0) (α 1)).2 ⟨hlt.1, hlt.2⟩)
    rw [eq_bideg α, coeff_hilbertSeriesOfTuple, hbotα, finrank_bot, Nat.cast_zero]
    exact coeff_posPrefix_nonneg _ _

private theorem coeff_posPrefix_zero_two (k : Type*) [Field k] {q a : ℕ}
    (hpos : q * a < (a + 1) * 3) (ha : 1 ≤ a) :
    MvPowerSeries.coeff (bideg a 2) (posPrefix (p1p1MixRaw k 0 q)) =
      ((a : ℤ) + 1) * 3 - (q : ℤ) * a := by
  rw [← coeff_p1p1MixRaw_zero_right_two k q ha]
  refine coeff_posPrefix_p1p1MixRaw_of_pos k fun a' b' ha' hb' ha_le hb2 ↦ ?_
  have h1 : (1 : ℤ) ≤ a' := Int.ofNat_le.2 ha'
  interval_cases b'
  · rw [coeff_p1p1MixRaw_bideg_right_one k 0 q ha']; norm_num
  · rw [coeff_p1p1MixRaw_zero_right_two k q ha']
    have h2 : (a' : ℤ) ≤ a := Int.ofNat_le.2 ha_le
    have h3 : (q : ℤ) * a < ((a : ℤ) + 1) * 3 := by exact_mod_cast hpos
    have hid : (a : ℤ) * (((a' : ℤ) + 1) * 3 - q * a') =
        a' * (((a : ℤ) + 1) * 3 - q * a) + 3 * (a - a') := by ring
    have ha1 : (1 : ℤ) ≤ a := Int.ofNat_le.2 ha; nlinarith

private theorem termwiseLE_p3 (k : Type*) [Field k] (q : ℕ)
    (fs : List (ℕ × ℕ × List ((ℕ × ℕ) × ℤ))) (hl : fs.length ≤ 3 + q)
    (hd : ∀ i (hi : i < fs.length), fs[i].1 = 1 ∧ fs[i].2.1 = if i < 3 then 1 else 2)
    (h11d : p1p1Dim k fs 1 1 ≤ 1) (h12 : p1p1Dim k fs 1 2 ≤ 0) (h21 : p1p1Dim k fs 2 1 ≤ 0) :
    ∃ f₀ : WeightedFormTuple k p1p1Weights
        (Fin.append (fun _ : Fin 3 ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)),
      TermwiseLE (hilbertSeriesOfTuple k p1p1Weights _ f₀) (p1p1FrobergSeries k
        (Fin.append (fun _ : Fin 3 ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2))) := by
  refine termwiseLE_pad_of_cases k 3 q fs hl hd fun a b _ _ _ ↦ ?_
  if ha1 : a = 1 then
    if hb1 : b = 1 then
      subst ha1 hb1; left
      have h := coeff_posPrefix_p1p1MixRaw_of_pos k (p := 3) (q := q) (a := 1) (b := 1)
        fun a' b' ha' hb' _ _ ↦ by
          rw [show a' = 1 by omega, show b' = 1 by omega,
            coeff_p1p1MixRaw_bideg_right_one k 3 q le_rfl]; norm_num
      rw [h, coeff_p1p1MixRaw_bideg_right_one k 3 q le_rfl]; norm_num; exact h11d
    else exact d0 (by omega) (by omega) h12
  else exact d0 (by omega) (by omega) h21

private theorem exists_termwiseLE_one_one_one_two (k : Type*) [Field k]
    (p q : ℕ) (hpq : 2 < p + q) :
    ∃ f₀ : WeightedFormTuple k p1p1Weights
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)),
      TermwiseLE (hilbertSeriesOfTuple k p1p1Weights _ f₀) (p1p1FrobergSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2))) := by
  if hp4 : 4 ≤ p then
    exact exists_termwiseLE_kill_box k (b₀ := 1) (by omega)
      (fun l hl ↦ by rw [append_bideg_eq]; simp [show l.1 < p by omega])
      (fun α h l ↦ by
        rw [eq_bideg α, append_bideg_eq, bideg_le_iff]
        rcases h with h | h <;> split_ifs <;> omega)
  else
    interval_cases p
    · if hq3 : q = 3 then
        subst hq3; refine termwiseLE_pad_of_cases k 0 3 p0_q3Forms (by decide) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb2 : b = 2 then
          subst hb2; left; rw [coeff_posPrefix_zero_two k (by omega) ha,
            show ((a : ℤ) + 1) * 3 - (3 : ℕ) * a = (3 : ℕ) by norm_num; ring]
          exact Int.ofNat_le.2 (finrank_ray_two_of_p0_q3 k ha)
        else if ha1 : a = 1 then
          subst ha1
          if hb3 : b = 3 then subst hb3; exact lp1 (by omega) (by norm_num) p0_q3_dim_1_3
          else if hb4 : b = 4 then subst hb4; exact lp1 (by omega) (by norm_num) p0_q3_dim_1_4
          else exact d0 (by omega) (by omega) p0_q3_dim_1_5
        else exact d0 (by omega) (by omega) p0_q3_dim_2_3
      else if hq4 : q = 4 then
        subst hq4; refine termwiseLE_pad_of_cases k 0 4 p0_q4Forms (by decide) (by decide)
          fun a b _ _ _ ↦ ?_
        if hb2 : b = 2 then
          subst hb2
          if ha1 : a = 1 then subst ha1; exact lp1 (by omega) (by norm_num) p0_q4_dim_1_2
          else if ha2 : a = 2 then
            subst ha2; left; rw [coeff_posPrefix_zero_two k (by omega) (by omega)]
            norm_num; exact p0_q4_dim_2_2
          else exact d0 (by omega) (by omega) p0_q4_dim_3_2
        else exact d0 (by omega) (by omega) p0_q4_dim_1_3
      else if hq5 : q = 5 then
        subst hq5; refine termwiseLE_pad_of_cases k 0 5 p0_q5Forms (by decide) (by decide)
          fun a b _ _ _ ↦ ?_
        if hb2 : b = 2 then
          subst hb2
          if ha1 : a = 1 then subst ha1; exact lp1 (by omega) (by norm_num) p0_q5_dim_1_2
          else exact d0 (by omega) (by omega) p0_q5_dim_2_2
        else exact d0 (by omega) (by omega) p0_q5_dim_1_3
      else
        have hq6 : 6 ≤ q := by omega
        exact exists_termwiseLE_kill_box k (b₀ := 2) (by omega)
          (fun l _ ↦ by rw [append_bideg_eq]; simp)
          (fun α h l ↦ by
            rw [eq_bideg α, append_bideg_eq, bideg_le_iff]
            simp only [Nat.not_lt_zero, ↓reduceIte]; omega)
    · if hq2 : q = 2 then
        subst hq2; refine termwiseLE_pad_of_cases k 1 2 p1_q2Forms (by decide) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb1 : b = 1 then
          subst hb1; exact lray (by omega) ha
            (finrank_ray_one_of_one_one_sum k p1_q2Forms.tail (by decide) ha) (by omega)
        else if ha1 : a = 1 then
          subst ha1
          if hb2 : b = 2 then subst hb2; exact lp1 (by omega) (by norm_num) p1_q2_dim_1_2
          else if hb3 : b = 3 then subst hb3; exact lp1 (by omega) (by norm_num) p1_q2_dim_1_3
          else exact d0 (by omega) (by omega) p1_q2_dim_1_4
        else if ha2 : a = 2 then
          subst ha2
          if hb2 : b = 2 then
            subst hb2; left
            have h22 : MvPowerSeries.coeff (bideg 2 2) (p1p1MixRaw k 1 2) = 1 := by
              dsimp only [p1p1MixRaw]; rw [pow_one, pow_two, ← mul_assoc]
              simp only [coeff_mul_one_sub_monomial, coeff_multiHilbertSeries_p1p1]; norm_num
            have h := coeff_posPrefix_p1p1MixRaw_of_pos k (p := 1) (q := 2) (a := 2) (b := 2)
              fun a' b' ha' hb' _ _ ↦ by
                interval_cases a' <;> interval_cases b' <;>
                  [rw [coeff_p1p1MixRaw_bideg_right_one k 1 2 le_rfl];
                   rw [coeff_p1p1MixRaw_one_left k 1 2 le_rfl];
                   rw [coeff_p1p1MixRaw_bideg_right_one k 1 2 (by omega)];
                   rw [h22]] <;> norm_num
            rw [h, h22]; norm_num; exact p1_q2_dim_2_2
          else exact d0 (by omega) (by omega) p1_q2_dim_2_3
        else exact d0 (by omega) (by omega) p1_q2_dim_3_2
      else if hq3 : q = 3 then
        subst hq3; refine termwiseLE_pad_of_cases k 1 3 p1_q3Forms (by decide) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb1 : b = 1 then
          subst hb1; exact lray (by omega) ha
            (finrank_ray_one_of_x0y0 k p1_q3Forms.tail (by decide) ha) (by omega)
        else if ha1 : a = 1 then
          subst ha1
          if hb2 : b = 2 then subst hb2; exact lp1 (by omega) (by norm_num) p1_q3_dim_1_2
          else exact d0 (by omega) (by omega) p1_q3_dim_1_3
        else exact d0 (by omega) (by omega) p1_q3_dim_2_2
      else
        have hq4 : 4 ≤ q := by omega
        refine termwiseLE_pad_of_cases k 1 q p1_q4Forms (by change 5 ≤ 1 + q; omega) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb1 : b = 1 then
          subst hb1; exact lray (by omega) ha
            (finrank_ray_one_of_x0y0 k p1_q4Forms.tail (by decide) ha) (by omega)
        else exact d0 (by omega) (by omega) p1_q4_dim_1_2
    · if hq1 : q = 1 then
        subst hq1; refine termwiseLE_pad_of_cases k 2 1 p2_q1Forms (by decide) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb1 : b = 1 then
          subst hb1; exact lray (by omega) ha
            (finrank_ray_one_of_two_one_one k (p2_q1Forms.drop 2) (by decide) ha) (by omega)
        else if hb2 : b = 2 then
          subst hb2
          if ha1 : a = 1 then subst ha1; exact lp1 (by omega) (by norm_num) p2_q1_dim_1_2
          else exact d0 (by omega) (by omega) p2_q1_dim_2_2
        else exact d0 (by omega) (by omega) p2_q1_dim_1_3
      else
        have hq2 : 2 ≤ q := by omega
        refine termwiseLE_pad_of_cases k 2 q p2_q2Forms (by change 4 ≤ 2 + q; omega) (by decide)
          fun a b ha _ _ ↦ ?_
        if hb1 : b = 1 then
          subst hb1; exact lray (by omega) ha
            (finrank_ray_one_of_two_one_one k (p2_q2Forms.drop 2) (by decide) ha) (by omega)
        else exact d0 (by omega) (by omega) p2_q2_dim_1_2
    · rcases eq_or_ne q 0 with rfl | hq
      · exact termwiseLE_p3 k 0 c11_r3Forms (by decide) (by decide)
          c11_r3_dim_1_1 c11_r3_dim_1_2 c11_r3_dim_2_1
      · exact termwiseLE_p3 k q p3_q1Forms (by change 4 ≤ 3 + q; omega) (by decide)
          p3_q1_dim_1_1 p3_q1_dim_1_2 p3_q1_dim_2_1

/-- **Case 3 (canonical order)**: for any counts `p, q : ℕ`, generic families of `p` forms of
bidegree `(1, 1)` and `q` forms of bidegree `(1, 2)` on `P^1 × P^1` attain the Fröberg Hilbert
series. -/
theorem case_three_one_one_one_two (k : Type*) [Field k] [Infinite k] (p q : ℕ) :
    p1p1GenericHilbertSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)) =
      p1p1FrobergSeries k
        (Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2)) := by
  by_cases hpq : p + q ≤ 2
  · exact case_one_ci_le_two k hpq _
  · obtain ⟨f₀, hf₀⟩ := exists_termwiseLE_one_one_one_two k p q (by omega)
    exact genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE p1p1Weights_ne_zero f₀ hf₀

private theorem p1p1GenericHilbertSeries_comp_equiv (k : Type*) [Field k] [Infinite k]
    {r₁ r₂ : ℕ} {d : Fin r₂ → (Fin 2 →₀ ℕ)} (e : Fin r₁ ≃ Fin r₂)
    (h : p1p1GenericHilbertSeries k (d ∘ e) = p1p1FrobergSeries k (d ∘ e)) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  have hfro : p1p1FrobergSeries k (d ∘ e) = p1p1FrobergSeries k d := by
    rw [p1p1FrobergSeries_eq, p1p1FrobergSeries_eq]; congr 2
    exact Equiv.prod_comp e fun l ↦
      (1 - MvPowerSeries.monomial (d l) (1 : ℤ) : MvPowerSeries (Fin 2) ℤ)
  rw [hfro] at h; change genericHilbertSeries k p1p1Weights (d ∘ e) p1p1Weights_ne_zero = _ at h
  obtain ⟨f₀, hf₀⟩ := nonempty_genericHilbertLocus (k := k) (d := d ∘ e) p1p1Weights_ne_zero
  rw [mem_genericHilbertLocus_iff, h] at hf₀
  let f₀' : WeightedFormTuple k p1p1Weights d := fun l ↦
    ⟨(f₀ (e.symm l) : MvPolynomial (Fin 2 ⊕ Fin 2) k), by simpa using (f₀ (e.symm l)).2⟩
  refine genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE p1p1Weights_ne_zero f₀' ?_
  have hideal : idealOfTuple f₀' = idealOfTuple f₀ := by
    rw [idealOfTuple_def, idealOfTuple_def]; congr 1; ext p; simp only [Set.mem_range]
    exact ⟨fun ⟨l, hl⟩ ↦ ⟨e.symm l, hl⟩,
      fun ⟨l, hl⟩ ↦ ⟨e l, by dsimp only [f₀']; rw [Equiv.symm_apply_apply]; exact hl⟩⟩
  rw [hilbertSeriesOfTuple_def, hideal, ← hilbertSeriesOfTuple_def, hf₀]; exact TermwiseLE.refl _

/-- **Case 3 (arbitrary orderings)**: any finite family of `(1, 1)`-forms and `(1, 2)`-forms in
arbitrary order attains the Fröberg Hilbert series. -/
theorem case_three_mixed (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (d : Fin r → (Fin 2 →₀ ℕ)) (hd : ∀ l, d l = bideg 1 1 ∨ d l = bideg 1 2) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  classical
  let s₁ : Finset (Fin r) := Finset.univ.filter fun l ↦ d l = bideg 1 1
  let p := s₁.card; let q := s₁ᶜ.card
  let e₁ : Fin p ≃ (s₁ : Set (Fin r)) := (s₁.orderIsoOfFin rfl).toEquiv
  let e₂ : Fin q ≃ {x : Fin r // x ∉ (s₁ : Set (Fin r))} :=
    (s₁ᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let e : Fin (p + q) ≃ Fin r := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (s₁ : Set (Fin r))))
  have hcomp : d ∘ e = Fin.append (fun _ : Fin p ↦ bideg 1 1) (fun _ : Fin q ↦ bideg 1 2) := by
    funext l; by_cases hl : l.1 < p
    · rw [show l = Fin.castAdd q ⟨l.1, hl⟩ from Fin.ext rfl, Function.comp_apply, Fin.append_left]
      have he : e (Fin.castAdd q ⟨l.1, hl⟩) = (e₁ ⟨l.1, hl⟩).1 := by
        dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.Set.sumCompl_apply_inl]
      rw [he]; exact (Finset.mem_filter.1 (e₁ ⟨l.1, hl⟩).2).2
    · rw [show l = Fin.natAdd p ⟨l.1 - p, by omega⟩ from Fin.ext (by simp; omega),
        Function.comp_apply, Fin.append_right]
      have he : e (Fin.natAdd p ⟨l.1 - p, by omega⟩) = (e₂ ⟨l.1 - p, by omega⟩).1 := by
        dsimp only [e]; rw [Equiv.trans_apply, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.Set.sumCompl_apply_inr]
      rw [he]; exact (hd _).resolve_left fun heq ↦
        (e₂ ⟨l.1 - p, by omega⟩).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
  exact p1p1GenericHilbertSeries_comp_equiv k e (hcomp ▸ case_three_one_one_one_two k p q)

/-- **Case 2**: for any `r : ℕ`, generic `(1, 1)`-forms on `P^1 × P^1` attain the Fröberg
Hilbert series. -/
theorem case_two_one_one (k : Type*) [Field k] [Infinite k] (r : ℕ) :
    p1p1GenericHilbertSeries k (fun _ : Fin r ↦ bideg 1 1) =
      p1p1FrobergSeries k (fun _ : Fin r ↦ bideg 1 1) :=
  case_three_mixed k _ fun _ ↦ Or.inl rfl

/-- **Case 4**: for any `q : ℕ`, generic `(1, 2)`-forms on `P^1 × P^1` attain the Fröberg
Hilbert series. -/
theorem case_four_one_two (k : Type*) [Field k] [Infinite k] (q : ℕ) :
    p1p1GenericHilbertSeries k (fun _ : Fin q ↦ bideg 1 2) =
      p1p1FrobergSeries k (fun _ : Fin q ↦ bideg 1 2) :=
  case_three_mixed k _ fun _ ↦ Or.inr rfl

end CasesTwoThreeFour

end Papers.arxiv_2102_11516
