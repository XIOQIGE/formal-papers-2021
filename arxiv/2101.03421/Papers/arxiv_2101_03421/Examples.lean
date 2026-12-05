module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.PartitionRelation
public import Papers.arxiv_2101_03421.Properties

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Section 5 Examples of Integral Representations ($N = 3, \dots, 9$) (`arXiv:2101.03421`)

Formalizes every display formula in Section 5 (*Examples of Establishing the Integral
Representations*, lines 588–702) of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`) under standard Lean axioms:
- $N = 3$: $\zeta(3) = Lz(1, 2) = Lz(2, 1)$ and their logarithmic integrals;
- $N = 4$: $\zeta(4) = -Lz(3, 1) = -4 Lz(2, 2) = -Lz(1, 3)$, integrals, and $S_n^{(2)}$,
  $S_n^{(3)}$, $\zeta(3, 1)$ series representations;
- $N = 5$: $Lz(4, 1), Lz(3, 2)$, the Apéry-constant integral for $\zeta(3)$, and the shifted
  $\zeta(5) - \frac{\pi\zeta(4)}{8\sqrt{3}}$ integral;
- $N = 6$: enumeration of $\mathcal{P}_2(6)$ ($|\mathcal{P}_2(6)| = 4$) and supports, repaired
  Eq. (3) at $N = 6$, counterexample to line 652's omitted $x^2 y^4, x y^5$ terms, evaluations of
  $Lz(5, 1), Lz(4, 2), Lz(3, 3)$, and the mixed $\zeta(3)^2$ integral;
- $N = 7$: $Lz(6, 1), Lz(5, 2), Lz(4, 3)$ and linear combinations isolating
  $\frac{3}{5}\zeta(2)\zeta(5)$ and $\frac{3}{4}\zeta(4)\zeta(3)$;
- $N = 8$: $Lz(7, 1), Lz(6, 2), Lz(5, 3), Lz(4, 4)$ in $\zeta(3), \zeta(5), \pi$;
- $N = 9$: $Lz(8, 1), Lz(7, 2)$ and both expanded and $\pi$-simplified forms of $Lz(6, 3)$,
  $Lz(5, 4)$.

## Main declarations

- $N = 3, 4, 5$: `zeta_three_eq_half_integral_log_one_sub_sq`,
  `zeta_three_eq_integral_log_mul_log_one_sub`, `zeta_four_eq_two_mul_tsum_compHarmonicSum_two`,
  `zeta_four_eq_four_mul_multipleZeta_three_one`, `zeta_three_eq_apery_integral`,
  `zeta_five_eq_integral_add_pi_sq`, `zeta_five_sub_pi_zeta_four_eq_integral`.
- $N = 6, 7, 8, 9$: `partGe_two_six_card`, `partGe_two_six_supports`, `eq_three_six_repaired`,
  `section5_N6_line652_counterexample`, `integral_log_sq_log_one_sub_sq_eq_six_zeta_three_sq`,
  `three_fifths_zeta_two_zeta_five_eq`, `three_fourths_zeta_four_zeta_three_eq`,
  `nielsenLz_four_four_eq`, `nielsenLz_six_three_eq_zeta`, `nielsenLz_six_three_eq_pi`,
  `nielsenLz_five_four_eq_zeta`, `nielsenLz_five_four_eq_pi`.

## Source correspondence

Corresponds to Section 5 (`Integral_Representation_zeta.tex`, lines 588–702) of `arXiv:2101.03421`.

## Formalization notes

On line 652 of `arXiv:2101.03421`, Equation (3) at $N = 6$ omits the symmetric $x^2 y^4$ and
$x y^5$ terms ($Lz(2, 4) x^2 y^4 + Lz(1, 5) x y^5$) from the left-hand side while retaining the full
right-hand side. `Papers.«arxiv-2101.03421».eq_three_six_repaired` proves the repaired identity, and
`Papers.«arxiv-2101.03421».section5_N6_line652_counterexample` proves the truncated equality fails
because its $x y^5$ coefficient is $0 \ne Lz(1, 5) = -\zeta(6)$.
-/

public section

namespace Papers.arxiv_2101_03421

open MeasureTheory Set

section ComputablePartitionHelpers

private def nondecListsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, target => if target = 0 then [[]] else []
  | _ + 1, _, 0 => [[]]
  | fuel + 1, minVal, target + 1 =>
    (List.range (target + 1)).flatMap fun d ↦
      if 1 ≤ minVal + d ∧ minVal + d ≤ target + 1 then
        (nondecListsAux fuel (minVal + d) (target + 1 - (minVal + d))).map ((minVal + d) :: ·)
      else []

private def nondecLists (minVal target : ℕ) : List (List ℕ) :=
  nondecListsAux target minVal target

private lemma mem_nondecListsAux_of_sorted {minVal : ℕ} (hmin : 1 ≤ minVal) :
    ∀ {L : List ℕ} {fuel : ℕ}, L.Pairwise (· ≤ ·) → (∀ x ∈ L, minVal ≤ x) →
      L.sum ≤ fuel → L ∈ nondecListsAux fuel minVal L.sum
  | [], 0, _, _, _ => by simp [nondecListsAux]
  | [], _ + 1, _, _, _ => by simp [nondecListsAux]
  | a :: L', 0, _, hge, hfuel => by
    have := hge a (by simp); simp only [List.sum_cons] at hfuel; omega
  | a :: L', fuel + 1, hpair, hge, hfuel => by
    have ha : minVal ≤ a := hge a (by simp)
    have hL'_ge : ∀ x ∈ L', a ≤ x := fun x hx ↦ (List.pairwise_cons.mp hpair).1 x hx
    have hL'_fuel : L'.sum ≤ fuel := by simp only [List.sum_cons] at hfuel; omega
    have hih : L' ∈ nondecListsAux fuel a L'.sum :=
      mem_nondecListsAux_of_sorted (by omega) hpair.tail hL'_ge hL'_fuel
    have hsum : (a :: L').sum = (a + L'.sum - 1) + 1 := by simp; omega
    rw [hsum, nondecListsAux]
    refine List.mem_flatMap.mpr ⟨a - minVal, List.mem_range.mpr (by omega), ?_⟩
    have hm : minVal + (a - minVal) = a := by omega
    have hcond : 1 ≤ minVal + (a - minVal) ∧ minVal + (a - minVal) ≤ (a + L'.sum - 1) + 1 := by
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    refine List.mem_map.mpr ⟨L', ?_, by simp [hm]⟩
    simpa only [hm, show (a + L'.sum - 1) + 1 - a = L'.sum by omega] using hih

private lemma spec_of_mem_nondecListsAux :
    ∀ (fuel minVal target : ℕ) {L : List ℕ}, L ∈ nondecListsAux fuel minVal target →
      L.Pairwise (· ≤ ·) ∧ (∀ x ∈ L, minVal ≤ x) ∧ L.sum = target
  | 0, _, target, L, hL => by
    rw [nondecListsAux] at hL
    split_ifs at hL with ht
    · subst ht; rw [List.mem_singleton] at hL; subst hL; simp
    · simp at hL
  | _ + 1, _, 0, L, hL => by rw [nondecListsAux, List.mem_singleton] at hL; subst hL; simp
  | fuel + 1, minVal, target + 1, L, hL => by
    rw [nondecListsAux, List.mem_flatMap] at hL
    rcases hL with ⟨d, _, hd⟩
    by_cases hm : 1 ≤ minVal + d ∧ minVal + d ≤ target + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), List.mem_map] at hd
      rcases hd with ⟨L', hL', rfl⟩
      have ih := spec_of_mem_nondecListsAux fuel (minVal + d) (target + 1 - (minVal + d)) hL'
      refine ⟨List.pairwise_cons.mpr ⟨ih.2.1, ih.1⟩, fun x hx ↦ ?_, by simp [ih.2.2]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact le_trans (by omega) (ih.2.1 x hx')
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm] at hd; simp at hd

private lemma nodup_nondecListsAux :
    ∀ (fuel minVal target : ℕ), (nondecListsAux fuel minVal target).Nodup
  | 0, _, target => by rw [nondecListsAux]; split_ifs <;> simp
  | _ + 1, _, 0 => by simp [nondecListsAux]
  | fuel + 1, minVal, target + 1 => by
    rw [nondecListsAux, List.nodup_flatMap]
    refine ⟨fun d _ ↦ ?_, (List.nodup_range (n := target + 1)).imp fun {d₁ d₂} hne ↦ ?_⟩
    · by_cases hm : 1 ≤ minVal + d ∧ minVal + d ≤ target + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        exact (nodup_nondecListsAux fuel (minVal + d) (target + 1 - (minVal + d))).map
          fun _ _ h ↦ (List.cons.inj h).2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; exact List.nodup_nil
    · refine List.disjoint_left.mpr fun L hL₁ hL₂ ↦ ?_
      dsimp only at hL₁ hL₂
      by_cases hm₁ : 1 ≤ minVal + d₁ ∧ minVal + d₁ ≤ target + 1
      · by_cases hm₂ : 1 ≤ minVal + d₂ ∧ minVal + d₂ ≤ target + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm₁ h), List.mem_map] at hL₁
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm₂ h), List.mem_map] at hL₂
          rcases hL₁ with ⟨_, _, rfl⟩; rcases hL₂ with ⟨_, _, heq⟩
          have := (List.cons.inj heq).1; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm₂] at hL₂; simp at hL₂
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm₁] at hL₁; simp at hL₁

private lemma sum_partGe_two_eq_list_sum {M : Type*} [AddCommMonoid M]
    (N : ℕ) (F : Multiset ℕ → M) :
    (∑ X ∈ partGe 2 N, F X.parts) =
      ((nondecLists 2 N).map fun L : List ℕ ↦ F (Multiset.ofList L)).sum := by
  have hnodup : (nondecLists 2 N).Nodup := nodup_nondecListsAux N 2 N
  rw [← List.sum_toFinset (fun L : List ℕ ↦ F (Multiset.ofList L)) hnodup]
  refine Finset.sum_bij (fun X _ ↦ X.parts.sort (· ≤ ·)) ?_ ?_ ?_ (fun X _ ↦ by
    rw [Multiset.sort_eq])
  · intro X hX
    rw [mem_partGe_iff] at hX
    rw [List.mem_toFinset]
    have hsum : (X.parts.sort (· ≤ ·)).sum = N := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, X.parts_sum]
    have hm := mem_nondecListsAux_of_sorted (by omega) (X.parts.pairwise_sort (· ≤ ·))
      (fun x hx ↦ hX x ((Multiset.mem_sort (· ≤ ·)).mp hx)) le_rfl
    rw [hsum] at hm
    exact hm
  · intro X _ Y _ heq
    exact Nat.Partition.ext (by
      rw [← Multiset.sort_eq X.parts (· ≤ ·), ← Multiset.sort_eq Y.parts (· ≤ ·), heq])
  · intro L hL
    rw [List.mem_toFinset] at hL
    have hspec := spec_of_mem_nondecListsAux N 2 N hL
    refine ⟨⟨Multiset.ofList L, fun {a} ha ↦ by
        have := hspec.2.1 a (Multiset.mem_coe.mp ha); omega,
      by rw [Multiset.sum_coe, hspec.2.2]⟩, ?_, ?_⟩
    · rw [mem_partGe_iff]
      exact fun n hn ↦ hspec.2.1 n (Multiset.mem_coe.mp hn)
    · exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hab hba)
        ((Multiset.ofList L).pairwise_sort (· ≤ ·)) hspec.1
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList L) (· ≤ ·)))

private lemma card_partGe_two_eq_length (N : ℕ) :
    (partGe 2 N).card = (nondecLists 2 N).length := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, List.map_const', List.sum_replicate] using
    sum_partGe_two_eq_list_sum N (fun _ ↦ (1 : ℕ))

private def symDiffCoeffProd : List ℕ → ℕ → ℕ
  | [], b => if b = 0 then 1 else 0
  | n :: ns, b =>
      ((List.range (min b (n - 1))).map fun d ↦
        n.choose (d + 1) * symDiffCoeffProd ns (b - (d + 1))).sum

private lemma symDiffCoeffProd_eq_zero_of_lt :
    ∀ (L : List ℕ) (b : ℕ), L.sum < b → symDiffCoeffProd L b = 0
  | [], b, hb => by simp only [List.sum_nil] at hb; simp [symDiffCoeffProd, Nat.ne_of_gt hb]
  | n :: ns, b, hb => by
    rw [symDiffCoeffProd]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    rw [List.mem_range] at hd
    have hns : ns.sum < b - (d + 1) := by simp only [List.sum_cons] at hb; omega
    rw [symDiffCoeffProd_eq_zero_of_lt ns (b - (d + 1)) hns, mul_zero]

private lemma coeff_map_symmetricDiffPoly_prod :
    ∀ (L : List ℕ), (∀ n ∈ L, 2 ≤ n) → ∀ a b : ℕ, a + b = L.sum →
      ((L.map symmetricDiffPoly).prod).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        (symDiffCoeffProd L b : ℤ)
  | [], _, a, b, hab => by
    have ha : a = 0 := by simp at hab; omega
    have hb : b = 0 := by simp at hab; omega
    subst ha; subst hb; simp [symDiffCoeffProd]
  | n :: ns, hge, a, b, hab => by
    have hn : 2 ≤ n := hge n (by simp)
    have hns : ∀ m ∈ ns, 2 ≤ m := fun m hm ↦ hge m (by simp [hm])
    let Q : MvPolynomial (Fin 2) ℤ := (ns.map symmetricDiffPoly).prod
    rw [List.map_cons, List.prod_cons, symmetricDiffPoly_eq_sum hn, Finset.sum_mul,
      MvPolynomial.coeff_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
        (MvPolynomial.C (n.choose j : ℤ) * MvPolynomial.X 0 ^ (n - j) * MvPolynomial.X 1 ^ j *
            Q).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
          if j ≤ b then (n.choose j : ℤ) * (symDiffCoeffProd ns (b - j) : ℤ) else 0 := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hrew : MvPolynomial.C (n.choose j : ℤ) * MvPolynomial.X (0 : Fin 2) ^ (n - j) *
            MvPolynomial.X 1 ^ j * Q =
          MvPolynomial.monomial (Finsupp.single 0 (n - j) + Finsupp.single 1 j)
            (n.choose j : ℤ) * Q := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hrew, MvPolynomial.coeff_monomial_mul']
      have hle_iff : Finsupp.single (0 : Fin 2) (n - j) + Finsupp.single 1 j ≤
          Finsupp.single 0 a + Finsupp.single 1 b ↔ n - j ≤ a ∧ j ≤ b := by
        rw [Finsupp.le_def]
        exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨h0, h1⟩ i ↦ by
          fin_cases i <;> simp [h0, h1]⟩
      by_cases hjb : j ≤ b
      · rw [ite_eq_left hjb]
        by_cases hna : n - j ≤ a
        · rw [ite_eq_left (hle_iff.mpr ⟨hna, hjb⟩)]
          have hsub : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b -
              (Finsupp.single 0 (n - j) + Finsupp.single 1 j) =
              Finsupp.single 0 (a - (n - j)) + Finsupp.single 1 (b - j) := by
            ext i; fin_cases i <;> simp
          have hsum_ns : (a - (n - j)) + (b - j) = ns.sum := by
            simp only [List.sum_cons] at hab; omega
          rw [hsub, coeff_map_symmetricDiffPoly_prod ns hns (a - (n - j)) (b - j) hsum_ns]
        · rw [ite_eq_right (fun h ↦ hna (hle_iff.mp h).1)]
          have hns_lt : ns.sum < b - j := by simp only [List.sum_cons] at hab; omega
          rw [symDiffCoeffProd_eq_zero_of_lt ns (b - j) hns_lt]; simp
      · rw [ite_eq_right hjb, ite_eq_right (fun h ↦ hjb (hle_iff.mp h).2)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 (n - 1)).filter (· ≤ b) = Finset.Icc 1 (min b (n - 1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
    rw [hfilt, symDiffCoeffProd]
    have hsum_range : (∑ j ∈ Finset.Icc 1 (min b (n - 1)),
          (n.choose j : ℤ) * (symDiffCoeffProd ns (b - j) : ℤ)) =
        ∑ d ∈ Finset.range (min b (n - 1)),
          (n.choose (d + 1) : ℤ) * (symDiffCoeffProd ns (b - (d + 1)) : ℤ) :=
      Finset.sum_bij' (fun j _ ↦ j - 1) (fun d _ ↦ d + 1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun d hd ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hd; omega))
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega)
        (fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [Nat.sub_add_cancel this.1])
    rw [hsum_range, Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range,
      Multiset.map_coe, Multiset.sum_coe, Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ ↦ rfl)

private lemma list_prod_map_eq_prod_toFinset_count {M : Type*} [CommMonoid M]
    (L : List ℕ) (f : ℕ → M) :
    (L.map f).prod = ∏ n ∈ L.toFinset, f n ^ L.count n := by
  induction L with
  | nil => simp
  | @cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      conv_lhs => rw [← Finset.mul_prod_erase L.toFinset (fun n ↦ f n ^ L.count n) ha]
      conv_rhs => rw [← Finset.mul_prod_erase L.toFinset (fun n ↦ f n ^ (a :: L).count n) ha]
      have hne : ∀ x ∈ L.toFinset.erase a, x ≠ a := fun x hx ↦ (Finset.mem_erase.mp hx).1
      have hprod : (∏ x ∈ L.toFinset.erase a, f x ^ (a :: L).count x) =
          ∏ x ∈ L.toFinset.erase a, f x ^ L.count x :=
        Finset.prod_congr rfl fun x hx ↦ by rw [List.count_cons_of_ne (hne x hx).symm]
      rw [hprod, List.count_cons_self, pow_succ', mul_assoc]
    · rw [Finset.prod_insert ha, List.count_cons_self,
        List.count_eq_zero.mpr (mt List.mem_toFinset.mpr ha), zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [List.count_cons_of_ne hxa.symm]

private lemma list_prod_map_inv {α : Type*} (l : List α) (g : α → ℚ) :
    (l.map fun x ↦ (g x)⁻¹).prod = (l.map g).prod⁻¹ := by
  induction l with
  | nil => simp
  | @cons x xs ih => simp [ih, mul_comm]

private def listPartNumDen (b : ℕ) (L : List ℕ) : ℤ × ℕ :=
  ((-1 : ℤ) ^ (L.sum + L.length) * (symDiffCoeffProd L b : ℤ),
    (L.dedup.map fun n ↦ (L.count n).factorial * n ^ (L.count n)).prod)

private def evalPartNumDen (b N : ℕ) : List ((ℤ × ℕ) × List ℕ) :=
  ((nondecLists 2 N).map fun L ↦ (listPartNumDen b L, L)).filter fun p ↦ p.1.1 ≠ 0

private lemma partitionCoeff_eq_listPartNumDen {b N : ℕ} {X : Nat.Partition N}
    {L : List ℕ} (hX : X.parts = Multiset.ofList L) (hge : ∀ n ∈ L, 2 ≤ n) (hb : b ≤ N) :
    partitionCoeff b X = ((listPartNumDen b L).1 : ℚ) / ((listPartNumDen b L).2 : ℚ) := by
  have hsum : N = L.sum := by rw [← X.parts_sum, hX, Multiset.sum_coe]
  have hcard : X.parts.card = L.length := by rw [hX, Multiset.coe_card]
  have hexp : N + X.parts.card = L.sum + L.length := congrArg₂ (· + ·) hsum hcard
  have hfin : X.parts.toFinset = L.toFinset := by rw [hX, List.toFinset_coe]
  have hbinom : partBinomCoeff b X = symDiffCoeffProd L b := by
    rw [← Int.natCast_inj, intCast_partBinomCoeff, hfin]
    have hprod : (∏ n ∈ L.toFinset, symmetricDiffPoly n ^ ((Multiset.ofList L).count n)) =
        (L.map symmetricDiffPoly).prod := by
      rw [list_prod_map_eq_prod_toFinset_count]
      exact Finset.prod_congr rfl fun n _ ↦ by rw [Multiset.coe_count]
    rw [hX, hprod, coeff_map_symmetricDiffPoly_prod L hge (N - b) b (by omega)]
  have hprod_den :
      (∏ n ∈ X.parts.toFinset, ((X.parts.count n).factorial * n ^ (X.parts.count n) : ℚ)⁻¹) =
        ((listPartNumDen b L).2 : ℚ)⁻¹ := by
    rw [hfin, ← List.toFinset_dedup (l := L), List.prod_toFinset _ L.nodup_dedup]
    have hcnt : (L.dedup.map fun n ↦
          ((X.parts.count n).factorial * n ^ X.parts.count n : ℚ)⁻¹).prod =
        (L.dedup.map fun n ↦ ((L.count n).factorial * n ^ L.count n : ℚ)⁻¹).prod :=
      congrArg List.prod (List.map_congr_left fun n _ ↦ by rw [hX, Multiset.coe_count])
    rw [hcnt, list_prod_map_inv, listPartNumDen]
    simp only [Nat.cast_list_prod, List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_pow]
  rw [partitionCoeff_def, hexp, hbinom, hprod_den, listPartNumDen, ← div_eq_mul_inv]
  push_cast; rfl

private lemma sum_filter_num_ne_zero_map (xs : List ((ℤ × ℕ) × List ℕ)) :
    ((xs.filter fun p ↦ p.1.1 ≠ 0).map fun p ↦
        ((p.1.1 : ℝ) / (p.1.2 : ℝ)) *
          (p.2.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod).sum =
      (xs.map fun p ↦
        ((p.1.1 : ℝ) / (p.1.2 : ℝ)) *
          (p.2.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod).sum := by
  induction xs with
  | nil => simp
  | @cons p xs ih =>
    rw [List.filter_cons]
    by_cases hp : p.1.1 = 0
    · simp only [hp, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, Int.cast_zero, zero_div, zero_mul, zero_add]
      exact ih
    · simp only [hp, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      rw [ih]

private lemma nielsenLz_eval {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {terms : List ((ℤ × ℕ) × List ℕ)} (h : evalPartNumDen b (a + b) = terms) :
    nielsenLz a b =
      (terms.map fun p ↦
        ((p.1.1 : ℝ) / (p.1.2 : ℝ)) *
          (p.2.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod).sum := by
  rw [nielsenLz_eq_sum_partitionCoeff ha hb]
  let F : Multiset ℕ → ℝ := fun m ↦
    (if _ : (∀ n ∈ m, 2 ≤ n) ∧ m.sum = a + b then
      ((listPartNumDen b (m.sort (· ≤ ·))).1 : ℝ) /
        ((listPartNumDen b (m.sort (· ≤ ·))).2 : ℝ)
    else 0) * (m.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod
  have hlhs : (∑ X ∈ partGe 2 (a + b),
      (partitionCoeff b X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
      ∑ X ∈ partGe 2 (a + b), F X.parts := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [mem_partGe_iff] at hX
    have hcond : (∀ n ∈ X.parts, 2 ≤ n) ∧ X.parts.sum = a + b := ⟨hX, X.parts_sum⟩
    have hcoeff := partitionCoeff_eq_listPartNumDen (b := b) (X := X)
      (Multiset.sort_eq X.parts (· ≤ ·)).symm
      (fun n hn ↦ hX n ((Multiset.mem_sort (· ≤ ·)).mp hn)) (by omega)
    have hprod : (∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2) =
        (X.parts.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod := by
      rw [prod_partSupp_eq X (fun n k ↦ (riemannZeta (n : ℂ)).re ^ k)]
      conv_rhs => rw [← Multiset.sort_eq X.parts (· ≤ ·)]
      rw [Multiset.map_coe, Multiset.prod_coe, list_prod_map_eq_prod_toFinset_count,
        ← List.toFinset_coe, Multiset.sort_eq]
      exact Finset.prod_congr rfl fun n _ ↦ by
        rw [partMult_def, ← Multiset.coe_count (a := n) (l := X.parts.sort (· ≤ ·)),
          Multiset.sort_eq]
    dsimp only [F]
    rw [dite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hcoeff, hprod]
    push_cast; rfl
  rw [hlhs, sum_partGe_two_eq_list_sum]
  have hlist : ((nondecLists 2 (a + b)).map fun L : List ℕ ↦ F (Multiset.ofList L)).sum =
      ((nondecLists 2 (a + b)).map fun L ↦
        ((listPartNumDen b L).1 : ℝ) / ((listPartNumDen b L).2 : ℝ) *
          (L.map fun n : ℕ ↦ (riemannZeta (n : ℂ)).re).prod).sum := by
    refine congrArg List.sum (List.map_congr_left fun (L : List ℕ) hL ↦ ?_)
    have hspec := spec_of_mem_nondecListsAux (a + b) 2 (a + b) hL
    have hcond : (∀ n ∈ Multiset.ofList L, 2 ≤ n) ∧ (Multiset.ofList L).sum = a + b :=
      ⟨fun n hn ↦ hspec.2.1 n (Multiset.mem_coe.mp hn), by rw [Multiset.sum_coe, hspec.2.2]⟩
    have hsort : (Multiset.ofList L).sort (· ≤ ·) = L :=
      List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx ↦ le_antisymm hxy hyx)
        ((Multiset.ofList L).pairwise_sort (· ≤ ·)) hspec.1
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList L) (· ≤ ·)))
    dsimp only [F]
    rw [dite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hsort, Multiset.map_coe, Multiset.prod_coe]
  rw [hlist, ← h, evalPartNumDen, sum_filter_num_ne_zero_map, List.map_map]; rfl

private lemma integral_Ioo_log_div_eq_nielsenLz {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∫ t in Ioo (0 : ℝ) 1, Real.log t ^ (a - 1) * Real.log (1 - t) ^ b / t) =
      (((a - 1).factorial : ℝ) * (b.factorial : ℝ)) * nielsenLz a b := by
  rw [nielsenLz_eq_integral_left ha hb]
  have hfac : (((a - 1).factorial : ℝ) * (b.factorial : ℝ)) ≠ 0 := by positivity
  field_simp [hfac]

private lemma integral_Ioo_log_linear_comb (G : ℝ → ℝ) {a₁ b₁ a₂ b₂ : ℕ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (c₁ c₂ : ℝ)
    (hG : EqOn G (fun t : ℝ ↦
      c₁ * (Real.log t ^ a₁ * Real.log (1 - t) ^ b₁ / t) +
        c₂ * (Real.log t ^ a₂ * Real.log (1 - t) ^ b₂ / t)) (Ioo 0 1)) :
    (∫ t in Ioo (0 : ℝ) 1, G t) =
      c₁ * (∫ t in Ioo (0 : ℝ) 1, Real.log t ^ a₁ * Real.log (1 - t) ^ b₁ / t) +
        c₂ * (∫ t in Ioo (0 : ℝ) 1, Real.log t ^ a₂ * Real.log (1 - t) ^ b₂ / t) := by
  have h1 := (integrableOn_log_pow_mul_log_one_sub_pow_div (a := a₁) hb₁).const_mul c₁
  have h2 := (integrableOn_log_pow_mul_log_one_sub_pow_div (a := a₂) hb₂).const_mul c₂
  rw [setIntegral_congr_fun measurableSet_Ioo hG, integral_add h1 h2, integral_const_mul,
    integral_const_mul]

end ComputablePartitionHelpers

section Section5N3

/-- Real zeta evaluation $\mathrm{Re}\,\zeta(3) = Lz(1, 2)$. -/
theorem zeta_three_eq_nielsenLz_one_two : (riemannZeta (3 : ℂ)).re = nielsenLz 1 2 := by
  rw [nielsenLz_symm 1 2, nielsenLz_two_one_eq_zeta_three]

/-- Integral representation
$\mathrm{Re}\,\zeta(3) = \frac{1}{2} \int_0^1 \frac{\log^2(1 - t)}{t}\,dt$. -/
theorem zeta_three_eq_half_integral_log_one_sub_sq :
    (riemannZeta (3 : ℂ)).re = (1 / 2 : ℝ) * ∫ t in Ioo (0 : ℝ) 1, Real.log (1 - t) ^ 2 / t := by
  rw [zeta_three_eq_nielsenLz_one_two, nielsenLz_one_two_eq_integral]; norm_num

/-- Real zeta evaluation $\mathrm{Re}\,\zeta(3) = Lz(2, 1)$. -/
theorem zeta_three_eq_nielsenLz_two_one : (riemannZeta (3 : ℂ)).re = nielsenLz 2 1 :=
  nielsenLz_two_one_eq_zeta_three.symm

/-- Integral representation $\mathrm{Re}\,\zeta(3) = \int_0^1 \frac{\log(t)\log(1 - t)}{t}\,dt$. -/
theorem zeta_three_eq_integral_log_mul_log_one_sub :
    (riemannZeta (3 : ℂ)).re = ∫ t in Ioo (0 : ℝ) 1, Real.log t * Real.log (1 - t) / t := by
  rw [zeta_three_eq_nielsenLz_two_one, nielsenLz_two_one_eq_integral]

end Section5N3

section Section5N4

/-- Exact evaluation $Lz(2, 2) = -\frac{1}{4}\mathrm{Re}\,\zeta(4)$. -/
theorem nielsenLz_two_two_eq_neg_quarter_zeta_four :
    nielsenLz 2 2 = -(1 / 4 : ℝ) * (riemannZeta (4 : ℂ)).re := by
  have hev : evalPartNumDen 2 4 = [((4, 8), [2, 2]), ((-6, 4), [4])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num
  linear_combination (1 / 2 : ℝ) * Harmonic.riemannZeta_two_re_sq

/-- Exact evaluation $\mathrm{Re}\,\zeta(4) = -Lz(3, 1)$. -/
theorem zeta_four_eq_neg_nielsenLz_three_one :
    (riemannZeta (4 : ℂ)).re = -nielsenLz 3 1 := by
  have h := nielsenLz_one_right_eq_zeta (a := 3) (by omega)
  norm_num at h; linarith

/-- Integral representation
$\mathrm{Re}\,\zeta(4) = -\frac{1}{2} \int_0^1 \frac{\log^2(t)\log(1 - t)}{t}\,dt$. -/
theorem zeta_four_eq_neg_half_integral :
    (riemannZeta (4 : ℂ)).re =
      -(1 / 2 : ℝ) * ∫ t in Ioo (0 : ℝ) 1, Real.log t ^ 2 * Real.log (1 - t) / t := by
  have h := integral_Ioo_log_div_eq_nielsenLz (a := 3) (b := 1) (by omega) (by omega)
  simp only [Nat.reduceSub, pow_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat,
    Nat.cast_one, mul_one] at h
  linarith [zeta_four_eq_neg_nielsenLz_three_one]

/-- Exact evaluation $\mathrm{Re}\,\zeta(4) = -4 Lz(2, 2)$. -/
theorem zeta_four_eq_neg_four_mul_nielsenLz_two_two :
    (riemannZeta (4 : ℂ)).re = -4 * nielsenLz 2 2 := by
  linarith [nielsenLz_two_two_eq_neg_quarter_zeta_four]

/-- Integral representation
$\mathrm{Re}\,\zeta(4) = -2 \int_0^1 \frac{\log(t)\log^2(1 - t)}{t}\,dt$. -/
theorem zeta_four_eq_neg_two_integral :
    (riemannZeta (4 : ℂ)).re =
      -2 * ∫ t in Ioo (0 : ℝ) 1, Real.log t * Real.log (1 - t) ^ 2 / t := by
  have h := integral_Ioo_log_div_eq_nielsenLz (a := 2) (b := 2) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_one] at h
  linarith [zeta_four_eq_neg_four_mul_nielsenLz_two_two]

/-- Exact evaluation $\mathrm{Re}\,\zeta(4) = -Lz(1, 3)$. -/
theorem zeta_four_eq_neg_nielsenLz_one_three :
    (riemannZeta (4 : ℂ)).re = -nielsenLz 1 3 := by
  rw [nielsenLz_symm 1 3, zeta_four_eq_neg_nielsenLz_three_one]

/-- Integral representation
$\mathrm{Re}\,\zeta(4) = -\frac{1}{6} \int_0^1 \frac{\log^3(1 - t)}{t}\,dt$. -/
theorem zeta_four_eq_neg_sixth_integral :
    (riemannZeta (4 : ℂ)).re =
      -(1 / 6 : ℝ) * ∫ t in Ioo (0 : ℝ) 1, Real.log (1 - t) ^ 3 / t := by
  have h := integral_Ioo_log_div_eq_nielsenLz (a := 1) (b := 3) (by omega) (by omega)
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, hf3] at h
  norm_num at h
  linarith [zeta_four_eq_neg_nielsenLz_one_three]

/-- Series evaluation $\mathrm{Re}\,\zeta(4) = \sum_{n=1}^\infty \frac{1}{n^4}$. -/
theorem zeta_four_eq_tsum_one_div_pow_four :
    (riemannZeta (4 : ℂ)).re = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 := by
  simpa only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    (Harmonic.tsum_one_div_nat_add_one_pow (n := 4) (by omega)).symm

/-- Composition-harmonic series evaluation
$\mathrm{Re}\,\zeta(4) = 2 \sum_{n=2}^\infty \frac{S_n^{(2)}}{n^2}$. -/
theorem zeta_four_eq_two_mul_tsum_compHarmonicSum_two :
    (riemannZeta (4 : ℂ)).re =
      2 * ∑' n : ℕ, compHarmonicSum 2 (n + 2) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
  have h := nielsenLz_eq_tsum_compHarmonicSum (a := 2) (b := 2) (by omega) (by omega)
  norm_num at h; push_cast at h ⊢; linarith [zeta_four_eq_neg_four_mul_nielsenLz_two_two]

/-- Multiple zeta evaluation $\mathrm{Re}\,\zeta(4) = 4\zeta(3, 1)$. -/
theorem zeta_four_eq_four_mul_multipleZeta_three_one :
    (riemannZeta (4 : ℂ)).re = 4 * MultipleZeta.multipleZeta [3, 1] := by
  have h := nielsenLz_eq_multipleZeta (a := 2) (b := 2) (by omega) (by omega)
  norm_num at h; linarith [zeta_four_eq_neg_four_mul_nielsenLz_two_two]

/-- Composition-harmonic series evaluation
$\mathrm{Re}\,\zeta(4) = \frac{1}{6} \sum_{n=3}^\infty \frac{S_n^{(3)}}{n}$. -/
theorem zeta_four_eq_sixth_tsum_compHarmonicSum_three :
    (riemannZeta (4 : ℂ)).re =
      (1 / 6 : ℝ) * ∑' n : ℕ, compHarmonicSum 3 (n + 3) / ((n + 3 : ℕ) : ℝ) := by
  have h := nielsenLz_eq_tsum_compHarmonicSum (a := 1) (b := 3) (by omega) (by omega)
  norm_num at h; push_cast at h ⊢; linarith [zeta_four_eq_neg_nielsenLz_one_three]

end Section5N4

section Section5N5

/-- Exact evaluation $Lz(4, 1) = \mathrm{Re}\,\zeta(5)$. -/
theorem nielsenLz_four_one_eq_zeta_five :
    nielsenLz 4 1 = (riemannZeta (5 : ℂ)).re := by
  have h := nielsenLz_one_right_eq_zeta (a := 4) (by omega); norm_num at h; exact h

/-- Exact evaluation
$Lz(3, 2) = 2\mathrm{Re}\,\zeta(5) - \mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem nielsenLz_three_two_eq :
    nielsenLz 3 2 =
      2 * (riemannZeta (5 : ℂ)).re - (riemannZeta (2 : ℂ)).re * (riemannZeta (3 : ℂ)).re := by
  have hev : evalPartNumDen 2 5 = [((-6, 6), [2, 3]), ((10, 5), [5])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- Linear combination formula
$\mathrm{Re}\,\zeta(3) = \frac{1}{\mathrm{Re}\,\zeta(2)}(2Lz(4, 1) - Lz(3, 2))$. -/
theorem zeta_three_eq_inv_zeta_two_mul_nielsenLz :
    (riemannZeta (3 : ℂ)).re =
      (1 / (riemannZeta (2 : ℂ)).re) * (2 * nielsenLz 4 1 - nielsenLz 3 2) := by
  have hz2 : (riemannZeta (2 : ℂ)).re ≠ 0 :=
    (Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)).ne'
  rw [nielsenLz_four_one_eq_zeta_five, nielsenLz_three_two_eq]
  field_simp [hz2]; ring

/-- Integral representation for Apéry's constant:
$\mathrm{Re}\,\zeta(3) = \frac{1}{2\pi^2} \int_0^1 \frac{\log^2(t)\log(1 - t)}{t}
\log\frac{t^4}{(1 - t)^3}\,dt$. -/
theorem zeta_three_eq_apery_integral :
    (riemannZeta (3 : ℂ)).re =
      (1 / (2 * Real.pi ^ 2)) *
        ∫ t in Ioo (0 : ℝ) 1,
          (Real.log t ^ 2 * Real.log (1 - t) / t) * Real.log (t ^ 4 / (1 - t) ^ 3) := by
  have hint := integral_Ioo_log_linear_comb
    (fun t : ℝ ↦ (Real.log t ^ 2 * Real.log (1 - t) / t) * Real.log (t ^ 4 / (1 - t) ^ 3))
    (a₁ := 3) (b₁ := 1) (a₂ := 2) (b₂ := 2) (by omega) (by omega) 4 (-3) fun t ht ↦ by
      dsimp only
      rw [Real.log_div (pow_pos ht.1 4).ne' (pow_pos (sub_pos.mpr ht.2) 3).ne',
        Real.log_pow, Real.log_pow]
      push_cast; ring
  have h41 := integral_Ioo_log_div_eq_nielsenLz (a := 4) (b := 1) (by omega) (by omega)
  have h32 := integral_Ioo_log_div_eq_nielsenLz (a := 3) (b := 2) (by omega) (by omega)
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  simp only [Nat.reduceSub, hf3, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.cast_one] at h41 h32
  rw [hint, h41, h32, nielsenLz_four_one_eq_zeta_five, nielsenLz_three_two_eq,
    Harmonic.riemannZeta_two_re]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

/-- Integral representation for $\mathrm{Re}\,\zeta(5)$:
$\mathrm{Re}\,\zeta(5) = \frac{1}{8} \int_0^1 \frac{\log^2(1 - t)}{t}
\left(\log^2(t) + \frac{\pi^2}{3}\right)\,dt$. -/
theorem zeta_five_eq_integral_add_pi_sq :
    (riemannZeta (5 : ℂ)).re =
      (1 / 8 : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1,
          (Real.log (1 - t) ^ 2 / t) * (Real.log t ^ 2 + Real.pi ^ 2 / 3) := by
  have hint := integral_Ioo_log_linear_comb
    (fun t : ℝ ↦ (Real.log (1 - t) ^ 2 / t) * (Real.log t ^ 2 + Real.pi ^ 2 / 3))
    (a₁ := 2) (b₁ := 2) (a₂ := 0) (b₂ := 2) (by omega) (by omega) 1 (Real.pi ^ 2 / 3)
    fun t _ ↦ by simp only [pow_zero, one_mul]; ring
  have h32 := integral_Ioo_log_div_eq_nielsenLz (a := 3) (b := 2) (by omega) (by omega)
  have h12 := integral_Ioo_log_div_eq_nielsenLz (a := 1) (b := 2) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.sub_self, Nat.factorial_zero, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat] at h32 h12
  rw [hint, h32, h12, nielsenLz_three_two_eq, ← zeta_three_eq_nielsenLz_one_two,
    Harmonic.riemannZeta_two_re]
  ring

/-- Cross-term logarithmic integral evaluation:
$\frac{1}{8} \int_0^1 \frac{\log^2(1 - t)}{t} \left(\log(t)\frac{2\pi}{\sqrt{3}}\right)\,dt =
-\frac{\pi\,\mathrm{Re}\,\zeta(4)}{8\sqrt{3}}$. -/
theorem integral_log_one_sub_sq_mul_log_t_sqrt_three :
    (1 / 8 : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1,
          (Real.log (1 - t) ^ 2 / t) * (Real.log t * (2 * Real.pi / Real.sqrt 3)) =
      -(Real.pi * (riemannZeta (4 : ℂ)).re / (8 * Real.sqrt 3)) := by
  have hint :
      (∫ t in Ioo (0 : ℝ) 1,
          (Real.log (1 - t) ^ 2 / t) * (Real.log t * (2 * Real.pi / Real.sqrt 3))) =
        (2 * Real.pi / Real.sqrt 3) *
          ∫ t in Ioo (0 : ℝ) 1, Real.log t * Real.log (1 - t) ^ 2 / t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have h22 := integral_Ioo_log_div_eq_nielsenLz (a := 2) (b := 2) (by omega) (by omega)
  simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat] at h22
  rw [hint, h22, nielsenLz_two_two_eq_neg_quarter_zeta_four]; ring

/-- Shifted logarithmic integral representation:
$\mathrm{Re}\,\zeta(5) - \frac{\pi\,\mathrm{Re}\,\zeta(4)}{8\sqrt{3}} =
\frac{1}{8} \int_0^1 \frac{\log^2(1 - t)\log^2(e^{\pi/\sqrt{3}} t)}{t}\,dt$. -/
theorem zeta_five_sub_pi_zeta_four_eq_integral :
    (riemannZeta (5 : ℂ)).re - Real.pi * (riemannZeta (4 : ℂ)).re / (8 * Real.sqrt 3) =
      (1 / 8 : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1,
          Real.log (1 - t) ^ 2 * Real.log (Real.exp (Real.pi / Real.sqrt 3) * t) ^ 2 / t := by
  have hf1 : IntegrableOn (fun t : ℝ ↦
      (Real.log (1 - t) ^ 2 / t) * (Real.log t ^ 2 + Real.pi ^ 2 / 3)) (Ioo 0 1) :=
    ((integrableOn_log_pow_mul_log_one_sub_pow_div (a := 2) (b := 2) (by omega)).fun_add
      ((integrableOn_log_pow_mul_log_one_sub_pow_div (a := 0) (b := 2) (by omega)).const_mul
        (Real.pi ^ 2 / 3))).congr_fun (fun _ _ ↦ by simp only [pow_zero, one_mul]; ring)
      measurableSet_Ioo
  have hf2 : IntegrableOn (fun t : ℝ ↦
      (Real.log (1 - t) ^ 2 / t) * (Real.log t * (2 * Real.pi / Real.sqrt 3))) (Ioo 0 1) :=
    IntegrableOn.congr_fun
      ((integrableOn_log_pow_mul_log_one_sub_pow_div (a := 1) (b := 2) (by omega)).const_mul
        (2 * Real.pi / Real.sqrt 3))
      (fun _ _ ↦ by simp only [pow_one]; ring) measurableSet_Ioo
  have heq : EqOn
      (fun t : ℝ ↦ Real.log (1 - t) ^ 2 * Real.log (Real.exp (Real.pi / Real.sqrt 3) * t) ^ 2 / t)
      (fun t : ℝ ↦ (Real.log (1 - t) ^ 2 / t) * (Real.log t ^ 2 + Real.pi ^ 2 / 3) +
        (Real.log (1 - t) ^ 2 / t) * (Real.log t * (2 * Real.pi / Real.sqrt 3))) (Ioo 0 1) := by
    intro t ht; dsimp only
    rw [Real.log_mul (Real.exp_pos _).ne' ht.1.ne', Real.log_exp]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show (Real.pi / Real.sqrt 3 + Real.log t) ^ 2 =
        Real.log t ^ 2 + Real.pi ^ 2 / 3 + Real.log t * (2 * Real.pi / Real.sqrt 3) by
      rw [add_sq, div_pow, hsq3]; ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_add hf1 hf2, mul_add,
    ← zeta_five_eq_integral_add_pi_sq, integral_log_one_sub_sq_mul_log_t_sqrt_three]
  ring

end Section5N5

section Section5N6

private def partSix1 : Nat.Partition 6 := ⟨{6}, fun {a} h ↦ by simp at h; omega, by decide⟩
private def partSix2 : Nat.Partition 6 := ⟨{2, 4}, fun {a} h ↦ by simp at h; omega, by decide⟩
private def partSix3 : Nat.Partition 6 := ⟨{3, 3}, fun {a} h ↦ by simp at h; omega, by decide⟩
private def partSix4 : Nat.Partition 6 := ⟨{2, 2, 2}, fun {a} h ↦ by simp at h; omega, by decide⟩

private lemma partSix_ne :
    partSix1 ≠ partSix2 ∧ partSix1 ≠ partSix3 ∧ partSix1 ≠ partSix4 ∧
      partSix2 ≠ partSix3 ∧ partSix2 ≠ partSix4 ∧ partSix3 ≠ partSix4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ by
    have hp := congrArg (fun X : Nat.Partition 6 ↦ (6 ∈ X.parts, 4 ∈ X.parts, 3 ∈ X.parts)) h
    simp [partSix1, partSix2, partSix3, partSix4] at hp

/-- Cardinality of restricted partitions of $6$ with parts $\ge 2$: $|\mathcal{P}_2(6)| = 4$. -/
theorem partGe_two_six_card : (partGe 2 6).card = 4 := by
  rw [card_partGe_two_eq_length]; decide

private lemma partGe_two_six_eq :
    partGe 2 6 = {partSix1, partSix2, partSix3, partSix4} := by
  have hmem : {partSix1, partSix2, partSix3, partSix4} ⊆ partGe 2 6 := by
    intro X hX; rw [mem_partGe_iff]
    rcases Finset.mem_insert.mp hX with rfl | hX
    · intro n hn; simp [partSix1] at hn; omega
    · rcases Finset.mem_insert.mp hX with rfl | hX
      · intro n hn; simp [partSix2] at hn; omega
      · rcases Finset.mem_insert.mp hX with rfl | hX
        · intro n hn; simp [partSix3] at hn; omega
        · rw [Finset.mem_singleton] at hX; subst hX; intro n hn; simp [partSix4] at hn; omega
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := partSix_ne
  have hcard : ({partSix1, partSix2, partSix3, partSix4} : Finset (Nat.Partition 6)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hmem (by rw [partGe_two_six_card, hcard])).symm

/-- Explicit enumeration of the four elements of $\mathcal{P}_2(6)$, their multiplicity vectors,
and their supports. -/
theorem partGe_two_six_supports :
    let X₁ : Nat.Partition 6 := ⟨{6}, fun {a} h ↦ by simp at h; omega, by decide⟩
    let X₂ : Nat.Partition 6 := ⟨{2, 4}, fun {a} h ↦ by simp at h; omega, by decide⟩
    let X₃ : Nat.Partition 6 := ⟨{3, 3}, fun {a} h ↦ by simp at h; omega, by decide⟩
    let X₄ : Nat.Partition 6 := ⟨{2, 2, 2}, fun {a} h ↦ by simp at h; omega, by decide⟩
    partGe 2 6 = {X₁, X₂, X₃, X₄} ∧
      (∀ i : Fin 6, (partitionEquivMultiplicity 6 X₁).1 i = ![0, 0, 0, 0, 0, 1] i) ∧
      (∀ i : Fin 6, (partitionEquivMultiplicity 6 X₂).1 i = ![0, 1, 0, 1, 0, 0] i) ∧
      (∀ i : Fin 6, (partitionEquivMultiplicity 6 X₃).1 i = ![0, 0, 2, 0, 0, 0] i) ∧
      (∀ i : Fin 6, (partitionEquivMultiplicity 6 X₄).1 i = ![0, 3, 0, 0, 0, 0] i) ∧
      partSupp X₁ = {(6, 1)} ∧ partSupp X₂ = {(2, 1), (4, 1)} ∧
      partSupp X₃ = {(3, 2)} ∧ partSupp X₄ = {(2, 3)} := by
  intro X₁ X₂ X₃ X₄
  have h1 : X₁ = partSix1 := Nat.Partition.ext rfl
  have h2 : X₂ = partSix2 := Nat.Partition.ext rfl
  have h3 : X₃ = partSix3 := Nat.Partition.ext rfl
  have h4 : X₄ = partSix4 := Nat.Partition.ext rfl
  rw [h1, h2, h3, h4]
  refine ⟨partGe_two_six_eq, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide, by decide, by decide, by decide, by decide⟩

/-- Full degree-$6$ generating polynomial identity, including the symmetric $x^2 y^4$ and
$x y^5$ terms on the left-hand side. -/
theorem eq_three_six_repaired :
    (MvPolynomial.C (nielsenLz 5 1 : ℂ) * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 +
        MvPolynomial.C (nielsenLz 4 2 : ℂ) * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (nielsenLz 3 3 : ℂ) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C (nielsenLz 2 4 : ℂ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C (nielsenLz 1 5 : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 :
          MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.C (gammaExpansionCoeff 6 1) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 6) +
        MvPolynomial.C (gammaExpansionCoeff 2 1 * gammaExpansionCoeff 4 1) *
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) *
            MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 4)) +
        MvPolynomial.C (gammaExpansionCoeff 3 2) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 3) ^ 2 +
        MvPolynomial.C (gammaExpansionCoeff 2 3) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) ^ 3 := by
  have h := sum_partGe_two_poly_eq_nielsenLz (N := 6) (by omega)
  have hrhs : (∑ j ∈ Finset.Icc 1 (6 - 1),
        MvPolynomial.C (nielsenLz (6 - j) j : ℂ) *
          MvPolynomial.X (0 : Fin 2) ^ (6 - j) * MvPolynomial.X 1 ^ j) =
      MvPolynomial.C (nielsenLz 5 1 : ℂ) * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 +
        MvPolynomial.C (nielsenLz 4 2 : ℂ) * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (nielsenLz 3 3 : ℂ) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.C (nielsenLz 2 4 : ℂ) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.C (nielsenLz 1 5 : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 := by
    rw [show Finset.Icc 1 (6 - 1) = {1, 2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  have hs1 : partSupp partSix1 = {(6, 1)} := by decide
  have hs2 : partSupp partSix2 = {(2, 1), (4, 1)} := by decide
  have hs3 : partSupp partSix3 = {(3, 2)} := by decide
  have hs4 : partSupp partSix4 = {(2, 3)} := by decide
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := partSix_ne
  have hlhs : (∑ X ∈ partGe 2 6, MvPolynomial.C (partGammaWeight X) *
        ∏ ab ∈ partSupp X,
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly ab.1)) ^ ab.2) =
      MvPolynomial.C (gammaExpansionCoeff 6 1) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 6) +
        MvPolynomial.C (gammaExpansionCoeff 2 1 * gammaExpansionCoeff 4 1) *
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) *
            MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 4)) +
        MvPolynomial.C (gammaExpansionCoeff 3 2) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 3) ^ 2 +
        MvPolynomial.C (gammaExpansionCoeff 2 3) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) ^ 3 := by
    rw [partGe_two_six_eq, Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    simp only [partGammaWeight_def, hs1, hs2, hs3, hs4, Finset.prod_singleton,
      Finset.prod_insert (by decide : (2, 1) ∉ ({(4, 1)} : Finset (ℕ × ℕ))), pow_one]
    ring
  rw [← hlhs, h, hrhs]

/-- Counterexample showing that omitting the $x^2 y^4$ and $x y^5$ terms from the degree-$6$
generating identity yields a false polynomial equality, since the $x y^5$ coefficient of the
right-hand side is $Lz(1, 5) = -\mathrm{Re}\,\zeta(6) \ne 0$. -/
theorem section5_N6_line652_counterexample :
    (MvPolynomial.C (nielsenLz 5 1 : ℂ) * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 +
        MvPolynomial.C (nielsenLz 4 2 : ℂ) * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (nielsenLz 3 3 : ℂ) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 :
          MvPolynomial (Fin 2) ℂ) ≠
      MvPolynomial.C (gammaExpansionCoeff 6 1) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 6) +
        MvPolynomial.C (gammaExpansionCoeff 2 1 * gammaExpansionCoeff 4 1) *
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) *
            MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 4)) +
        MvPolynomial.C (gammaExpansionCoeff 3 2) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 3) ^ 2 +
        MvPolynomial.C (gammaExpansionCoeff 2 3) *
          MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly 2) ^ 3 := by
  intro heq
  rw [← eq_three_six_repaired] at heq
  have hdiff : MvPolynomial.C (nielsenLz 2 4 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
        MvPolynomial.X 1 ^ 4 +
      MvPolynomial.C (nielsenLz 1 5 : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 5 = 0 := by
    linear_combination -heq
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1 + Finsupp.single 1 5)) hdiff
  have hterm1 : (MvPolynomial.C (nielsenLz 2 4 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X 1 ^ 4).coeff (Finsupp.single 0 1 + Finsupp.single 1 5) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at h0
  have hterm2 : (MvPolynomial.C (nielsenLz 1 5 : ℂ) * MvPolynomial.X (0 : Fin 2) *
      MvPolynomial.X 1 ^ 5).coeff (Finsupp.single 0 1 + Finsupp.single 1 5) =
      (nielsenLz 1 5 : ℂ) := by
    rw [show MvPolynomial.X (0 : Fin 2) = MvPolynomial.X 0 ^ 1 by simp,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  change ((MvPolynomial.C (nielsenLz 2 4 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
        MvPolynomial.X 1 ^ 4).coeff +
      (MvPolynomial.C (nielsenLz 1 5 : ℂ) * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1 ^ 5).coeff)
      (Finsupp.single 0 1 + Finsupp.single 1 5) = 0 at hcoeff
  rw [Finsupp.add_apply, hterm1, hterm2, zero_add] at hcoeff
  have h15 : nielsenLz 1 5 = -(riemannZeta (6 : ℂ)).re := by
    have h := nielsenLz_one_left_eq_zeta (b := 5) (by omega); norm_num at h; exact h
  have hpos : 0 < (riemannZeta (6 : ℂ)).re := Harmonic.riemannZeta_nat_re_pos (n := 6) (by omega)
  have hre := congrArg Complex.re hcoeff
  simp only [Complex.ofReal_re, h15, Complex.zero_re] at hre
  linarith

/-- Exact evaluation $Lz(5, 1) = -\mathrm{Re}\,\zeta(6)$. -/
theorem nielsenLz_five_one_eq_neg_zeta_six :
    nielsenLz 5 1 = -(riemannZeta (6 : ℂ)).re := by
  have h := nielsenLz_one_right_eq_zeta (a := 5) (by omega); norm_num at h; exact h

/-- Exact evaluation $Lz(4, 2) = \frac{1}{2}(\mathrm{Re}\,\zeta(3))^2 +
\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(4) - \frac{5}{2}\mathrm{Re}\,\zeta(6)$. -/
theorem nielsenLz_four_two_eq_zeta :
    nielsenLz 4 2 =
      (1 / 2 : ℝ) * (riemannZeta (3 : ℂ)).re ^ 2 +
        (riemannZeta (2 : ℂ)).re * (riemannZeta (4 : ℂ)).re -
        (5 / 2 : ℝ) * (riemannZeta (6 : ℂ)).re := by
  have hev : evalPartNumDen 2 6 = [((8, 8), [2, 4]), ((9, 18), [3, 3]), ((-15, 6), [6])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- Exact evaluation $Lz(4, 2) = \frac{1}{2}(\mathrm{Re}\,\zeta(3))^2 - \frac{\pi^6}{1260}$. -/
theorem nielsenLz_four_two_eq_pi :
    nielsenLz 4 2 = (1 / 2 : ℝ) * (riemannZeta (3 : ℂ)).re ^ 2 - Real.pi ^ 6 / 1260 := by
  rw [nielsenLz_four_two_eq_zeta, Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re,
    Harmonic.riemannZeta_six_re]
  ring

/-- Exact evaluation $Lz(3, 3) = (\mathrm{Re}\,\zeta(3))^2 +
\frac{3}{2}\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(4) - \frac{10}{3}\mathrm{Re}\,\zeta(6) -
\frac{1}{6}(\mathrm{Re}\,\zeta(2))^3$. -/
theorem nielsenLz_three_three_eq_zeta :
    nielsenLz 3 3 =
      (riemannZeta (3 : ℂ)).re ^ 2 +
        (3 / 2 : ℝ) * (riemannZeta (2 : ℂ)).re * (riemannZeta (4 : ℂ)).re -
        (10 / 3 : ℝ) * (riemannZeta (6 : ℂ)).re -
        (1 / 6 : ℝ) * (riemannZeta (2 : ℂ)).re ^ 3 := by
  have hev : evalPartNumDen 3 6 =
      [((-8, 48), [2, 2, 2]), ((12, 8), [2, 4]), ((18, 18), [3, 3]), ((-20, 6), [6])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- Exact evaluation $Lz(3, 3) = (\mathrm{Re}\,\zeta(3))^2 - \frac{23\pi^6}{15120}$. -/
theorem nielsenLz_three_three_eq_pi :
    nielsenLz 3 3 = (riemannZeta (3 : ℂ)).re ^ 2 - 23 * Real.pi ^ 6 / 15120 := by
  rw [nielsenLz_three_three_eq_zeta, Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re,
    Harmonic.riemannZeta_six_re]
  ring

/-- Integral representation for $(\mathrm{Re}\,\zeta(3))^2$:
$\int_0^1 \frac{\log^2(t)\log^2(1 - t)}{t} \log\frac{(1 - t)^{12}}{t^{23}}\,dt =
6(\mathrm{Re}\,\zeta(3))^2$. -/
theorem integral_log_sq_log_one_sub_sq_eq_six_zeta_three_sq :
    (∫ t in Ioo (0 : ℝ) 1,
        (Real.log t ^ 2 * Real.log (1 - t) ^ 2 / t) * Real.log ((1 - t) ^ 12 / t ^ 23)) =
      6 * (riemannZeta (3 : ℂ)).re ^ 2 := by
  have hint := integral_Ioo_log_linear_comb
    (fun t : ℝ ↦ (Real.log t ^ 2 * Real.log (1 - t) ^ 2 / t) * Real.log ((1 - t) ^ 12 / t ^ 23))
    (a₁ := 2) (b₁ := 3) (a₂ := 3) (b₂ := 2) (by omega) (by omega) 12 (-23) fun t ht ↦ by
      dsimp only
      rw [Real.log_div (pow_pos (sub_pos.mpr ht.2) 12).ne' (pow_pos ht.1 23).ne',
        Real.log_pow, Real.log_pow]
      push_cast; ring
  have h33 := integral_Ioo_log_div_eq_nielsenLz (a := 3) (b := 3) (by omega) (by omega)
  have h42 := integral_Ioo_log_div_eq_nielsenLz (a := 4) (b := 2) (by omega) (by omega)
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  simp only [Nat.reduceSub, Nat.factorial_two, hf3, Nat.cast_ofNat] at h33 h42
  rw [hint, h33, h42, nielsenLz_three_three_eq_pi, nielsenLz_four_two_eq_pi]; ring

end Section5N6

section Section5N7

/-- Exact evaluation $Lz(6, 1) = \mathrm{Re}\,\zeta(7)$. -/
theorem nielsenLz_six_one_eq_zeta_seven :
    nielsenLz 6 1 = (riemannZeta (7 : ℂ)).re := by
  have h := nielsenLz_one_right_eq_zeta (a := 6) (by omega); norm_num at h; exact h

/-- Exact evaluation $Lz(5, 2) = 3\mathrm{Re}\,\zeta(7) -
\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) - \mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3)$. -/
theorem nielsenLz_five_two_eq :
    nielsenLz 5 2 =
      3 * (riemannZeta (7 : ℂ)).re - (riemannZeta (2 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        (riemannZeta (4 : ℂ)).re * (riemannZeta (3 : ℂ)).re := by
  have hev : evalPartNumDen 2 7 = [((-10, 10), [2, 5]), ((-12, 12), [3, 4]), ((21, 7), [7])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- Exact evaluation $Lz(4, 3) = 5\mathrm{Re}\,\zeta(7) -
2\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) -
\frac{5}{4}\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3)$. -/
theorem nielsenLz_four_three_eq :
    nielsenLz 4 3 =
      5 * (riemannZeta (7 : ℂ)).re - 2 * (riemannZeta (2 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        (5 / 4 : ℝ) * (riemannZeta (4 : ℂ)).re * (riemannZeta (3 : ℂ)).re := by
  have hev : evalPartNumDen 3 7 =
      [((12, 24), [2, 2, 3]), ((-20, 10), [2, 5]), ((-30, 12), [3, 4]), ((35, 7), [7])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num
  linear_combination (1 / 2 : ℝ) * (riemannZeta (3 : ℂ)).re * Harmonic.riemannZeta_two_re_sq

/-- Linear combination isolating
$\frac{3}{5}\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) =
Lz(6, 1) + Lz(5, 2) - \frac{4}{5}Lz(4, 3)$. -/
theorem three_fifths_zeta_two_zeta_five_eq :
    (3 / 5 : ℝ) * (riemannZeta (2 : ℂ)).re * (riemannZeta (5 : ℂ)).re =
      nielsenLz 6 1 + nielsenLz 5 2 - (4 / 5 : ℝ) * nielsenLz 4 3 := by
  rw [nielsenLz_six_one_eq_zeta_seven, nielsenLz_five_two_eq, nielsenLz_four_three_eq]; ring

/-- Linear combination isolating
$\frac{3}{4}\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3) = Lz(6, 1) - 2Lz(5, 2) + Lz(4, 3)$. -/
theorem three_fourths_zeta_four_zeta_three_eq :
    (3 / 4 : ℝ) * (riemannZeta (4 : ℂ)).re * (riemannZeta (3 : ℂ)).re =
      nielsenLz 6 1 - 2 * nielsenLz 5 2 + nielsenLz 4 3 := by
  rw [nielsenLz_six_one_eq_zeta_seven, nielsenLz_five_two_eq, nielsenLz_four_three_eq]; ring

end Section5N7

section Section5N8

/-- Exact evaluation $Lz(7, 1) = -\mathrm{Re}\,\zeta(8)$. -/
theorem nielsenLz_seven_one_eq_neg_zeta_eight :
    nielsenLz 7 1 = -(riemannZeta (8 : ℂ)).re := by
  have h := nielsenLz_one_right_eq_zeta (a := 7) (by omega); norm_num at h; exact h

/-- Exact evaluation
$Lz(6, 2) = \mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) - \frac{\pi^8}{7560}$. -/
theorem nielsenLz_six_two_eq :
    nielsenLz 6 2 =
      (riemannZeta (3 : ℂ)).re * (riemannZeta (5 : ℂ)).re - Real.pi ^ 8 / 7560 := by
  have hev : evalPartNumDen 2 8 =
      [((12, 12), [2, 6]), ((15, 15), [3, 5]), ((16, 32), [4, 4]), ((-28, 8), [8])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num
  rw [Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re, Harmonic.riemannZeta_six_re,
    Harmonic.riemannZeta_eight_re]
  ring

/-- Exact evaluation
$Lz(5, 3) = 3\mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) -
\frac{\pi^2 (\mathrm{Re}\,\zeta(3))^2}{12} - \frac{61\pi^8}{226800}$. -/
theorem nielsenLz_five_three_eq :
    nielsenLz 5 3 =
      3 * (riemannZeta (3 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        Real.pi ^ 2 * (riemannZeta (3 : ℂ)).re ^ 2 / 12 - 61 * Real.pi ^ 8 / 226800 := by
  have hev : evalPartNumDen 3 8 =
      [((-16, 32), [2, 2, 4]), ((-18, 36), [2, 3, 3]), ((30, 12), [2, 6]), ((45, 15), [3, 5]),
        ((48, 32), [4, 4]), ((-56, 8), [8])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num
  rw [Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re, Harmonic.riemannZeta_six_re,
    Harmonic.riemannZeta_eight_re]
  ring

/-- Exact evaluation
$Lz(4, 4) = 4\mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) -
\frac{\pi^2 (\mathrm{Re}\,\zeta(3))^2}{6} - \frac{499\pi^8}{1814400}$. -/
theorem nielsenLz_four_four_eq :
    nielsenLz 4 4 =
      4 * (riemannZeta (3 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        Real.pi ^ 2 * (riemannZeta (3 : ℂ)).re ^ 2 / 6 - 499 * Real.pi ^ 8 / 1814400 := by
  have hev : evalPartNumDen 4 8 =
      [((16, 384), [2, 2, 2, 2]), ((-24, 32), [2, 2, 4]), ((-36, 36), [2, 3, 3]),
        ((40, 12), [2, 6]), ((60, 15), [3, 5]), ((68, 32), [4, 4]), ((-70, 8), [8])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num
  rw [Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re, Harmonic.riemannZeta_six_re,
    Harmonic.riemannZeta_eight_re]
  ring

end Section5N8

section Section5N9

/-- Exact evaluation $Lz(8, 1) = \mathrm{Re}\,\zeta(9)$. -/
theorem nielsenLz_eight_one_eq_zeta_nine :
    nielsenLz 8 1 = (riemannZeta (9 : ℂ)).re := by
  have h := nielsenLz_one_right_eq_zeta (a := 8) (by omega); norm_num at h; exact h

/-- Exact evaluation
$Lz(7, 2) = 4\mathrm{Re}\,\zeta(9) - \mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(7) -
\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(5) - \mathrm{Re}\,\zeta(6)\,\mathrm{Re}\,\zeta(3)$. -/
theorem nielsenLz_seven_two_eq :
    nielsenLz 7 2 =
      4 * (riemannZeta (9 : ℂ)).re - (riemannZeta (2 : ℂ)).re * (riemannZeta (7 : ℂ)).re -
        (riemannZeta (4 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        (riemannZeta (6 : ℂ)).re * (riemannZeta (3 : ℂ)).re := by
  have hev : evalPartNumDen 2 9 =
      [((-14, 14), [2, 7]), ((-18, 18), [3, 6]), ((-20, 20), [4, 5]), ((36, 9), [9])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- Expanded zeta evaluation:
$Lz(6, 3) = \frac{28}{3}\zeta(9) - 3\zeta(2)\zeta(7) - \frac{7}{2}\zeta(4)\zeta(5) -
\frac{7}{2}\zeta(6)\zeta(3) + \zeta(2)\zeta(3)\zeta(4) + \frac{1}{2}\zeta(2)^2\zeta(5) +
\frac{1}{6}\zeta(3)^3$. -/
theorem nielsenLz_six_three_eq_zeta :
    nielsenLz 6 3 =
      (28 / 3 : ℝ) * (riemannZeta (9 : ℂ)).re -
        3 * (riemannZeta (2 : ℂ)).re * (riemannZeta (7 : ℂ)).re -
        (7 / 2 : ℝ) * (riemannZeta (4 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        (7 / 2 : ℝ) * (riemannZeta (6 : ℂ)).re * (riemannZeta (3 : ℂ)).re +
        (riemannZeta (2 : ℂ)).re * (riemannZeta (3 : ℂ)).re * (riemannZeta (4 : ℂ)).re +
        (1 / 2 : ℝ) * (riemannZeta (2 : ℂ)).re ^ 2 * (riemannZeta (5 : ℂ)).re +
        (1 / 6 : ℝ) * (riemannZeta (3 : ℂ)).re ^ 3 := by
  have hev : evalPartNumDen 3 9 =
      [((20, 40), [2, 2, 5]), ((24, 24), [2, 3, 4]), ((-42, 14), [2, 7]),
        ((27, 162), [3, 3, 3]), ((-63, 18), [3, 6]), ((-70, 20), [4, 5]), ((84, 9), [9])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- $\pi$-simplified evaluation:
$Lz(6, 3) = \frac{\zeta(3)^3}{6} + \frac{28\zeta(9)}{3} - \frac{\pi^6\zeta(3)}{540} -
\frac{\pi^4\zeta(5)}{40} - \frac{\pi^2\zeta(7)}{2}$. -/
theorem nielsenLz_six_three_eq_pi :
    nielsenLz 6 3 =
      (riemannZeta (3 : ℂ)).re ^ 3 / 6 + 28 * (riemannZeta (9 : ℂ)).re / 3 -
        Real.pi ^ 6 * (riemannZeta (3 : ℂ)).re / 540 -
        Real.pi ^ 4 * (riemannZeta (5 : ℂ)).re / 40 -
        Real.pi ^ 2 * (riemannZeta (7 : ℂ)).re / 2 := by
  rw [nielsenLz_six_three_eq_zeta, Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re,
    Harmonic.riemannZeta_six_re]
  ring

/-- Expanded zeta evaluation:
$Lz(5, 4) = 14\zeta(9) - 5\zeta(2)\zeta(7) - 6\zeta(4)\zeta(5) - \frac{35}{6}\zeta(6)\zeta(3) +
\frac{5}{2}\zeta(2)\zeta(3)\zeta(4) + \zeta(2)^2\zeta(5) + \frac{1}{2}\zeta(3)^3 -
\frac{1}{6}\zeta(2)^3\zeta(3)$. -/
theorem nielsenLz_five_four_eq_zeta :
    nielsenLz 5 4 =
      14 * (riemannZeta (9 : ℂ)).re -
        5 * (riemannZeta (2 : ℂ)).re * (riemannZeta (7 : ℂ)).re -
        6 * (riemannZeta (4 : ℂ)).re * (riemannZeta (5 : ℂ)).re -
        (35 / 6 : ℝ) * (riemannZeta (6 : ℂ)).re * (riemannZeta (3 : ℂ)).re +
        (5 / 2 : ℝ) * (riemannZeta (2 : ℂ)).re * (riemannZeta (3 : ℂ)).re *
          (riemannZeta (4 : ℂ)).re +
        (riemannZeta (2 : ℂ)).re ^ 2 * (riemannZeta (5 : ℂ)).re +
        (1 / 2 : ℝ) * (riemannZeta (3 : ℂ)).re ^ 3 -
        (1 / 6 : ℝ) * (riemannZeta (2 : ℂ)).re ^ 3 * (riemannZeta (3 : ℂ)).re := by
  have hev : evalPartNumDen 4 9 =
      [((-24, 144), [2, 2, 2, 3]), ((40, 40), [2, 2, 5]), ((60, 24), [2, 3, 4]),
        ((-70, 14), [2, 7]), ((81, 162), [3, 3, 3]), ((-105, 18), [3, 6]),
        ((-120, 20), [4, 5]), ((126, 9), [9])] := rfl
  rw [nielsenLz_eval (by omega) (by omega) hev]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  norm_num; ring

/-- $\pi$-simplified evaluation:
$Lz(5, 4) = \frac{\zeta(3)^3}{2} + 14\zeta(9) - \frac{\pi^6\zeta(3)}{432} -
\frac{7\pi^4\zeta(5)}{180} - \frac{5\pi^2\zeta(7)}{6}$. -/
theorem nielsenLz_five_four_eq_pi :
    nielsenLz 5 4 =
      (riemannZeta (3 : ℂ)).re ^ 3 / 2 + 14 * (riemannZeta (9 : ℂ)).re -
        Real.pi ^ 6 * (riemannZeta (3 : ℂ)).re / 432 -
        7 * Real.pi ^ 4 * (riemannZeta (5 : ℂ)).re / 180 -
        5 * Real.pi ^ 2 * (riemannZeta (7 : ℂ)).re / 6 := by
  rw [nielsenLz_five_four_eq_zeta, Harmonic.riemannZeta_two_re, Harmonic.riemannZeta_four_re,
    Harmonic.riemannZeta_six_re]
  ring

end Section5N9

end Papers.arxiv_2101_03421
