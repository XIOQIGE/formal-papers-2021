module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen L. Petersen and
   James A. Sellers, "Partitions Associated to Class Groups of Imaginary Quadratic
   Number Fields", arXiv:2111.12031 (v1), https://arxiv.org/abs/2111.12031.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
public import Papers.arxiv_2111_12031.Defs

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import PaperLib.GroupTheory.FiniteAbelian.HillarRhea

/-!
# Finite Abelian p-Groups Associated to Partitions and Automorphism Orders

Formalization of the group-theoretic and Cohen--Lenstra automorphism claims from Sections 1, 2,
and 3 of Kathleen L. Petersen and James A. Sellers, *Partitions Associated to Class Groups of
Imaginary Quadratic Number Fields* (`arXiv:2111.12031v1`), built directly on the canonical
partition-indexed $p$-group carrier `AddCommGroup.partitionAbelianPGroup` and the Hillar--Rhea
automorphism order formula.

## Main declarations

* **Cyclicity and Extremal Isomorphisms**:
  - `Papers.arxiv_2111_12031.nonempty_addEquiv_partitionAbelianPGroup_indiscrete` and
    `Papers.arxiv_2111_12031.nonempty_addEquiv_partitionAbelianPGroup_ones`.
  - `Papers.arxiv_2111_12031.isAddCyclic_partitionAbelianPGroup_iff` and
    `Papers.arxiv_2111_12031.isAddCyclic_partitionAbelianPGroup_iff_cyclicityIndex`.
  - `Papers.arxiv_2111_12031.natCard_addAut_indiscrete` and
  `Papers.arxiv_2111_12031.natCard_addAut_ones`.
* **Exact Automorphism Order Formula via Cyclicity Index**:
  - `Papers.arxiv_2111_12031.ratCast_natCard_addAut_partitionAbelianPGroup` and
    `Papers.arxiv_2111_12031.realCast_natCard_addAut_partitionAbelianPGroup`.
* **Extremal Automorphism Orders and Attainable Maximality**:
  - `Papers.arxiv_2111_12031.natCard_addAut_pair_eq_sq` and
  `Papers.arxiv_2111_12031.natCard_addAut_pair_succ`.
  - `Papers.arxiv_2111_12031.natCard_addAut_lt_pair_eq_of_isAttainable`,
    `Papers.arxiv_2111_12031.natCard_addAut_le_pair_eq_of_isAttainable`,
    `Papers.arxiv_2111_12031.natCard_addAut_lt_pair_succ_of_isAttainable`, and
    `Papers.arxiv_2111_12031.natCard_addAut_le_pair_succ_of_isAttainable`.
* **Cohen--Lenstra Order-`p^n` Weights and Holmin et al. Asymptotic**:
  - `Papers.arxiv_2111_12031.partitionCohenLenstraProb`,
    `Papers.arxiv_2111_12031.partitionCohenLenstraProb_def`,
    `Papers.arxiv_2111_12031.partitionCohenLenstraProb_pos`,
    `Papers.arxiv_2111_12031.sum_partitionCohenLenstraProb`,
    `Papers.arxiv_2111_12031.partitionCohenLenstraProb_eq_cohenLenstraWeight_div`, and
    `Papers.arxiv_2111_12031.tendsto_partitionCohenLenstraProb_div_zpow`.
* **Concrete Witnesses**:
  - `Papers.arxiv_2111_12031.example_three_one_one` (`n = 5` non-attainable witness `(3, 1, 1)` at
  `p = 5`)
    and `Papers.arxiv_2111_12031.example_four_two` (`n = 6` witness `(4, 2)`).

## Source correspondence

* Section 1 (`AddCommGroup.partitionAbelianPGroup`,
  `Papers.arxiv_2111_12031.ratCast_natCard_addAut_partitionAbelianPGroup`,
  `Papers.arxiv_2111_12031.isAddCyclic_partitionAbelianPGroup_iff_cyclicityIndex`).
* Section 2 (`Papers.arxiv_2111_12031.partitionCohenLenstraProb`,
  `Papers.arxiv_2111_12031.partitionCohenLenstraProb_eq_cohenLenstraWeight_div`,
  `Papers.arxiv_2111_12031.ratCast_natCard_addAut_partitionAbelianPGroup`,
  `Papers.arxiv_2111_12031.realCast_natCard_addAut_partitionAbelianPGroup`,
  `Papers.arxiv_2111_12031.tendsto_partitionCohenLenstraProb_div_zpow`,
  `Papers.arxiv_2111_12031.natCard_addAut_pair_eq_sq`,
  `Papers.arxiv_2111_12031.natCard_addAut_pair_succ`,
  `Papers.arxiv_2111_12031.natCard_addAut_le_pair_eq_of_isAttainable`,
  `Papers.arxiv_2111_12031.natCard_addAut_le_pair_succ_of_isAttainable`,
  `Papers.arxiv_2111_12031.natCard_addAut_indiscrete`,
  `Papers.arxiv_2111_12031.example_three_one_one`).
* Section 3 (`Papers.arxiv_2111_12031.isAddCyclic_partitionAbelianPGroup_iff`,
  `Papers.arxiv_2111_12031.isAddCyclic_partitionAbelianPGroup_iff_cyclicityIndex`,
  `Papers.arxiv_2111_12031.nonempty_addEquiv_partitionAbelianPGroup_indiscrete`,
  `Papers.arxiv_2111_12031.nonempty_addEquiv_partitionAbelianPGroup_ones`).

## Formalization Notes

* Table discrepancy (Section 2, table of attainable partitions of $6$ in `arXiv:2111.12031v1`):
  the row for $(4, 2)$ prints $G_\lambda(p) = \mathbb{Z}/p^2\mathbb{Z} \times
  \mathbb{Z}/p^2\mathbb{Z}$ instead of $\mathbb{Z}/p^4\mathbb{Z} \times
  \mathbb{Z}/p^2\mathbb{Z}$ (`Papers.arxiv_2111_12031.example_four_two`).
-/

@[expose] public section

namespace Papers.arxiv_2111_12031

open Nat.Partition AddCommGroup PaperLib.AddCommGroup PaperLib.NumberTheory.CohenLenstra

/-! ### 1. Structural equivalences and cyclicity characterization -/

private def piZModPowEquivOfEq {p : ℕ} {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    (∀ i : Fin l₁.length, ZMod (p ^ l₁.get i)) ≃+ ∀ i : Fin l₂.length, ZMod (p ^ l₂[i]) := by
  subst h; exact AddEquiv.refl _

private def partitionAbelianPGroupEquivOfSortedParts {p n : ℕ} {lam : n.Partition}
    {l : List ℕ} (hl : (sortedParts lam) = l) :
    partitionAbelianPGroup p lam ≃+ ∀ i : Fin l.length, ZMod (p ^ l[i]) :=
  piZModPowEquivOfEq ((sortedParts_def lam).symm.trans hl)

private def addEquivOfSubsingleton {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] [Subsingleton B] : A ≃+ B where
  toFun _ := 0; invFun _ := 0; left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _; map_add' _ _ := Subsingleton.elim _ _

private def piFinTwoZModEquiv (p a b : ℕ) :
    (∀ i : Fin ([a, b] : List ℕ).length, ZMod (p ^ ([a, b] : List ℕ)[i])) ≃+
      ZMod (p ^ a) × ZMod (p ^ b) where
  toFun f := (f ⟨0, Nat.zero_lt_succ 1⟩, f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  invFun x i := match i with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl; map_add' _ _ := rfl

private def piFinThreeZModEquiv (p a b c : ℕ) :
    (∀ i : Fin ([a, b, c] : List ℕ).length, ZMod (p ^ ([a, b, c] : List ℕ)[i])) ≃+
      ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c) where
  toFun f := (f ⟨0, Nat.zero_lt_succ 2⟩, f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,
    f ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩)
  invFun x i := match i with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2.1 | ⟨2, _⟩ => x.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl; map_add' _ _ := rfl

/-- The canonical `p`-group attached to the coarsest partition `(n)` is additively isomorphic
to `ZMod (p ^ n)`. -/
theorem nonempty_addEquiv_partitionAbelianPGroup_indiscrete (p n : ℕ) :
    Nonempty (partitionAbelianPGroup p (Nat.Partition.indiscrete n) ≃+ ZMod (p ^ n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have e1 := partitionAbelianPGroupEquivOfSortedParts (p := p)
      (sortedParts_zero (Nat.Partition.indiscrete 0))
    have hsub1 : Subsingleton (∀ i : Fin ([] : List ℕ).length, ZMod (p ^ ([] : List ℕ)[i])) :=
      ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    have hsub2 : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; exact inferInstance
    exact ⟨e1.trans (@addEquivOfSubsingleton _ _ _ _ hsub1 hsub2)⟩
  · have e1 := partitionAbelianPGroupEquivOfSortedParts (p := p)
      (sortedParts_indiscrete hn)
    let e2 : (∀ i : Fin ([n] : List ℕ).length, ZMod (p ^ ([n] : List ℕ)[i])) ≃+ ZMod (p ^ n) :=
      { toFun := fun f ↦ f ⟨0, Nat.zero_lt_succ 0⟩
        invFun := fun z i ↦ match i with | ⟨0, _⟩ => z
        left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨e1.trans e2⟩

/-- The canonical `p`-group attached to the finest partition `(1ⁿ)` is additively isomorphic
to `(Fin n → ZMod p)`. -/
theorem nonempty_addEquiv_partitionAbelianPGroup_ones (p n : ℕ) :
    Nonempty (partitionAbelianPGroup p (TauCeti.Nat.Partition.ones n) ≃+ (Fin n → ZMod p)) := by
  have e1 := partitionAbelianPGroupEquivOfSortedParts (p := p) (sortedParts_ones n)
  let e2 : (∀ i : Fin (List.replicate n 1).length,
      ZMod (p ^ (List.replicate n 1)[i])) ≃+ (Fin n → ZMod p) :=
    (AddEquiv.piCongrRight fun i ↦
      (ZMod.ringEquivCongr (by simp [pow_one])).toAddEquiv).trans
      (RingEquiv.piCongrLeft' (fun _ : Fin (List.replicate n 1).length ↦ ZMod p)
        (finCongr (List.length_replicate))).toAddEquiv
  exact ⟨e1.trans e2⟩

/-- For a prime `p`, `partitionAbelianPGroup p lam` is cyclic if and only if `lam` is the
coarsest partition `Nat.Partition.indiscrete n`. -/
theorem isAddCyclic_partitionAbelianPGroup_iff {p n : ℕ} (hp : p.Prime) (lam : n.Partition) :
    IsAddCyclic (partitionAbelianPGroup p lam) ↔ lam = Nat.Partition.indiscrete n := by
  constructor
  · intro hcyc; have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨eInd⟩ := nonempty_addEquiv_partitionAbelianPGroup_indiscrete p n
    have eZ : ZMod (p ^ n) ≃+ partitionAbelianPGroup p lam := by
      rw [← natCard_partitionAbelianPGroup hp lam]; exact zmodAddCyclicAddEquiv hcyc
    have hsig := (nonempty_addEquiv_partitionAbelianPGroup_iff hp).mp ⟨eZ.symm.trans eInd.symm⟩
    exact eq_of_heq (Sigma.mk.inj hsig).2
  · rintro rfl; obtain ⟨eInd⟩ := nonempty_addEquiv_partitionAbelianPGroup_indiscrete p n
    exact eInd.isAddCyclic.mpr inferInstance

/-- For a prime `p`, `partitionAbelianPGroup p lam` is cyclic if and only if its cyclicity
index equals `n`. -/
theorem isAddCyclic_partitionAbelianPGroup_iff_cyclicityIndex {p n : ℕ} (hp : p.Prime)
    (lam : n.Partition) : IsAddCyclic (partitionAbelianPGroup p lam) ↔ (cyclicityIndex lam) = n :=
  (isAddCyclic_partitionAbelianPGroup_iff hp lam).trans
    (cyclicityIndex_eq_self_iff lam).symm

/-- For a prime `p` and `1 ≤ n`, the cyclic `p`-group `partitionAbelianPGroup p (indiscrete n)`
has `p ^ (n - 1) * (p - 1)` automorphisms. -/
theorem natCard_addAut_indiscrete {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card (AddAut (partitionAbelianPGroup p (Nat.Partition.indiscrete n))) =
      p ^ (n - 1) * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcyc : IsAddCyclic (partitionAbelianPGroup p (Nat.Partition.indiscrete n)) :=
    (isAddCyclic_partitionAbelianPGroup_iff hp _).mpr rfl
  rw [IsAddCyclic.card_addAut, natCard_partitionAbelianPGroup hp, Nat.totient_prime_pow hp hn]

/-- For a prime `p` and `n : ℕ`, the elementary abelian `p`-group
`partitionAbelianPGroup p (ones n)` has `∏ k : Fin n, (p ^ n - p ^ k.1)` automorphisms. -/
theorem natCard_addAut_ones {p n : ℕ} (hp : p.Prime) :
    Nat.card (AddAut (partitionAbelianPGroup p (TauCeti.Nat.Partition.ones n))) =
      ∏ k : Fin n, (p ^ n - p ^ k.1) := by
  obtain ⟨e⟩ := nonempty_addEquiv_partitionAbelianPGroup_ones p n
  rw [Nat.card_congr (AddAut.congr e).toEquiv, card_addAut_fin_pi_zmod_prime hp]

/-! ### 2. Exact automorphism order formula via cyclicity index -/

private lemma sum_hillarRheaMaxIdx_eq_sum_add_one_sub_minIdx {r : ℕ} (e : Fin r → ℕ) :
    ∑ k : Fin r, hillarRheaMaxIdx e k = ∑ i : Fin r, (r + 1 - hillarRheaMinIdx e i) := by
  simp_rw [hillarRheaMaxIdx_def, add_one_sub_hillarRheaMinIdx_eq_card_filter_le,
    Finset.card_filter]
  exact Finset.sum_comm

private lemma sum_mul_sub_max_add_sub_min_eq {r : ℕ} {e : Fin r → ℕ} (he : Monotone e) :
    (∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j) +
        ∑ i : Fin r, e i * (r + 1 - hillarRheaMinIdx e i)) =
      ∑ k : Fin r, (2 * (r - 1 - k.1) + 1) * e k := by
  have h1 : (∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j)) =
      ∑ k : Fin r, ∑ l : Fin r, if e l < e k then e l else 0 := by
    simp_rw [sub_hillarRheaMaxIdx_eq_card_filter_lt, Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have h2 : (∑ i : Fin r, e i * (r + 1 - hillarRheaMinIdx e i)) =
      ∑ k : Fin r, ∑ l : Fin r, if e k ≤ e l then e k else 0 := by
    simp_rw [add_one_sub_hillarRheaMinIdx_eq_card_filter_le, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hL : (∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j) +
      ∑ i : Fin r, e i * (r + 1 - hillarRheaMinIdx e i)) =
      ∑ k : Fin r, ∑ l : Fin r, min (e l) (e k) := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlt : e l < e k
    · simp [hlt, show ¬ e k ≤ e l by omega, min_eq_left hlt.le]
    · have hle : e k ≤ e l := not_lt.mp hlt; simp [hlt, hle]
  have hsplit : (∑ k : Fin r, ∑ l : Fin r, min (e l) (e k)) =
      (∑ k : Fin r, ∑ l : Fin r, if l.1 < k.1 then e l else 0) +
        ∑ k : Fin r, ∑ l : Fin r, if k.1 ≤ l.1 then e k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l.1 < k.1
    · simp [hlk, show ¬ k.1 ≤ l.1 by omega, min_eq_left (he (Fin.le_def.mpr hlk.le))]
    · have hkl : k.1 ≤ l.1 := by omega
      simp [hlk, hkl, min_eq_right (he (Fin.le_def.mpr hkl))]
  have hfirst : (∑ k : Fin r, ∑ l : Fin r, if l.1 < k.1 then e l else 0) =
      ∑ k : Fin r, (r - 1 - k.1) * e k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : (Finset.univ.filter fun l : Fin r ↦ k.1 < l.1) = Finset.Ioi k := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      exact Fin.lt_def
    rw [← Finset.sum_filter, hset, Finset.sum_const, smul_eq_mul, Fin.card_Ioi]
  have hsecond : (∑ k : Fin r, ∑ l : Fin r, if k.1 ≤ l.1 then e k else 0) =
      ∑ k : Fin r, (r - k.1) * e k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : (Finset.univ.filter fun l : Fin r ↦ k.1 ≤ l.1) = Finset.Ici k := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      exact Fin.le_def
    rw [← Finset.sum_filter, hset, Finset.sum_const, smul_eq_mul, Fin.card_Ici]
  rw [hL, hsplit, hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < r := k.isLt
  rw [← add_mul, show (r - 1 - k.1) + (r - k.1) = 2 * (r - 1 - k.1) + 1 by omega]

private lemma hillarRhea_total_exponent_eq {n : ℕ} (lam : n.Partition) :
    let l := (sortedParts lam)
    let r := l.length
    let e : Fin r → ℕ := fun k ↦ l[k.rev]
    ((∑ k : Fin r, hillarRheaMaxIdx e k +
        ∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j) +
        ∑ i : Fin r, (e i - 1) * (r + 1 - hillarRheaMinIdx e i) : ℕ) : ℤ) =
      2 * (n : ℤ) - (cyclicityIndex lam) := by
  intro l r e
  have he : Monotone e := fun k₁ k₂ hk ↦
    (sortedParts_antitone lam) (Fin.rev_le_rev.mpr hk)
  have he_pos : ∀ k : Fin r, 1 ≤ e k := fun k ↦
    pos_of_mem_sortedParts (List.getElem_mem _)
  set A : ℤ := ∑ k : Fin r, (hillarRheaMaxIdx e k : ℤ)
  set B : ℤ := ∑ j : Fin r, (e j : ℤ) * ((r - hillarRheaMaxIdx e j : ℕ) : ℤ)
  set C : ℤ := ∑ i : Fin r, (e i : ℤ) * ((r + 1 - hillarRheaMinIdx e i : ℕ) : ℤ)
  set D : ℤ := ∑ i : Fin r, ((r + 1 - hillarRheaMinIdx e i : ℕ) : ℤ)
  set E : ℤ := ∑ k : Fin r, (2 * ((r - 1 - k.1 : ℕ) : ℤ) + 1) * (e k : ℤ)
  have hcancel : A = D := by
    dsimp only [A, D]; exact_mod_cast sum_hillarRheaMaxIdx_eq_sum_add_one_sub_minIdx e
  have hmid : B + C = E := by
    have hZ := congrArg ((↑) : ℕ → ℤ) (sum_mul_sub_max_add_sub_min_eq he)
    push_cast at hZ; exact hZ
  have h3 : (∑ i : Fin r, ((e i - 1 : ℕ) : ℤ) * ((r + 1 - hillarRheaMinIdx e i : ℕ) : ℤ)) =
      C - D := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (he_pos i), Nat.cast_one, sub_mul, one_mul]
  have hcast :
      ((∑ k : Fin r, hillarRheaMaxIdx e k + ∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j) +
          ∑ i : Fin r, (e i - 1) * (r + 1 - hillarRheaMinIdx e i) : ℕ) : ℤ) = E := by
    push_cast; change A + B + _ = E; rw [h3]; linarith [hcancel, hmid]
  have hrev : E = ∑ i : Fin r, (2 * (i : ℤ) + 1) * (l[i] : ℤ) := by
    dsimp only [E]
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin r ↦ (2 * (i : ℤ) + 1) * (l[i] : ℤ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 < r := k.isLt
    have hs1 : ((r - 1 - k.1 : ℕ) : ℤ) = (r : ℤ) - 1 - k.1 := by omega
    have hs2 : ((k.rev : ℕ) : ℤ) = (r : ℤ) - 1 - k.1 := by rw [Fin.val_rev]; omega
    simp only [Fin.revPerm_apply, Fin.getElem_fin, e, hs1, hs2]
  rw [hcast, hrev, cyclicityIndex_eq_sub_two_mul_sum]
  have hsum_l : (∑ i : Fin r, (l[i] : ℤ)) = (n : ℤ) := by
    exact_mod_cast (Fin.sum_univ_getElem l).trans (sum_sortedParts lam)
  have hsplit : (∑ i : Fin r, (2 * (i : ℤ) + 1) * (l[i] : ℤ)) =
      2 * (∑ i : Fin r, (i : ℤ) * (l[i] : ℤ)) + ∑ i : Fin r, (l[i] : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hsum_l]; ring

private lemma prod_one_sub_inv_pow_hillarRhea_eq {p n : ℕ} (lam : n.Partition) :
    let l := (sortedParts lam)
    let r := l.length
    let e : Fin r → ℕ := fun k ↦ l[k.rev]
    (∏ k : Fin r, (1 - (p : ℚ)⁻¹ ^ (hillarRheaMaxIdx e k - k.1))) =
      ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v),
        (1 - (p : ℚ)⁻¹ ^ j) := by
  intro l r e
  have he : Monotone e := fun k₁ k₂ hk ↦
    (sortedParts_antitone lam) (Fin.rev_le_rev.mpr hk)
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Fin r)), e k ∈ lam.parts.toFinset := by
    intro k _
    rw [Multiset.mem_toFinset, ← (coe_sortedParts lam), Multiset.mem_coe]
    exact List.getElem_mem _
  rw [← Finset.prod_fiberwise_of_maps_to (g := e) hmaps]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_l : v ∈ l := by
    rw [← Multiset.mem_coe, (coe_sortedParts lam)]
    exact Multiset.mem_toFinset.mp hv
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hv_l
  let k₀ : Fin r := ⟨r - 1 - i₀, by omega⟩
  have hk₀_eq : e k₀ = v := by
    have hrev : k₀.rev = ⟨i₀, hi₀_lt⟩ := Fin.ext (by
      rw [Fin.val_rev]; change r - (r - 1 - i₀ + 1) = i₀; omega)
    exact (congrArg (fun j : Fin r ↦ l[j]) hrev).trans hi₀_eq
  let c := hillarRheaMinIdx e k₀
  let d := hillarRheaMaxIdx e k₀
  have hc1 : 1 ≤ c := one_le_hillarRheaMinIdx e k₀
  have hcd : c ≤ d := hillarRheaMinIdx_le_hillarRheaMaxIdx_of_monotone he k₀
  have hdr : d ≤ r := hillarRheaMaxIdx_le e k₀
  have hfiber_iff : ∀ k : Fin r, e k = v ↔ c ≤ k.1 + 1 ∧ k.1 + 1 ≤ d := fun k ↦ by
    rw [← hk₀_eq]
    exact eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx he k₀ k
  have hcount_eq : lam.parts.count v = d + 1 - c := by
    have hcard_l : (Finset.univ.filter fun i : Fin r ↦ l[i] = v).card = l.count v := by
      rw [Finset.card_filter]
      have hind : ∀ m : List ℕ, (∑ i : Fin m.length, if m[i] = v then 1 else 0) = m.count v := by
        intro m; induction m with
        | nil => simp
        | cons a t ih =>
          change (∑ i : Fin (t.length + 1), if (a :: t)[i.1] = v then 1 else 0) = (a :: t).count v
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
            List.getElem_cons_succ, List.count_cons, beq_iff_eq]
          change (if a = v then 1 else 0) + (∑ i : Fin t.length, if t[i] = v then 1 else 0) = _
          rw [ih]; split_ifs <;> omega
      exact hind l
    have hcard1 : (Finset.univ.filter fun k : Fin r ↦ e k = v).card = lam.parts.count v := by
      have heq : (Finset.univ.filter fun k : Fin r ↦ e k = v).card =
          (Finset.univ.filter fun i : Fin r ↦ l[i] = v).card :=
        Finset.card_bij (fun k _ ↦ k.rev)
          (fun _ hk ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk)
          (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
          (fun i hi ↦ ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (congrArg (fun j : Fin r ↦ l[j]) (Fin.rev_rev i)).trans
              (Finset.mem_filter.mp hi).2⟩, Fin.rev_rev i⟩)
      rw [heq, hcard_l, ← Multiset.coe_count, (coe_sortedParts lam)]
    have hcard2 : (Finset.univ.filter fun k : Fin r ↦ e k = v).card =
        (Finset.Ico (c - 1) d).card :=
      Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ico.mpr
          (by have h := (hfiber_iff k).mp (Finset.mem_filter.mp hk).2; omega))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_Ico] at hm; omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hfiber_iff _).mpr
            (by rw [Finset.mem_Ico] at hm; dsimp only; omega)⟩, rfl⟩)
    rw [← hcard1, hcard2, Nat.card_Ico]; omega
  rw [hcount_eq]
  refine Finset.prod_bij (fun k _ ↦ d - k.1)
    (fun k hk ↦ Finset.mem_Icc.mpr
      (by have h := (hfiber_iff k).mp (Finset.mem_filter.mp hk).2; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
      have h1 := (hfiber_iff k₁).mp (Finset.mem_filter.mp hk₁).2
      have h2 := (hfiber_iff k₂).mp (Finset.mem_filter.mp hk₂).2; omega))
    (fun j hj ↦ ⟨⟨d - j, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hfiber_iff _).mpr
        (by rw [Finset.mem_Icc] at hj; dsimp only; omega)⟩,
      by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
    (fun k hk ↦ by
      rw [hillarRheaMaxIdx_eq_of_eq e ((Finset.mem_filter.mp hk).2.trans hk₀_eq.symm)])

/-- **Exact automorphism group order formula in terms of the cyclicity index**: for every prime `p`
and every partition `lam : n.Partition` (including `n = 0`),
`|Aut(G_λ(p))| = p ^ (2n - c(λ)) ∏_{v ∈ λ} ∏_{j=1}^{m_v} (1 - p^{-j})` in `ℚ`. -/
theorem ratCast_natCard_addAut_partitionAbelianPGroup {p n : ℕ} (hp : p.Prime)
    (lam : n.Partition) :
    (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℚ) =
      (p : ℚ) ^ (2 * (n : ℤ) - (cyclicityIndex lam)) *
        ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v),
          (1 - (p : ℚ)⁻¹ ^ j) := by
  let l := (sortedParts lam); let r := l.length; let e : Fin r → ℕ := fun k ↦ l[k.rev]
  have he : Monotone e := fun k₁ k₂ hk ↦ (sortedParts_antitone lam) (Fin.rev_le_rev.mpr hk)
  have he_pos : ∀ k : Fin r, 1 ≤ e k := fun k ↦ pos_of_mem_sortedParts (List.getElem_mem _)
  let e1 : partitionAbelianPGroup p lam ≃+ ∀ i : Fin r, ZMod (p ^ l[i]) :=
    partitionAbelianPGroupEquivOfSortedParts (p := p) rfl
  let e2 : (∀ i : Fin r, ZMod (p ^ l[i])) ≃+ ∀ k : Fin r, ZMod (p ^ e k) :=
    (RingEquiv.piCongrLeft' (fun i : Fin r ↦ ZMod (p ^ l[i])) Fin.revPerm).toAddEquiv
  rw [Nat.card_congr (AddAut.congr (e1.trans e2)).toEquiv,
    card_addAut_pi_zmod_prime_pow_hillarRhea hp he he_pos]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hterm : ∀ k : Fin r, ((p ^ hillarRheaMaxIdx e k - p ^ k.1 : ℕ) : ℚ) =
      (p : ℚ) ^ hillarRheaMaxIdx e k * (1 - (p : ℚ)⁻¹ ^ (hillarRheaMaxIdx e k - k.1)) := fun k ↦ by
    have hkd : k.1 + 1 ≤ hillarRheaMaxIdx e k := le_hillarRheaMaxIdx_of_monotone he k
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega))]
    push_cast; rw [mul_sub, mul_one, inv_pow, ← pow_sub₀ (p : ℚ) hp_ne (by omega)]
    congr 2; omega
  push_cast
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ((p : ℚ) ^ (∑ x : Fin r, hillarRheaMaxIdx e x) *
      ∏ x : Fin r, (1 - (p : ℚ)⁻¹ ^ (hillarRheaMaxIdx e x - x.1))) *
      (p : ℚ) ^ (∑ x : Fin r, e x * (r - hillarRheaMaxIdx e x)) *
      (p : ℚ) ^ (∑ x : Fin r, (e x - 1) * (r + 1 - hillarRheaMinIdx e x)) =
      (p : ℚ) ^ (∑ k : Fin r, hillarRheaMaxIdx e k +
        ∑ j : Fin r, e j * (r - hillarRheaMaxIdx e j) +
        ∑ i : Fin r, (e i - 1) * (r + 1 - hillarRheaMinIdx e i)) *
        ∏ x : Fin r, (1 - (p : ℚ)⁻¹ ^ (hillarRheaMaxIdx e x - x.1)) by
      rw [pow_add, pow_add]; ring,
    ← zpow_natCast (p : ℚ), hillarRhea_total_exponent_eq lam,
    prod_one_sub_inv_pow_hillarRhea_eq lam]

/-- Real-valued form of `ratCast_natCard_addAut_partitionAbelianPGroup`. -/
theorem realCast_natCard_addAut_partitionAbelianPGroup {p n : ℕ} (hp : p.Prime)
    (lam : n.Partition) :
    (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℝ) =
      (p : ℝ) ^ (2 * (n : ℤ) - (cyclicityIndex lam)) *
        ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v),
          (1 - (p : ℝ)⁻¹ ^ j) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (ratCast_natCard_addAut_partitionAbelianPGroup hp lam)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_zpow, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_one, Rat.cast_pow, Rat.cast_inv] using hq

/-! ### 3. Extremal automorphism orders and maximality among attainable partitions -/

private noncomputable def autEulerFactor (p : ℕ) {n : ℕ} (lam : n.Partition) : ℚ :=
  ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v), (1 - (p : ℚ)⁻¹ ^ j)

private lemma one_sub_inv_pow_pos {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    (0 : ℚ) < 1 - (p : ℚ)⁻¹ ^ j := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  linarith [pow_lt_one₀ (inv_nonneg.mpr (by positivity))
    (inv_lt_one_of_one_lt₀ hp1) (by omega : j ≠ 0)]

private lemma one_sub_inv_pos {p : ℕ} (hp : p.Prime) : (0 : ℚ) < 1 - (p : ℚ)⁻¹ := by
  simpa only [pow_one] using one_sub_inv_pow_pos hp le_rfl

private lemma one_sub_inv_pow_lt_one {p j : ℕ} (hp : p.Prime) : 1 - (p : ℚ)⁻¹ ^ j < 1 := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  linarith [pow_pos (inv_pos.mpr hp_pos) j]

private lemma prod_Icc_pos {p m : ℕ} (hp : p.Prime) :
    0 < ∏ j ∈ Finset.Icc 1 m, (1 - (p : ℚ)⁻¹ ^ j) :=
  Finset.prod_pos fun _ hj ↦ one_sub_inv_pow_pos hp (Finset.mem_Icc.mp hj).1

private lemma prod_Icc_le_one {p m : ℕ} (hp : p.Prime) :
    ∏ j ∈ Finset.Icc 1 m, (1 - (p : ℚ)⁻¹ ^ j) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ hj ↦ (one_sub_inv_pow_pos hp (Finset.mem_Icc.mp hj).1).le)
    fun _ _ ↦ (one_sub_inv_pow_lt_one hp).le

private lemma prod_Icc_le_one_sub_inv {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Icc 1 m, (1 - (p : ℚ)⁻¹ ^ j) ≤ 1 - (p : ℚ)⁻¹ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩), pow_one]
  exact mul_le_of_le_one_right (one_sub_inv_pos hp).le
    (Finset.prod_le_one₀ (fun _ hj ↦ (one_sub_inv_pow_pos hp
        (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1).le)
      fun _ _ ↦ (one_sub_inv_pow_lt_one hp).le)

private lemma prod_Icc_le_one_sub_inv_mul_sq {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    ∏ j ∈ Finset.Icc 1 m, (1 - (p : ℚ)⁻¹ ^ j) ≤ (1 - (p : ℚ)⁻¹) * (1 - (p : ℚ)⁻¹ ^ 2) := by
  have hmem2 : 2 ∈ (Finset.Icc 1 m).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, hm⟩⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
    ← Finset.mul_prod_erase _ _ hmem2, pow_one, ← mul_assoc]
  have hrem : (∏ j ∈ ((Finset.Icc 1 m).erase 1).erase 2, (1 - (p : ℚ)⁻¹ ^ j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ hj ↦ (one_sub_inv_pow_pos hp (Finset.mem_Icc.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1).le)
      fun _ _ ↦ (one_sub_inv_pow_lt_one hp).le
  exact mul_le_of_le_one_right
    (mul_nonneg (one_sub_inv_pos hp).le (one_sub_inv_pow_pos hp (j := 2) (by decide)).le) hrem

private lemma prod_Icc_sub_le_mem {p n : ℕ} (hp : p.Prime) (s : Finset ℕ) (lam : n.Partition)
    {a : ℕ} (ha : a ∈ s) :
    (∏ x ∈ s, ∏ j ∈ Finset.Icc 1 (lam.parts.count x), (1 - (p : ℚ)⁻¹ ^ j)) ≤
      ∏ j ∈ Finset.Icc 1 (lam.parts.count a), (1 - (p : ℚ)⁻¹ ^ j) := by
  rw [← Finset.mul_prod_erase _ _ ha]
  exact mul_le_of_le_one_right (prod_Icc_pos hp).le
    (Finset.prod_le_one₀ (fun _ _ ↦ (prod_Icc_pos hp).le) fun _ _ ↦ prod_Icc_le_one hp)

private lemma prod_Icc_sub_le_mul_two {p n : ℕ} (hp : p.Prime) (s : Finset ℕ) (lam : n.Partition)
    {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (∏ x ∈ s, ∏ j ∈ Finset.Icc 1 (lam.parts.count x), (1 - (p : ℚ)⁻¹ ^ j)) ≤
      (∏ j ∈ Finset.Icc 1 (lam.parts.count a), (1 - (p : ℚ)⁻¹ ^ j)) *
        ∏ j ∈ Finset.Icc 1 (lam.parts.count b), (1 - (p : ℚ)⁻¹ ^ j) := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb', ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (prod_Icc_pos hp).le (prod_Icc_pos hp).le)
    (Finset.prod_le_one₀ (fun _ _ ↦ (prod_Icc_pos hp).le) fun _ _ ↦ prod_Icc_le_one hp)

private lemma autEulerFactor_le_one_sub_inv {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (lam : n.Partition) : autEulerFactor p lam ≤ 1 - (p : ℚ)⁻¹ := by
  have h0 : lam.parts ≠ 0 := fun h ↦ by
    have hsum := lam.parts_sum; rw [h, Multiset.sum_zero] at hsum; omega
  obtain ⟨v₀, hv₀⟩ := Multiset.exists_mem_of_ne_zero h0
  have hv₀' := Multiset.mem_toFinset.mpr hv₀
  exact (prod_Icc_sub_le_mem hp lam.parts.toFinset lam hv₀').trans
    (prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr hv₀))

private lemma autEulerFactor_le_sq_of_two_le_card {p n : ℕ} (hp : p.Prime)
    {lam : n.Partition} (hcard : 2 ≤ lam.parts.toFinset.card) :
    autEulerFactor p lam ≤ (1 - (p : ℚ)⁻¹) ^ 2 := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < lam.parts.toFinset.card)
  have h12 := prod_Icc_sub_le_mul_two hp lam.parts.toFinset lam hv₁ hv₂ hne
  have hp1 := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv₁))
  have hp2 := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv₂))
  exact h12.trans (by
    simpa only [sq] using mul_le_mul hp1 hp2 (prod_Icc_pos hp).le (one_sub_inv_pos hp).le)

private lemma autEulerFactor_lt_sq_of_three_le_length {p n : ℕ} (hp : p.Prime)
    {lam : n.Partition} (hlen : 3 ≤ (sortedParts lam).length)
    (hcard : 2 ≤ lam.parts.toFinset.card) :
    autEulerFactor p lam < (1 - (p : ℚ)⁻¹) ^ 2 := by
  have hsum_cnt : ∑ v ∈ lam.parts.toFinset, lam.parts.count v = (sortedParts lam).length := by
    rw [(length_sortedParts lam)]; exact Multiset.toFinset_sum_count_eq lam.parts
  by_cases hcard3 : 3 ≤ lam.parts.toFinset.card
  · obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < lam.parts.toFinset.card)
    obtain ⟨v₂, hv₂', v₃, hv₃', h23⟩ := Finset.one_lt_card.mp
      (by rw [Finset.card_erase_of_mem hv₁]; omega : 1 < (lam.parts.toFinset.erase v₁).card)
    have h12_erase : ∏ x ∈ lam.parts.toFinset.erase v₁,
        ∏ j ∈ Finset.Icc 1 (lam.parts.count x), (1 - (p : ℚ)⁻¹ ^ j) ≤ (1 - (p : ℚ)⁻¹) ^ 2 := by
      have hp2 := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hv₂')))
      have hp3 := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hv₃')))
      exact (prod_Icc_sub_le_mul_two hp (lam.parts.toFinset.erase v₁) lam hv₂' hv₃' h23).trans (by
        simpa only [sq] using mul_le_mul hp2 hp3 (prod_Icc_pos hp).le (one_sub_inv_pos hp).le)
    rw [autEulerFactor, ← Finset.mul_prod_erase _ _ hv₁]
    have hp1 := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv₁))
    have hle3 : (∏ j ∈ Finset.Icc 1 (lam.parts.count v₁), (1 - (p : ℚ)⁻¹ ^ j)) *
        (∏ x ∈ lam.parts.toFinset.erase v₁,
          ∏ j ∈ Finset.Icc 1 (lam.parts.count x), (1 - (p : ℚ)⁻¹ ^ j)) ≤ (1 - (p : ℚ)⁻¹) ^ 3 := by
      simpa only [pow_succ, mul_comm] using mul_le_mul hp1 h12_erase
        (Finset.prod_nonneg fun _ _ ↦ (prod_Icc_pos hp).le) (one_sub_inv_pos hp).le
    have hpos_sq : 0 < (1 - (p : ℚ)⁻¹) ^ 2 := sq_pos_of_pos (one_sub_inv_pos hp)
    have hp1_lt : 1 - (p : ℚ)⁻¹ < 1 := by
      simpa only [pow_one] using one_sub_inv_pow_lt_one hp (j := 1)
    have hcube : (1 - (p : ℚ)⁻¹) ^ 3 < (1 - (p : ℚ)⁻¹) ^ 2 := by rw [pow_succ]; nlinarith
    exact hle3.trans_lt hcube
  · have hcard2 : lam.parts.toFinset.card = 2 := by omega
    obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < lam.parts.toFinset.card)
    have hex_ge : ∃ v ∈ lam.parts.toFinset, 2 ≤ lam.parts.count v := by
      by_contra! hlt
      have hle_sum : ∑ v ∈ lam.parts.toFinset, lam.parts.count v ≤
          ∑ v ∈ lam.parts.toFinset, 1 := Finset.sum_le_sum fun v hv ↦ Nat.lt_succ_iff.mp (hlt v hv)
      rw [Finset.sum_const, smul_eq_mul, mul_one, hcard2, hsum_cnt] at hle_sum; omega
    obtain ⟨va, hva, hca⟩ := hex_ge
    obtain ⟨vb, hvb, hba⟩ : ∃ vb ∈ lam.parts.toFinset, vb ≠ va := by
      by_cases h1 : v₁ = va
      · exact ⟨v₂, hv₂, fun h ↦ h12 (h1.trans h.symm)⟩
      · exact ⟨v₁, hv₁, h1⟩
    have hab := prod_Icc_sub_le_mul_two hp lam.parts.toFinset lam hva hvb hba.symm
    have ha_le := prod_Icc_le_one_sub_inv_mul_sq hp hca
    have hb_le := prod_Icc_le_one_sub_inv hp (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hvb))
    have hbound : autEulerFactor p lam ≤ (1 - (p : ℚ)⁻¹) ^ 2 * (1 - (p : ℚ)⁻¹ ^ 2) := by
      have hmul := mul_le_mul ha_le hb_le (prod_Icc_pos hp).le
        (mul_nonneg (one_sub_inv_pos hp).le (one_sub_inv_pow_pos hp (j := 2) (by decide)).le)
      exact hab.trans (hmul.trans (le_of_eq (by ring)))
    have hpos_sq : 0 < (1 - (p : ℚ)⁻¹) ^ 2 := sq_pos_of_pos (one_sub_inv_pos hp)
    have hlt2 : 1 - (p : ℚ)⁻¹ ^ 2 < 1 := one_sub_inv_pow_lt_one hp
    nlinarith

private lemma cyclicityIndex_of_sortedParts_pair {n a b : ℕ} {lam : n.Partition}
    (h : (sortedParts lam) = [a, b]) : (cyclicityIndex lam) = (a : ℤ) - b := by
  rw [cyclicityIndex_eq_sum_of_sortedParts h]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Nat.cast_zero, zero_add, Fin.getElem_fin, List.getElem_cons_zero, Fin.val_one,
    Nat.cast_one, List.getElem_cons_succ]
  ring

private lemma two_le_card_toFinset_of_ne_pair {n : ℕ} (lam : n.Partition)
    (hn : 2 ≤ n) (hnonneg : 0 ≤ (cyclicityIndex lam)) (hc_le : (cyclicityIndex lam) ≤ 1)
    (hnot_pair : ∀ a b : ℕ, (sortedParts lam) = [a, b] → (a : ℤ) - b ≠ (cyclicityIndex lam)) :
    3 ≤ (sortedParts lam).length ∧ 2 ≤ lam.parts.toFinset.card := by
  have hlen : 3 ≤ (sortedParts lam).length := by
    by_contra! hlt
    have hn0 : n ≠ 0 := by omega
    have hlen_pos := (length_sortedParts_pos_iff (lam := lam)).mpr (by omega)
    rcases (by omega : (sortedParts lam).length = 1 ∨ (sortedParts lam).length = 2) with h1 | h2
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      have ha_eq : a = n := by simpa [ha] using (sum_sortedParts lam)
      have hind : lam = Nat.Partition.indiscrete n := sortedParts_injective
        (by rw [ha, ha_eq, sortedParts_indiscrete hn0])
      rw [hind, cyclicityIndex_indiscrete] at hc_le; omega
    · obtain ⟨a, t, ht_eq, ht_len⟩ := List.length_eq_succ_iff.mp h2
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ht_len
      have hab : (sortedParts lam) = [a, b] := by rw [← ht_eq, hb]
      exact hnot_pair a b hab (cyclicityIndex_of_sortedParts_pair hab).symm
  refine ⟨hlen, ?_⟩
  by_contra! hlt
  have h0 : lam.parts ≠ 0 := fun h ↦ by
    have hs := lam.parts_sum; rw [h, Multiset.sum_zero] at hs; omega
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero h0
  have hpos_card : 0 < lam.parts.toFinset.card :=
    Finset.card_pos.mpr ⟨v, Multiset.mem_toFinset.mpr hv⟩
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (by omega : lam.parts.toFinset.card = 1)
  have hall : ∀ i : Fin (sortedParts lam).length, (sortedParts lam)[i] = d := fun i ↦ by
    have hm : (sortedParts lam)[i] ∈ lam.parts.toFinset := by
      rw [Multiset.mem_toFinset, ← (coe_sortedParts lam), Multiset.mem_coe]
      exact List.getElem_mem i.isLt
    simpa [hd] using hm
  have hd_pos : 0 < d :=
    lam.parts_pos (Multiset.mem_toFinset.mp (by rw [hd]; exact Finset.mem_singleton_self d))
  have hsum_coeff : ∀ r : ℕ, (∑ i : Fin r, (3 - 2 * ((i : ℤ) + 1))) = (r : ℤ) * (2 - (r : ℤ)) := by
    intro r; induction r with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one, ih]; ring
  have hc : (cyclicityIndex lam) =
      (d : ℤ) * (((sortedParts lam).length : ℤ) * (2 - ((sortedParts lam).length : ℤ))) := by
    rw [cyclicityIndex_def]; simp_rw [hall]
    rw [← Finset.sum_mul, hsum_coeff, mul_comm]
  have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd_pos
  have hrZ : (3 : ℤ) ≤ (sortedParts lam).length := by exact_mod_cast hlen
  have h1 : ((sortedParts lam).length : ℤ) * (2 - ((sortedParts lam).length : ℤ)) < 0 := by
    nlinarith
  nlinarith

private lemma aut_mul_euler_le_zpow_mul_one_sub_inv {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {lam : n.Partition} {k : ℤ} (hk : k ≤ (cyclicityIndex lam)) :
    (p : ℚ) ^ (2 * (n : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam ≤
      (p : ℚ) ^ (2 * (n : ℤ) - k) * (1 - (p : ℚ)⁻¹) := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h1 := mul_le_mul_of_nonneg_left (autEulerFactor_le_one_sub_inv hp hn lam)
    (zpow_pos hp_pos (2 * (n : ℤ) - (cyclicityIndex lam))).le
  have h2 := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp_gt1.le (by omega :
    2 * (n : ℤ) - (cyclicityIndex lam) ≤ 2 * (n : ℤ) - k)) (one_sub_inv_pos hp).le
  exact h1.trans h2

/-- For `m ≥ 1` and prime `p`, the two-part partition `(m, m)` of `n = 2m` has automorphism
group order `p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2`. -/
theorem natCard_addAut_pair_eq_sq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m).Partition} (hlam : (sortedParts lam) = [m, m]) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) =
      p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2 := by
  have hc : (cyclicityIndex lam) = 0 := by rw [cyclicityIndex_of_sortedParts_pair hlam, sub_self]
  have hparts : lam.parts = Multiset.ofList [m, m] := by rw [← (coe_sortedParts lam), hlam]
  have hfin : lam.parts.toFinset = {m} := by rw [hparts]; ext x; simp
  have hcnt : lam.parts.count m = 2 := by rw [hparts, Multiset.coe_count]; simp
  have hrat := ratCast_natCard_addAut_partitionAbelianPGroup hp lam
  rw [hc, sub_zero, hfin, Finset.prod_singleton, hcnt, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide)] at hrat
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hexp : (2 * ((2 * m : ℕ) : ℤ)) = ((2 * (2 * m) - 3 : ℕ) : ℤ) + 3 := by omega
  have hcast_eq : (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℚ) =
      ((p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2 : ℕ) : ℚ) := by
    rw [hrat, hexp, zpow_add₀ hp_ne, zpow_natCast, zpow_ofNat]
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [hp1]; field_simp; ring
  exact Nat.cast_injective hcast_eq

/-- For `m ≥ 1` and prime `p`, the two-part partition `(m + 1, m)` of `n = 2m + 1` has
automorphism group order `p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2`. -/
theorem natCard_addAut_pair_succ {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m + 1).Partition} (hlam : (sortedParts lam) = [m + 1, m]) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) =
      p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2 := by
  have hc : (cyclicityIndex lam) = 1 := by
    rw [cyclicityIndex_of_sortedParts_pair hlam]; push_cast; ring
  have hparts : lam.parts = Multiset.ofList [m + 1, m] := by rw [← (coe_sortedParts lam), hlam]
  have hne : m + 1 ≠ m := by omega
  have hfin : lam.parts.toFinset = {m + 1, m} := by rw [hparts]; ext x; simp
  have hcnt1 : lam.parts.count (m + 1) = 1 := by
    rw [hparts, Multiset.coe_count, List.count_cons, List.count_cons, List.count_nil]; simp
  have hcnt2 : lam.parts.count m = 1 := by
    rw [hparts, Multiset.coe_count, List.count_cons, List.count_cons, List.count_nil]; simp
  have hrat := ratCast_natCard_addAut_partitionAbelianPGroup hp lam
  rw [hc, hfin, Finset.prod_pair hne, hcnt1, hcnt2, show Finset.Icc 1 1 = {1} by decide,
    Finset.prod_singleton, pow_one] at hrat
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hexp : (2 * ((2 * m + 1 : ℕ) : ℤ) - 1) = ((2 * (2 * m + 1) - 3 : ℕ) : ℤ) + 2 := by omega
  have hcast_eq : (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℚ) =
      ((p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2 : ℕ) : ℚ) := by
    rw [hrat, hexp, zpow_add₀ hp_ne, zpow_natCast, zpow_ofNat]
    have hp1 : 1 ≤ p := hp.one_lt.le
    push_cast [hp1]; field_simp
  exact Nat.cast_injective hcast_eq

/-- Strict maximality among attainable partitions of `2m` (`m ≥ 1`): every attainable
`lam : (2 * m).Partition` with `(sortedParts lam) ≠ [m, m]` has strictly fewer automorphisms than
`(m, m)`. -/
theorem natCard_addAut_lt_pair_eq_of_isAttainable {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m).Partition} (hatt : (IsAttainable lam)) (hne : (sortedParts lam) ≠ [m, m]) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) <
      p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2 := by
  refine (Nat.cast_lt (α := ℚ)).mp ?_
  rw [ratCast_natCard_addAut_partitionAbelianPGroup hp lam]
  change (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam < _
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp_gt1 : (1 : ℚ) < p := by linarith
  have hp_pos : (0 : ℚ) < p := by positivity
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  rw [show ((p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2 : ℕ) : ℚ) =
    (p : ℚ) ^ (2 * (2 * m) - 3) * ((p : ℚ) + 1) * ((p : ℚ) - 1) ^ 2 by push_cast [hp1]; rfl]
  have hc_nonneg := zero_le_cyclicityIndex_of_isAttainable hatt
  have hmod := cyclicityIndex_mod_two lam
  rcases (by omega : (cyclicityIndex lam) = 0 ∨ 2 ≤ (cyclicityIndex lam)) with hc0 | hc2
  · obtain ⟨_, hcard2⟩ := two_le_card_toFinset_of_ne_pair lam (by omega) hc_nonneg (by omega)
        fun a b hab _ ↦ by
      have hsum : a + b = 2 * m := by simpa [hab] using (sum_sortedParts lam)
      exact hne (by rw [hab, show a = m by omega, show b = m by omega])
    have heuler := autEulerFactor_le_sq_of_two_le_card hp hcard2
    have hcmp : (1 - (p : ℚ)⁻¹) ^ 2 < (1 - (p : ℚ)⁻¹) * (1 - (p : ℚ)⁻¹ ^ 2) := by
      have hpos1 := one_sub_inv_pos hp
      have hlt_inv : (p : ℚ)⁻¹ ^ 2 < (p : ℚ)⁻¹ := by
        rw [sq]; exact mul_lt_of_lt_one_right (inv_pos.mpr hp_pos) (inv_lt_one_of_one_lt₀ hp_gt1)
      nlinarith
    have hpow_pos := zpow_pos hp_pos (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam))
    have hexp : 2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam) = ((2 * (2 * m) - 3 : ℕ) : ℤ) + 3 := by
      omega
    calc (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam
        ≤ (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam)) * (1 - (p : ℚ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left heuler hpow_pos.le
      _ < (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam)) *
            ((1 - (p : ℚ)⁻¹) * (1 - (p : ℚ)⁻¹ ^ 2)) := mul_lt_mul_of_pos_left hcmp hpow_pos
      _ = (p : ℚ) ^ (2 * (2 * m) - 3) * ((p : ℚ) + 1) * ((p : ℚ) - 1) ^ 2 := by
            rw [hexp, zpow_add₀ hp_ne, zpow_natCast, zpow_ofNat]; field_simp; ring
  · have hle := aut_mul_euler_le_zpow_mul_one_sub_inv hp (by omega) hc2
    have hexp : 2 * ((2 * m : ℕ) : ℤ) - 2 = ((2 * (2 * m) - 3 : ℕ) : ℤ) + 1 := by omega
    have hpp_ge : (1 : ℚ) < ((p : ℚ) + 1) * ((p : ℚ) - 1) := by nlinarith
    have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    calc (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam
        ≤ (p : ℚ) ^ (2 * ((2 * m : ℕ) : ℤ) - 2) * (1 - (p : ℚ)⁻¹) := hle
      _ = (p : ℚ) ^ (2 * (2 * m) - 3) * ((p : ℚ) - 1) * 1 := by
            rw [hexp, zpow_add₀ hp_ne, zpow_natCast, zpow_one, mul_one]; field_simp
      _ < (p : ℚ) ^ (2 * (2 * m) - 3) * ((p : ℚ) - 1) * (((p : ℚ) + 1) * ((p : ℚ) - 1)) :=
            mul_lt_mul_of_pos_left hpp_ge (mul_pos (pow_pos hp_pos _) hpm1_pos)
      _ = (p : ℚ) ^ (2 * (2 * m) - 3) * ((p : ℚ) + 1) * ((p : ℚ) - 1) ^ 2 := by ring

/-- Maximality among attainable partitions of `2m` (`m ≥ 1`): every attainable
`lam : (2 * m).Partition` satisfies
`|Aut(G_λ(p))| ≤ p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2`. -/
theorem natCard_addAut_le_pair_eq_of_isAttainable {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m).Partition} (hatt : (IsAttainable lam)) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) ≤
      p ^ (2 * (2 * m) - 3) * (p + 1) * (p - 1) ^ 2 := by
  by_cases h : (sortedParts lam) = [m, m]
  · exact (natCard_addAut_pair_eq_sq hp hm h).le
  · exact (natCard_addAut_lt_pair_eq_of_isAttainable hp hm hatt h).le

/-- Strict maximality among attainable partitions of `2m + 1` (`m ≥ 1`): every attainable
`lam : (2 * m + 1).Partition` with `(sortedParts lam) ≠ [m + 1, m]` has strictly fewer automorphisms
than `(m + 1, m)`. -/
theorem natCard_addAut_lt_pair_succ_of_isAttainable {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m + 1).Partition} (hatt : (IsAttainable lam))
    (hne : (sortedParts lam) ≠ [m + 1, m]) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) <
      p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2 := by
  refine (Nat.cast_lt (α := ℚ)).mp ?_
  rw [ratCast_natCard_addAut_partitionAbelianPGroup hp lam]
  change (p : ℚ) ^ (2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam < _
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℚ) < p := by positivity
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  rw [show ((p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2 : ℕ) : ℚ) =
    (p : ℚ) ^ (2 * (2 * m + 1) - 3) * ((p : ℚ) - 1) ^ 2 by push_cast [hp1]; rfl]
  have hc_one := one_le_cyclicityIndex_of_isAttainable_odd hatt
  have hmod := cyclicityIndex_mod_two lam
  rcases (by omega : (cyclicityIndex lam) = 1 ∨ 3 ≤ (cyclicityIndex lam)) with hc1 | hc3
  · obtain ⟨hlen3, hcard2⟩ := two_le_card_toFinset_of_ne_pair lam (by omega) (by omega) (by omega)
        fun a b hab _ ↦ by
      have hsum : a + b = 2 * m + 1 := by simpa [hab] using (sum_sortedParts lam)
      exact hne (by rw [hab, show a = m + 1 by omega, show b = m by omega])
    have heuler := autEulerFactor_lt_sq_of_three_le_length hp hlen3 hcard2
    have hpow_pos := zpow_pos hp_pos (2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam))
    have hexp : 2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam) =
        ((2 * (2 * m + 1) - 3 : ℕ) : ℤ) + 2 := by omega
    calc (p : ℚ) ^ (2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam
        < (p : ℚ) ^ (2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam)) * (1 - (p : ℚ)⁻¹) ^ 2 :=
            mul_lt_mul_of_pos_left heuler hpow_pos
      _ = (p : ℚ) ^ (2 * (2 * m + 1) - 3) * ((p : ℚ) - 1) ^ 2 := by
            rw [hexp, zpow_add₀ hp_ne, zpow_natCast, zpow_ofNat]; field_simp
  · have hle := aut_mul_euler_le_zpow_mul_one_sub_inv hp (by omega) hc3
    have hexp : 2 * ((2 * m + 1 : ℕ) : ℤ) - 3 = ((2 * (2 * m + 1) - 3 : ℕ) : ℤ) := by omega
    have hlt_one : 1 - (p : ℚ)⁻¹ < ((p : ℚ) - 1) ^ 2 := by
      have h1 : 1 - (p : ℚ)⁻¹ < 1 := by
        simpa only [pow_one] using one_sub_inv_pow_lt_one hp (j := 1)
      have h2 : (1 : ℚ) ≤ ((p : ℚ) - 1) ^ 2 := by nlinarith
      linarith
    calc (p : ℚ) ^ (2 * ((2 * m + 1 : ℕ) : ℤ) - (cyclicityIndex lam)) * autEulerFactor p lam
        ≤ (p : ℚ) ^ (2 * ((2 * m + 1 : ℕ) : ℤ) - 3) * (1 - (p : ℚ)⁻¹) := hle
      _ = (p : ℚ) ^ (2 * (2 * m + 1) - 3) * (1 - (p : ℚ)⁻¹) := by rw [hexp, zpow_natCast]
      _ < (p : ℚ) ^ (2 * (2 * m + 1) - 3) * ((p : ℚ) - 1) ^ 2 :=
            mul_lt_mul_of_pos_left hlt_one (pow_pos hp_pos _)

/-- Maximality among attainable partitions of `2m + 1` (`m ≥ 1`): every attainable
`lam : (2 * m + 1).Partition` satisfies
`|Aut(G_λ(p))| ≤ p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2`. -/
theorem natCard_addAut_le_pair_succ_of_isAttainable {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {lam : (2 * m + 1).Partition} (hatt : (IsAttainable lam)) :
    Nat.card (AddAut (partitionAbelianPGroup p lam)) ≤
      p ^ (2 * (2 * m + 1) - 3) * (p - 1) ^ 2 := by
  by_cases h : (sortedParts lam) = [m + 1, m]
  · exact (natCard_addAut_pair_succ hp hm h).le
  · exact (natCard_addAut_lt_pair_succ_of_isAttainable hp hm hatt h).le

/-! ### 4. Cohen--Lenstra order-`p^n` conditional probability and asymptotic -/

/-- Conditional Cohen--Lenstra probability weight `P(G_λ(p)) = |Aut(G_λ(p))|⁻¹ /
∑_{μ ⊢ n} |Aut(G_μ(p))|⁻¹` on isomorphism classes of finite abelian `p`-groups of order
`p^n`. -/
noncomputable def partitionCohenLenstraProb (p n : ℕ) (lam : n.Partition) : ℝ :=
  (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℝ)⁻¹ /
    ∑ mu : n.Partition, (Nat.card (AddAut (partitionAbelianPGroup p mu)) : ℝ)⁻¹

/-- Definitional unfolding of `NumberTheory.CohenLenstra.partitionCohenLenstraProb`. -/
theorem partitionCohenLenstraProb_def (p n : ℕ) (lam : n.Partition) :
    partitionCohenLenstraProb p n lam =
      (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℝ)⁻¹ /
        ∑ mu : n.Partition, (Nat.card (AddAut (partitionAbelianPGroup p mu)) : ℝ)⁻¹ :=
  rfl

private lemma inv_natCard_addAut_partition_pos {p n : ℕ} (hp : p.Prime) (lam : n.Partition) :
    0 < (Nat.card (AddAut (partitionAbelianPGroup p lam)) : ℝ)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr (natCard_addAut_pos _))

private lemma sum_inv_natCard_addAut_partition_pos {p n : ℕ} (hp : p.Prime) :
    0 < ∑ mu : n.Partition, (Nat.card (AddAut (partitionAbelianPGroup p mu)) : ℝ)⁻¹ :=
  Finset.sum_pos (fun mu _ ↦ inv_natCard_addAut_partition_pos hp mu) Finset.univ_nonempty

/-- For every prime `p`, `n : ℕ`, and `lam : n.Partition`,
`0 < partitionCohenLenstraProb p n lam`. -/
theorem partitionCohenLenstraProb_pos {p n : ℕ} (hp : p.Prime) (lam : n.Partition) :
    0 < partitionCohenLenstraProb p n lam :=
  div_pos (inv_natCard_addAut_partition_pos hp lam) (sum_inv_natCard_addAut_partition_pos hp)

/-- For every prime `p` and `n : ℕ`, the conditional probabilities
`partitionCohenLenstraProb p n lam` sum to `1` over `lam : n.Partition`. -/
theorem sum_partitionCohenLenstraProb {p n : ℕ} (hp : p.Prime) :
    ∑ lam : n.Partition, partitionCohenLenstraProb p n lam = 1 := by
  simp_rw [partitionCohenLenstraProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul]; exact mul_inv_cancel₀ (sum_inv_natCard_addAut_partition_pos hp).ne'

/-- The conditional probability `partitionCohenLenstraProb p n lam` equals the normalized ratio of
`cohenLenstraWeight p (partitionAbelianPGroup p lam)` over `n.Partition`. -/
theorem partitionCohenLenstraProb_eq_cohenLenstraWeight_div {p n : ℕ} (hp : p.Prime)
    (lam : n.Partition) :
    partitionCohenLenstraProb p n lam =
      (have : NeZero p := ⟨hp.ne_zero⟩; cohenLenstraWeight p (partitionAbelianPGroup p lam)) /
        ∑ mu : n.Partition, (have : NeZero p := ⟨hp.ne_zero⟩
          cohenLenstraWeight p (partitionAbelianPGroup p mu)) := by
  have hterm : ∀ mu : n.Partition,
      (have : NeZero p := ⟨hp.ne_zero⟩; cohenLenstraWeight p (partitionAbelianPGroup p mu)) =
        cohenLenstraConst p * (Nat.card (AddAut (partitionAbelianPGroup p mu)) : ℝ)⁻¹ := fun mu ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩; rw [cohenLenstraWeight_def]
  simp_rw [hterm, ← Finset.mul_sum, partitionCohenLenstraProb_def]
  rw [mul_div_mul_left _ _ (cohenLenstraConst_pos hp).ne']

private noncomputable def autEulerFactorReal (p : ℕ) {n : ℕ} (lam : n.Partition) : ℝ :=
  ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v), (1 - (p : ℝ)⁻¹ ^ j)

private lemma tendsto_autEulerFactorReal (n : ℕ) (lam : n.Partition) :
    Filter.Tendsto (fun p : ℕ ↦ autEulerFactorReal p lam) Filter.atTop (nhds 1) := by
  rw [show (1 : ℝ) = ∏ v ∈ lam.parts.toFinset, ∏ j ∈ Finset.Icc 1 (lam.parts.count v), 1 by simp]
  refine tendsto_finsetProd _ fun v _ ↦ tendsto_finsetProd _ fun j hj ↦ ?_
  have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hpow := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow j
  rw [zero_pow (by omega)] at hpow
  simpa using tendsto_const_nhds.sub hpow

private lemma tendsto_zpow_neg_natCast {k : ℤ} (hk : k < 0) :
    Filter.Tendsto (fun p : ℕ ↦ (p : ℝ) ^ k) Filter.atTop (nhds 0) := by
  generalize hm_eq : (-k).toNat = m
  have hm : 1 ≤ m := by omega
  have hk_eq : k = -(m : ℤ) := by omega
  have hpow := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow m
  rw [zero_pow (by omega)] at hpow
  refine hpow.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply]
  rw [hk_eq, zpow_neg, zpow_natCast, ← inv_pow]

/-- **Holmin et al. asymptotic (Proposition 7.1)**: for fixed `n : ℕ` and `lam : n.Partition`,
as `p → ∞` through the primes, `partitionCohenLenstraProb p n lam / p ^ (c(lam) - n)` tends
to `1`. -/
theorem tendsto_partitionCohenLenstraProb_div_zpow (n : ℕ) (lam : n.Partition) :
    Filter.Tendsto
      (fun p : ℕ ↦ partitionCohenLenstraProb p n lam / (p : ℝ) ^ ((cyclicityIndex lam) - (n : ℤ)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1) := by
  let F : Filter ℕ := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have hF_le : F ≤ Filter.atTop := inf_le_left
  have hprime : ∀ᶠ p in F, p.Prime := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hnum : Filter.Tendsto (fun p : ℕ ↦ (autEulerFactorReal p lam)⁻¹) F (nhds 1) := by
    simpa using ((tendsto_autEulerFactorReal n lam).mono_left hF_le).inv₀ one_ne_zero
  have hden_term : ∀ mu : n.Partition, Filter.Tendsto
      (fun p : ℕ ↦ (p : ℝ) ^ ((cyclicityIndex mu) - (n : ℤ)) * (autEulerFactorReal p mu)⁻¹)
      F (nhds (if mu = Nat.Partition.indiscrete n then 1 else 0)) := fun mu ↦ by
    have heul : Filter.Tendsto (fun p : ℕ ↦ (autEulerFactorReal p mu)⁻¹) F (nhds 1) := by
      simpa using ((tendsto_autEulerFactorReal n mu).mono_left hF_le).inv₀ one_ne_zero
    by_cases hmu : mu = Nat.Partition.indiscrete n
    · subst hmu; simpa [cyclicityIndex_indiscrete] using heul
    · simp only [hmu, ↓reduceIte]
      have hlt : (cyclicityIndex mu) - (n : ℤ) < 0 := by
        have := cyclicityIndex_le_sub_two_of_ne_indiscrete hmu; omega
      simpa using ((tendsto_zpow_neg_natCast hlt).mono_left hF_le).mul heul
  have hden : Filter.Tendsto (fun p : ℕ ↦ ∑ mu : n.Partition,
      (p : ℝ) ^ ((cyclicityIndex mu) - (n : ℤ)) * (autEulerFactorReal p mu)⁻¹) F (nhds 1) := by
    simpa using tendsto_finsetSum Finset.univ fun mu _ ↦ hden_term mu
  have hquot : Filter.Tendsto (fun p : ℕ ↦ (autEulerFactorReal p lam)⁻¹ / ∑ mu : n.Partition,
      (p : ℝ) ^ ((cyclicityIndex mu) - (n : ℤ)) * (autEulerFactorReal p mu)⁻¹) F (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' (hprime.mono fun p hp ↦ ?_)
  dsimp only
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hterm_eq : ∀ mu : n.Partition, (Nat.card (AddAut (partitionAbelianPGroup p mu)) : ℝ)⁻¹ =
      (p : ℝ) ^ ((cyclicityIndex mu) - 2 * (n : ℤ)) * (autEulerFactorReal p mu)⁻¹ := fun mu ↦ by
    rw [realCast_natCard_addAut_partitionAbelianPGroup hp mu]
    change ((p : ℝ) ^ (2 * (n : ℤ) - (cyclicityIndex mu)) * autEulerFactorReal p mu)⁻¹ = _
    rw [mul_inv, ← zpow_neg, neg_sub]
  rw [partitionCohenLenstraProb_def, hterm_eq lam]; simp_rw [hterm_eq]
  have hden_factor : (∑ mu : n.Partition, (p : ℝ) ^ ((cyclicityIndex mu) - 2 * (n : ℤ)) *
      (autEulerFactorReal p mu)⁻¹) = (p : ℝ) ^ (-(n : ℤ)) * ∑ mu : n.Partition,
      (p : ℝ) ^ ((cyclicityIndex mu) - (n : ℤ)) * (autEulerFactorReal p mu)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← mul_assoc, ← zpow_add₀ hp_ne]; congr 2; ring
  have hnum_factor : (p : ℝ) ^ ((cyclicityIndex lam) - 2 * (n : ℤ)) * (autEulerFactorReal p lam)⁻¹ =
      ((p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ ((cyclicityIndex lam) - (n : ℤ))) *
        (autEulerFactorReal p lam)⁻¹ := by rw [← zpow_add₀ hp_ne]; congr 2; ring
  rw [hden_factor, hnum_factor]
  have hp_neg_n_ne : (p : ℝ) ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hp_ne
  have hp_cn_ne : (p : ℝ) ^ ((cyclicityIndex lam) - (n : ℤ)) ≠ 0 := zpow_ne_zero _ hp_ne
  field_simp

/-! ### 5. Concrete witnesses from Sections 2 and 3 -/

/-- Concrete `n = 5` non-attainable witness from Section 2: `lam = (3, 1, 1)` has cyclicity
index `-1` (so it is not attainable) and `partitionAbelianPGroup 5 lam ≃+ ZMod (5 ^ 3) ×
ZMod 5 × ZMod 5`. -/
theorem example_three_one_one :
    let lam := ofPosList [3, 1, 1] (by decide)
    (cyclicityIndex lam) = -1 ∧ ¬ (IsAttainable lam) ∧
      Nonempty (partitionAbelianPGroup 5 lam ≃+ ZMod (5 ^ 3) × ZMod 5 × ZMod 5) := by
  intro lam
  have hs : (sortedParts lam) = [3, 1, 1] :=
    sortedParts_ofPosList [3, 1, 1] (by decide) (by decide)
  have hc : (cyclicityIndex lam) = -1 := by
    dsimp only [lam]; rw [cyclicityIndex_triple (by decide) (by decide) (by decide)]
    norm_num
  have hnot : ¬ (IsAttainable lam) := by rw [isAttainable_iff, hc]; norm_num
  have e3 : ZMod (5 ^ 3) × ZMod (5 ^ 1) × ZMod (5 ^ 1) ≃+ ZMod (5 ^ 3) × ZMod 5 × ZMod 5 :=
    (AddEquiv.refl _).prodCongr ((ZMod.ringEquivCongr (pow_one 5)).toAddEquiv.prodCongr
      (ZMod.ringEquivCongr (pow_one 5)).toAddEquiv)
  exact ⟨hc, hnot, ⟨(partitionAbelianPGroupEquivOfSortedParts (p := 5) hs).trans
    ((piFinThreeZModEquiv 5 3 1 1).trans e3)⟩⟩

/-- Concrete `n = 6` witness for `(4, 2)`: `lam = (4, 2)` is attainable with cyclicity index `2`,
`partitionAbelianPGroup p lam ≃+ ZMod (p ^ 4) × ZMod (p ^ 2)`, and for prime `p`,
`partitionAbelianPGroup p lam` is not isomorphic to `ZMod (p ^ 2) × ZMod (p ^ 2)`. -/
theorem example_four_two (p : ℕ) :
    let lam := ofPosList [4, 2] (by decide)
    (cyclicityIndex lam) = 2 ∧ (IsAttainable lam) ∧
      Nonempty (partitionAbelianPGroup p lam ≃+ ZMod (p ^ 4) × ZMod (p ^ 2)) ∧
      (p.Prime → IsEmpty (partitionAbelianPGroup p lam ≃+ ZMod (p ^ 2) × ZMod (p ^ 2))) := by
  intro lam
  have hs : (sortedParts lam) = [4, 2] :=
    sortedParts_ofPosList [4, 2] (by decide) (by decide)
  have hc : (cyclicityIndex lam) = 2 := by
    dsimp only [lam]; rw [cyclicityIndex_pair (by decide) (by decide)]; norm_num
  have hatt : (IsAttainable lam) := by rw [isAttainable_iff, hc]; norm_num
  refine ⟨hc, hatt, ⟨(partitionAbelianPGroupEquivOfSortedParts (p := p) hs).trans
    (piFinTwoZModEquiv p 4 2)⟩, fun hp ↦ ⟨fun iso ↦ ?_⟩⟩
  have hcard1 : Nat.card (partitionAbelianPGroup p lam) = p ^ 6 :=
    natCard_partitionAbelianPGroup hp lam
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcard2 : Nat.card (ZMod (p ^ 2) × ZMod (p ^ 2)) = p ^ 4 := by
    rw [Nat.card_prod, Nat.card_zmod, ← pow_add]
  have hpow : p ^ 6 = p ^ 4 := by rw [← hcard1, ← hcard2]; exact Nat.card_congr iso.toEquiv
  exact absurd (Nat.pow_right_injective hp.two_le hpow) (by decide)

end Papers.arxiv_2111_12031

end
