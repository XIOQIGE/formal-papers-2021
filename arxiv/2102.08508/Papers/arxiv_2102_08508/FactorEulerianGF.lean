module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.RefinedEulerianGF

/-!
# Combinatorial Formula for Factor Eulerian Numbers

This module formalizes Theorem 3.1 (`\label{recEndj}`, Equation `\label{Endj}`) in Section 3.1 of
Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot permutations*
(`arXiv:2102.08508v1`) under standard Lean axioms, together with genuine-carrier counterexamples
for the printed upper bound $k \le l - 1$ in Equation `\label{Endj}`.

## Main declarations

* `Papers.«arxiv-2102.08508».factorEulerian_eq_sum_min`,
  `Papers.«arxiv-2102.08508».factorEulerian_eq_sum`: repaired Theorem 3.1 (`\label{recEndj}`,
  Equation `\label{Endj}`) summing $k$ over $0 \le k \le l$.
* `Papers.«arxiv-2102.08508».printedRecEndjRHS`,
  `Papers.«arxiv-2102.08508».printedRecEndjRHS_eq_sum_range`,
  `Papers.«arxiv-2102.08508».printedRecEndjRHS_three_two_two`,
  `Papers.«arxiv-2102.08508».factorEulerian_three_two_two`,
  `Papers.«arxiv-2102.08508».printedRecEndjRHS_three_two_two_ne`,
  `Papers.«arxiv-2102.08508».printedRecEndjRHS_four_two_two`,
  `Papers.«arxiv-2102.08508».factorEulerian_four_two_two`,
  `Papers.«arxiv-2102.08508».printedRecEndjRHS_four_two_two_ne`: faithful encoding of the printed
  RHS of Equation `\label{Endj}` and counterexamples at $(n, d, j) = (3, 2, 2)$ and $(4, 2, 2)$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 3.1, lines 437–511).

## Formalization notes

* In Section 3.1, Theorem 3.1 (`\label{recEndj}`, Equation `\label{Endj}`, `main.tex` line 440),
  the inner summation over $k$ is printed as $\sum_{k=0}^{l-1}$ (with draft symbol $V$ for $A$),
  omitting the $k = l$ summand needed in Case 2 (where the suffix $j \pi_{n-l+2} \cdots \pi_n$ of
  length $l$ has $k - 1$ descents, allowing $k - 1 = l - 1$, i.e. $k = l$) and in the $l = n - 2$
  boundary evaluation at `main.tex` line 508 (which itself writes $\sum_{k=0}^l$). Under the
  standing hypotheses $n \ge 3$, $2 \le j \le n - 1$, $0 \le d \le n - 1$, the printed RHS gives
  $-1 \ne E(3, 2, 2) = 0$ at $(3, 2, 2)$ (`printedRecEndjRHS_three_two_two_ne`) and
  $1 \ne E(4, 2, 2) = 2$ at $(4, 2, 2)$ (`printedRecEndjRHS_four_two_two_ne`). Extending the sum
  to $0 \le k \le l$ yields the exact identity (`factorEulerian_eq_sum`).
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm
open scoped Polynomial PowerSeries

/-! ### 1. Combinatorial Decomposition of $E(n, d, j)$ (Theorem 3.1, `\label{recEndj}`) -/

section Theorem31

private def isDescIdx {n : ℕ} (σ : Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i + 1 < n, σ ⟨i + 1, h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩

private instance instDecidablePredIsDescIdx {n : ℕ} (σ : Perm (Fin n)) :
    DecidablePred (isDescIdx σ) := fun i ↦
  if h : i + 1 < n then decidable_of_iff (σ ⟨i + 1, h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩)
    ⟨fun hlt ↦ ⟨h, hlt⟩, fun ⟨_, hlt⟩ ↦ hlt⟩
  else isFalse fun ⟨h', _⟩ ↦ h h'

private lemma descentCount_eq_card_Ico {n : ℕ} (σ : Perm (Fin n)) :
    σ.descentCount = ((Finset.Ico 0 (n - 1)).filter (isDescIdx σ)).card := by
  rcases n with _ | m
  · simp
  · rw [descentCount_succ_eq_card_filter, show m + 1 - 1 = m by omega]
    refine Finset.card_bij (fun (k : Fin m) _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, k.isLt⟩, ⟨Nat.succ_lt_succ k.isLt, hk.2⟩⟩
    · intro _ _ _ _ h; exact Fin.ext h
    · intro i hi
      obtain ⟨hi_mem, ⟨_, hlt⟩⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i, (Finset.mem_Ico.mp hi_mem).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩

private lemma orderEmbOfFin_apply_eq_iff_card_lt {l n : ℕ} (T : Finset (Fin n))
    (hT : T.card = l) {x : Fin n} (hx : x ∈ T) (q : Fin l) :
    T.orderEmbOfFin hT q = x ↔ (T.filter (· < x)).card = (q : ℕ) := by
  have hmem : x ∈ Set.range (T.orderEmbOfFin hT) := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨r, rfl⟩ := hmem
  have hset : T.filter (· < T.orderEmbOfFin hT r) =
      (Finset.Iio r).map (T.orderEmbOfFin hT).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hyT, hylt⟩ ↦ ?_, fun ⟨s, hsr, hsy⟩ ↦ ?_⟩
    · have hyr : y ∈ Set.range (T.orderEmbOfFin hT) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨s, rfl⟩ := hyr
      exact ⟨s, (T.orderEmbOfFin hT).lt_iff_lt.mp hylt, rfl⟩
    · subst hsy
      exact ⟨Finset.orderEmbOfFin_mem T hT s, (T.orderEmbOfFin hT).lt_iff_lt.mpr hsr⟩
  rw [hset, Finset.card_map, Fin.card_Iio, (T.orderEmbOfFin hT).eq_iff_eq, Fin.ext_iff]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

private def remFinset (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ (x : ℕ) ≠ 0 ∧ (x : ℕ) ≠ j - 1 ∧ (x : ℕ) ≠ n - 1

private lemma card_remFinset {n j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (remFinset n j).card = n - 3 := by
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  have hset : remFinset n j = ((Finset.univ.erase amax).erase aj).erase a0 := by
    ext x; simp [remFinset, a0, aj, amax, Fin.ext_iff, and_comm]
  rw [hset, Finset.card_erase_of_mem (by simp [a0, aj, amax, Fin.ext_iff]; omega),
    Finset.card_erase_of_mem (by simp [aj, amax, Fin.ext_iff]; omega),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_powersetCard_remFinset_filter_lt {n j m u : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (hmu : u ≤ m) :
    (((remFinset n j).powersetCard m).filter fun S ↦
      (S.filter (fun x : Fin n ↦ (x : ℕ) < j - 1)).card = u).card =
      (j - 2).choose u * (n - j - 1).choose (m - u) := by
  let L : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ 0 < (x : ℕ) ∧ (x : ℕ) < j - 1
  let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ j - 1 < (x : ℕ) ∧ (x : ℕ) < n - 1
  have hLcard : L.card = j - 2 := by
    refine (Finset.card_bij (fun (x : Fin n) _ ↦ (x : ℕ))
      (fun x hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)).trans
      (Nat.card_Ico 1 (j - 1))
  have hUcard : U.card = n - j - 1 := by
    have hbij : U.card = (Finset.Ico j (n - 1)).card :=
      Finset.card_bij (fun (x : Fin n) _ ↦ (x : ℕ))
        (fun x hx ↦ by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2; exact Finset.mem_Ico.mpr ⟨by omega, h2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, show j - 1 < k by omega, h2⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hdisj : Disjoint L U := Finset.disjoint_left.mpr fun x hxL hxU ↦ by
    have := (Finset.mem_filter.mp hxL).2; have := (Finset.mem_filter.mp hxU).2; omega
  have hunion : L ∪ U = remFinset n j := by
    ext x; simp only [L, U, remFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; have := x.isLt; omega
  rw [← hLcard, ← hUcard, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
    ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
  · intro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    obtain ⟨hAL, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBU, hBc⟩ := Finset.mem_powersetCard.mp hB
    have hflt : (A ∪ B).filter (fun x : Fin n ↦ (x : ℕ) < j - 1) = A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hx, hlt⟩ ↦ hx.elim id fun hxB ↦ ?_,
        fun hxA ↦ ⟨Or.inl hxA, (Finset.mem_filter.mp (hAL hxA)).2.2⟩⟩
      have := (Finset.mem_filter.mp (hBU hxB)).2; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hunion ▸ Finset.union_subset_union hAL
      hBU, by rw [Finset.card_union_of_disjoint (hdisj.mono hAL hBU), hAc, hBc]; omega⟩,
      by rw [hflt, hAc]⟩
  · intro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    obtain ⟨hA₁, hB₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨hA₂, hB₂⟩ := Finset.mem_product.mp h₂
    have hAL₁ := (Finset.mem_powersetCard.mp hA₁).1
    have hBU₁ := (Finset.mem_powersetCard.mp hB₁).1
    have hAL₂ := (Finset.mem_powersetCard.mp hA₂).1
    have hBU₂ := (Finset.mem_powersetCard.mp hB₂).1
    have hintL : ∀ A B, A ⊆ L → B ⊆ U → (A ∪ B) ∩ L = A := fun A B hA hB ↦ by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono hB le_rfl), Finset.union_empty]
    have hintU : ∀ A B, A ⊆ L → B ⊆ U → (A ∪ B) ∩ U = B := fun A B hA hB ↦ by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono hA le_rfl),
        Finset.inter_eq_left.mpr hB, Finset.empty_union]
    exact Prod.ext (by rw [← hintL A₁ B₁ hAL₁ hBU₁, heq, hintL A₂ B₂ hAL₂ hBU₂])
      (by rw [← hintU A₁ B₁ hAL₁ hBU₁, heq, hintU A₂ B₂ hAL₂ hBU₂])
  · intro S hS
    obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSrem, hSm⟩ := Finset.mem_powersetCard.mp hSp
    rw [← hunion] at hSrem
    have hAB : (S ∩ L) ∪ (S ∩ U) = S := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hSrem]
    have hAeq : S ∩ L = S.filter (fun x : Fin n ↦ (x : ℕ) < j - 1) := by
      ext x; simp only [L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hxS, _, hlt⟩ ↦ ⟨hxS, hlt⟩, fun ⟨hxS, hlt⟩ ↦ ⟨hxS, ?_, hlt⟩⟩
      have hxLU := hSrem hxS
      simp only [L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hxLU
      omega
    have hAc : (S ∩ L).card = u := hAeq ▸ hSc
    have hBc : (S ∩ U).card = m - u := by
      have hsum : (S ∩ L).card + (S ∩ U).card = m := by
        rw [← Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right), hAB, hSm]
      omega
    exact ⟨(S ∩ L, S ∩ U), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hAc⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hBc⟩⟩, hAB⟩

private lemma not_both_wordFactors {n j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (σ : Perm (Fin n)) :
    ¬ (HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩] ∧
      HasWordFactor σ [⟨j - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩]) := by
  rintro ⟨h1, h2⟩
  obtain ⟨p, hp, hp0, hp1, -⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h1
  obtain ⟨q, hq, hq0, hq1, -⟩ := (hasWordFactor_triple_iff σ _ _ _).mp h2
  have hpq : p = q := by
    have h := congr_arg Fin.val (σ.injective (hp1.trans hq1.symm)); simp at h; omega
  subst hpq
  have h := congr_arg Fin.val (hp0.symm.trans hq0); simp at h; omega

private lemma card_factorCase1_eq_card_rev {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨j - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩]).card =
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = n - 1 - d ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩]).card := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let a0 : Fin (m + 1) := ⟨0, by omega⟩
  let aj : Fin (m + 1) := ⟨j - 1, by omega⟩
  let amax : Fin (m + 1) := ⟨m + 1 - 1, by omega⟩
  refine Finset.card_bij (fun σ _ ↦ σ * Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hdes, hfac⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨p, hp, hp0, hp1, hp2⟩ := (hasWordFactor_triple_iff σ aj amax a0).mp hfac
    have hdes' : (σ * Fin.revPerm).descentCount = m + 1 - 1 - d := by
      have hadd := σ.descentCount_mul_revPerm_add; omega
    have hfac' : HasWordFactor (σ * Fin.revPerm) [a0, amax, aj] := by
      refine (hasWordFactor_triple_iff _ a0 amax aj).mpr ⟨m + 1 - p - 3, by omega, ?_, ?_, ?_⟩
      · change σ (Fin.rev ⟨m + 1 - p - 3, by omega⟩) = a0
        convert hp2 using 2; exact Fin.ext (by simp; omega)
      · change σ (Fin.rev ⟨m + 1 - p - 3 + 1, by omega⟩) = amax
        convert hp1 using 2; exact Fin.ext (by simp; omega)
      · change σ (Fin.rev ⟨m + 1 - p - 3 + 2, by omega⟩) = aj
        convert hp0 using 2; exact Fin.ext (by simp; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdes', hfac'⟩
  · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
  · intro τ hτ
    obtain ⟨hdes, hfac⟩ := (Finset.mem_filter.mp hτ).2
    obtain ⟨p, hp, hp0, hp1, hp2⟩ := (hasWordFactor_triple_iff τ a0 amax aj).mp hfac
    have hdes_le : τ.descentCount ≤ m := by have := τ.descentCount_le_pred; omega
    have hd_le : d ≤ m := by
      by_contra hgt
      have hτd : τ.descentCount = 0 := by omega
      have hlt : τ ⟨p + 2, hp⟩ < τ ⟨p + 1, by omega⟩ := by
        rw [hp2, hp1, Fin.lt_def]; simp [aj, amax]; omega
      have hmem : (⟨p + 1, by omega⟩ : Fin (m + 1)) ∈ τ.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; exact ⟨by simp; omega, hlt⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [← descentCount_def, hτd] at hpos; omega
    have hσdes : (τ * Fin.revPerm).descentCount = d := by
      have hadd := τ.descentCount_mul_revPerm_add; omega
    have hσfac : HasWordFactor (τ * Fin.revPerm) [aj, amax, a0] := by
      refine (hasWordFactor_triple_iff _ aj amax a0).mpr ⟨m + 1 - p - 3, by omega, ?_, ?_, ?_⟩
      · change τ (Fin.rev ⟨m + 1 - p - 3, by omega⟩) = aj
        convert hp2 using 2; exact Fin.ext (by simp; omega)
      · change τ (Fin.rev ⟨m + 1 - p - 3 + 1, by omega⟩) = amax
        convert hp1 using 2; exact Fin.ext (by simp; omega)
      · change τ (Fin.rev ⟨m + 1 - p - 3 + 2, by omega⟩) = a0
        convert hp0 using 2; exact Fin.ext (by simp; omega)
    exact ⟨τ * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσdes, hσfac⟩,
      Equiv.ext fun x ↦ by simp [Perm.mul_apply, Fin.revPerm_apply]⟩

private noncomputable def mkCase2Perm {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (_hln : l ≤ n - 2) {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j)
    (hScard : S.card = l - 1) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2))) : Perm (Fin n) :=
  let m := n - l - 2
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  let T : Finset (Fin n) := insert aj S
  let T' : Finset (Fin n) := remFinset n j \ S
  have haj_not : aj ∉ S := fun h ↦ by
    have := (Finset.mem_filter.mp (hSsub h)).2; simp [aj] at this
  have hT : T.card = l := by rw [Finset.card_insert_of_notMem haj_not, hScard]; omega
  have hT' : T'.card = m := by
    rw [Finset.card_sdiff_of_subset hSsub, card_remFinset hn hj2 hjn, hScard]; omega
  let f : Fin n → Fin n := fun i ↦
    if hi1 : (i : ℕ) < m then T'.orderEmbOfFin hT' (τ ⟨i, by omega⟩)
    else if (i : ℕ) = m then a0
    else if (i : ℕ) = m + 1 then amax
    else T.orderEmbOfFin hT (ρ ⟨(i : ℕ) - (m + 2), by omega⟩)
  have hmemT : ∀ x ∈ T, x ≠ amax ∧ x ≠ a0 ∧ x ∉ T' := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · refine ⟨Fin.ne_of_val_ne (by simp [aj, amax]; omega),
        Fin.ne_of_val_ne (by simp [aj, a0]; omega), fun h ↦ ?_⟩
      have := (Finset.mem_filter.mp (Finset.sdiff_subset h)).2; simp [aj] at this
    · have hr := (Finset.mem_filter.mp (hSsub hxS)).2
      exact ⟨Fin.ne_of_val_ne hr.2.2, Fin.ne_of_val_ne hr.1,
        fun h ↦ (Finset.mem_sdiff.mp h).2 hxS⟩
  have hmemT' : ∀ x ∈ T', x ≠ amax ∧ x ≠ a0 := fun x hx ↦ by
    have hr := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2
    exact ⟨Fin.ne_of_val_ne hr.2.2, Fin.ne_of_val_ne hr.1⟩
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    dsimp only [f] at heq
    have ha_ne : a0 ≠ amax := Fin.ne_of_val_ne (by simp [a0, amax]; omega)
    by_cases h1 : (i₁ : ℕ) < m <;> by_cases h2 : (i₂ : ℕ) < m
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h := congr_arg Fin.val (τ.injective ((T'.orderEmbOfFin hT').injective heq))
      exact Fin.ext (by simp at h; omega)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm' := hmemT' _ (Finset.orderEmbOfFin_mem T' hT' (τ ⟨(i₁ : ℕ), by omega⟩))
      split_ifs at heq
      · exact (hm'.2 heq).elim
      · exact (hm'.1 heq).elim
      · exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).2.2
          (heq.symm ▸ Finset.orderEmbOfFin_mem T' hT' _)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hm' := hmemT' _ (Finset.orderEmbOfFin_mem T' hT' (τ ⟨(i₂ : ℕ), by omega⟩))
      split_ifs at heq
      · exact (hm'.2 heq.symm).elim
      · exact (hm'.1 heq.symm).elim
      · exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).2.2
          (heq ▸ Finset.orderEmbOfFin_mem T' hT' _)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      by_cases e1 : (i₁ : ℕ) = m <;> by_cases e2 : (i₂ : ℕ) = m
      · exact Fin.ext (e1.trans e2.symm)
      · simp only [e1, e2, ↓reduceIte] at heq
        split_ifs at heq
        · exact (ha_ne heq).elim
        · exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).2.1 heq.symm).elim
      · simp only [e1, e2, ↓reduceIte] at heq
        split_ifs at heq
        · exact (ha_ne heq.symm).elim
        · exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).2.1 heq).elim
      · simp only [e1, e2, ↓reduceIte] at heq
        by_cases f1 : (i₁ : ℕ) = m + 1 <;> by_cases f2 : (i₂ : ℕ) = m + 1
        · exact Fin.ext (f1.trans f2.symm)
        · simp only [f1, f2, ↓reduceIte] at heq
          exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).1 heq.symm).elim
        · simp only [f1, f2, ↓reduceIte] at heq
          exact ((hmemT _ (Finset.orderEmbOfFin_mem T hT _)).1 heq).elim
        · simp only [f1, f2, ↓reduceIte] at heq
          have h := congr_arg Fin.val (ρ.injective ((T.orderEmbOfFin hT).injective heq))
          exact Fin.ext (by simp at h; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma mkCase2Perm_apply_lt {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 2) {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j)
    (hScard : S.card = l - 1) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2)))
    {i : ℕ} (hi : i < n - l - 2) (hT' : (remFinset n j \ S).card = n - l - 2) :
    mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ ⟨i, by omega⟩ =
      (remFinset n j \ S).orderEmbOfFin hT' (τ ⟨i, hi⟩) := by
  simp [mkCase2Perm, hi]

private lemma mkCase2Perm_apply_m {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 2) {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j)
    (hScard : S.card = l - 1) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2))) :
    mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ ⟨n - l - 2, by omega⟩ = ⟨0, by omega⟩ := by
  simp [mkCase2Perm]

private lemma mkCase2Perm_apply_m1 {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 2) {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j)
    (hScard : S.card = l - 1) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2))) :
    mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ ⟨n - l - 2 + 1, by omega⟩ =
      ⟨n - 1, by omega⟩ := by
  simp [mkCase2Perm]

private lemma mkCase2Perm_apply_ge {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 2) {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j)
    (hScard : S.card = l - 1) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2)))
    {i : ℕ} (hi1 : n - l - 2 + 2 ≤ i) (hi2 : i < n)
    (hT : (insert (⟨j - 1, by omega⟩ : Fin n) S).card = l) :
    mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ ⟨i, hi2⟩ =
      (insert (⟨j - 1, by omega⟩ : Fin n) S).orderEmbOfFin hT
        (ρ ⟨i - (n - l - 2 + 2), by omega⟩) := by
  simp [mkCase2Perm, show ¬ (i < n - l - 2) by omega, show i ≠ n - l - 2 by omega,
    show i ≠ n - l - 2 + 1 by omega]

private lemma mkCase2Perm_descentCount_of_lt {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n - 3) {S : Finset (Fin n)}
    (hSsub : S ⊆ remFinset n j) (hScard : S.card = l - 1) (ρ : Perm (Fin l))
    (τ : Perm (Fin (n - l - 2))) :
    (mkCase2Perm hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ).descentCount =
      τ.descentCount + 2 + ρ.descentCount := by
  let m := n - l - 2
  have hm1 : 1 ≤ m := by omega
  let σ := mkCase2Perm hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ
  let aj : Fin n := ⟨j - 1, by omega⟩
  let T : Finset (Fin n) := insert aj S
  let T' : Finset (Fin n) := remFinset n j \ S
  have haj_not : aj ∉ S := fun h ↦ by
    have := (Finset.mem_filter.mp (hSsub h)).2; simp [aj] at this
  have hT : T.card = l := by rw [Finset.card_insert_of_notMem haj_not, hScard]; omega
  have hT' : T'.card = m := by
    rw [Finset.card_sdiff_of_subset hSsub, card_remFinset hn hj2 hjn, hScard]; omega
  have hlt_app : ∀ (i : ℕ) (hi : i < m), σ ⟨i, by omega⟩ =
      T'.orderEmbOfFin hT' (τ ⟨i, hi⟩) := fun i hi ↦
    mkCase2Perm_apply_lt hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ hi hT'
  have hm_app : σ ⟨m, by omega⟩ = ⟨0, by omega⟩ :=
    mkCase2Perm_apply_m hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ
  have hm1_app : σ ⟨m + 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
    mkCase2Perm_apply_m1 hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ
  have hge_app : ∀ (i : ℕ) (hi1 : m + 2 ≤ i) (hi2 : i < n), σ ⟨i, hi2⟩ =
      T.orderEmbOfFin hT (ρ ⟨i - (m + 2), by omega⟩) := fun i hi1 hi2 ↦
    mkCase2Perm_apply_ge hn hj2 hjn hl1 (by omega) hSsub hScard ρ τ hi1 hi2 hT
  change σ.descentCount = _
  rw [descentCount_eq_card_Ico σ]
  have hsplit : Finset.Ico 0 (n - 1) =
      Finset.Ico 0 (m - 1) ∪ (Finset.Ico (m - 1) (m + 2) ∪ Finset.Ico (m + 2) (n - 1)) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hd1 : Disjoint (Finset.Ico 0 (m - 1))
      (Finset.Ico (m - 1) (m + 2) ∪ Finset.Ico (m + 2) (n - 1)) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hd2 : Disjoint (Finset.Ico (m - 1) (m + 2)) (Finset.Ico (m + 2) (n - 1)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint
      (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← add_assoc]
  congr 1
  · congr 1
    · rw [descentCount_eq_card_Ico τ]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨hi, _, hlt⟩ ↦ ⟨hi, ⟨by omega, ?_⟩⟩,
        fun ⟨hi, _, hlt⟩ ↦ ⟨hi, ⟨by omega, ?_⟩⟩⟩
      · rw [hlt_app (i + 1) (by omega), hlt_app i (by omega), OrderEmbedding.lt_iff_lt] at hlt
        exact hlt
      · rw [hlt_app (i + 1) (by omega), hlt_app i (by omega), OrderEmbedding.lt_iff_lt]
        exact hlt
    · have hset : (Finset.Ico (m - 1) (m + 2)).filter (isDescIdx σ) = {m - 1, m + 1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨⟨h1, h2⟩, _, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases (show i = m - 1 ∨ i = m ∨ i = m + 1 by omega) with rfl | rfl | rfl
          · exact Or.inl rfl
          · rw [hm1_app, hm_app, Fin.lt_def] at hlt; simp at hlt
          · exact Or.inr rfl
        · rcases h with rfl | rfl
          · refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, ?_⟩⟩
            have hlt' : σ ⟨m, by omega⟩ < σ ⟨m - 1, by omega⟩ := by
              rw [hm_app, hlt_app (m - 1) (by omega)]
              have hx := Finset.orderEmbOfFin_mem T' hT' (τ ⟨m - 1, by omega⟩)
              have hr := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2.1
              rw [Fin.lt_def]; simp; omega
            convert hlt' using 2; exact Fin.ext (by dsimp; omega)
          · refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
            rw [hm1_app, hge_app (m + 2) le_rfl (by omega)]
            have hx := Finset.orderEmbOfFin_mem T hT (ρ ⟨m + 2 - (m + 2), by omega⟩)
            rcases Finset.mem_insert.mp hx with heq | hxS
            · rw [heq, Fin.lt_def]; simp [aj]; omega
            · have hr := (Finset.mem_filter.mp (hSsub hxS)).2.2.2
              have hv := (T.orderEmbOfFin hT (ρ ⟨m + 2 - (m + 2), by omega⟩)).isLt
              rw [Fin.lt_def]
              change ((T.orderEmbOfFin hT (ρ ⟨m + 2 - (m + 2), by omega⟩) : Fin n) : ℕ) < n - 1
              omega
      rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  · rw [descentCount_eq_card_Ico ρ]
    refine Finset.card_bij (fun i _ ↦ i - (m + 2)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨him, _, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp him
      rw [hge_app (i + 1) (by omega) (by omega), hge_app i hi1 (by omega),
        OrderEmbedding.lt_iff_lt] at hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ⟨by omega, ?_⟩⟩
      convert hlt using 2; exact Fin.ext (by dsimp; omega)
    · intro i₁ h₁ i₂ h₂ heq
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
      omega
    · intro r hr
      obtain ⟨hrm, _, hlt⟩ := Finset.mem_filter.mp hr
      have hrl : r < l - 1 := (Finset.mem_Ico.mp hrm).2
      refine ⟨m + 2 + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        ⟨by omega, ?_⟩⟩, by omega⟩
      rw [hge_app (m + 2 + r + 1) (by omega) (by omega),
        hge_app (m + 2 + r) (by omega) (by omega), OrderEmbedding.lt_iff_lt]
      convert hlt using 2 <;> exact Fin.ext (by dsimp; omega)

private lemma card_tuple_product_sum {n j l : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 2) (d : ℕ) :
    (((((remFinset n j).powersetCard (l - 1)).attach ×ˢ
      ((Finset.univ : Finset (Perm (Fin l))) ×ˢ
        (Finset.univ : Finset (Perm (Fin (n - l - 2)))))).filter fun x ↦
      (x.1.1.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card = (x.2.1 ⟨0, hl1⟩ : ℕ) ∧
        x.2.2.descentCount + 2 + x.2.1.descentCount = d)).card =
      ∑ k ∈ Finset.range (l + 1), ∑ u ∈ Finset.range (min (j - 1) l),
        (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
          eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
          refinedEulerian l ((k : ℤ) - 1) (u + 1) := by
  let Valid := ((((remFinset n j).powersetCard (l - 1)).attach ×ˢ
      ((Finset.univ : Finset (Perm (Fin l))) ×ˢ
        (Finset.univ : Finset (Perm (Fin (n - l - 2)))))).filter fun x ↦
      (x.1.1.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card = (x.2.1 ⟨0, hl1⟩ : ℕ) ∧
        x.2.2.descentCount + 2 + x.2.1.descentCount = d)
  let keyOf : { S : Finset (Fin n) // S ∈ (remFinset n j).powersetCard (l - 1) } ×
      Perm (Fin l) × Perm (Fin (n - l - 2)) → ℕ × ℕ :=
    fun x ↦ (x.2.1.descentCount + 1, (x.2.1 ⟨0, hl1⟩ : ℕ))
  have hmaps : ∀ x ∈ Valid, keyOf x ∈ Finset.range (l + 1) ×ˢ Finset.range (min (j - 1) l) := by
    intro x hx
    obtain ⟨_, hcard_u, hrdes⟩ := Finset.mem_filter.mp hx
    have hρle : x.2.1.descentCount ≤ l - 1 := by have := x.2.1.descentCount_le_pred; omega
    have hu_lt_j : (x.1.1.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card ≤ j - 2 := by
      have hsub : x.1.1.filter (fun y : Fin n ↦ (y : ℕ) < j - 1) ⊆
          Finset.univ.filter (fun y : Fin n ↦ 0 < (y : ℕ) ∧ (y : ℕ) < j - 1) := fun y hy ↦ by
        obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
        have hy0 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp x.1.2).1 hyS)).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hylt⟩
      refine (Finset.card_le_card hsub).trans ?_
      have hc : (Finset.univ.filter (fun y : Fin n ↦ 0 < (y : ℕ) ∧ (y : ℕ) < j - 1)).card =
          j - 2 :=
        (Finset.card_bij (fun (y : Fin n) _ ↦ (y : ℕ))
          (fun y hy ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hy).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun q hq ↦ by
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hq
            exact ⟨⟨q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)).trans
          (Nat.card_Ico 1 (j - 1))
      omega
    have hu_lt_l : (x.2.1 ⟨0, hl1⟩ : ℕ) < l := (x.2.1 ⟨0, hl1⟩).isLt
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [keyOf]; omega),
      Finset.mem_range.mpr (by dsimp [keyOf]; omega)⟩
  change Valid.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  have hk_lt : k < l + 1 := Finset.mem_range.mp hk
  have hu_lt : u < min (j - 1) l := Finset.mem_range.mp hu
  have hul : u ≤ l - 1 := by omega
  let A_S := ((remFinset n j).powersetCard (l - 1)).filter fun S ↦
    (S.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card = u
  let A_ρ := (Finset.univ : Finset (Perm (Fin l))).filter fun ρ ↦
    (ρ.descentCount : ℤ) = (k : ℤ) - 1 ∧ (ρ ⟨0, hl1⟩ : ℕ) + 1 = u + 1
  let A_τ := (Finset.univ : Finset (Perm (Fin (n - l - 2)))).filter fun τ ↦
    (τ.descentCount : ℤ) = (d : ℤ) - k - 1
  have hfib : (Valid.filter fun x ↦ keyOf x = (k, u)).card = A_S.card * A_τ.card * A_ρ.card := by
    rw [mul_right_comm, ← Finset.card_product, ← Finset.card_product]
    refine Finset.card_bij (fun x _ ↦ ((x.1.1, x.2.1), x.2.2)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxv, hkey⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hcu, hrdes⟩ := Finset.mem_filter.mp hxv
      obtain ⟨hk_key, hu_key⟩ := Prod.mk.inj hkey
      change x.2.1.descentCount + 1 = k at hk_key
      change (x.2.1 ⟨0, hl1⟩ : ℕ) = u at hu_key
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨x.1.2, hu_key ▸ hcu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            show (x.2.1.descentCount : ℤ) = (k : ℤ) - 1 by omega,
            show (x.2.1 ⟨0, hl1⟩ : ℕ) + 1 = u + 1 by omega⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show (x.2.2.descentCount : ℤ) = (d : ℤ) - k - 1 by omega⟩⟩
    · intro x₁ _ x₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      obtain ⟨hS, hρ⟩ := Prod.mk.inj h1
      exact Prod.ext (Subtype.ext hS) (Prod.ext hρ h2)
    · intro ⟨⟨S, ρ⟩, τ⟩ hp
      obtain ⟨hSρ, hτ⟩ := Finset.mem_product.mp hp
      obtain ⟨hS, hρ⟩ := Finset.mem_product.mp hSρ
      obtain ⟨hSp, hSu⟩ := Finset.mem_filter.mp hS
      obtain ⟨_, hρd, hρ0⟩ := Finset.mem_filter.mp hρ
      obtain ⟨_, hτd⟩ := Finset.mem_filter.mp hτ
      dsimp only at hSp hSu hρd hρ0 hτd
      have hρd' : (ρ.descentCount : ℤ) = (k : ℤ) - 1 := hρd
      have hρ0' : (ρ ⟨0, hl1⟩ : ℕ) + 1 = u + 1 := hρ0
      have hτd' : (τ.descentCount : ℤ) = (d : ℤ) - k - 1 := hτd
      have hk1 : 1 ≤ k := by omega
      have hτ_le : τ.descentCount ≤ n - l - 2 := τ.descentCount_le_pred.trans (Nat.pred_le _)
      have hkey_eq : keyOf (⟨S, hSp⟩, ρ, τ) = (k, u) :=
        Prod.ext (by dsimp [keyOf]; omega) (by dsimp [keyOf]; omega)
      have hu_eq : (S.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card = (ρ ⟨0, hl1⟩ : ℕ) := by
        rw [hSu]; omega
      have hrdes' : τ.descentCount + 2 + ρ.descentCount = d := by omega
      exact ⟨(⟨S, hSp⟩, ρ, τ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ ⟨S, hSp⟩, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hu_eq, hrdes'⟩, hkey_eq⟩, rfl⟩
  have hcard_τ : A_τ.card = eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) := by
    rw [show (n : ℤ) - (l : ℤ) - 2 = ((n - l - 2 : ℕ) : ℤ) by omega]
    by_cases hdk : (d : ℤ) - k - 1 < 0
    · rw [eulerianSeq_eq_zero_of_lt_zero_right _ hdk, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro τ _; omega
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (d : ℤ) - k - 1 = (q : ℤ) := ⟨((d : ℤ) - k - 1).toNat, by omega⟩
      rw [hq, eulerianSeq_natCast, ← card_filter_descentCount_eq_eulerianNumber]
      congr 1; ext τ; simp [A_τ, hq]
  have hcard_ρ : A_ρ.card = refinedEulerian l ((k : ℤ) - 1) (u + 1) := by
    rcases k with _ | r
    · rw [Nat.cast_zero, zero_sub, refinedEulerian_eq_zero_of_not_bounds (by omega),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ρ _; omega
    · rw [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega]
      change _ = refinedEulerian (l : ℕ) (r : ℕ) (u + 1 : ℕ)
      rw [refinedEulerian_natCast hl1 r (Nat.succ_pos u) (by omega)]
      congr 1; ext ρ; simp [A_ρ]
  rw [hfib, card_powersetCard_remFinset_filter_lt hn hj2 hjn hul, hcard_τ, hcard_ρ]

private lemma card_factorCase2 {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩] ∧
      σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩).card =
      ∑ l ∈ Finset.Icc 1 (n - 3), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j - 1) l),
          (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
            eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
            refinedEulerian l ((k : ℤ) - 1) (u + 1) := by
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  let lOf : Perm (Fin n) → ℕ := fun σ ↦ n - 1 - (σ.symm amax : ℕ)
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [a0, amax, aj] ∧ σ ⟨0, by omega⟩ ≠ a0),
      lOf σ ∈ Finset.Icc 1 (n - 3) := fun σ hσ ↦ by
    obtain ⟨_, hfac, hne0⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨p, hp, hp0, hp1, _⟩ := (hasWordFactor_triple_iff σ a0 amax aj).mp hfac
    have hp_pos : 1 ≤ p := by
      by_contra hpz
      have hp0' : p = 0 := by omega
      subst hp0'; exact hne0 hp0
    have hsym : σ.symm amax = ⟨p + 1, by omega⟩ := σ.symm_apply_eq.mpr hp1.symm
    rw [Finset.mem_Icc]; dsimp [lOf]; rw [hsym]; simp; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln3⟩ := Finset.mem_Icc.mp hl
  have hln : l ≤ n - 2 := by omega
  rw [← card_tuple_product_sum hn hj2 hjn hl1 hln d]
  symm
  refine Finset.card_bij (fun x _ ↦ mkCase2Perm hn hj2 hjn hl1 hln
    (Finset.mem_powersetCard.mp x.1.2).1 (Finset.mem_powersetCard.mp x.1.2).2 x.2.1 x.2.2)
    ?_ ?_ ?_
  · rintro ⟨⟨S, hSmem⟩, ρ, τ⟩ hx
    obtain ⟨_, hcu, hrdes⟩ := Finset.mem_filter.mp hx
    dsimp only at hcu hrdes
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hSmem
    let σ := mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ
    let m := n - l - 2
    have hm1 : 1 ≤ m := by omega
    have hdes : σ.descentCount = d :=
      (mkCase2Perm_descentCount_of_lt hn hj2 hjn hl1 hln3 hSsub hScard ρ τ).trans hrdes
    let T : Finset (Fin n) := insert aj S
    let T' : Finset (Fin n) := remFinset n j \ S
    have haj_not : aj ∉ S := fun h ↦ by
      have := (Finset.mem_filter.mp (hSsub h)).2; simp [aj] at this
    have hT : T.card = l := by rw [Finset.card_insert_of_notMem haj_not, hScard]; omega
    have hT' : T'.card = m := by
      rw [Finset.card_sdiff_of_subset hSsub, card_remFinset hn hj2 hjn, hScard]; omega
    have hTflt : (T.filter (· < aj)).card = (ρ ⟨0, hl1⟩ : ℕ) := by
      have heq : T.filter (· < aj) = S.filter (fun y : Fin n ↦ (y : ℕ) < j - 1) := by
        ext y; simp only [T, Finset.mem_filter, Finset.mem_insert, Fin.lt_def, aj]
        exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy.resolve_left (by rintro rfl; simp at hlt), hlt⟩,
          fun ⟨hy, hlt⟩ ↦ ⟨Or.inr hy, hlt⟩⟩
      exact heq ▸ hcu
    have hσ0 : σ ⟨m, by omega⟩ = a0 := mkCase2Perm_apply_m hn hj2 hjn hl1 hln hSsub hScard ρ τ
    have hσ1 : σ ⟨m + 1, by omega⟩ = amax :=
      mkCase2Perm_apply_m1 hn hj2 hjn hl1 hln hSsub hScard ρ τ
    have hσ2 : σ ⟨m + 2, by omega⟩ = aj := by
      have happ := mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub hScard ρ τ
        (show n - l - 2 + 2 ≤ m + 2 by omega) (by omega) hT
      have hidx : (⟨m + 2 - (n - l - 2 + 2), by omega⟩ : Fin l) = ⟨0, hl1⟩ :=
        Fin.ext (by simp [m])
      calc σ ⟨m + 2, by omega⟩
          = T.orderEmbOfFin hT (ρ ⟨m + 2 - (n - l - 2 + 2), by omega⟩) := happ
        _ = T.orderEmbOfFin hT (ρ ⟨0, hl1⟩) := by rw [hidx]
        _ = aj := (orderEmbOfFin_apply_eq_iff_card_lt T hT
            (Finset.mem_insert_self _ _) _).mpr hTflt
    have hne0 : σ ⟨0, by omega⟩ ≠ a0 := by
      have h0_app := mkCase2Perm_apply_lt hn hj2 hjn hl1 hln hSsub hScard ρ τ
        (show 0 < n - l - 2 by omega) hT'
      rw [show σ ⟨0, by omega⟩ = T'.orderEmbOfFin hT' (τ ⟨0, hm1⟩) from h0_app]
      have hx' := Finset.orderEmbOfFin_mem T' hT' (τ ⟨0, hm1⟩)
      exact Fin.ne_of_val_ne (Finset.mem_filter.mp (Finset.sdiff_subset hx')).2.1
    have hpos : lOf σ = l := by
      have hsym : σ.symm amax = ⟨m + 1, by omega⟩ := σ.symm_apply_eq.mpr hσ1.symm
      dsimp [lOf]; rw [hsym]; simp [m]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdes,
      (hasWordFactor_triple_iff σ a0 amax aj).mpr ⟨m, by omega, hσ0, hσ1, hσ2⟩, hne0⟩, hpos⟩
  · rintro ⟨⟨S₁, hSmem₁⟩, ρ₁, τ₁⟩ _ ⟨⟨S₂, hSmem₂⟩, ρ₂, τ₂⟩ _ heq
    dsimp only at heq
    obtain ⟨hSsub₁, hScard₁⟩ := Finset.mem_powersetCard.mp hSmem₁
    obtain ⟨hSsub₂, hScard₂⟩ := Finset.mem_powersetCard.mp hSmem₂
    have heq' : mkCase2Perm hn hj2 hjn hl1 hln hSsub₁ hScard₁ ρ₁ τ₁ =
        mkCase2Perm hn hj2 hjn hl1 hln hSsub₂ hScard₂ ρ₂ τ₂ := heq
    let m := n - l - 2
    have hT_eq : ∀ {S : Finset (Fin n)} (hSsub : S ⊆ remFinset n j) (hScard : S.card = l - 1)
        (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l - 2))),
        insert aj S = (Finset.univ.filter fun i : Fin n ↦ m + 2 ≤ (i : ℕ)).image
          (mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ) := by
      intro S hSsub hScard ρ τ
      have haj_not : aj ∉ S := fun h ↦ by
        have := (Finset.mem_filter.mp (hSsub h)).2; simp [aj] at this
      have hT : (insert aj S).card = l := by
        rw [Finset.card_insert_of_notMem haj_not, hScard]; omega
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hy ↦ ?_, fun ⟨i, him, hiy⟩ ↦ ?_⟩
      · have hyr : y ∈ Set.range ((insert aj S).orderEmbOfFin hT) := by
          rwa [Finset.range_orderEmbOfFin]
        obtain ⟨q, rfl⟩ := hyr
        obtain ⟨r, rfl⟩ := ρ.surjective q
        refine ⟨⟨m + 2 + r, by omega⟩, by simp, ?_⟩
        rw [mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub hScard ρ τ (by simp [m]) (by omega) hT]
        congr 2; exact Fin.ext (by dsimp [m]; omega)
      · subst hiy
        have happ := mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub hScard ρ τ him i.isLt hT
        change (mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ) ⟨(i : ℕ), i.isLt⟩ ∈ insert aj S
        rw [happ]; exact Finset.orderEmbOfFin_mem _ _ _
    have hTeq : insert aj S₁ = insert aj S₂ := by
      rw [hT_eq hSsub₁ hScard₁ ρ₁ τ₁, heq', ← hT_eq hSsub₂ hScard₂ ρ₂ τ₂]
    have haj₁ : aj ∉ S₁ := fun h ↦ by
      have := (Finset.mem_filter.mp (hSsub₁ h)).2; simp [aj] at this
    have haj₂ : aj ∉ S₂ := fun h ↦ by
      have := (Finset.mem_filter.mp (hSsub₂ h)).2; simp [aj] at this
    have hSeq : S₁ = S₂ := by rw [← Finset.erase_insert haj₁, hTeq, Finset.erase_insert haj₂]
    subst hSeq
    have heq'' : mkCase2Perm hn hj2 hjn hl1 hln hSsub₁ hScard₁ ρ₁ τ₁ =
        mkCase2Perm hn hj2 hjn hl1 hln hSsub₂ hScard₂ ρ₂ τ₂ := heq'
    have hT : (insert aj S₁).card = l := by
      rw [Finset.card_insert_of_notMem haj₁, hScard₁]; omega
    have hT' : (remFinset n j \ S₁).card = m := by
      rw [Finset.card_sdiff_of_subset hSsub₁, card_remFinset hn hj2 hjn, hScard₁]; omega
    have hρ_eq : ρ₁ = ρ₂ := Equiv.ext fun q ↦ by
      have hc := Equiv.congr_fun heq'' ⟨m + 2 + q, by omega⟩
      have hL := mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub₁ hScard₁ ρ₁ τ₁
        (show n - l - 2 + 2 ≤ m + 2 + q by omega) (by omega) hT
      have hR := mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub₂ hScard₂ ρ₂ τ₂
        (show n - l - 2 + 2 ≤ m + 2 + q by omega) (by omega) hT
      have hidx : (⟨m + 2 + (q : ℕ) - (n - l - 2 + 2), by omega⟩ : Fin l) = q :=
        Fin.ext (by dsimp [m]; omega)
      rw [hL, hR, hidx] at hc
      exact ((insert aj S₁).orderEmbOfFin hT).injective hc
    have hτ_eq : τ₁ = τ₂ := Equiv.ext fun q ↦ by
      have hc := Equiv.congr_fun heq'' ⟨q, by omega⟩
      have hL := mkCase2Perm_apply_lt hn hj2 hjn hl1 hln hSsub₁ hScard₁ ρ₁ τ₁
        (show (q : ℕ) < n - l - 2 by omega) hT'
      have hR := mkCase2Perm_apply_lt hn hj2 hjn hl1 hln hSsub₂ hScard₂ ρ₂ τ₂
        (show (q : ℕ) < n - l - 2 by omega) hT'
      rw [hL, hR] at hc
      exact ((remFinset n j \ S₁).orderEmbOfFin hT').injective hc
    exact Prod.ext rfl (Prod.ext hρ_eq hτ_eq)
  · intro σ hσ
    obtain ⟨hσf, hpos⟩ := Finset.mem_filter.mp hσ
    obtain ⟨_, hdes, hfac, _⟩ := Finset.mem_filter.mp hσf
    obtain ⟨p, hp, hp0, hp1, hp2⟩ := (hasWordFactor_triple_iff σ a0 amax aj).mp hfac
    let m := n - l - 2
    have hpm : p = m := by
      have hsym : σ.symm amax = ⟨p + 1, by omega⟩ := σ.symm_apply_eq.mpr hp1.symm
      dsimp [lOf] at hpos; rw [hsym] at hpos; simp at hpos; omega
    subst hpm
    let S : Finset (Fin n) :=
      (Finset.univ.filter fun i : Fin n ↦ m + 3 ≤ (i : ℕ)).map σ.toEmbedding
    have hSsub : S ⊆ remFinset n j := fun y hy ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      have him : m + 3 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro h0; have := σ.injective ((Fin.ext h0 : σ i = a0).trans hp0.symm)
        simp [Fin.ext_iff] at this; omega
      · intro hj; have := σ.injective ((Fin.ext hj : σ i = aj).trans hp2.symm)
        simp [Fin.ext_iff] at this; omega
      · intro hm; have := σ.injective ((Fin.ext hm : σ i = amax).trans hp1.symm)
        simp [Fin.ext_iff] at this; omega
    have hScard : S.card = l - 1 := by
      rw [Finset.card_map]
      have hbij : (Finset.univ.filter fun i : Fin n ↦ m + 3 ≤ (i : ℕ)).card =
          (Finset.Ico (m + 3) n).card :=
        Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ by obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
                         exact ⟨⟨r, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]; omega
    let T : Finset (Fin n) := insert aj S
    let T' : Finset (Fin n) := remFinset n j \ S
    have haj_not : aj ∉ S := fun h ↦ by
      have := (Finset.mem_filter.mp (hSsub h)).2; simp [aj] at this
    have hT : T.card = l := by rw [Finset.card_insert_of_notMem haj_not, hScard]; omega
    have hT' : T'.card = m := by
      rw [Finset.card_sdiff_of_subset hSsub, card_remFinset hn hj2 hjn, hScard]; omega
    have hmem_T : ∀ q : Fin l, σ ⟨m + 2 + q, by omega⟩ ∈ T := fun q ↦ by
      rcases eq_or_ne (q : ℕ) 0 with hq0 | hq0
      · have e : (⟨m + 2 + q, by omega⟩ : Fin n) = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [e, hp2]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨m + 2 + q, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩)
    have hmem_T' : ∀ q : Fin m, σ ⟨q, by omega⟩ ∈ T' := fun q ↦ by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · intro h0; have := σ.injective ((Fin.ext h0 : σ _ = a0).trans hp0.symm)
        simp [Fin.ext_iff] at this; omega
      · intro hj; have := σ.injective ((Fin.ext hj : σ _ = aj).trans hp2.symm)
        simp [Fin.ext_iff] at this; omega
      · intro hm; have := σ.injective ((Fin.ext hm : σ _ = amax).trans hp1.symm)
        simp [Fin.ext_iff] at this; omega
      · intro hs
        obtain ⟨i, hi, hi_eq⟩ := Finset.mem_map.mp hs
        have him : m + 3 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        have := σ.injective hi_eq; simp [Fin.ext_iff] at this; omega
    let g₁ : Fin l → Fin l := fun q ↦
      (T.orderIsoOfFin hT).symm ⟨σ ⟨m + 2 + q, by omega⟩, hmem_T q⟩
    have hg₁_inj : Function.Injective g₁ := fun q₁ q₂ h ↦ by
      have hs := congr_arg Subtype.val ((T.orderIsoOfFin hT).symm.injective h)
      have hi := congr_arg Fin.val (σ.injective hs); simp at hi; omega
    let ρ : Perm (Fin l) := Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj)
    let g₂ : Fin m → Fin m := fun q ↦
      (T'.orderIsoOfFin hT').symm ⟨σ ⟨q, by omega⟩, hmem_T' q⟩
    have hg₂_inj : Function.Injective g₂ := fun q₁ q₂ h ↦ by
      have hs := congr_arg Subtype.val ((T'.orderIsoOfFin hT').symm.injective h)
      exact Fin.ext (by simpa using congr_arg Fin.val (σ.injective hs))
    let τ : Perm (Fin m) := Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj)
    have hρ_app : ∀ q : Fin l, T.orderEmbOfFin hT (ρ q) = σ ⟨m + 2 + q, by omega⟩ := fun q ↦ by
      change ((T.orderIsoOfFin hT) ((T.orderIsoOfFin hT).symm _) : Fin n) = _
      rw [OrderIso.apply_symm_apply]
    have hτ_app : ∀ q : Fin m, T'.orderEmbOfFin hT' (τ q) = σ ⟨q, by omega⟩ := fun q ↦ by
      change ((T'.orderIsoOfFin hT') ((T'.orderIsoOfFin hT').symm _) : Fin n) = _
      rw [OrderIso.apply_symm_apply]
    have hmk : mkCase2Perm hn hj2 hjn hl1 hln hSsub hScard ρ τ = σ := Equiv.ext fun i ↦ by
      by_cases hi1 : (i : ℕ) < m
      · rw [show i = ⟨(i : ℕ), i.isLt⟩ from Fin.ext rfl,
          mkCase2Perm_apply_lt hn hj2 hjn hl1 hln hSsub hScard ρ τ hi1 hT']
        exact hτ_app ⟨i, hi1⟩
      · by_cases hi2 : (i : ℕ) = m
        · rw [show i = ⟨m, by omega⟩ from Fin.ext hi2,
            mkCase2Perm_apply_m hn hj2 hjn hl1 hln hSsub hScard ρ τ]
          exact hp0.symm
        · by_cases hi3 : (i : ℕ) = m + 1
          · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi3,
              mkCase2Perm_apply_m1 hn hj2 hjn hl1 hln hSsub hScard ρ τ]
            exact hp1.symm
          · rw [show i = ⟨(i : ℕ), i.isLt⟩ from Fin.ext rfl,
              mkCase2Perm_apply_ge hn hj2 hjn hl1 hln hSsub hScard ρ τ (by omega) i.isLt hT]
            exact (hρ_app ⟨(i : ℕ) - (m + 2), by omega⟩).trans
              (congr_arg σ (Fin.ext (by dsimp; omega)))
    have hSmem : S ∈ (remFinset n j).powersetCard (l - 1) :=
      Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩
    have hcu : (S.filter (fun y : Fin n ↦ (y : ℕ) < j - 1)).card = (ρ ⟨0, hl1⟩ : ℕ) := by
      have h0_eq : T.orderEmbOfFin hT (ρ ⟨0, hl1⟩) = aj := by
        rw [hρ_app ⟨0, hl1⟩]; exact hp2
      have hcT := (orderEmbOfFin_apply_eq_iff_card_lt T hT
        (Finset.mem_insert_self _ _) (ρ ⟨0, hl1⟩)).mp h0_eq
      have heq : T.filter (· < aj) = S.filter (fun y : Fin n ↦ (y : ℕ) < j - 1) := by
        ext y; simp only [T, Finset.mem_filter, Finset.mem_insert, Fin.lt_def, aj]
        exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy.resolve_left (by rintro rfl; simp at hlt), hlt⟩,
          fun ⟨hy, hlt⟩ ↦ ⟨Or.inr hy, hlt⟩⟩
      rwa [heq] at hcT
    have hrdes : τ.descentCount + 2 + ρ.descentCount = d := by
      rw [← mkCase2Perm_descentCount_of_lt hn hj2 hjn hl1 hln3 hSsub hScard ρ τ, hmk, hdes]
    exact ⟨(⟨S, hSmem⟩, ρ, τ), Finset.mem_filter.mpr ⟨by simp, hcu, hrdes⟩, hmk⟩

private noncomputable def mkCase3Perm {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin (n - 2))) :
    Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    if (i : ℕ) = 0 then ⟨0, by omega⟩
    else if (i : ℕ) = 1 then ⟨n - 1, by omega⟩
    else ⟨(ρ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) + 1, by have := (ρ ⟨(i : ℕ) - 2, by omega⟩).isLt; omega⟩
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    dsimp only [f] at heq
    by_cases h1 : (i₁ : ℕ) = 0 <;> by_cases h2 : (i₂ : ℕ) = 0
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [h1, h2, ↓reduceIte] at heq
      split_ifs at heq
      · simp [Fin.ext_iff] at heq; omega
      · simp [Fin.ext_iff] at heq
    · simp only [h1, h2, ↓reduceIte] at heq
      split_ifs at heq
      · simp [Fin.ext_iff] at heq; omega
      · simp [Fin.ext_iff] at heq
    · simp only [h1, h2, ↓reduceIte] at heq
      by_cases e1 : (i₁ : ℕ) = 1 <;> by_cases e2 : (i₂ : ℕ) = 1
      · exact Fin.ext (e1.trans e2.symm)
      · simp only [e1, e2, ↓reduceIte, Fin.ext_iff] at heq
        have := (ρ ⟨(i₂ : ℕ) - 2, by omega⟩).isLt; omega
      · simp only [e1, e2, ↓reduceIte, Fin.ext_iff] at heq
        have := (ρ ⟨(i₁ : ℕ) - 2, by omega⟩).isLt; omega
      · simp only [e1, e2, ↓reduceIte, Fin.ext_iff] at heq
        have hr := congr_arg Fin.val (ρ.injective (Fin.ext (by omega :
          (ρ ⟨(i₁ : ℕ) - 2, by omega⟩ : ℕ) = (ρ ⟨(i₂ : ℕ) - 2, by omega⟩ : ℕ))))
        exact Fin.ext (by dsimp at hr; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma mkCase3Perm_apply_zero {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin (n - 2))) :
    mkCase3Perm hn ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [mkCase3Perm]

private lemma mkCase3Perm_apply_one {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin (n - 2))) :
    mkCase3Perm hn ρ ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by simp [mkCase3Perm]

private lemma mkCase3Perm_apply_ge {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin (n - 2)))
    {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i < n) :
    (mkCase3Perm hn ρ ⟨i, hi2⟩ : ℕ) = (ρ ⟨i - 2, by omega⟩ : ℕ) + 1 := by
  simp [mkCase3Perm, show i ≠ 0 by omega, show i ≠ 1 by omega]

private lemma mkCase3Perm_descentCount {n : ℕ} (hn : 3 ≤ n) (ρ : Perm (Fin (n - 2))) :
    (mkCase3Perm hn ρ).descentCount = 1 + ρ.descentCount := by
  let σ := mkCase3Perm hn ρ
  have h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := mkCase3Perm_apply_zero hn ρ
  have h1 : σ ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := mkCase3Perm_apply_one hn ρ
  have hge : ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i < n),
      (σ ⟨i, hi2⟩ : ℕ) = (ρ ⟨i - 2, by omega⟩ : ℕ) + 1 :=
    fun _ hi1 hi2 ↦ mkCase3Perm_apply_ge hn ρ hi1 hi2
  change σ.descentCount = _
  rw [descentCount_eq_card_Ico σ, descentCount_eq_card_Ico ρ]
  have hsplit : Finset.Ico 0 (n - 1) = Finset.Ico 0 2 ∪ Finset.Ico 2 (n - 1) :=
    (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le 2) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico 0 2) (Finset.Ico 2 (n - 1)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · have hset : (Finset.Ico 0 2).filter (isDescIdx σ) = {1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hi2⟩, ⟨_, hlt⟩⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [h1, h0, Fin.lt_def] at hlt; simp at hlt
        · rfl
      · subst h; refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
        rw [Fin.lt_def, hge 2 le_rfl (by omega), h1]; simp
        have := (ρ ⟨0, by omega⟩).isLt; omega
    rw [hset, Finset.card_singleton]
  · refine Finset.card_bij (fun i _ ↦ i - 2) ?_ ?_ ?_
    · intro i hi
      obtain ⟨him, _, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp him
      rw [Fin.lt_def, hge (i + 1) (by omega) (by omega), hge i hi1 (by omega)] at hlt
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ⟨by omega, ?_⟩⟩
      rw [Fin.lt_def]
      have e : (⟨i + 1 - 2, by omega⟩ : Fin (n - 2)) = ⟨i - 2 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e] at hlt; omega
    · intro i₁ h₁ i₂ h₂ heq
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1; omega
    · intro r hr
      obtain ⟨hrm, _, hlt⟩ := Finset.mem_filter.mp hr
      have hrl : r < n - 2 - 1 := (Finset.mem_Ico.mp hrm).2
      refine ⟨r + 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        ⟨by omega, ?_⟩⟩, by omega⟩
      rw [Fin.lt_def, hge (r + 2 + 1) (by omega) (by omega), hge (r + 2) (by omega) (by omega)]
      rw [Fin.lt_def] at hlt
      have e1 : (⟨r + 2 + 1 - 2, by omega⟩ : Fin (n - 2)) = ⟨r + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have e2 : (⟨r + 2 - 2, by omega⟩ : Fin (n - 2)) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, e2]; omega

private lemma card_factorCase3 {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩] ∧
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩).card =
      refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 1) ((j : ℤ) - 1) := by
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  rcases d with _ | k
  · rw [Nat.cast_zero, zero_sub, refinedEulerian_eq_zero_of_not_bounds (by omega),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨hdes, hfac, h0⟩
    obtain ⟨p, hp, hp0, hp1, hp2⟩ := (hasWordFactor_triple_iff σ a0 amax aj).mp hfac
    have hpz : p = 0 := Fin.val_eq_of_eq (σ.injective (hp0.trans h0.symm))
    subst hpz
    have hlt : σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ := by
      rw [hp2, hp1, Fin.lt_def]; simp [aj, amax]; omega
    have hmem : 1 ∈ (Finset.Ico 0 (n - 1)).filter (isDescIdx σ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, hlt⟩⟩
    have hpos := Finset.card_pos.mpr ⟨1, hmem⟩
    rw [← descentCount_eq_card_Ico σ, hdes] at hpos; omega
  · rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
      show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
      show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega]
    change _ = refinedEulerian (n - 2 : ℕ) (k : ℕ) (j - 1 : ℕ)
    rw [refinedEulerian_natCast (by omega) k (by omega) (by omega)]
    symm
    refine Finset.card_bij (fun ρ _ ↦ mkCase3Perm hn ρ) ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨_, hdes, _⟩ := Finset.mem_filter.mp hρ
      set σ := mkCase3Perm hn ρ
      have hσ0 : σ ⟨0, by omega⟩ = a0 := mkCase3Perm_apply_zero hn ρ
      have hσ1 : σ ⟨1, by omega⟩ = amax := mkCase3Perm_apply_one hn ρ
      have hσ2 : σ ⟨2, by omega⟩ = aj := Fin.ext <| by
        rw [show (σ ⟨2, by omega⟩ : ℕ) = (mkCase3Perm hn ρ ⟨2, by omega⟩ : ℕ) by rfl,
          mkCase3Perm_apply_ge hn ρ le_rfl (by omega)]
        simp [aj] at *; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [mkCase3Perm_descentCount hn ρ, hdes]; omega,
        (hasWordFactor_triple_iff σ a0 amax aj).mpr ⟨0, by omega, hσ0, hσ1, hσ2⟩, hσ0⟩
    · intro ρ₁ _ ρ₂ _ heq
      refine Equiv.ext fun q ↦ Fin.ext ?_
      have hc := congr_arg Fin.val (Equiv.congr_fun heq ⟨(q : ℕ) + 2, by omega⟩)
      rw [mkCase3Perm_apply_ge hn ρ₁ (by omega) (by omega),
        mkCase3Perm_apply_ge hn ρ₂ (by omega) (by omega)] at hc
      have e : (⟨(q : ℕ) + 2 - 2, by omega⟩ : Fin (n - 2)) = q := Fin.ext (by dsimp; omega)
      rw [e] at hc; omega
    · intro σ hσ
      obtain ⟨_, hdes, hfac, h0⟩ := Finset.mem_filter.mp hσ
      obtain ⟨p, hp, hp0, hp1, hp2⟩ := (hasWordFactor_triple_iff σ a0 amax aj).mp hfac
      have hpz : p = 0 := Fin.val_eq_of_eq (σ.injective (hp0.trans h0.symm))
      subst hpz
      have hbounds : ∀ q : Fin (n - 2),
          1 ≤ (σ ⟨(q : ℕ) + 2, by omega⟩ : ℕ) ∧ (σ ⟨(q : ℕ) + 2, by omega⟩ : ℕ) ≤ n - 2 :=
        fun q ↦ by
          have hv := (σ ⟨(q : ℕ) + 2, by omega⟩).isLt
          have hne0 : (σ ⟨(q : ℕ) + 2, by omega⟩ : ℕ) ≠ 0 := fun hz ↦ by
            have := σ.injective ((Fin.ext hz : σ _ = a0).trans h0.symm)
            simp [Fin.ext_iff] at this
          have hnem : (σ ⟨(q : ℕ) + 2, by omega⟩ : ℕ) ≠ n - 1 := fun hm ↦ by
            have := σ.injective ((Fin.ext hm : σ _ = amax).trans hp1.symm)
            simp [Fin.ext_iff] at this
          omega
      let g : Fin (n - 2) → Fin (n - 2) := fun q ↦
        ⟨(σ ⟨(q : ℕ) + 2, by omega⟩ : ℕ) - 1, by have := hbounds q; omega⟩
      have hginj : Function.Injective g := fun q₁ q₂ h ↦ by
        have hv := congr_arg Fin.val h; dsimp [g] at hv
        have hb₁ := hbounds q₁; have hb₂ := hbounds q₂
        have hs := σ.injective (Fin.ext (by omega :
          (σ ⟨(q₁ : ℕ) + 2, _⟩ : ℕ) = (σ ⟨(q₂ : ℕ) + 2, _⟩ : ℕ)))
        have hfv := congr_arg Fin.val hs; exact Fin.ext (by dsimp at hfv; omega)
      let ρ : Perm (Fin (n - 2)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      have hmk : mkCase3Perm hn ρ = σ := Equiv.ext fun i ↦ by
        by_cases hi0 : (i : ℕ) = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, mkCase3Perm_apply_zero hn ρ]
          exact h0.symm
        · by_cases hi1 : (i : ℕ) = 1
          · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, mkCase3Perm_apply_one hn ρ]
            exact hp1.symm
          · have hb := hbounds ⟨(i : ℕ) - 2, by omega⟩
            have hρv : (ρ ⟨(i : ℕ) - 2, by omega⟩ : ℕ) =
                (σ ⟨(i : ℕ) - 2 + 2, by omega⟩ : ℕ) - 1 := rfl
            ext
            rw [show (mkCase3Perm hn ρ i : ℕ) =
              (mkCase3Perm hn ρ ⟨(i : ℕ), i.isLt⟩ : ℕ) by rfl,
              mkCase3Perm_apply_ge hn ρ (by omega) i.isLt, hρv]
            have e : (⟨(i : ℕ) - 2 + 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            rw [e] at hb ⊢; omega
      have hρdes : ρ.descentCount = k := by
        have := mkCase3Perm_descentCount hn ρ; rw [hmk, hdes] at this; omega
      have hρ0 : (ρ ⟨0, by omega⟩ : ℕ) + 1 = j - 1 := by
        change (σ ⟨2, by omega⟩ : ℕ) - 1 + 1 = j - 1
        rw [hp2]; simp [aj]; omega
      exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρdes, hρ0⟩, hmk⟩

private lemma card_factor0nj {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨j - 1, by omega⟩]).card =
      (∑ l ∈ Finset.Icc 1 (n - 3), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j - 1) l),
          (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
            eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
            refinedEulerian l ((k : ℤ) - 1) (u + 1)) +
        refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 1) ((j : ℤ) - 1) := by
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  let C2 := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.descentCount = d ∧ HasWordFactor σ [a0, amax, aj] ∧ σ a0 ≠ a0
  let C3 := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.descentCount = d ∧ HasWordFactor σ [a0, amax, aj] ∧ σ a0 = a0
  have hunion : (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.descentCount = d ∧ HasWordFactor σ [a0, amax, aj]) = C2 ∪ C3 := by
    ext σ; simp only [C2, C3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : σ a0 = a0 <;> tauto
  have hdisj : Disjoint C2 C3 := Finset.disjoint_left.mpr fun σ h2 h3 ↦
    (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h3).2.2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_factorCase2 hn hj2 hjn,
    card_factorCase3 hn hj2 hjn]

private lemma sum_case2_slice_last {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hd : d + 1 ≤ n) :
    ∑ k ∈ Finset.range (n - 2 + 1), ∑ u ∈ Finset.range (min (j - 1) (n - 2)),
      (j - 2).choose u * (n - j - 1).choose (n - 2 - 1 - u) *
        eulerianSeq ((n : ℤ) - (n - 2 : ℕ) - 2) ((d : ℤ) - k - 1) *
        refinedEulerian (n - 2 : ℕ) ((k : ℤ) - 1) (u + 1) =
      refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 2) ((j : ℤ) - 1) := by
  have hmin : min (j - 1) (n - 2) = j - 1 := Nat.min_eq_left (by omega)
  have hn0 : (n : ℤ) - (n - 2 : ℕ) - 2 = 0 := by omega
  rw [hmin, hn0]
  have hinner : ∀ k : ℕ, ∑ u ∈ Finset.range (j - 1),
      (j - 2).choose u * (n - j - 1).choose (n - 2 - 1 - u) *
        eulerianSeq 0 ((d : ℤ) - k - 1) *
        refinedEulerian (n - 2 : ℕ) ((k : ℤ) - 1) (u + 1) =
      eulerianSeq 0 ((d : ℤ) - k - 1) *
        refinedEulerian ((n : ℤ) - 2) ((k : ℤ) - 1) ((j : ℤ) - 1) := fun k ↦ by
    rw [Finset.sum_eq_single (j - 2)]
    · rw [Nat.choose_self, show n - 2 - 1 - (j - 2) = n - j - 1 by omega, Nat.choose_self,
        one_mul, one_mul, show ((j - 2 : ℕ) : ℤ) + 1 = (j : ℤ) - 1 by omega,
        show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
    · intro u hu hne
      have hul : u < j - 2 := by rw [Finset.mem_range] at hu; omega
      rw [Nat.choose_eq_zero_of_lt (by omega : n - j - 1 < n - 2 - 1 - u)]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  simp_rw [hinner]
  rcases d with _ | r
  · rw [Nat.cast_zero, zero_sub, refinedEulerian_eq_zero_of_not_bounds (by omega)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [eulerianSeq_eq_zero_of_lt_zero_right 0 (by omega), zero_mul]
  · rw [Finset.sum_eq_single r]
    · rw [show ((r + 1 : ℕ) : ℤ) - (r : ℤ) - 1 = 0 by omega, eulerianSeq_zero_zero, one_mul,
        show (r : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) - 2 by omega]
    · intro k _ hkr
      rw [eulerianSeq_zero_of_ne_zero (by omega), zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma sum_case1_from_rev {n d j : ℕ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j + 1 ≤ n)
    (hdn : d + 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦ σ.descentCount = d ∧
      HasWordFactor σ [⟨j - 1, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩]).card =
      ∑ l ∈ Finset.Icc 1 (n - 2), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j - 1) l),
          (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
            eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
            refinedEulerian l ((l : ℤ) - 1 - k) (u + 1) := by
  rw [card_factorCase1_eq_card_rev hn hj2 hjn, card_factor0nj hn hj2 hjn]
  set d' := n - 1 - d
  have hicc : Finset.Icc 1 (n - 2) = insert (n - 2) (Finset.Icc 1 (n - 3)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  let g : ℕ → ℕ := fun l ↦ ∑ k ∈ Finset.range (l + 1), ∑ u ∈ Finset.range (min (j - 1) l),
    (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
      eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
      refinedEulerian l ((l : ℤ) - 1 - k) (u + 1)
  let h : ℕ → ℕ := fun l ↦ ∑ k ∈ Finset.range (l + 1), ∑ u ∈ Finset.range (min (j - 1) l),
    (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
      eulerianSeq ((n : ℤ) - l - 2) ((d' : ℤ) - k - 1) *
      refinedEulerian l ((k : ℤ) - 1) (u + 1)
  have hlast_g : g (n - 2) = refinedEulerian ((n : ℤ) - 2) ((d' : ℤ) - 1) ((j : ℤ) - 1) := by
    dsimp [g]
    have hmin : min (j - 1) (n - 2) = j - 1 := Nat.min_eq_left (by omega)
    have hn0 : (n : ℤ) - (n - 2 : ℕ) - 2 = 0 := by omega
    rw [hmin, hn0]
    have hinner : ∀ k : ℕ, ∑ u ∈ Finset.range (j - 1),
        (j - 2).choose u * (n - j - 1).choose (n - 2 - 1 - u) *
          eulerianSeq 0 ((d : ℤ) - k - 1) *
          refinedEulerian (n - 2 : ℕ) (((n - 2 : ℕ) : ℤ) - 1 - k) (u + 1) =
        eulerianSeq 0 ((d : ℤ) - k - 1) *
          refinedEulerian ((n : ℤ) - 2) ((n : ℤ) - 3 - k) ((j : ℤ) - 1) := fun k ↦ by
      rw [Finset.sum_eq_single (j - 2)]
      · rw [Nat.choose_self, show n - 2 - 1 - (j - 2) = n - j - 1 by omega, Nat.choose_self,
          one_mul, one_mul, show ((j - 2 : ℕ) : ℤ) + 1 = (j : ℤ) - 1 by omega,
          show ((n - 2 : ℕ) : ℤ) - 1 - k = (n : ℤ) - 3 - k by omega,
          show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
      · intro u hu hne
        have hul : u < j - 2 := by rw [Finset.mem_range] at hu; omega
        rw [Nat.choose_eq_zero_of_lt (by omega : n - j - 1 < n - 2 - 1 - u)]; simp
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    simp_rw [hinner]
    rcases d with _ | r
    · rw [Finset.sum_eq_zero]
      · rw [show (d' : ℤ) - 1 = (n : ℤ) - 2 by omega,
          refinedEulerian_eq_zero_of_not_bounds (by omega)]
      · intro k _; rw [eulerianSeq_eq_zero_of_lt_zero_right 0 (by omega), zero_mul]
    · rw [Finset.sum_eq_single r]
      · rw [show ((r + 1 : ℕ) : ℤ) - (r : ℤ) - 1 = 0 by omega, eulerianSeq_zero_zero, one_mul,
          show (n : ℤ) - 3 - r = (d' : ℤ) - 1 by omega]
      · intro k _ hkr
        rw [eulerianSeq_zero_of_ne_zero (by omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h13 : ∑ l ∈ Finset.Icc 1 (n - 3), h l = ∑ l ∈ Finset.Icc 1 (n - 3), g l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hln3⟩ := Finset.mem_Icc.mp hl
    dsimp [h, g]
    have hflip := Finset.sum_range_reflect (fun k ↦ ∑ u ∈ Finset.range (min (j - 1) l),
      (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
        eulerianSeq ((n : ℤ) - l - 2) ((d' : ℤ) - k - 1) *
        refinedEulerian l ((k : ℤ) - 1) (u + 1)) (l + 1)
    rw [← hflip]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mem_range] at hk
    have h_eul : eulerianSeq ((n : ℤ) - l - 2) ((d' : ℤ) - ((l + 1 - 1 - k : ℕ) : ℤ) - 1) =
        eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) := by
      have he := eulerianSeq_sub (n := (n : ℤ) - l - 2) (by omega) ((d : ℤ) - k - 1)
      rwa [show ((n : ℤ) - l - 2) - 1 - ((d : ℤ) - k - 1) =
        (d' : ℤ) - ((l + 1 - 1 - k : ℕ) : ℤ) - 1 by omega] at he
    rw [h_eul, show ((l + 1 - 1 - k : ℕ) : ℤ) - 1 = (l : ℤ) - 1 - k by omega]
  change (∑ l ∈ Finset.Icc 1 (n - 3), h l) +
    refinedEulerian ((n : ℤ) - 2) ((d' : ℤ) - 1) ((j : ℤ) - 1) =
    ∑ l ∈ Finset.Icc 1 (n - 2), g l
  rw [hicc, Finset.sum_insert (by simp; omega), h13, hlast_g, add_comm]

private lemma sum_u_min_eq_sum_u_range (n j l k : ℕ) (d : ℤ) :
    ∑ u ∈ Finset.range (min (j - 1) l),
      ((j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
        eulerianSeq ((n : ℤ) - l - 2) (d - k - 1) *
        symmRefinedEulerian l k (u + 1) : ℤ) =
    ∑ u ∈ Finset.range (j - 1),
      ((j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
        eulerianSeq ((n : ℤ) - l - 2) (d - k - 1) *
        symmRefinedEulerian l k (u + 1) : ℤ) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun u hu hnot ↦ ?_
  rw [Finset.mem_range] at hu hnot
  rw [symmRefinedEulerian_eq_zero_of_not_bounds (by omega)]; simp

/-- Combinatorial decomposition of the factor Eulerian number $E(n, d, j)$ for $n \ge 3$,
$2 \le j \le n - 1$, and $0 \le d \le n - 1$, with $u < \min(j - 1, l)$ so every binomial
index $l - 1 - u$ is manifestly nonnegative. -/
theorem factorEulerian_eq_sum_min {n d j : ℤ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (hd0 : 0 ≤ d) (hdn : d ≤ n - 1) :
    (factorEulerian n d j : ℤ) =
      (∑ l ∈ Finset.Icc 1 (n.toNat - 2), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j.toNat - 1) l),
          ((j.toNat - 2).choose u * (n.toNat - j.toNat - 1).choose (l - 1 - u) *
            eulerianSeq (n - l - 2) (d - k - 1) * symmRefinedEulerian l k (u + 1) : ℤ)) +
      (refinedEulerian (n - 2) (d - 1) (j - 1) : ℤ) -
      (refinedEulerian (n - 2) (d - 2) (j - 1) : ℤ) := by
  lift n to ℕ using (by omega)
  lift d to ℕ using hd0
  lift j to ℕ using (by omega)
  simp only [Int.toNat_natCast]
  have hn' : 3 ≤ n := by omega
  have hj2' : 2 ≤ j := by omega
  have hjn' : j + 1 ≤ n := by omega
  have hdn' : d + 1 ≤ n := by omega
  rw [factorEulerian_natCast hn' hj2' hjn' hdn']
  let a0 : Fin n := ⟨0, by omega⟩
  let aj : Fin n := ⟨j - 1, by omega⟩
  let amax : Fin n := ⟨n - 1, by omega⟩
  let C1 := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.descentCount = d ∧ HasWordFactor σ [aj, amax, a0]
  let C0 := Finset.univ.filter fun σ : Perm (Fin n) ↦
    σ.descentCount = d ∧ HasWordFactor σ [a0, amax, aj]
  have hunion : (Finset.univ.filter fun σ : Perm (Fin n) ↦
      σ.descentCount = d ∧ (HasWordFactor σ [a0, amax, aj] ∨ HasWordFactor σ [aj, amax, a0])) =
      C1 ∪ C0 := by
    ext σ; simp only [C1, C0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint C1 C0 := Finset.disjoint_left.mpr fun σ h1 h0 ↦
    not_both_wordFactors hn' hj2' hjn' σ
      ⟨(Finset.mem_filter.mp h0).2.2, (Finset.mem_filter.mp h1).2.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hc1 := sum_case1_from_rev hn' hj2' hjn' hdn'
  have hc0 := card_factor0nj (d := d) hn' hj2' hjn'
  have hlast := sum_case2_slice_last hn' hj2' hjn' hdn'
  have hicc : Finset.Icc 1 (n - 2) = insert (n - 2) (Finset.Icc 1 (n - 3)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  let f2 : ℕ → ℕ := fun l ↦ ∑ k ∈ Finset.range (l + 1), ∑ u ∈ Finset.range (min (j - 1) l),
    (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
      eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
      refinedEulerian l ((k : ℤ) - 1) (u + 1)
  have hf2_split : ∑ l ∈ Finset.Icc 1 (n - 2), f2 l =
      f2 (n - 2) + ∑ l ∈ Finset.Icc 1 (n - 3), f2 l := by
    rw [hicc, Finset.sum_insert (by simp; omega)]
  have hcomb : (∑ l ∈ Finset.Icc 1 (n - 2), ∑ k ∈ Finset.range (l + 1),
      ∑ u ∈ Finset.range (min (j - 1) l),
        (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
          eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
          refinedEulerian l ((l : ℤ) - 1 - k) (u + 1)) +
      ∑ l ∈ Finset.Icc 1 (n - 2), f2 l =
      ∑ l ∈ Finset.Icc 1 (n - 2), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (min (j - 1) l),
          (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
            eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
            symmRefinedEulerian l k (u + 1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [f2]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [symmRefinedEulerian_def, show (l : ℤ) - (k : ℤ) - 1 = (l : ℤ) - 1 - k by omega, mul_add]
  change ((C1.card + C0.card : ℕ) : ℤ) = _
  rw [Nat.cast_add, hc1, hc0]
  have hf2_last : f2 (n - 2) = refinedEulerian ((n : ℤ) - 2) ((d : ℤ) - 2) ((j : ℤ) - 1) := hlast
  have hc0_eq : (∑ l ∈ Finset.Icc 1 (n - 3), ∑ k ∈ Finset.range (l + 1),
      ∑ u ∈ Finset.range (min (j - 1) l),
        (j - 2).choose u * (n - j - 1).choose (l - 1 - u) *
          eulerianSeq ((n : ℤ) - l - 2) ((d : ℤ) - k - 1) *
          refinedEulerian l ((k : ℤ) - 1) (u + 1)) = ∑ l ∈ Finset.Icc 1 (n - 3), f2 l := rfl
  rw [hc0_eq]
  zify at hcomb hf2_split hf2_last ⊢
  linarith

/-- Combinatorial formula for the factor Eulerian number $E(n, d, j)$ for $n \ge 3$,
$2 \le j \le n - 1$, and $0 \le d \le n - 1$, summing $k$ over $0 \le k \le l$ and $u$ over
$0 \le u \le j - 2$. -/
theorem factorEulerian_eq_sum {n d j : ℤ} (hn : 3 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1)
    (hd0 : 0 ≤ d) (hdn : d ≤ n - 1) :
    (factorEulerian n d j : ℤ) =
      (∑ l ∈ Finset.Icc 1 (n.toNat - 2), ∑ k ∈ Finset.range (l + 1),
        ∑ u ∈ Finset.range (j.toNat - 1),
          ((j.toNat - 2).choose u * (n.toNat - j.toNat - 1).choose (l - 1 - u) *
            eulerianSeq (n - l - 2) (d - k - 1) * symmRefinedEulerian l k (u + 1) : ℤ)) +
      (refinedEulerian (n - 2) (d - 1) (j - 1) : ℤ) -
      (refinedEulerian (n - 2) (d - 2) (j - 1) : ℤ) := by
  rw [factorEulerian_eq_sum_min hn hj2 hjn hd0 hdn]
  have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [hn_eq] using sum_u_min_eq_sum_u_range n.toNat j.toNat l k d

end Theorem31

/-! ### 2. Source Discrepancy Counterexamples for Printed Upper Bound $k \le l - 1$ -/

section Errata3

/-- Right-hand side over $\mathbb{Z}$ with the inner summation restricted to $0 \le k \le l - 1$
(`Finset.range l`), omitting the $k = l$ summand. -/
def printedRecEndjRHS (n d j : ℤ) : ℤ :=
  (∑ l ∈ Finset.Icc 1 (n.toNat - 2), ∑ k ∈ Finset.range l,
    ∑ u ∈ Finset.range (min (j.toNat - 1) l),
      ((j.toNat - 2).choose u * (n.toNat - j.toNat - 1).choose (l - 1 - u) *
        eulerianSeq (n - l - 2) (d - k - 1) * symmRefinedEulerian l k (u + 1) : ℤ)) +
  (refinedEulerian (n - 2) (d - 1) (j - 1) : ℤ) -
  (refinedEulerian (n - 2) (d - 2) (j - 1) : ℤ)

theorem printedRecEndjRHS_def (n d j : ℤ) :
    printedRecEndjRHS n d j =
      (∑ l ∈ Finset.Icc 1 (n.toNat - 2), ∑ k ∈ Finset.range l,
        ∑ u ∈ Finset.range (min (j.toNat - 1) l),
          ((j.toNat - 2).choose u * (n.toNat - j.toNat - 1).choose (l - 1 - u) *
            eulerianSeq (n - l - 2) (d - k - 1) * symmRefinedEulerian l k (u + 1) : ℤ)) +
      (refinedEulerian (n - 2) (d - 1) (j - 1) : ℤ) -
      (refinedEulerian (n - 2) (d - 2) (j - 1) : ℤ) := by rfl

/-- Equivalence between `printedRecEndjRHS` and the unclipped inner sum over
`u ∈ Finset.range (j.toNat - 1)` when $n \ge 0$, since $U(l, k, u + 1) = 0$ whenever
$u + 1 > l$. -/
theorem printedRecEndjRHS_eq_sum_range {n : ℤ} (hn : 0 ≤ n) (d j : ℤ) :
    printedRecEndjRHS n d j =
      (∑ l ∈ Finset.Icc 1 (n.toNat - 2), ∑ k ∈ Finset.range l,
        ∑ u ∈ Finset.range (j.toNat - 1),
          ((j.toNat - 2).choose u * (n.toNat - j.toNat - 1).choose (l - 1 - u) *
            eulerianSeq (n - l - 2) (d - k - 1) * symmRefinedEulerian l k (u + 1) : ℤ)) +
      (refinedEulerian (n - 2) (d - 1) (j - 1) : ℤ) -
      (refinedEulerian (n - 2) (d - 2) (j - 1) : ℤ) := by
  rw [printedRecEndjRHS_def]
  have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [hn_eq] using sum_u_min_eq_sum_u_range n.toNat j.toNat l k d

/-- At $(n, d, j) = (3, 2, 2)$, `printedRecEndjRHS 3 2 2` evaluates to $-1$. -/
theorem printedRecEndjRHS_three_two_two : printedRecEndjRHS 3 2 2 = -1 := by
  rw [printedRecEndjRHS_def]
  simp only [show (3 : ℤ).toNat = 3 by rfl, show (2 : ℤ).toNat = 2 by rfl,
    show 3 - 2 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, min_self,
    Finset.range_one, Nat.choose_self, Nat.sub_self]
  rw [show (3 : ℤ) - (1 : ℕ) - 2 = 0 by norm_num, show (2 : ℤ) - (0 : ℕ) - 1 = 1 by norm_num,
    eulerianSeq_zero_of_ne_zero one_ne_zero,
    show (3 : ℤ) - 2 = 1 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num,
    refinedEulerian_eq_zero_of_not_bounds (by omega : ¬(1 ≤ (1 : ℤ) ∧ (0 : ℤ) ≤ 1 ∧
      1 ≤ (1 : ℤ) - 1 ∧ 1 ≤ (1 : ℤ) ∧ 1 ≤ (1 : ℤ))), refinedEulerian_one_zero_one]
  norm_num

/-- At $(n, d, j) = (3, 2, 2)$, the factor Eulerian count $E(3, 2, 2)$ equals $0$. -/
theorem factorEulerian_three_two_two : factorEulerian 3 2 2 = 0 :=
  factorEulerian_eq_zero_of_not_bounds (by omega)

/-- Counterexample at $(n, d, j) = (3, 2, 2)$ under $n \ge 3$, $2 \le j \le n - 1$,
$0 \le d \le n - 1$: `printedRecEndjRHS 3 2 2 = -1` whereas `factorEulerian 3 2 2 = 0`. -/
theorem printedRecEndjRHS_three_two_two_ne :
    printedRecEndjRHS 3 2 2 ≠ (factorEulerian 3 2 2 : ℤ) := by
  rw [printedRecEndjRHS_three_two_two, factorEulerian_three_two_two]; decide

/-- At $(n, d, j) = (4, 2, 2)$, `printedRecEndjRHS 4 2 2` evaluates to $1$. -/
theorem printedRecEndjRHS_four_two_two : printedRecEndjRHS 4 2 2 = 1 := by
  rw [printedRecEndjRHS_def]
  have hicc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  simp only [show (4 : ℤ).toNat = 4 by rfl, show (2 : ℤ).toNat = 2 by rfl,
    show 4 - 2 = 2 by rfl, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
    hicc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  simp only [show min 1 1 = 1 by rfl, show min 1 2 = 1 by rfl, Finset.range_one,
    Finset.sum_singleton, hr2, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Nat.choose_zero_right, one_mul, Nat.cast_zero, Nat.cast_one]
  have he11 : eulerianSeq 1 1 = 0 := eulerianSeq_eq_zero_of_le le_rfl le_rfl
  have he01 : eulerianSeq 0 1 = 0 := eulerianSeq_zero_of_ne_zero one_ne_zero
  have hu211 : symmRefinedEulerian 2 1 1 = 2 := by
    rw [symmRefinedEulerian_def, show (2 : ℤ) - 1 - 1 = 0 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num, refinedEulerian_one_right (by omega) 0]
    change eulerianSeq (1 : ℕ) (0 : ℕ) + eulerianSeq (1 : ℕ) (0 : ℕ) = 2
    rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
  have hr211 : refinedEulerian 2 1 1 = 0 := by
    rw [refinedEulerian_one_right (by omega) 1]
    exact eulerianSeq_eq_zero_of_le le_rfl le_rfl
  have hr201 : refinedEulerian 2 0 1 = 1 := by
    rw [refinedEulerian_one_right (by omega) 0]
    change eulerianSeq (1 : ℕ) (0 : ℕ) = 1
    rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
  norm_num [he11, he01, hu211, hr211, hr201]

/-- At $(n, d, j) = (4, 2, 2)$, the factor Eulerian count $E(4, 2, 2)$ equals $2$ (counting the
permutations $3142$ and $3241$ in $\mathfrak{S}_4$). -/
theorem factorEulerian_four_two_two : factorEulerian 4 2 2 = 2 := by
  have h := factorEulerian_eq_sum_min (n := 4) (d := 2) (j := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hicc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  have hr3 : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
  simp only [show (4 : ℤ).toNat = 4 by rfl, show (2 : ℤ).toNat = 2 by rfl,
    show 4 - 2 = 2 by rfl, show (4 : ℤ) - 2 = 2 by rfl,
    show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) - 2 = 0 by rfl, hicc,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at h
  simp only [show min 1 1 = 1 by rfl, show min 1 2 = 1 by rfl, Finset.range_one,
    Finset.sum_singleton, hr2, hr3, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Nat.choose_zero_right, one_mul, Nat.cast_zero, Nat.cast_one] at h
  have he11 : eulerianSeq 1 1 = 0 := eulerianSeq_eq_zero_of_le le_rfl le_rfl
  have he10 : eulerianSeq 1 0 = 1 := by
    change eulerianSeq (1 : ℕ) (0 : ℕ) = 1
    rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
  have he01 : eulerianSeq 0 1 = 0 := eulerianSeq_zero_of_ne_zero one_ne_zero
  have he0neg : eulerianSeq 0 (-1) = 0 := eulerianSeq_eq_zero_of_lt_zero_right 0 (by omega)
  have hu211 : symmRefinedEulerian 2 1 1 = 2 := by
    rw [symmRefinedEulerian_def, show (2 : ℤ) - 1 - 1 = 0 by norm_num,
      show (1 : ℤ) - 1 = 0 by norm_num, refinedEulerian_one_right (by omega) 0]
    change eulerianSeq (1 : ℕ) (0 : ℕ) + eulerianSeq (1 : ℕ) (0 : ℕ) = 2
    rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
  have hr211 : refinedEulerian 2 1 1 = 0 := by
    rw [refinedEulerian_one_right (by omega) 1]
    exact eulerianSeq_eq_zero_of_le le_rfl le_rfl
  have hr201 : refinedEulerian 2 0 1 = 1 := by
    rw [refinedEulerian_one_right (by omega) 0]
    change eulerianSeq (1 : ℕ) (0 : ℕ) = 1
    rw [eulerianSeq_natCast, Nat.eulerianNumber_zero_right]
  norm_num [he11, he10, he01, he0neg, hu211, hr211, hr201,
    symmRefinedEulerian_one_one_one] at h
  omega

/-- Positive-value counterexample at $(n, d, j) = (4, 2, 2)$ under $n \ge 3$,
$2 \le j \le n - 1$, $0 \le d \le n - 1$: `printedRecEndjRHS 4 2 2 = 1` whereas
`factorEulerian 4 2 2 = 2`. -/
theorem printedRecEndjRHS_four_two_two_ne :
    printedRecEndjRHS 4 2 2 ≠ (factorEulerian 4 2 2 : ℤ) := by
  rw [printedRecEndjRHS_four_two_two, factorEulerian_four_two_two]; decide

end Errata3

end Papers.arxiv_2102_08508

end
