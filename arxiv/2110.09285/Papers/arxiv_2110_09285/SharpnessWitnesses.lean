module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Nonstandard proof of
   combined sum and product structure in IP$^{*}$ sets", arXiv:2110.09285 (v1),
   https://arxiv.org/abs/2110.09285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09285.CombinedSumProduct

/-!
# Zero-Inclusive $\mathbb{N}$ Analogue, Intended-Domain Non-Vacuity, and Sharpness Witnesses

This module complements `Papers.arxiv_2110_09285.CombinedSumProduct` under standard Lean axioms
with:

1. **Zero-inclusive natural-number analogue
   (`exists_isOrderedSumSubsystemNat_fs_union_fp_subset`)**:
   Extending the nonstandard combined sum-product theorem from $\mathbb{N}_+ = \{1, 2, \dots\}$ to
   $\mathbb{N} = \{0, 1, 2, \dots\}$ via the standard $u$-idempotent $0 \in {}^*\mathbb{N}$ and
   positive-tail reduction.
2. **Concrete intended-domain non-vacuity witness
   (`exists_nontrivial_orderedSumSubsystem_twoPowTwoValCompl`)**:
   Instantiating the main theorem and dilate-preimage lemma on the non-periodic,
   non-$\mathrm{IP}_1^*$ additive $\mathrm{IP}^*$ set `Set.twoPowTwoValCompl` ($A \neq
   \mathbb{N}_+$) and the geometric sequence $x_n = 2^n$, producing a strictly increasing ordered
   sum subsystem $y$ with $\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq
   \mathrm{Set.twoPowTwoValCompl}$.
3. **Hypothesis-sharpness counterexample (`exists_isIPSet_forall_not_fs_union_fp_subset`)**:
   Constructing the additive $\mathrm{IP}$ set $A = \mathrm{FS}(\langle 2^{2k+1} \rangle_{k \ge 0})$
   whose elements all have odd $2$-adic valuation while products of two elements have even $2$-adic
   valuation, proving no sequence $y$ satisfies $\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq A$.

## Main declarations

- `Papers.arxiv_2110_09285.exists_isOrderedSumSubsystemNat_fs_union_fp_subset`
- `Papers.arxiv_2110_09285.exists_nontrivial_orderedSumSubsystem_twoPowTwoValCompl`
- `Papers.arxiv_2110_09285.exists_isIPSet_forall_not_fs_union_fp_subset`

## Source correspondence

`main.tex` (`arXiv:2110.09285v1`):
- Zero-inclusive $\mathbb{N}$ generalization, intended-domain non-vacuity instantiation, and
  hypothesis-sharpness verification for the main theorem (Theorem 1, lines 68–76) and the
  dilate-preimage lemma (Lemma 6, lines 181–185).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_09285

open Filter Set
open scoped Finset

/-! ### 1. Zero-Inclusive $\mathbb{N}$ Analogue -/

private lemma zero_mem_of_isIPStar_nat {A : Set ℕ} (hA : A.IsIPStar) : (0 : ℕ) ∈ A := by
  let U := Ultrafilter.saturatedUltrafilter ℕ
  have h0 : ((0 : ℕ) : Germ (U : Filter _) ℕ) ∈ U.starSet A :=
    (U.isAddUIdempotent_zero_nat).mem_starSet_of_isIPStar hA
  exact (U.const_mem_starSet).mp h0

private lemma isIPStar_pnat_preimage_of_isIPStar_nat {A : Set ℕ} (hA : A.IsIPStar) :
    ({n : ℕ+ | (n : ℕ) ∈ A}).IsIPStar := by
  let U := Ultrafilter.saturatedUltrafilter ℕ+
  have hU := Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter ℕ+
  rw [hU.isIPStar_iff_forall_isAddUIdempotent]
  intro α hα
  have hmap_idem : U.IsAddUIdempotent (α.map PNat.coeAddHom) := hα.map_addHom PNat.coeAddHom
  have hmem : α.map PNat.coeAddHom ∈ U.starSet A := hmap_idem.mem_starSet_of_isIPStar hA
  have hpre : U.starSet {n : ℕ+ | (n : ℕ) ∈ A} = Germ.map PNat.coeAddHom ⁻¹' U.starSet A :=
    U.starSet_preimage PNat.coeAddHom A
  rw [hpre]
  exact hmem

/-- Zero-inclusive natural-number analogue of the combined sum-product theorem: for every sequence
$x : \mathbb{N} \to \mathbb{N}$ and every additive $\mathrm{IP}^*$ set $A \subseteq \mathbb{N}$,
there exists an ordered sum subsystem $y : \mathbb{N} \to \mathbb{N}$ of $x$ such that
$\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq A$. -/
theorem exists_isOrderedSumSubsystemNat_fs_union_fp_subset
    (x : Stream' ℕ) {A : Set ℕ} (hA : A.IsIPStar) :
    ∃ y : Stream' ℕ, IsOrderedSumSubsystemNat x y ∧
      ({s : ℕ | Hindman.FS y s} ∪ {s : ℕ | Hindman.FP y s}) ⊆ A := by
  by_cases hinf0 : ({t : ℕ | x.get t = 0}).Infinite
  · have hstep : ∀ bound : ℕ, ∃ t : ℕ, bound < t ∧ x.get t = 0 := by
      intro bound
      obtain ⟨t, ht0, htle⟩ := (hinf0.sdiff (Set.finite_le_nat bound)).nonempty
      exact ⟨t, Nat.lt_of_not_ge htle, ht0⟩
    let idx : ℕ → ℕ := fun n ↦ Nat.rec
      (Classical.choose (hstep 0))
      (fun _ prev ↦ Classical.choose (hstep prev)) n
    have hidx_lt : ∀ n : ℕ, idx n < idx (n + 1) := fun n ↦
      (Classical.choose_spec (hstep (idx n))).1
    have hidx_zero : ∀ n : ℕ, x.get (idx n) = 0 := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hstep 0)).2
      | succ m => exact (Classical.choose_spec (hstep (idx m))).2
    let yZero : Stream' ℕ := fun _ ↦ 0
    refine ⟨yZero, isOrderedSumSubsystemNat_iff.mpr
      ⟨fun n ↦ {idx n}, fun n ↦ Finset.singleton_nonempty _,
        fun n ↦ by simpa using hidx_lt n,
        fun n ↦ by rw [Finset.sum_singleton, hidx_zero n]; rfl⟩, ?_⟩
    have h0A : (0 : ℕ) ∈ A := zero_mem_of_isIPStar_nat hA
    rintro z (hz | hz)
    · obtain ⟨K, _, rfl⟩ := Hindman.fs_iff_exists_finsetSum.mp hz
      simpa [yZero, Stream'.get] using h0A
    · obtain ⟨K, hKne, rfl⟩ := Hindman.fp_iff_exists_finsetProd.mp hz
      obtain ⟨k₀, hk₀⟩ := hKne
      have hprod0 : (∏ t ∈ K, yZero.get t) = 0 := Finset.prod_eq_zero hk₀ rfl
      rw [hprod0]
      exact h0A
  · have hfin0 : ({t : ℕ | x.get t = 0}).Finite := Set.not_infinite.mp hinf0
    obtain ⟨B, hB⟩ := hfin0.bddAbove
    let M : ℕ := B + 1
    have hpos : ∀ k : ℕ, 0 < x.get (M + k) := by
      intro k
      by_contra hle0
      have hx0 : x.get (M + k) = 0 := Nat.eq_zero_of_not_pos hle0
      have hleB : M + k ≤ B := hB hx0
      omega
    let xPos : Stream' ℕ+ := fun k ↦ ⟨x.get (M + k), hpos k⟩
    have hApnat : ({n : ℕ+ | (n : ℕ) ∈ A}).IsIPStar := isIPStar_pnat_preimage_of_isIPStar_nat hA
    obtain ⟨yPos, hyPos_ord, hy_sub⟩ :=
      exists_isOrderedSumSubsystem_fs_union_fp_subset xPos hApnat
    obtain ⟨H, hne, hlt, hsum⟩ := isOrderedSumSubsystem_iff.mp hyPos_ord
    let emb : ℕ ↪ ℕ := ⟨fun k ↦ M + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
    let H' : ℕ → Finset ℕ := fun n ↦ (H n).map emb
    have hne' : ∀ n : ℕ, (H' n).Nonempty := fun n ↦ (hne n).map
    let y : Stream' ℕ := yPos.map PNat.coeAddHom
    refine ⟨y, isOrderedSumSubsystemNat_iff.mpr ⟨H', hne', ?_, ?_⟩, ?_⟩
    · intro n
      have hmax : (H' n).max' (hne' n) = M + (H n).max' (hne n) := by
        apply le_antisymm
        · refine Finset.max'_le (H' n) (hne' n) (M + (H n).max' (hne n)) fun t ht ↦ ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
          exact Nat.add_le_add_left (Finset.le_max' (H n) k hk) M
        · exact Finset.le_max' (H' n) _
            (Finset.mem_map.mpr ⟨(H n).max' (hne n), Finset.max'_mem _ _, rfl⟩)
      have hmin : (H' (n + 1)).min' (hne' (n + 1)) = M + (H (n + 1)).min' (hne (n + 1)) := by
        apply le_antisymm
        · exact Finset.min'_le (H' (n + 1)) _
            (Finset.mem_map.mpr ⟨(H (n + 1)).min' (hne (n + 1)), Finset.min'_mem _ _, rfl⟩)
        · refine Finset.le_min' (H' (n + 1)) (hne' (n + 1))
            (M + (H (n + 1)).min' (hne (n + 1))) fun t ht ↦ ?_
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
          exact Nat.add_le_add_left (Finset.min'_le (H (n + 1)) k hk) M
      rw [hmax, hmin]
      exact Nat.add_lt_add_left (hlt n) M
    · intro n
      dsimp only [H', y]
      rw [Finset.sum_map]
      exact hsum n
    · rintro z (hz_fs | hz_fp)
      · obtain ⟨K, hKne, hKsum⟩ := Hindman.fs_iff_exists_finsetSum.mp hz_fs
        have hpos_z : 0 < ∑ t ∈ K, (yPos.get t : ℕ) := by
          obtain ⟨k₀, hk₀⟩ := hKne
          exact lt_of_lt_of_le (yPos.get k₀).pos
            (Finset.single_le_sum (f := fun t ↦ (yPos.get t : ℕ))
              (fun _ _ ↦ Nat.zero_le _) hk₀)
        let zPos : ℕ+ := ⟨∑ t ∈ K, (yPos.get t : ℕ), hpos_z⟩
        have hzPos_fs : Hindman.FS yPos zPos :=
          Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨K, hKne, rfl⟩
        have hzPos_A : (zPos : ℕ) ∈ A := hy_sub (Or.inl hzPos_fs)
        have heq : (zPos : ℕ) = z := by
          rw [← hKsum]
          rfl
        rwa [heq] at hzPos_A
      · obtain ⟨K, hKne, hKprod⟩ := Hindman.fp_iff_exists_finsetProd.mp hz_fp
        have hpos_z : 0 < ∏ t ∈ K, (yPos.get t : ℕ) :=
          Nat.pos_of_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun t _ ↦ Nat.ne_of_gt (yPos.get t).pos)
        let zPos : ℕ+ := ⟨∏ t ∈ K, (yPos.get t : ℕ), hpos_z⟩
        have hzPos_fp : Hindman.FP yPos zPos :=
          Hindman.fp_pnat_iff_exists_finsetProd.mpr ⟨K, hKne, rfl⟩
        have hzPos_A : (zPos : ℕ) ∈ A := hy_sub (Or.inr hzPos_fp)
        have heq : (zPos : ℕ) = z := by
          rw [← hKprod]
          rfl
        rwa [heq] at hzPos_A

/-! ### 2. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Concrete intended-domain non-vacuity witness: on the non-periodic, non-$\mathrm{IP}_1^*$
additive $\mathrm{IP}^*$ set `Set.twoPowTwoValCompl` ($A \neq \mathbb{N}_+$) and the strictly
increasing geometric sequence $x_n = 2^n$, the nonstandard theorem produces a strictly increasing
ordered sum subsystem $y$ with $\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq
\mathrm{Set.twoPowTwoValCompl}$, while every dilate preimage $n^{-1} A$ is also $\mathrm{IP}^*$. -/
theorem exists_nontrivial_orderedSumSubsystem_twoPowTwoValCompl :
    let A : Set ℕ+ := Set.twoPowTwoValCompl
    let x : Stream' ℕ+ := fun n ↦ ⟨2 ^ n, by positivity⟩
    A.IsIPStar ∧
    A ≠ Set.univ ∧
    ¬ A.IsIPrStar 1 ∧
    (∀ n : ℕ+, (Set.leftPreimageSet n A).IsIPStar) ∧
    ∃ y : Stream' ℕ+, StrictMono y ∧ IsOrderedSumSubsystem x y ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A := by
  intro A x
  have hA : A.IsIPStar := Set.isIPStar_twoPowTwoValCompl
  have hne_univ : A ≠ Set.univ := by
    intro huniv
    have hnot1 : ¬ A.IsIPrStar 1 := Set.not_isIPrStar_twoPowTwoValCompl (le_refl 1)
    rw [huniv] at hnot1
    apply hnot1
    intro B ⟨z, hz⟩
    exact ⟨z 0, Set.mem_univ _, hz _ (Hindman.FSFin.head z)⟩
  obtain ⟨y, hy_ord, hy_sub⟩ := exists_isOrderedSumSubsystem_fs_union_fp_subset x hA
  refine ⟨hA, hne_univ, Set.not_isIPrStar_twoPowTwoValCompl (le_refl 1),
    fun n ↦ isIPStar_leftPreimageSet hA n, y, ?_, hy_ord, hy_sub⟩
  obtain ⟨H, hne, hlt, hsum⟩ := isOrderedSumSubsystem_iff.mp hy_ord
  have hgeom_all : ∀ k : ℕ, ∑ t ∈ Finset.range k, 2 ^ t < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  change (y.get n : ℕ) < (y.get (n + 1) : ℕ)
  rw [← hsum n, ← hsum (n + 1)]
  let M : ℕ := (H n).max' (hne n)
  let m' : ℕ := (H (n + 1)).min' (hne (n + 1))
  have hMm : M + 1 ≤ m' := hlt n
  have hsub_range : H n ⊆ Finset.range (M + 1) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' (H n) t ht))
  have hsum_le : ∑ t ∈ H n, 2 ^ t ≤ ∑ t ∈ Finset.range (M + 1), 2 ^ t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ Nat.zero_le _
  have hgeom : ∑ t ∈ Finset.range (M + 1), 2 ^ t < 2 ^ (M + 1) := hgeom_all (M + 1)
  have hpow_le : 2 ^ (M + 1) ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hMm
  have hmin_le : 2 ^ m' ≤ ∑ t ∈ H (n + 1), 2 ^ t :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.min'_mem (H (n + 1)) (hne (n + 1)))
  exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hgeom (le_trans hpow_le hmin_le))

private lemma odd_two_pow_decomp_of_fs {s : ℕ+}
    (hs : Hindman.FS ((fun k : ℕ ↦ (⟨2 ^ (2 * k + 1), by positivity⟩ : ℕ+)) : Stream' ℕ+) s) :
    ∃ k u : ℕ, u % 2 = 1 ∧ (s : ℕ) = 2 ^ (2 * k + 1) * u := by
  obtain ⟨H, hne, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hs
  have hsum' : ∑ t ∈ H, 2 ^ (2 * t + 1) = (s : ℕ) := hsum
  let k₀ : ℕ := H.min' hne
  have hk₀_mem : k₀ ∈ H := Finset.min'_mem H hne
  let H' : Finset ℕ := H.erase k₀
  refine ⟨k₀, 1 + ∑ t ∈ H', 2 ^ (2 * (t - k₀)), ?_, ?_⟩
  · have heven : (∑ t ∈ H', 2 ^ (2 * (t - k₀))) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have h0 : ∀ t ∈ H', (2 ^ (2 * (t - k₀))) % 2 = 0 := by
        intro t ht
        have hne_k : t ≠ k₀ := (Finset.mem_erase.mp ht).1
        have hle_k : k₀ ≤ t := Finset.min'_le H t (Finset.mem_erase.mp ht).2
        have hpos_diff : 0 < 2 * (t - k₀) := by omega
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (Nat.ne_of_gt hpos_diff))
      rw [Finset.sum_eq_zero h0]
      rfl
    omega
  · rw [← hsum', ← Finset.add_sum_erase H (fun t : ℕ ↦ 2 ^ (2 * t + 1)) hk₀_mem]
    rw [Nat.mul_add, Nat.mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hle_k : k₀ ≤ t := Finset.min'_le H t (Finset.mem_erase.mp ht).2
    rw [← pow_add]
    congr 1
    omega

private lemma ne_even_odd_two_pow {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    2 ^ (2 * a) * u ≠ 2 ^ (2 * b + 1) * v := by
  intro heq
  rcases le_or_gt (2 * a) (2 * b + 1) with hle | hlt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd_pos : 0 < d := by omega
    rw [hd, pow_add, mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (2 * a)) heq
    have hdvd : 2 ∣ u := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt hd_pos)) v
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    have hd_pos : 0 < d := by omega
    rw [hd, pow_add, mul_assoc] at heq
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (2 * b + 1)) heq
    have hdvd : 2 ∣ v := by
      rw [← hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt hd_pos)) u
    omega

/-- Hypothesis-sharpness witness: there exists an additive $\mathrm{IP}$ set
$A \subseteq \mathbb{N}_+$ (namely $A = \mathrm{FS}(\langle 2^{2k+1} \rangle_{k \ge 0})$) such
that no sequence $y : \mathbb{N} \to \mathbb{N}_+$ satisfies
$\mathrm{FS}(y) \cup \mathrm{FP}(y) \subseteq A$, showing that the $\mathrm{IP}^*$ hypothesis in
`exists_isOrderedSumSubsystem_fs_union_fp_subset` cannot be weakened to `IsIPSet`. -/
theorem exists_isIPSet_forall_not_fs_union_fp_subset :
    ∃ A : Set ℕ+, A.IsIPSet ∧
      ∀ y : Stream' ℕ+, ¬ ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A := by
  let z : Stream' ℕ+ := fun k ↦ ⟨2 ^ (2 * k + 1), by positivity⟩
  let A : Set ℕ+ := {s : ℕ+ | Hindman.FS z s}
  refine ⟨A, ⟨z, fun _ hs ↦ hs⟩, fun y hsub ↦ ?_⟩
  have hy0 : y.get 0 ∈ A := hsub (Or.inl (Hindman.FS.head y))
  have hy1 : y.get 1 ∈ A := hsub (Or.inl (Hindman.FS.of_tail y (y.get 1) (Hindman.FS.head y.tail)))
  have hy01 : y.get 0 * y.get 1 ∈ A :=
    hsub (Or.inr (Hindman.FP.cons y (y.get 1) (Hindman.FP.head y.tail)))
  obtain ⟨k₀, u₀, hu₀, h0⟩ := odd_two_pow_decomp_of_fs hy0
  obtain ⟨k₁, u₁, hu₁, h1⟩ := odd_two_pow_decomp_of_fs hy1
  obtain ⟨k₂, u₂, hu₂, h2⟩ := odd_two_pow_decomp_of_fs hy01
  have hprod : ((y.get 0 * y.get 1 : ℕ+) : ℕ) =
      2 ^ (2 * (k₀ + k₁ + 1)) * (u₀ * u₁) := by
    change (y.get 0 : ℕ) * (y.get 1 : ℕ) = _
    rw [h0, h1]
    calc
      (2 ^ (2 * k₀ + 1) * u₀) * (2 ^ (2 * k₁ + 1) * u₁)
          = (2 ^ (2 * k₀ + 1) * 2 ^ (2 * k₁ + 1)) * (u₀ * u₁) := by ring
      _ = 2 ^ ((2 * k₀ + 1) + (2 * k₁ + 1)) * (u₀ * u₁) := by rw [← pow_add]
      _ = 2 ^ (2 * (k₀ + k₁ + 1)) * (u₀ * u₁) := by congr 1; congr 1; omega
  have hu01 : (u₀ * u₁) % 2 = 1 := by
    rw [Nat.mul_mod, hu₀, hu₁]
  exact ne_even_odd_two_pow hu01 hu₂ (hprod.symm.trans h2)

end Papers.arxiv_2110_09285
