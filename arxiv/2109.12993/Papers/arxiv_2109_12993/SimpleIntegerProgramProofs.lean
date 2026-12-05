module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations
public import Papers.arxiv_2109_12993.MaxSumDP
public import Papers.arxiv_2109_12993.IntegerProgram

/-!
# Dynamic Programming Bounds and Symmetry Bridges for the Simple-Graph IP

Supporting mathematical lemmas for `Papers.«arxiv-2109.12993».SimpleIntegerProgram` (Theorem 20,
`main.tex:627-655`), isolating the big-`M` value bounds for the max-sum DP recurrences,
`Fin`/`Finset.range` supremum translations, ensemble sum identities for capped neighbor counts,
and the `i < j` to `i ≠ j` Gale–Ryser symmetry bridge via `SimpleGraph.isBipartiteGraphical_comm`.

## Main declarations

- **Degree and DP bounds**: `bipartiteDegLeft_le`, `bipartiteDegRight_le`, `monoDegSeq_le`,
  `maxAtMostSum_le_mul`, `truncDPRec_le_mul`, `truncDPRec_le_sum_min`,
  `maxAtMostSum_cand_bounds`, `truncDPRec_cand_bounds`.
- **Supremum and ensemble-sum translations**: `int_sup'_fin_eq_nat_sup_range`,
  `sum_min_bipartiteDegRight_eq`, `sum_min_monoDegSeq_eq`.
- **Erdős–Gallai and Gale–Ryser bridges**: `isErdosGallaiPrefix_iff_add_truncDPRec`,
  `ensembleSimpleCond_of_ordered_galeRyser`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 4):
- Lemma 19 (`lem:dp-for-maxsum`), truncated DP (`main.tex:580-625`), and Theorem 20
  (`main.tex:627-655`): `maxAtMostSum_cand_bounds`, `truncDPRec_cand_bounds`,
  `isErdosGallaiPrefix_iff_add_truncDPRec`, `ensembleSimpleCond_of_ordered_galeRyser`.
-/

public section

namespace Papers.arxiv_2109_12993

/-! ### 1. Degree Bounds and DP Value Bounds -/

section DPBounds

/-- Every entry of `bipartiteDegLeft i j S` is bounded by `i`. -/
theorem bipartiteDegLeft_le {n : ℕ} (i j : ℕ) (S : Fin n → StubStar) (v : Fin n) :
    bipartiteDegLeft i j S v ≤ i := by
  rw [bipartiteDegLeft_apply]
  split_ifs with h
  · rw [StubStar.count_def]
    exact (Multiset.count_le_card j (S v).labels).trans (by rw [← StubStar.degree_def, h])
  · exact Nat.zero_le i

/-- Every entry of `bipartiteDegRight i j S` is bounded by `j`. -/
theorem bipartiteDegRight_le {n : ℕ} (i j : ℕ) (S : Fin n → StubStar) (v : Fin n) :
    bipartiteDegRight i j S v ≤ j := by
  rw [bipartiteDegRight_apply]
  split_ifs with h
  · rw [StubStar.count_def]
    exact (Multiset.count_le_card i (S v).labels).trans (by rw [← StubStar.degree_def, h])
  · exact Nat.zero_le j

/-- Every entry of `monoDegSeq i S` is bounded by `i`. -/
theorem monoDegSeq_le {n : ℕ} (i : ℕ) (S : Fin n → StubStar) (v : Fin n) :
    monoDegSeq i S v ≤ i := by
  rw [monoDegSeq_apply, chromaticDeg_self]
  split_ifs with h
  · rw [StubStar.count_def]
    exact (Multiset.count_le_card i (S v).labels).trans (by rw [← StubStar.degree_def, h])
  · exact Nat.zero_le i

/-- Upper bound `maxAtMostSum u l k ≤ l * k`. -/
theorem maxAtMostSum_le_mul {n : ℕ} (u : Fin n → ℕ) (l k : ℕ) :
    maxAtMostSum u l k ≤ l * k := by
  rw [maxAtMostSum_def]
  refine Finset.sup_le fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA
  calc ∑ v ∈ A, u v ≤ ∑ _v ∈ A, l := Finset.sum_le_sum fun v hv ↦ hA.2.2 v hv
    _ = A.card * l := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * l := Nat.mul_le_mul_right l hA.2.1
    _ = l * k := mul_comm k l

/-- Upper bound `truncDPRec s k₀ l k ≤ l * k`. -/
theorem truncDPRec_le_mul (s : ℕ → ℕ) (k₀ : ℕ) :
    ∀ l k : ℕ, truncDPRec s k₀ l k ≤ l * k
  | 0, k => by simp
  | l + 1, k => by
      rw [truncDPRec_succ]
      refine Finset.sup_le fun k' hk' ↦ ?_
      rw [Finset.mem_range] at hk'
      have ih := truncDPRec_le_mul s k₀ l (k - k')
      have hmin : min (l + 1) k₀ * min k' (s (l + 1)) ≤ (l + 1) * k' :=
        Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
      have hsplit : l * (k - k') + l * k' = l * k := by
        rw [← Nat.mul_add]
        have hk'k : k' ≤ k := Nat.lt_succ_iff.mp hk'
        rw [Nat.sub_add_cancel hk'k]
      calc truncDPRec s k₀ l (k - k') + min (l + 1) k₀ * min k' (s (l + 1))
          ≤ l * (k - k') + (l + 1) * k' := Nat.add_le_add ih hmin
        _ = l * (k - k') + (l * k' + k') := by rw [Nat.add_one_mul]
        _ = (l * (k - k') + l * k') + k' := by rw [add_assoc]
        _ = l * k + k' := by rw [hsplit]
        _ ≤ l * k + k := Nat.add_le_add_left (Nat.lt_succ_iff.mp hk') _
        _ = (l + 1) * k := by rw [Nat.add_one_mul]

/-- The truncated DP value is bounded above by the full capped sum `∑ v, min k₀ (u v)`. -/
theorem truncDPRec_le_sum_min {n : ℕ} (u : Fin n → ℕ) (k₀ l k : ℕ) :
    truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ u v = r).card) k₀ l k ≤
      ∑ v : Fin n, min k₀ (u v) := by
  rw [← truncMaxAtMostSum_eq_truncDPRec, truncMaxAtMostSum_def]
  refine Finset.sup_le fun A _ ↦ ?_
  calc ∑ v ∈ A, min (u v) k₀
      = ∑ v ∈ A, min k₀ (u v) := Finset.sum_congr rfl fun _ _ ↦ min_comm _ _
    _ ≤ ∑ v : Fin n, min k₀ (u v) := Finset.sum_le_sum_of_subset (Finset.subset_univ A)

/-- Big-`M` candidate bounds `[0, Δ * Δ]` for the `maxAtMostSum` DP recurrence step. -/
theorem maxAtMostSum_cand_bounds {n Δ l k : ℕ} (u : Fin n → ℕ) (s : ℕ)
    (hl : l + 1 ≤ Δ) (hk : k ≤ Δ) {k' : ℕ} (hk' : k' ≤ k) :
    (0 : ℤ) ≤ ((maxAtMostSum u l (k - k') + (l + 1) * min k' s : ℕ) : ℤ) ∧
      ((maxAtMostSum u l (k - k') + (l + 1) * min k' s : ℕ) : ℤ) ≤ (Δ * Δ : ℤ) := by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩
  have h1 := maxAtMostSum_le_mul u l (k - k')
  have h2 : (l + 1) * min k' s ≤ (l + 1) * k' := Nat.mul_le_mul_left _ (min_le_left _ _)
  have hsplit : l * (k - k') + l * k' = l * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk']
  have hle : maxAtMostSum u l (k - k') + (l + 1) * min k' s ≤ (l + 1) * k := by
    calc maxAtMostSum u l (k - k') + (l + 1) * min k' s
        ≤ l * (k - k') + (l + 1) * k' := Nat.add_le_add h1 h2
      _ = l * (k - k') + (l * k' + k') := by rw [Nat.add_one_mul]
      _ = (l * (k - k') + l * k') + k' := by rw [add_assoc]
      _ = l * k + k' := by rw [hsplit]
      _ ≤ l * k + k := Nat.add_le_add_left hk' _
      _ = (l + 1) * k := by rw [Nat.add_one_mul]
  exact hle.trans (Nat.mul_le_mul hl hk)

/-- Big-`M` candidate bounds `[0, Δ * Δ]` for the `truncDPRec` DP recurrence step. -/
theorem truncDPRec_cand_bounds {Δ k₀ l m : ℕ} (s : ℕ → ℕ)
    (hl : l + 1 ≤ Δ) (hm : m ≤ Δ) {m' : ℕ} (hm' : m' ≤ m) :
    (0 : ℤ) ≤ ((truncDPRec s k₀ l (m - m') + min (l + 1) k₀ * min m' (s (l + 1)) : ℕ) : ℤ) ∧
      ((truncDPRec s k₀ l (m - m') + min (l + 1) k₀ * min m' (s (l + 1)) : ℕ) : ℤ) ≤
        (Δ * Δ : ℤ) := by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr ?_⟩
  have h1 := truncDPRec_le_mul s k₀ l (m - m')
  have h2 : min (l + 1) k₀ * min m' (s (l + 1)) ≤ (l + 1) * m' :=
    Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
  have hsplit : l * (m - m') + l * m' = l * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm']
  have hle : truncDPRec s k₀ l (m - m') + min (l + 1) k₀ * min m' (s (l + 1)) ≤ (l + 1) * m := by
    calc truncDPRec s k₀ l (m - m') + min (l + 1) k₀ * min m' (s (l + 1))
        ≤ l * (m - m') + (l + 1) * m' := Nat.add_le_add h1 h2
      _ = l * (m - m') + (l * m' + m') := by rw [Nat.add_one_mul]
      _ = (l * (m - m') + l * m') + m' := by rw [add_assoc]
      _ = l * m + m' := by rw [hsplit]
      _ ≤ l * m + m := Nat.add_le_add_left hm' _
      _ = (l + 1) * m := by rw [Nat.add_one_mul]
  exact hle.trans (Nat.mul_le_mul hl hm)

end DPBounds

/-! ### 2. Supremum and Ensemble-Sum Translations -/

section Translations

/-- Cast translation between `Finset.univ.sup'` over `Fin (k + 1)` in `ℤ` and `Finset.sup` over
`Finset.range (k + 1)` in `ℕ`. -/
theorem int_sup'_fin_eq_nat_sup_range (k : ℕ) (f : ℕ → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (k + 1) ↦ (f r.1 : ℤ)) =
      (((Finset.range (k + 1)).sup f : ℕ) : ℤ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun r _ ↦ Int.ofNat_le.mpr ?_
    exact Finset.le_sup (Finset.mem_range.mpr r.isLt)
  · have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    obtain ⟨r, hr, hsup⟩ := (Finset.range (k + 1)).exists_mem_eq_sup hne f
    rw [hsup]
    exact Finset.le_sup' (fun r : Fin (k + 1) ↦ (f r.1 : ℤ))
      (Finset.mem_univ (⟨r, Finset.mem_range.mp hr⟩ : Fin (k + 1)))

/-- Ensemble sum `∑_{h(λ) = j} ensembleCount S λ * min(k, N(λ, i))` equals
`∑ v, min k (bipartiteDegRight i j S v)`. -/
theorem sum_min_bipartiteDegRight_eq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i j k : ℕ) :
    (∑ p : BoundedPartition Δ with p.1.degree = j,
        (min k (p.1.count i) : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ v : Fin n, min k (bipartiteDegRight i j S v) : ℕ) : ℤ) := by
  rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = j)
    (fun s ↦ (min k (s.count i) : ℤ) * (ensembleCount S s : ℤ))]
  have hcast :
      (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = j),
          (min k (s.count i) : ℤ) * (ensembleCount S s : ℤ)) =
        ((∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = j),
          ensembleCount S s * min k (s.count i) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hcast, Nat.cast_inj, Finset.sum_filter]
  have hrew :
      (∑ a ∈ boundedPartitionFinset Δ,
          if a.degree = j then ensembleCount S a * min k (a.count i) else 0) =
        ∑ a ∈ boundedPartitionFinset Δ,
          ensembleCount S a * (if a.degree = j then min k (a.count i) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [hrew, ← sum_comp_ensemble_eq_sum_ensembleCount S hS
    (fun s ↦ if s.degree = j then min k (s.count i) else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [bipartiteDegRight_apply]
  split_ifs <;> simp

/-- Ensemble sum `∑_{h(λ) = i} ensembleCount S λ * min(k, N(λ, i))` equals
`∑ v, min k (monoDegSeq i S v)`. -/
theorem sum_min_monoDegSeq_eq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i k : ℕ) :
    (∑ p : BoundedPartition Δ with p.1.degree = i,
        (min k (p.1.count i) : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ v : Fin n, min k (monoDegSeq i S v) : ℕ) : ℤ) := by
  have hfun : (fun v ↦ monoDegSeq i S v) = fun v ↦ bipartiteDegRight i i S v := by
    ext v
    simp [monoDegSeq_apply, chromaticDeg_self, bipartiteDegRight_apply]
  simpa only [hfun] using sum_min_bipartiteDegRight_eq S hS i i k

end Translations

/-! ### 3. Erdős–Gallai and Gale–Ryser Bridges -/

section ConditionsBridge

/-- Equivalence between `IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k`
and the linearized DP inequality `t^{i,i}_{i, k} + \tilde{t}^{i, k}_{i, k} ≤ k * (k - 1) +
∑ v, min k (monoDegSeq i S v)`. -/
theorem isErdosGallaiPrefix_iff_add_truncDPRec {n : ℕ} (S : Fin n → StubStar) (i k : ℕ) :
    SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k ↔
      (maxAtMostSum (monoDegSeq i S) i k : ℤ) +
        (truncDPRec (fun r ↦ (Finset.univ.filter fun v ↦ monoDegSeq i S v = r).card) k i k : ℤ) ≤
        ((k * (k - 1) : ℕ) : ℤ) + ((∑ v : Fin n, min k (monoDegSeq i S v) : ℕ) : ℤ) := by
  rw [SimpleGraph.isErdosGallaiPrefix_iff]
  have hmono : ∀ v, monoDegSeq i S v ≤ i := monoDegSeq_le i S
  have hlhs := maxAtMostSum_eq_prefixSum_sortDesc (monoDegSeq i S) hmono k
  have hrhs := sum_min_sub_truncDPRec_eq (monoDegSeq i S) hmono k
  have hle := truncDPRec_le_sum_min (monoDegSeq i S) k i k
  dsimp only [Function.comp_apply]
  rw [← hlhs, ← hrhs]
  omega

/-- From `EnsembleMultigraphCond Δ S` and the ordered Gale–Ryser inequalities (`1 ≤ i < j ≤ Δ`,
`1 ≤ k ≤ Δ - 1`), deduce the full `i ≠ j` Gale–Ryser condition in `EnsembleSimpleCond Δ S`
using `SimpleGraph.isBipartiteGraphical_comm` and `isBipartiteGraphical_iff_galeRyser_le`. -/
theorem ensembleSimpleCond_of_ordered_galeRyser {n Δ : ℕ} {S : Fin n → StubStar}
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ)
    (hmulti : EnsembleMultigraphCond Δ S)
    (heg : ∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
      SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k)
    (hgr_lt : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
      (∑ u : Fin n with u.1 < k,
        bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
        ∑ w : Fin n, min k (bipartiteDegRight i j S w)) :
    EnsembleSimpleCond Δ S := by
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v _ ↦ hS v
  have hcross := ((ensembleMultigraphCond_iff_degSeq hsub).mp hmulti).2
  have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦
    (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
  have hright_le : ∀ a b w, bipartiteDegRight a b S w ≤ Δ := fun a b w ↦ by
    rw [bipartiteDegRight_apply]
    split_ifs with h
    · rw [StubStar.count_def]
      exact (Multiset.count_le_card a (S w).labels).trans
        (by rw [← StubStar.degree_def]; exact hdeg_le w)
    · exact Nat.zero_le Δ
  refine (ensembleSimpleCond_iff).mpr ⟨hmulti, heg, fun i hi j hj hij k hk ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hgr_lt i hi j hj hlt k hk
  · exact absurd rfl hij
  · have hbip_ji :
        SimpleGraph.IsBipartiteGraphical (bipartiteDegLeft j i S) (bipartiteDegRight j i S) :=
      (SimpleGraph.isBipartiteGraphical_iff_galeRyser_le
        (bipartiteDegLeft j i S) (bipartiteDegRight j i S) (hright_le j i)).mpr
        ⟨hcross j hj i hi (ne_of_lt hgt),
          fun k' hk1 hkΔ ↦ hgr_lt j hj i hi hgt k' (Finset.mem_Icc.mpr ⟨hk1, hkΔ⟩)⟩
    have hbip_swap :
        SimpleGraph.IsBipartiteGraphical (bipartiteDegRight j i S) (bipartiteDegLeft j i S) :=
      (SimpleGraph.isBipartiteGraphical_comm _ _).mp hbip_ji
    have hL_eq : bipartiteDegRight j i S = bipartiteDegLeft i j S := by
      ext v
      simp [bipartiteDegLeft_apply, bipartiteDegRight_apply]
    have hR_eq : bipartiteDegLeft j i S = bipartiteDegRight i j S := by
      ext v
      simp [bipartiteDegLeft_apply, bipartiteDegRight_apply]
    rw [hL_eq, hR_eq] at hbip_swap
    have hgr_ij :=
      (SimpleGraph.isBipartiteGraphical_iff_galeRyser_le
        (bipartiteDegLeft i j S) (bipartiteDegRight i j S) (hright_le i j)).mp hbip_swap
    exact hgr_ij.2 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

end ConditionsBridge

end Papers.arxiv_2109_12993
