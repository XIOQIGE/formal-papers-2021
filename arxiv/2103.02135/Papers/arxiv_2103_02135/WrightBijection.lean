module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.WrightCore

/-!
# Modified and Standard Wright Bijections

Formalizes the Seo–Yee modified Wright bijection $\varphi_m$ on bipartitions into distinct odd
parts (`modifiedWrightEquiv`, `modifiedWrightEquiv_apply_core`) together with the paper's
explicit numerical example (`modifiedWrightEquiv_example`), and the standard Wright bijection
$\Phi_W$ on bipartitions into distinct parts (`standardWrightBoolEquiv` and
`standardWrightEquiv`) built on `WrightTopRows` and `WrightCore` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02135.evensEquivYoungDiagram`,
  `Papers.arxiv_2103_02135.evensEquivYoungDiagram_symm_transpose`: equivalence between even-part
  partitions of `k` and Young diagrams of half size, with transpose-conjugate compatibility.
- `Papers.arxiv_2103_02135.strictAntiBipartitionSumEquiv`,
  `Papers.arxiv_2103_02135.modifiedWrightRhsEquiv`,
  `Papers.arxiv_2103_02135.modifiedWrightEquiv`,
  `Papers.arxiv_2103_02135.modifiedWrightEquiv_apply_core`,
  `Papers.arxiv_2103_02135.modifiedWrightEquiv_example`: Seo–Yee modified Wright bijection
  $\varphi_m$ and verification of
  `((9, 7, 3), (17, 15, 11, 7, 3, 1)) ↦ ((16, 16, 14, 8, 6, 4), -3)`.
- `Papers.arxiv_2103_02135.intEquivBoolNat`,
  `Papers.arxiv_2103_02135.standardWrightRhsEquiv`,
  `Papers.arxiv_2103_02135.standardWrightBoolEquiv`,
  `Papers.arxiv_2103_02135.standardWrightEquiv`: constructive `Bool`-decorated Wright bijection
  and weight-preserving equivalence deduced by cancelling the `Bool` factor.

## Source correspondence

Source file: `main.tex` (Section 5):
- Lines 656–727 (``): `modifiedWrightEquiv`, `modifiedWrightEquiv_apply_core`,
  `modifiedWrightEquiv_example`.
- Lines 161 & 840 (`\eqref{o-3}`): `standardWrightBoolEquiv`, `standardWrightEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

open scoped BigOperators

/-! ### Modified Wright Bijection $\varphi_m$ (Seo–Yee) -/

private theorem ofPartition_eq_of_parts_eq {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {p : Nat.Partition m₁} {q : Nat.Partition m₂} (hp : p.parts = q.parts) :
    YoungDiagram.ofPartition p = YoungDiagram.ofPartition q := by
  subst h; rw [Nat.Partition.ext hp]

/-- Equivalence between partitions of `k` into even parts (`evens k`) and Young diagrams `γ` with
`2 * γ.card = k`. -/
def evensEquivYoungDiagram (k : ℕ) :
    { π : Nat.Partition k // π ∈ evens k } ≃ { γ : YoungDiagram // 2 * γ.card = k } where
  toFun π :=
    have hev : Even k := even_of_mem_evens π.2
    let q : Nat.Partition (k / 2) := ⟨π.1.parts.map (· / 2), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have hbpos := π.1.parts_pos hb
        obtain ⟨m, hm⟩ := mem_evens.mp π.2 b hb; omega, by
          have h2 : (π.1.parts.map (· / 2)).map (2 * ·) = π.1.parts := by
            rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id π.1.parts]
            refine Multiset.map_congr rfl fun b hb ↦ ?_
            obtain ⟨m, hm⟩ := mem_evens.mp π.2 b hb; dsimp; omega
          have hsum := congrArg Multiset.sum h2
          rw [Multiset.sum_map_mul_left, Multiset.map_id', π.1.parts_sum] at hsum; omega⟩
    ⟨YoungDiagram.ofPartition q, by
      rw [YoungDiagram.card_ofPartition]; obtain ⟨m, hm⟩ := hev; omega⟩
  invFun γ :=
    let q : Nat.Partition γ.1.card := γ.1.toPartition rfl
    ⟨⟨q.parts.map (2 * ·), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.mul_pos (by decide) (q.parts_pos hb),
      by rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum, γ.2]⟩,
      by rw [mem_evens]; intro a ha; dsimp only at ha
         obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact even_two_mul b⟩
  left_inv π := Subtype.ext (Nat.Partition.ext (by
    dsimp only; rw [YoungDiagram.toPartition_parts,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id π.1.parts]
    refine Multiset.map_congr rfl fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := mem_evens.mp π.2 b hb; dsimp; omega))
  right_inv γ := Subtype.ext (by
    dsimp only
    have hparts : ((γ.1.toPartition rfl).parts.map (2 * ·)).map (· / 2) =
        (γ.1.toPartition rfl).parts := by
      rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id (γ.1.toPartition rfl).parts]
      exact Multiset.map_congr rfl fun b _ ↦ by dsimp; omega
    exact (ofPartition_eq_of_parts_eq (by have := γ.2; omega) hparts).trans
      (YoungDiagram.ofPartition_toPartition rfl))

/-- For `γ : YoungDiagram`, the underlying half-partition of `(evensEquivYoungDiagram _).symm`
applied to `γ.transpose` is the conjugate partition `(γ.toPartition rfl).conjugate`. -/
theorem evensEquivYoungDiagram_symm_transpose (γ : YoungDiagram) :
    ((evensEquivYoungDiagram (2 * γ.transpose.card)).symm ⟨γ.transpose, rfl⟩).1.parts =
      (γ.toPartition rfl).conjugate.parts.map (2 * ·) := by
  dsimp [evensEquivYoungDiagram]
  rw [Nat.Partition.conjugate_parts, YoungDiagram.toPartition_parts,
    YoungDiagram.ofPartition_toPartition]

/-- Re-indexes graded pairs of strictly antitone tuples by their total weighted sum `n`. -/
def strictAntiBipartitionSumEquiv (n : ℕ) (w₁ w₂ : ℕ → ℕ) :
    (Σ k : Fin (n + 1),
      (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a ∧ ∑ i, w₁ (a i) = k.1 }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b ∧ ∑ j, w₂ (b j) = n - k.1 })) ≃
    { x : (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
        (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b }) //
      (∑ i : Fin x.1.1, w₁ (x.1.2.1 i)) + (∑ j : Fin x.2.1, w₂ (x.2.2.1 j)) = n } where
  toFun z := ⟨(⟨z.2.1.1, ⟨z.2.1.2.1, z.2.1.2.2.1⟩⟩, ⟨z.2.2.1, ⟨z.2.2.2.1, z.2.2.2.2.1⟩⟩), by
    have h1 := z.2.1.2.2.2; have h2 := z.2.2.2.2.2; have := z.1.isLt; dsimp only; omega⟩
  invFun x :=
    ⟨⟨∑ i : Fin x.1.1.1, w₁ (x.1.1.2.1 i), Nat.lt_succ_of_le (by have := x.2; omega)⟩,
      (⟨x.1.1.1, ⟨x.1.1.2.1, x.1.1.2.2, rfl⟩⟩,
       ⟨x.1.2.1, ⟨x.1.2.2.1, x.1.2.2.2, by have := x.2; dsimp only; omega⟩⟩)⟩
  left_inv z := by
    rcases z with ⟨⟨k, hk⟩, ⟨⟨l₁, ⟨a, ha, hs₁⟩⟩, ⟨l₂, ⟨b, hb, hs₂⟩⟩⟩⟩; dsimp only at hs₁ hs₂ ⊢
    refine Sigma.ext (Fin.ext hs₁ : (⟨∑ i, w₁ (a i), _⟩ : Fin (n + 1)) = ⟨k, hk⟩) ?_
    subst hs₁; rfl
  right_inv _ := rfl

private theorem modifiedWright_weight_aux
    (x : (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) :
    2 * (coreWrightEquiv x).2.card + (coreWrightEquiv x).1.natAbs ^ 2 =
      (∑ i : Fin x.1.1, (2 * x.1.2.1 i + 1)) + (∑ j : Fin x.2.1, (2 * x.2.2.1 j + 1)) := by
  have hw := coreWrightEquiv_weight x; have hm := coreWrightEquiv_fst x
  have htri := two_mul_intTriangular (coreWrightEquiv x).1
  have hexp : (coreWrightEquiv x).1 * ((coreWrightEquiv x).1 + 1) =
      (coreWrightEquiv x).1 ^ 2 + (coreWrightEquiv x).1 := by ring
  have hs1 : ((∑ i : Fin x.1.1, (2 * x.1.2.1 i + 1) : ℕ) : ℤ) =
      2 * (∑ i : Fin x.1.1, (x.1.2.1 i : ℤ)) + (x.1.1 : ℤ) := by
    push_cast; simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs2 : ((∑ j : Fin x.2.1, (2 * x.2.2.1 j + 1) : ℕ) : ℤ) =
      2 * (∑ j : Fin x.2.1, (x.2.2.1 j : ℤ)) + (x.2.1 : ℤ) := by
    push_cast; simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : |(coreWrightEquiv x).1| ^ 2 = (coreWrightEquiv x).1 ^ 2 := by
    cases abs_choice (coreWrightEquiv x).1 with | inl h => rw [h] | inr h => rw [h]; ring
  zify; push_cast at hs1 hs2 ⊢; rw [hsq]; linarith

private theorem modifiedWrightRhs_ext {n k₁ k₂ : ℕ} (hk₁ : k₁ < n + 1) (hk₂ : k₂ < n + 1)
    (heq : k₁ = k₂) (π₁ : { π : Nat.Partition k₁ // π ∈ evens k₁ })
    (π₂ : { π : Nat.Partition k₂ // π ∈ evens k₂ }) (hp : π₁.1.parts = π₂.1.parts)
    (m₁ : { m : ℤ // m.natAbs ^ 2 = n - k₁ }) (m₂ : { m : ℤ // m.natAbs ^ 2 = n - k₂ })
    (hm : m₁.1 = m₂.1) : (⟨⟨k₁, hk₁⟩, (π₁, m₁)⟩ :
      Σ k : Fin (n + 1), { π // π ∈ evens k.1 } × { m : ℤ // m.natAbs ^ 2 = n - k.1 }) =
    ⟨⟨k₂, hk₂⟩, (π₂, m₂)⟩ := by
  subst heq
  exact congrArg (fun p ↦ (⟨⟨k₁, hk₁⟩, p⟩ :
    Σ k : Fin (n + 1), { π // π ∈ evens k.1 } × { m : ℤ // m.natAbs ^ 2 = n - k.1 }))
    (Prod.ext (Subtype.ext (Nat.Partition.ext hp)) (Subtype.ext hm))

/-- Equivalence converting `2 * γ.card + m.natAbs ^ 2 = n` pairs into `evens` partitions and
signed indices `m : ℤ`. -/
def modifiedWrightRhsEquiv (n : ℕ) :
    { y : ℤ × YoungDiagram // 2 * y.2.card + y.1.natAbs ^ 2 = n } ≃
      (Σ k : Fin (n + 1), { π // π ∈ evens k.1 } × { m : ℤ // m.natAbs ^ 2 = n - k.1 }) where
  toFun y := ⟨⟨2 * y.1.2.card, Nat.lt_succ_of_le (by have := y.2; omega)⟩,
    ((evensEquivYoungDiagram (2 * y.1.2.card)).symm ⟨y.1.2, rfl⟩,
      ⟨y.1.1, by have := y.2; dsimp; omega⟩)⟩
  invFun z := ⟨⟨z.2.2.1, ((evensEquivYoungDiagram z.1.1) z.2.1).1⟩, by
    have := ((evensEquivYoungDiagram z.1.1) z.2.1).2; have := z.2.2.2; dsimp; omega⟩
  left_inv y := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((evensEquivYoungDiagram (2 * y.1.2.card)).apply_symm_apply ⟨y.1.2, rfl⟩)))
  right_inv z := by
    rcases z with ⟨k, ⟨π, ⟨m, hm⟩⟩⟩; dsimp only
    have h2 : 2 * ((evensEquivYoungDiagram k.1) π).1.card = k.1 :=
      ((evensEquivYoungDiagram k.1) π).2
    refine modifiedWrightRhs_ext _ _ h2 _ _ ?_ _ _ rfl
    have hs := congrArg (fun q : { p : Nat.Partition k.1 // p ∈ evens k.1 } ↦ q.1.parts)
      ((evensEquivYoungDiagram k.1).left_inv π)
    dsimp [evensEquivYoungDiagram] at hs ⊢; exact hs

/-- **Seo–Yee modified Wright bijection** $\varphi_m$ for bipartitions of `n` into distinct odd
parts (`oddDistincts`): pairs `(d₁, d₂)` of total size `n` correspond bijectively to
`(π, m)` with `π ∈ evens k`, `m : ℤ`, and `k + m.natAbs ^ 2 = n`. -/
def modifiedWrightEquiv (n : ℕ) : (Σ k : Fin (n + 1),
      { d₁ // d₁ ∈ Nat.Partition.oddDistincts k.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.oddDistincts (n - k.1) }) ≃
    (Σ k : Fin (n + 1), { π // π ∈ evens k.1 } × { m : ℤ // m.natAbs ^ 2 = n - k.1 }) :=
  ((Equiv.sigmaCongrRight fun k : Fin (n + 1) ↦ Equiv.prodCongr
      (oddDistinctsEquivStrictAnti k.1) (oddDistinctsEquivStrictAnti (n - k.1))).trans
    (strictAntiBipartitionSumEquiv n (fun t ↦ 2 * t + 1) (fun t ↦ 2 * t + 1))).trans
    ((Equiv.subtypeEquiv coreWrightEquiv fun x ↦ by rw [modifiedWright_weight_aux x]).trans
      (modifiedWrightRhsEquiv n))

private theorem pairwise_ge_map_two_mul {l : List ℕ} (hl : l.SortedGE) :
    (l.map (2 * ·)).Pairwise (· ≥ ·) :=
  List.pairwise_map.mpr (by simpa only [ge_iff_le] using
    (hl.pairwise.imp fun {a b} h ↦ Nat.mul_le_mul_left 2 h))

/-- Explicit characterization of `modifiedWrightEquiv` in terms of `coreWrightEquiv`. -/
theorem modifiedWrightEquiv_apply_core (n : ℕ) (k : Fin (n + 1))
    (d₁ : { d₁ // d₁ ∈ Nat.Partition.oddDistincts k.1 })
    (d₂ : { d₂ // d₂ ∈ Nat.Partition.oddDistincts (n - k.1) }) :
    let x₁ := oddDistinctsEquivStrictAnti k.1 d₁
    let x₂ := oddDistinctsEquivStrictAnti (n - k.1) d₂
    let y := coreWrightEquiv (⟨x₁.1, ⟨x₁.2.1, x₁.2.2.1⟩⟩, ⟨x₂.1, ⟨x₂.2.1, x₂.2.2.1⟩⟩)
    (modifiedWrightEquiv n ⟨k, (d₁, d₂)⟩).1.1 = 2 * y.2.card ∧
      (modifiedWrightEquiv n ⟨k, (d₁, d₂)⟩).2.1.1.parts.sort (· ≥ ·) =
        y.2.rowLens.map (2 * ·) ∧
      (modifiedWrightEquiv n ⟨k, (d₁, d₂)⟩).2.2.1 = y.1 := by
  dsimp [modifiedWrightEquiv, modifiedWrightRhsEquiv, strictAntiBipartitionSumEquiv]
  refine ⟨rfl, ?_, rfl⟩
  dsimp [evensEquivYoungDiagram]; rw [YoungDiagram.toPartition_parts, Multiset.map_coe]
  exact sort_coe_of_pairwise_ge (pairwise_ge_map_two_mul (coreWrightEquiv _).2.rowLens_sorted)

private def exA₀ : Fin 3 → ℕ := ![4, 3, 1]
private def exB₀ : Fin 6 → ℕ := ![8, 7, 5, 3, 1, 0]
private def exT₀ : Fin 8 → ℕ := ![6, 6, 5, 4, 3, 3, 3, 2]
private def exT₁ : Fin 6 → ℕ := ![8, 8, 7, 4, 3, 2]

private theorem ex_transpose_filter_card (j : Fin 6) :
    (Finset.univ.filter fun i : Fin 8 ↦ j.1 < exT₀ i).card = exT₁ j := by
  fin_cases j <;> (rw [Finset.card_filter, Fin.sum_univ_eight]; norm_num [exT₀, exT₁])

private theorem ex_γ₀_eq :
    let ha₀ : StrictAnti exA₀ := by dsimp [exA₀]; exact Fin.strictAnti_iff_succ_lt.mpr (by decide)
    let hb₀ : StrictAnti exB₀ := by dsimp [exB₀]; exact Fin.strictAnti_iff_succ_lt.mpr (by decide)
    let ht₀ : Antitone exT₀ := by dsimp [exT₀]; exact Fin.antitone_iff_succ_le.mpr (by decide)
    wrightDiagram 3 3 (fun i ↦ exB₀ ⟨i.1, by omega⟩) exA₀
      (fun _ _ hij ↦ hb₀ (Fin.mk_lt_mk.mpr hij)) ha₀ =
        YoungDiagram.ofRowLensFin exT₀ ht₀ := by
  intro ha₀ hb₀ ht₀
  have hsub_anti : StrictAnti (fun i : Fin 3 ↦ exB₀ ⟨3 + i.1, by omega⟩) :=
    fun _ _ h ↦ hb₀ (Fin.mk_lt_mk.mpr (by omega))
  let μ := wrightFrobenius 3 3 (fun i ↦ exB₀ ⟨i.1, by omega⟩) exA₀
    (fun _ _ hij ↦ hb₀ (Fin.mk_lt_mk.mpr hij)) ha₀
  have hμ_u : μ = YoungDiagram.ofFrobenius (fun i : Fin 3 ↦ exB₀ ⟨3 + i.1, by omega⟩) exA₀
      hsub_anti ha₀ := wrightFrobenius_def _ _ _ _ _ _
  have hμ0 : μ.rowLen 0 = 4 := by
    rw [hμ_u, YoungDiagram.rowLen_ofFrobenius_of_lt _ exA₀ _ ha₀ ⟨0, by decide⟩]; rfl
  have hμ1 : μ.rowLen 1 = 3 := by
    rw [hμ_u, YoungDiagram.rowLen_ofFrobenius_of_lt _ exA₀ _ ha₀ ⟨1, by decide⟩]; rfl
  have hμ2 : μ.rowLen 2 = 3 := by
    rw [hμ_u, YoungDiagram.rowLen_ofFrobenius_of_lt _ exA₀ _ ha₀ ⟨2, by decide⟩]; rfl
  have hμ3 : μ.rowLen 3 = 3 := le_antisymm
    (by by_contra! h; rw [hμ_u] at h
        have hm := YoungDiagram.mem_ofFrobenius_iff.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
        rw [ite_eq_left le_rfl] at hm; rcases hm with ⟨hlt, _⟩; omega)
    (YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
      rw [hμ_u, YoungDiagram.mem_ofFrobenius_iff, ite_eq_right (by omega)]
      refine ⟨by omega, ?_⟩
      rcases j with _ | _ | _ | j <;>
        [norm_num [exA₀]; norm_num [exA₀]; norm_num [exA₀]; omega])
  have hμ4 : μ.rowLen 4 = 2 := le_antisymm
    (by by_contra! h; rw [hμ_u] at h
        have hm := YoungDiagram.mem_ofFrobenius_iff.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
        rw [ite_eq_right (by omega)] at hm; rcases hm with ⟨hlt, hj⟩
        have h2 : (⟨2, hlt⟩ : Fin 3) = 2 := rfl; rw [h2] at hj; dsimp [exA₀] at hj; omega)
    (YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
      rw [hμ_u, YoungDiagram.mem_ofFrobenius_iff, ite_eq_right (by omega)]
      refine ⟨by omega, ?_⟩
      rcases j with _ | _ | j <;> [norm_num [exA₀]; norm_num [exA₀]; omega])
  have hμ5 : μ.rowLen 5 = 0 := by
    by_contra h; have hlt : 0 < μ.rowLen 5 := Nat.pos_of_ne_zero h; rw [hμ_u] at hlt
    have hm := YoungDiagram.mem_ofFrobenius_iff.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    rw [ite_eq_right (by omega)] at hm; rcases hm with ⟨_, hbad⟩; dsimp [exA₀] at hbad; omega
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  refine (congrArg (fun ν : YoungDiagram ↦ ν.rowLen r)
    (wrightDiagram_def _ _ _ _ _ _)).trans ?_
  change (prependTopRows (wrightTopRows 3 3 (fun i ↦ exB₀ ⟨i.1, by omega⟩))
    (wrightTopRows_anti 3 3 (fun _ _ hij ↦ hb₀ (Fin.mk_lt_mk.mpr hij))) μ
    (wrightTopRows_fit 3 3 (fun _ _ hij ↦ hb₀ (Fin.mk_lt_mk.mpr hij)) ha₀)).rowLen r = _
  rcases (by omega :
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ 8 ≤ r) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  · rw [rowLen_prependTopRows_lt _ _ _ _ ⟨0, by decide⟩, wrightTopRows_apply,
      YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨0, by decide⟩]; rfl
  · rw [rowLen_prependTopRows_lt _ _ _ _ ⟨1, by decide⟩, wrightTopRows_apply,
      YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨1, by decide⟩]; rfl
  · rw [rowLen_prependTopRows_lt _ _ _ _ ⟨2, by decide⟩, wrightTopRows_apply,
      YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨2, by decide⟩]; rfl
  · change (prependTopRows _ _ μ _).rowLen (3 + 0) = _
    rw [rowLen_prependTopRows_add, hμ0, YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨3, by decide⟩]
    rfl
  · change (prependTopRows _ _ μ _).rowLen (3 + 1) = _
    rw [rowLen_prependTopRows_add, hμ1, YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨4, by decide⟩]
    rfl
  · change (prependTopRows _ _ μ _).rowLen (3 + 2) = _
    rw [rowLen_prependTopRows_add, hμ2, YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨5, by decide⟩]
    rfl
  · change (prependTopRows _ _ μ _).rowLen (3 + 3) = _
    rw [rowLen_prependTopRows_add, hμ3, YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨6, by decide⟩]
    rfl
  · change (prependTopRows _ _ μ _).rowLen (3 + 4) = _
    rw [rowLen_prependTopRows_add, hμ4, YoungDiagram.rowLen_ofRowLensFin exT₀ ht₀ ⟨7, by decide⟩]
    rfl
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le exT₀ ht₀ hr,
      show r = 3 + (r - 3) by omega, rowLen_prependTopRows_add]
    exact Nat.eq_zero_of_le_zero (hμ5 ▸ μ.rowLen_anti 5 (r - 3) (by omega))

/-- Verification of the paper's numerical example for $\varphi_m$:
`((9, 7, 3), (17, 15, 11, 7, 3, 1)) ↦ ((16, 16, 14, 8, 6, 4), -3)`. -/
theorem modifiedWrightEquiv_example :
    let μ₁ : Nat.Partition 19 := Nat.Partition.ofSums 19 ↑[9, 7, 3] (by decide)
    let μ₂ : Nat.Partition 54 := Nat.Partition.ofSums 54 ↑[17, 15, 11, 7, 3, 1] (by decide)
    have hμ₁ : μ₁ ∈ Nat.Partition.oddDistincts 19 := by
      have hp : μ₁.parts = ↑[9, 7, 3] := by
        rw [Nat.Partition.ofSums_parts]; exact Multiset.filter_eq_self.mpr (by decide)
      refine Finset.mem_inter.mpr ⟨?_, by simp [Nat.Partition.distincts, hp]⟩
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and, hp]
      intro a ha
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    have hμ₂ : μ₂ ∈ Nat.Partition.oddDistincts 54 := by
      have hp : μ₂.parts = ↑[17, 15, 11, 7, 3, 1] := by
        rw [Nat.Partition.ofSums_parts]; exact Multiset.filter_eq_self.mpr (by decide)
      refine Finset.mem_inter.mpr ⟨?_, by simp [Nat.Partition.distincts, hp]⟩
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and, hp]
      intro a ha
      simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let res := modifiedWrightEquiv 73 ⟨⟨19, by decide⟩, (⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩)⟩
    res.1.1 = 64 ∧ res.2.1.1.parts.sort (· ≥ ·) = [16, 16, 14, 8, 6, 4] ∧ res.2.2.1 = -3 := by
  intro μ₁ μ₂ hμ₁ hμ₂ res
  have hcore := modifiedWrightEquiv_apply_core 73 ⟨19, by decide⟩ ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩
  dsimp only at hcore
  have ha₀ : StrictAnti exA₀ := by dsimp [exA₀]; exact Fin.strictAnti_iff_succ_lt.mpr (by decide)
  have hb₀ : StrictAnti exB₀ := by dsimp [exB₀]; exact Fin.strictAnti_iff_succ_lt.mpr (by decide)
  have hsum1 : ∑ i : Fin 3, (2 * exA₀ i + 1) = 19 := by rw [Fin.sum_univ_three]; rfl
  have hsum2 : ∑ j : Fin 6, (2 * exB₀ j + 1) = 54 := by rw [Fin.sum_univ_six]; rfl
  have heq1 : oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩ = ⟨3, ⟨exA₀, ha₀, hsum1⟩⟩ := by
    rw [← (oddDistinctsEquivStrictAnti 19).eq_symm_apply]
    refine Subtype.ext (Nat.Partition.ext ?_)
    rw [oddDistinctsEquivStrictAnti_symm_parts exA₀ ha₀ hsum1, Nat.Partition.ofSums_parts,
      Multiset.filter_eq_self.mpr (by decide), List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero]; dsimp [exA₀]
  have heq2 : oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩ = ⟨6, ⟨exB₀, hb₀, hsum2⟩⟩ := by
    rw [← (oddDistinctsEquivStrictAnti (73 - 19)).eq_symm_apply]
    refine Subtype.ext (Nat.Partition.ext ?_)
    rw [oddDistinctsEquivStrictAnti_symm_parts exB₀ hb₀ (by simpa using hsum2),
      Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr (by decide), List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero]; dsimp [exB₀]
  have hp1 : (⟨(oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).1,
      ⟨(oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).2.1,
       (oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).2.2.1⟩⟩ :
        Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a }) = ⟨3, ⟨exA₀, ha₀⟩⟩ := by rw [heq1]
  have hp2 : (⟨(oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).1,
      ⟨(oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).2.1,
       (oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).2.2.1⟩⟩ :
        Σ l : ℕ, { a : Fin l → ℕ // StrictAnti a }) = ⟨6, ⟨exB₀, hb₀⟩⟩ := by rw [heq2]
  have hpair_eq :
      (⟨(oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).1,
          ⟨(oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).2.1,
           (oddDistinctsEquivStrictAnti 19 ⟨μ₁, hμ₁⟩).2.2.1⟩⟩,
       ⟨(oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).1,
          ⟨(oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).2.1,
           (oddDistinctsEquivStrictAnti (73 - 19) ⟨μ₂, hμ₂⟩).2.2.1⟩⟩) =
      ((⟨3, ⟨exA₀, ha₀⟩⟩, ⟨6, ⟨exB₀, hb₀⟩⟩) :
        (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
        (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) := Prod.ext hp1 hp2
  have hcore_eq := congrArg coreWrightEquiv hpair_eq
  change (modifiedWrightEquiv 73 ⟨⟨19, _⟩, (⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩)⟩).1.1 =
      2 * (coreWrightEquiv _).2.card ∧ _ at hcore
  rw [hcore_eq] at hcore
  set y₀ := coreWrightEquiv (⟨3, ⟨exA₀, ha₀⟩⟩, ⟨6, ⟨exB₀, hb₀⟩⟩)
  have hy1 : y₀.1 = -3 := by rw [coreWrightEquiv_fst]; norm_num
  have ht₁ : Antitone exT₁ := by dsimp [exT₁]; exact Fin.antitone_iff_succ_le.mpr (by decide)
  have hy2 : y₀.2 = (wrightDiagram 3 3 (fun i ↦ exB₀ ⟨i.1, by omega⟩) exA₀
      (fun _ _ hij ↦ hb₀ (Fin.mk_lt_mk.mpr hij)) ha₀).transpose :=
    congrArg Prod.snd (coreWrightEquiv_of_lt (by decide) exA₀ ha₀ exB₀ hb₀)
  have hy2_eq : y₀.2 = YoungDiagram.ofRowLensFin exT₁ ht₁ := by
    refine YoungDiagram.rowLen_injective (funext fun j ↦ ?_)
    rw [hy2, ex_γ₀_eq, YoungDiagram.transpose_rowLen_ofRowLensFin]
    by_cases hj : j < 6
    · rw [YoungDiagram.rowLen_ofRowLensFin exT₁ ht₁ ⟨j, hj⟩]
      exact ex_transpose_filter_card ⟨j, hj⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le exT₁ ht₁ (Nat.not_lt.mp hj),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; fin_cases i <;> dsimp [exT₀] <;> omega
  have hcol : y₀.2.colLen 0 = 6 := le_antisymm
    (hy2_eq ▸ YoungDiagram.colLen_zero_ofRowLensFin_le exT₁ ht₁)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by
      rw [hy2_eq, YoungDiagram.rowLen_ofRowLensFin exT₁ ht₁ ⟨5, by decide⟩]; norm_num [exT₁])))
  have hrowLens : y₀.2.rowLens = [8, 8, 7, 4, 3, 2] := by
    rw [YoungDiagram.rowLens, hcol]; refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    rw [List.getElem_map, List.getElem_range, hy2_eq,
      YoungDiagram.rowLen_ofRowLensFin exT₁ ht₁ ⟨i, by simpa using h₁⟩]
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      [rfl; rfl; rfl; rfl; rfl; rfl; (simp at h₁; omega)]
  have hcard : y₀.2.card = 32 := by
    rw [hy2_eq, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_six]; norm_num [exT₁]
  exact ⟨by rw [hcore.1, hcard], by rw [hcore.2.1, hrowLens]; decide, by rw [hcore.2.2, hy1]⟩

/-! ### Standard Wright Bijection $\Phi_W$ -/

/-- Equivalence `ℤ ≃ Bool × ℕ` sending `m ≥ 0` to `(false, m.natAbs)` and `m < 0` to
`(true, m.natAbs - 1)`, identifying `intTriangular m` with `(r + 1).choose 2`. -/
def intEquivBoolNat : ℤ ≃ Bool × ℕ where
  toFun m := if 0 ≤ m then (false, m.natAbs) else (true, m.natAbs - 1)
  invFun | (false, r) => (r : ℤ) | (true, r) => -((r + 1 : ℕ) : ℤ)
  left_inv m := by
    dsimp only; split_ifs with hm
    · exact Int.natAbs_of_nonneg hm
    · push_cast; omega
  right_inv := fun (flag, r) ↦ by
    cases flag with
    | false => dsimp only; rw [ite_eq_left (Int.natCast_nonneg r)]; rfl
    | true => dsimp only; rw [ite_eq_right (by omega)]; exact Prod.ext rfl (by omega)

/-- Compatibility of `intTriangular` with the second component of `intEquivBoolNat`. -/
theorem intTriangular_intEquivBoolNat (m : ℤ) :
    ((intEquivBoolNat m).2 + 1).choose 2 = intTriangular m := by
  dsimp [intEquivBoolNat]; rw [intTriangular_def]; split_ifs with hm
  · rfl
  · rw [Nat.sub_add_cancel (by omega)]

/-- Compatibility of `intTriangular` with `intEquivBoolNat.symm`. -/
theorem intTriangular_intEquivBoolNat_symm (flag : Bool) (r : ℕ) :
    intTriangular (intEquivBoolNat.symm (flag, r)) = (r + 1).choose 2 := by
  have h := intTriangular_intEquivBoolNat (intEquivBoolNat.symm (flag, r))
  rw [intEquivBoolNat.apply_symm_apply] at h; exact h.symm

private theorem standardWright_weight_aux
    (x : (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) :
    (coreWrightEquiv x).2.card + intTriangular (coreWrightEquiv x).1 =
      (∑ i : Fin x.1.1, (x.1.2.1 i + 1)) + (∑ j : Fin x.2.1, x.2.2.1 j) := by
  have hw := coreWrightEquiv_weight x
  have hs1 : ((∑ i : Fin x.1.1, (x.1.2.1 i + 1) : ℕ) : ℤ) =
      (∑ i : Fin x.1.1, (x.1.2.1 i : ℤ)) + (x.1.1 : ℤ) := by
    push_cast; simp [Finset.sum_add_distrib]
  zify; simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] at hs1 ⊢; linarith

private theorem sigma_partition_right_inv_aux {n k₁ k₂ : ℕ} (hk₁ : k₁ < n + 1) (hk₂ : k₂ < n + 1)
    (heq : k₁ = k₂) (π₁ : Nat.Partition k₁) (π₂ : Nat.Partition k₂)
    (hparts : π₁.parts = π₂.parts) (m₁ : { m : ℕ // (m + 1).choose 2 = n - k₁ })
    (m₂ : { m : ℕ // (m + 1).choose 2 = n - k₂ }) (hm : m₁.1 = m₂.1) : (⟨⟨k₁, hk₁⟩, (π₁, m₁)⟩ :
      Σ k : Fin (n + 1), Nat.Partition k.1 × { m : ℕ // (m + 1).choose 2 = n - k.1 }) =
    ⟨⟨k₂, hk₂⟩, (π₂, m₂)⟩ := by
  subst heq; exact congrArg (fun p ↦ (⟨⟨k₁, hk₁⟩, p⟩ :
    Σ k : Fin (n + 1), Nat.Partition k.1 × { m : ℕ // (m + 1).choose 2 = n - k.1 }))
    (Prod.ext (Nat.Partition.ext hparts) (Subtype.ext hm))

/-- Pulls a `Bool` factor into the second component of a product inside a `Sigma` type. -/
def boolProdSigmaEquiv {ι : Type*} (A B : ι → Type*) :
    Bool × (Σ i : ι, A i × B i) ≃ Σ i : ι, A i × (Bool × B i) where
  toFun := fun (flag, ⟨i, (a, b)⟩) ↦ ⟨i, (a, (flag, b))⟩
  invFun := fun ⟨i, (a, (flag, b))⟩ ↦ (flag, ⟨i, (a, b)⟩)
  left_inv := fun (_, ⟨_, _⟩) ↦ rfl
  right_inv := fun ⟨_, (_, (_, _))⟩ ↦ rfl

/-- Equivalence converting `γ.card + intTriangular m = n` pairs into `Bool × (Σ k, ...)` via
`intEquivBoolNat` and `YoungDiagram.toPartition`. -/
def standardWrightRhsEquiv (n : ℕ) :
    { y : ℤ × YoungDiagram // y.2.card + intTriangular y.1 = n } ≃
      Bool × (Σ k : Fin (n + 1),
        Nat.Partition k.1 × { m : ℕ // (m + 1).choose 2 = n - k.1 }) where
  toFun y :=
    let p := intEquivBoolNat y.1.1
    (p.1, ⟨⟨y.1.2.card, Nat.lt_succ_of_le (by have := y.2; omega)⟩,
      (y.1.2.toPartition rfl, ⟨p.2, by
        have hy := y.2; dsimp only [p] at hy ⊢; rw [intTriangular_intEquivBoolNat]; omega⟩)⟩)
  invFun z :=
    ⟨⟨intEquivBoolNat.symm (z.1, z.2.2.2.1), YoungDiagram.ofPartition z.2.2.1⟩, by
      dsimp only; rw [YoungDiagram.card_ofPartition, intTriangular_intEquivBoolNat_symm]
      have := z.2.2.2.2; have := z.2.1.isLt; omega⟩
  left_inv y := by
    change (⟨⟨intEquivBoolNat.symm (intEquivBoolNat y.1.1),
      YoungDiagram.ofPartition (y.1.2.toPartition rfl)⟩, _⟩ :
        { y : ℤ × YoungDiagram // y.2.card + intTriangular y.1 = n }) = y
    exact Subtype.ext (Prod.ext (intEquivBoolNat.left_inv y.1.1)
      (YoungDiagram.ofPartition_toPartition rfl))
  right_inv z := by
    rcases z with ⟨flag, ⟨k, ⟨π, ⟨r, hr⟩⟩⟩⟩; dsimp only
    have hk : (YoungDiagram.ofPartition π).card = k.1 := YoungDiagram.card_ofPartition π
    have hflag : (intEquivBoolNat (intEquivBoolNat.symm (flag, r))).1 = flag :=
      congrArg Prod.fst (intEquivBoolNat.right_inv (flag, r))
    have hr_eq : (intEquivBoolNat (intEquivBoolNat.symm (flag, r))).2 = r :=
      congrArg Prod.snd (intEquivBoolNat.right_inv (flag, r))
    refine Prod.ext hflag (sigma_partition_right_inv_aux _ _ hk _ _ ?_ _ _ hr_eq)
    rw [YoungDiagram.toPartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq]

/-- **Standard Wright bijection** $\Phi_W$ with explicit `Bool` sign tag:
`Bool × (Σ k, distincts k × distincts (n - k))` is equivalent to
`Bool × (Σ k, Partition k × { m // (m + 1).choose 2 = n - k })`. -/
def standardWrightBoolEquiv (n : ℕ) : Bool × (Σ k : Fin (n + 1),
      { d₁ // d₁ ∈ Nat.Partition.distincts k.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.distincts (n - k.1) }) ≃
    Bool × (Σ k : Fin (n + 1),
      Nat.Partition k.1 × { m : ℕ // (m + 1).choose 2 = n - k.1 }) :=
  (boolProdSigmaEquiv (fun k : Fin (n + 1) ↦ { d₁ // d₁ ∈ Nat.Partition.distincts k.1 })
      (fun k : Fin (n + 1) ↦ { d₂ // d₂ ∈ Nat.Partition.distincts (n - k.1) })).trans
  ((Equiv.sigmaCongrRight fun k : Fin (n + 1) ↦ Equiv.prodCongr
      (distinctsEquivStrictAnti k.1) (boolProdDistinctsEquivStrictAnti (n - k.1))).trans
  ((strictAntiBipartitionSumEquiv n (fun t ↦ t + 1) id).trans
  ((Equiv.subtypeEquiv coreWrightEquiv fun x ↦ by rw [standardWright_weight_aux x]; rfl).trans
    (standardWrightRhsEquiv n))))

private theorem le_of_choose_two_eq {m r : ℕ} (h : (m + 1).choose 2 = r) : m ≤ r := by
  rcases m with _ | m
  · exact Nat.zero_le r
  · have h2 := Nat.choose_two_right (m + 2); rw [show m + 2 - 1 = m + 1 by omega] at h2
    rw [show m + 1 + 1 = m + 2 by rfl] at h
    have hmul : 2 * (m + 1) ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
    have hdiv : m + 1 ≤ (m + 2) * (m + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega

/-- Constructive `Fintype` instance on `{ m : ℕ // (m + 1).choose 2 = r }`. -/
scoped instance instFintypeTriangularSubtype (r : ℕ) :
    Fintype { m : ℕ // (m + 1).choose 2 = r } :=
  let s : Finset ℕ := (Finset.range (r + 1)).filter fun m ↦ (m + 1).choose 2 = r
  Fintype.ofEquiv (↥s) (Equiv.subtypeEquivRight fun m ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hm ↦ Nat.lt_succ_of_le (le_of_choose_two_eq hm))

/-- **Standard Wright bijection** $\Phi_W$ (weight-preserving equivalence on bipartitions of `n`
into distinct parts), obtained from `standardWrightBoolEquiv` via `Fintype.equivOfCardEq`. -/
noncomputable def standardWrightEquiv (n : ℕ) : (Σ k : Fin (n + 1),
      { d₁ // d₁ ∈ Nat.Partition.distincts k.1 } ×
        { d₂ // d₂ ∈ Nat.Partition.distincts (n - k.1) }) ≃
    (Σ k : Fin (n + 1), Nat.Partition k.1 × { m : ℕ // (m + 1).choose 2 = n - k.1 }) :=
  Fintype.equivOfCardEq <| by
    have hcard := Fintype.card_congr (standardWrightBoolEquiv n)
    simp only [Fintype.card_prod, Fintype.card_bool] at hcard; omega

end Papers.arxiv_2103_02135
