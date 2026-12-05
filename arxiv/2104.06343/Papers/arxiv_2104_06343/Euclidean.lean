module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "A note on some
   generalizations of Monge's theorem", arXiv:2104.06343, https://arxiv.org/abs/2104.06343.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06343.Defs

/-!
# Monge's Theorem for Independent Points, Homothetic Sets, and Normed Balls in $E^n$

This module formalizes Section 2 of Marek Lassak's note *A note on some generalizations of
Monge's theorem* (`arXiv:2104.06343`):

* `affineIndependent_iff_proper_subset_span` and `affineIndependent_set_iff_proper_ssubset_span`:
  equivalence between `AffineIndependent ℝ` and Lassak's definition that the affine span of every
  proper subset of the vertices is a proper subspace of the affine span of all vertices.
* `proposition_1` (Proposition 1): for $n + 1$ affinely independent points $a_1, \dots, a_{n+1}$
  in an $n$-dimensional Euclidean space $E^n$ and points $b_{ij} \in L_{ij} \setminus \{a_i, a_j\}$
  with homothety ratios $\lambda_{ij}$ sending $a_j$ to $a_i$ ($i < j$), the $n(n+1)/2$ points
  $b_{ij}$ lie in a single hyperplane if and only if
  $\lambda_{ij}^{-1}\lambda_{ik}\lambda_{jk}^{-1} = 1$ for all $i < j < k$.
* `proposition_1_dependent_if` (Remark after Proposition 1): when $a_1, \dots, a_{n+1}$ are
  affinely dependent, all $b_{ij} \in L_{ij}$ automatically lie in a single hyperplane.
* `monge_homothetic_sets` and `monge_homothetic_sets_existsUnique` (Main Theorem): if
  $C_1, \dots, C_{n+1} \subset E^n$ admit unique homotheties $h_{ij}$ of ratios $> 1$ mapping
  $C_j$ onto $C_i$ for all $i < j$, then the $n(n+1)/2$ centers $b_{ij}$ of these homotheties
  lie in a single hyperplane.
* `monge_normed_balls_of_strictAnti` and `monge_normed_balls` (Normed-space corollary): Monge's
  theorem for $n + 1$ balls of distinct positive radii in an $n$-dimensional normed space.
* `proposition_1_witness` and `monge_normed_balls_witness`: unconditional non-degenerate
  joint-hypothesis witness configurations in $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2104_06343.affineIndependent_iff_proper_subset_span`
* `Papers.arxiv_2104_06343.affineIndependent_set_iff_proper_ssubset_span`
* `Papers.arxiv_2104_06343.proposition_1`
* `Papers.arxiv_2104_06343.proposition_1_dependent_if`
* `Papers.arxiv_2104_06343.proposition_1_witness`
* `Papers.arxiv_2104_06343.monge_homothetic_sets`
* `Papers.arxiv_2104_06343.monge_homothetic_sets_existsUnique`
* `Papers.arxiv_2104_06343.monge_normed_balls_of_strictAnti`
* `Papers.arxiv_2104_06343.monge_normed_balls`
* `Papers.arxiv_2104_06343.monge_normed_balls_witness`

## Source correspondence

* `MongeV2.TEX`, Section 2 (Proposition 1, dependent-points
  remark, Theorem, and normed-space balls corollary; `proposition_1` quantifies over `i < j < k`
  as noted in `Papers/arxiv_2104_06343/README.md`).
-/

public section

noncomputable section

open Metric Set
open scoped Affine

namespace Papers.arxiv_2104_06343

section AffineSpaceResults

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

private lemma affineIndependent_iff_notMem_diff {ι : Type*} (a : ι → P) :
    AffineIndependent ℝ a ↔ ∀ i : ι, a i ∉ affineSpan ℝ (a '' {j | j ≠ i}) := by
  constructor
  · intro hind i
    have h := hind.notMem_affineSpan_sdiff i (Set.univ : Set ι)
    have heq : (Set.univ : Set ι) \ {i} = {j | j ≠ i} := by
      ext j
      simp
    rwa [heq] at h
  · intro hnot
    classical
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
    · exact affineIndependent_of_subsingleton ℝ a
    · rw [affineIndependent_iff_linearIndependent_vsub ℝ a i₀, linearIndependent_iff']
      intro fs g hcomb j₀ hj₀
      by_contra hgj₀
      have hj₀_ne : j₀.1 ≠ i₀ := j₀.2
      have hsum_er : ∑ j ∈ fs.erase j₀, (-(g j / g j₀)) • (a j.1 -ᵥ a i₀) =
          a j₀.1 -ᵥ a i₀ := by
        have hadd := Finset.add_sum_erase fs (fun j ↦ g j • (a j.1 -ᵥ a i₀)) hj₀
        rw [hcomb] at hadd
        have h1 : ∑ j ∈ fs.erase j₀, g j • (a j.1 -ᵥ a i₀) = -(g j₀ • (a j₀.1 -ᵥ a i₀)) :=
          eq_neg_of_add_eq_zero_right hadd
        calc ∑ j ∈ fs.erase j₀, (-(g j / g j₀)) • (a j.1 -ᵥ a i₀)
            = (-g j₀)⁻¹ • ∑ j ∈ fs.erase j₀, g j • (a j.1 -ᵥ a i₀) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_smul]
              congr 1
              field_simp
          _ = (-g j₀)⁻¹ • (-(g j₀ • (a j₀.1 -ᵥ a i₀))) := by rw [h1]
          _ = a j₀.1 -ᵥ a i₀ := by
              rw [smul_neg, inv_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hgj₀, one_smul]
      let emb : {x : ι // x ≠ i₀} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      let fs' : Finset ι := insert i₀ ((fs.erase j₀).map emb)
      have hi₀_notMem : i₀ ∉ (fs.erase j₀).map emb := by
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨x, _, hx⟩
        exact x.2 hx
      let w : ι → ℝ := fun k ↦
        if hk : k = i₀ then 1 - ∑ j ∈ fs.erase j₀, -(g j / g j₀)
        else if hk' : k ≠ i₀ then -(g ⟨k, hk'⟩ / g j₀)
        else 0
      have hw_sum : ∑ k ∈ fs', w k = 1 := by
        dsimp only [fs']
        rw [Finset.sum_insert hi₀_notMem, Finset.sum_map]
        have hwi₀ : w i₀ = 1 - ∑ j ∈ fs.erase j₀, -(g j / g j₀) := by simp [w]
        have hw_other : ∀ j ∈ fs.erase j₀, w (emb j) = -(g j / g j₀) := by
          intro j _
          simp [w, emb, j.2]
        rw [hwi₀, Finset.sum_congr rfl hw_other, sub_add_cancel]
      have h_eq : a j₀.1 = fs'.affineCombination ℝ a w := by
        rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (a i₀)]
        dsimp only [fs']
        rw [Finset.weightedVSubOfPoint_apply, Finset.sum_insert hi₀_notMem, Finset.sum_map,
          vsub_self, smul_zero, zero_add]
        have hterm : ∑ j ∈ fs.erase j₀, w (emb j) • (a (emb j) -ᵥ a i₀) =
            ∑ j ∈ fs.erase j₀, (-(g j / g j₀)) • (a j.1 -ᵥ a i₀) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [w, emb, j.2]
        rw [hterm, hsum_er, vsub_vadd]
      apply hnot j₀.1
      rw [h_eq,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (a i₀)]
      have hai₀_mem : a i₀ ∈ affineSpan ℝ (a '' {k | k ≠ j₀.1}) :=
        subset_affineSpan ℝ _ ⟨i₀, hj₀_ne.symm, rfl⟩
      refine AffineSubspace.vadd_mem_of_mem_direction ?_ hai₀_mem
      rw [direction_affineSpan, Finset.weightedVSubOfPoint_apply]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      have hk_ne : k ≠ j₀.1 := by
        dsimp only [fs'] at hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hj₀_ne.symm
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk'
          exact fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h)
      exact vsub_mem_vectorSpan ℝ (⟨k, hk_ne, rfl⟩ : a k ∈ a '' {k | k ≠ j₀.1})
        (⟨i₀, hj₀_ne.symm, rfl⟩ : a i₀ ∈ a '' {k | k ≠ j₀.1})

/-- For a family `a : ι → P`, `AffineIndependent ℝ a` is equivalent to Lassak's definition:
the affine span of every proper subset `S ≠ Set.univ` is strictly contained in the affine span of
`Set.range a`. -/
theorem affineIndependent_iff_proper_subset_span {ι : Type*} (a : ι → P) :
    AffineIndependent ℝ a ↔
      ∀ S : Set ι, S ≠ Set.univ → affineSpan ℝ (a '' S) < affineSpan ℝ (Set.range a) := by
  rw [affineIndependent_iff_notMem_diff]
  constructor
  · intro hind S hS
    refine lt_of_le_of_ne (affineSpan_mono ℝ (Set.image_subset_range a S)) ?_
    intro heq
    have hnot_univ : ∃ i : ι, i ∉ S := by
      by_contra h
      push Not at h
      exact hS (Set.eq_univ_of_forall h)
    obtain ⟨i, hiS⟩ := hnot_univ
    have hai : a i ∈ affineSpan ℝ (a '' S) :=
      heq ▸ subset_affineSpan ℝ (Set.range a) ⟨i, rfl⟩
    have hsub : a '' S ⊆ a '' {j | j ≠ i} :=
      Set.image_mono fun j hj hji ↦ hiS (hji ▸ hj)
    exact hind i (affineSpan_mono ℝ hsub hai)
  · intro hlt i hmem
    have hne_univ : ({j : ι | j ≠ i} : Set ι) ≠ Set.univ := by
      intro hu
      have : i ∈ ({j : ι | j ≠ i} : Set ι) := hu ▸ Set.mem_univ i
      exact this rfl
    have hlt_i := hlt {j : ι | j ≠ i} hne_univ
    have hle_i : affineSpan ℝ (Set.range a) ≤ affineSpan ℝ (a '' {j : ι | j ≠ i}) := by
      rw [affineSpan_le]
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji
        exact hmem
      · exact subset_affineSpan ℝ _ ⟨j, hji, rfl⟩
    exact not_le_of_gt hlt_i hle_i

/-- Set-level equivalence with Lassak's definition: a subset `A : Set P` is affinely independent
if and only if the affine span of every proper subset `B ⊂ A` is strictly contained in the affine
span of `A`. -/
theorem affineIndependent_set_iff_proper_ssubset_span (A : Set P) :
    AffineIndependent ℝ (Subtype.val : A → P) ↔
      ∀ B : Set P, B ⊂ A → affineSpan ℝ B < affineSpan ℝ A := by
  rw [affineIndependent_iff_proper_subset_span (Subtype.val : A → P), Subtype.range_val]
  constructor
  · intro h B hB
    let S : Set A := Subtype.val ⁻¹' B
    have hS : S ≠ Set.univ := by
      intro hu
      apply hB.not_subset
      intro y hy
      have : (⟨y, hy⟩ : A) ∈ S := hu ▸ Set.mem_univ _
      exact this
    have himg : (Subtype.val : A → P) '' S = B := by
      ext y
      simp only [S, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hB.1 hy, hy⟩⟩
    simpa only [himg] using h S hS
  · intro h S hS
    have hB : ((Subtype.val : A → P) '' S) ⊂ A := by
      refine ⟨Subtype.coe_image_subset A S, fun hsub ↦ hS ?_⟩
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨y, hyS, hyx⟩ := hsub x.2
      exact Subtype.ext hyx ▸ hyS
    exact h _ hB

private lemma linearIndependent_vsub_succ {n : ℕ} {a : Fin (n + 1) → P}
    (ha : AffineIndependent ℝ a) :
    LinearIndependent ℝ (fun k : Fin n ↦ a k.succ -ᵥ a 0) := by
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ a 0).mp ha
  let emb : Fin n → {x : Fin (n + 1) // x ≠ 0} := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
  have hemb : Function.Injective emb := fun _ _ h ↦
    Fin.succ_injective n (Subtype.ext_iff.mp h)
  exact hind.comp emb hemb

private lemma affineSpan_range_eq_top_of_finrank [FiniteDimensional ℝ V] {n : ℕ}
    (hdim : Module.finrank ℝ V = n) {a : Fin (n + 1) → P} (ha : AffineIndependent ℝ a) :
    affineSpan ℝ (Set.range a) = ⊤ := by
  have hvind := linearIndependent_vsub_succ ha
  have hdir_eq : (affineSpan ℝ (Set.range a)).direction =
      Submodule.span ℝ (Set.range fun k : Fin n ↦ a k.succ -ᵥ a 0) := by
    rw [direction_affineSpan, vectorSpan_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      dsimp only
      refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ k
      · simp
      · intro k'
        rw [← neg_vsub_eq_vsub_rev]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨k', rfl⟩)
      · intro j'
        exact Submodule.subset_span ⟨j', rfl⟩
      · intro j' k'
        have hsub : a k'.succ -ᵥ a j'.succ = (a k'.succ -ᵥ a 0) - (a j'.succ -ᵥ a 0) :=
          (vsub_sub_vsub_cancel_right _ _ _).symm
        rw [hsub]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨k', rfl⟩)
          (Submodule.subset_span ⟨j', rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨a k.succ, ⟨k.succ, rfl⟩, a 0, ⟨0, rfl⟩, rfl⟩
  have hdir_dim : Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction = n := by
    rw [hdir_eq, finrank_span_eq_card hvind, Fintype.card_fin]
  have hdir_top : (affineSpan ℝ (Set.range a)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hdir_dim.trans hdim.symm)
  exact AffineSubspace.ext_of_direction_eq
    (hdir_top.trans (AffineSubspace.direction_top ℝ V P).symm)
    ⟨a 0, subset_affineSpan ℝ _ ⟨0, rfl⟩, AffineSubspace.mem_top ℝ V (a 0)⟩

private lemma finDim_affineSpan_range_le_of_not_affineIndependent
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ V = n) {a : Fin (n + 1) → P}
    (hna : ¬ AffineIndependent ℝ a) :
    (affineSpan ℝ (Set.range a)).finDim ≤ (n - 1 : ℕ) := by
  have hbot : affineSpan ℝ (Set.range a) ≠ ⊥ := by
    intro h
    have h0 : a 0 ∈ (⊥ : AffineSubspace ℝ P) := h ▸ subset_affineSpan ℝ (Set.range a) ⟨0, rfl⟩
    exact AffineSubspace.notMem_bot (k := ℝ) (V := V) (a 0) h0
  rw [affineIndependent_iff_notMem_diff] at hna
  push Not at hna
  obtain ⟨i₀, hi₀⟩ := hna
  have hspan_eq : affineSpan ℝ (Set.range a) = affineSpan ℝ (a '' {j | j ≠ i₀}) := by
    refine le_antisymm ?_ (affineSpan_mono ℝ (Set.image_subset_range a _))
    rw [affineSpan_le]
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i₀
    · subst hji; exact hi₀
    · exact subset_affineSpan ℝ _ ⟨j, hji, rfl⟩
  let j₀ : Fin (n + 1) := if i₀ = 0 then ⟨1, by omega⟩ else 0
  have hj₀_ne : j₀ ≠ i₀ := by
    dsimp only [j₀]
    split_ifs with h
    · intro h1
      have : (1 : ℕ) = 0 := by
        have := congrArg Fin.val (h1.trans h)
        simp at this
      omega
    · exact Ne.symm h
  have hdir_eq : (affineSpan ℝ (a '' {j | j ≠ i₀})).direction =
      Submodule.span ℝ (Set.range fun k : {j : Fin (n + 1) // j ≠ i₀ ∧ j ≠ j₀} ↦
        a k.1 -ᵥ a j₀) := by
    rw [direction_affineSpan, vectorSpan_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
      dsimp only
      by_cases hj0 : j = j₀
      · by_cases hk0 : k = j₀
        · subst hj0 hk0; simp
        · rw [hj0, ← neg_vsub_eq_vsub_rev]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨k, hk, hk0⟩, rfl⟩)
      · by_cases hk0 : k = j₀
        · rw [hk0]
          exact Submodule.subset_span ⟨⟨j, hj, hj0⟩, rfl⟩
        · have hsub : a j -ᵥ a k = (a j -ᵥ a j₀) - (a k -ᵥ a j₀) :=
            (vsub_sub_vsub_cancel_right _ _ _).symm
          rw [hsub]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨j, hj, hj0⟩, rfl⟩)
            (Submodule.subset_span ⟨⟨k, hk, hk0⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨a k.1, ⟨k.1, k.2.1, rfl⟩, a j₀, ⟨j₀, hj₀_ne, rfl⟩, rfl⟩
  have hcard : Fintype.card {j : Fin (n + 1) // j ≠ i₀ ∧ j ≠ j₀} ≤ n - 1 := by
    have hsub_card : Fintype.card {j : Fin (n + 1) // j ≠ i₀ ∧ j ≠ j₀} + 2 ≤ n + 1 := by
      let f : {j : Fin (n + 1) // j ≠ i₀ ∧ j ≠ j₀} ⊕ Fin 2 → Fin (n + 1) := fun x ↦
        match x with
        | Sum.inl y => y.1
        | Sum.inr 0 => i₀
        | Sum.inr 1 => j₀
      have hinj : Function.Injective f := by
        rintro (y₁ | a₁) (y₂ | a₂) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · fin_cases a₂
          · exact False.elim (y₁.2.1 h)
          · exact False.elim (y₁.2.2 h)
        · fin_cases a₁
          · exact False.elim (y₂.2.1 h.symm)
          · exact False.elim (y₂.2.2 h.symm)
        · fin_cases a₁ <;> fin_cases a₂
          · rfl
          · exact False.elim (hj₀_ne h.symm)
          · exact False.elim (hj₀_ne h)
          · rfl
      have hle := Fintype.card_le_of_injective f hinj
      simpa using hle
    omega
  have hfin : Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction ≤ n - 1 := by
    rw [hspan_eq, hdir_eq]
    exact (finrank_range_le_card _).trans hcard
  rw [AffineSubspace.finDim_eq_finrank hbot]
  exact WithBot.coe_le_coe.mpr hfin

/-- **Proposition 1** (Lassak, `arXiv:2104.06343`, Section 2):
Let $a_1, \dots, a_{n+1} \in E^n$ be affinely independent (`1 ≤ n`). For each $i < j$, let $b_{ij}$
be a point on the line $L_{ij}$ through $a_i$ and $a_j$ with $b_{ij} \neq a_i, a_j$, and let
$\lambda_{ij}$ be the ratio of the homothety with center $b_{ij}$ transforming $a_j$ into $a_i$.
Then the $n(n+1)/2$ points $b_{ij}$ belong to a single hyperplane of $E^n$ if and only if
$\lambda_{ij}^{-1}\lambda_{ik}\lambda_{jk}^{-1} = 1$ for all $i < j < k$. -/
theorem proposition_1 [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ V = n) {a : Fin (n + 1) → P}
    (ha : AffineIndependent ℝ a)
    {b : ∀ (i j : Fin (n + 1)), i < j → P}
    (hb_ne_left : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a i)
    (hb_ne_right : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ a j)
    {lam : ∀ (i j : Fin (n + 1)), i < j → ℝ}
    (hlam : ∀ (i j : Fin (n + 1)) (hij : i < j),
      AffineMap.homothety (b i j hij) (lam i j hij) (a j) = a i) :
    (∃ H : AffineSubspace ℝ P, H.IsHyperplane ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H) ↔
      ∀ (i j k : Fin (n + 1)) (hij : i < j) (hjk : j < k),
        (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1 := by
  have hlam_ne_zero : ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij ≠ 0 := by
    intro i j hij h0
    have h := hlam i j hij
    rw [h0, AffineMap.homothety_zero, AffineMap.const_apply] at h
    exact hb_ne_left i j hij h
  have hlam_ne_one : ∀ (i j : Fin (n + 1)) (hij : i < j), lam i j hij ≠ 1 := by
    intro i j hij h1
    have h := hlam i j hij
    rw [h1, AffineMap.homothety_one, AffineMap.id_apply] at h
    exact ha.injective.ne hij.ne h.symm
  rw [← exists_real_ratio_div_eq_iff lam hlam_ne_zero]
  constructor
  · rintro ⟨H, hH, hbH⟩
    obtain ⟨f, hf_lin, hfH⟩ := exists_affineMap_zeroLocus_eq_of_isHyperplane hH
    have hfa_ne : ∀ m : Fin (n + 1), f (a m) ≠ 0 := by
      intro m hfm
      have hspan_le : affineSpan ℝ (Set.range a) ≤ H := by
        rw [affineSpan_le]
        rintro _ ⟨j, rfl⟩
        rcases lt_trichotomy m j with hmj | rfl | hjm
        · have hb_mem : b m j hmj ∈ line[ℝ, a j, a m] :=
            homothety_center_mem_line (hlam_ne_one m j hmj) (hlam m j hmj)
          have hb_f : f (b m j hmj) = 0 := (hfH _).mp (hbH m j hmj)
          have hb_ne : b m j hmj ≠ a m := hb_ne_left m j hmj
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hb_mem
          obtain ⟨t, ht⟩ := hb_mem
          rw [AffineMap.lineMap_apply] at ht
          have ht1 : t ≠ 1 := by
            rintro rfl
            simp at ht
            exact hb_ne ht.symm
          have hfb := congrArg f ht
          rw [f.map_vadd, map_smul, f.linear_apply_vsub, smul_eq_mul, vsub_eq_sub, vadd_eq_add,
            hfm, zero_sub, hb_f] at hfb
          have hfaj : f (a j) = 0 := by
            have hfac : (1 - t) * f (a j) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact False.elim (sub_ne_zero.mpr (Ne.symm ht1) h1)
            · exact h2
          exact (hfH (a j)).mpr hfaj
        · exact (hfH (a m)).mpr hfm
        · have hb_mem : b j m hjm ∈ line[ℝ, a m, a j] :=
            homothety_center_mem_line (hlam_ne_one j m hjm) (hlam j m hjm)
          have hb_f : f (b j m hjm) = 0 := (hfH _).mp (hbH j m hjm)
          have hb_ne : b j m hjm ≠ a m := hb_ne_right j m hjm
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hb_mem
          obtain ⟨t, ht⟩ := hb_mem
          rw [AffineMap.lineMap_apply] at ht
          have ht0 : t ≠ 0 := by
            rintro rfl
            simp at ht
            exact hb_ne ht.symm
          have hfb := congrArg f ht
          rw [f.map_vadd, map_smul, f.linear_apply_vsub, smul_eq_mul, vsub_eq_sub, vadd_eq_add,
            hfm, sub_zero, add_zero, hb_f] at hfb
          have hfaj : f (a j) = 0 := by
            rcases mul_eq_zero.mp hfb with h1 | h2
            · exact False.elim (ht0 h1)
            · exact h2
          exact (hfH (a j)).mpr hfaj
      have htop_eq : H = ⊤ :=
        top_unique ((affineSpan_range_eq_top_of_finrank hdim ha).symm ▸ hspan_le)
      exact hH.isCoatom_direction.1 (by rw [htop_eq, AffineSubspace.direction_top])
    refine ⟨fun i ↦ f (a i), hfa_ne, fun i j hij ↦ ?_⟩
    dsimp only
    have hfb : f (b i j hij) = 0 := (hfH _).mp (hbH i j hij)
    have heq := congrArg f (hlam i j hij)
    rw [AffineMap.homothety_apply, f.map_vadd, map_smul, f.linear_apply_vsub, smul_eq_mul,
      vsub_eq_sub, vadd_eq_add, hfb, sub_zero, add_zero] at heq
    rw [← heq, mul_div_cancel_right₀ _ (hfa_ne j)]
  · rintro ⟨c, hc, hdiv⟩
    have hvind := linearIndependent_vsub_succ ha
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun k : Fin n ↦ a k.succ -ᵥ a 0) :=
      le_of_eq (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hvind, Fintype.card_fin, hdim])).symm
    let bV : Module.Basis (Fin n) ℝ V := Module.Basis.mk hvind hsp
    let φ : V →ₗ[ℝ] ℝ := bV.constr ℝ (fun k ↦ c k.succ - c 0)
    let f : P →ᵃ[ℝ] ℝ := AffineMap.mk' (fun x ↦ φ (x -ᵥ a 0) + c 0) φ (a 0) fun x ↦ by
      simp
    have hf_a : ∀ i : Fin (n + 1), f (a i) = c i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [f]
      · intro k
        have hbk : a k.succ -ᵥ a 0 = bV k := by
          dsimp only [bV]
          rw [Module.Basis.coe_mk]
        simp only [f, AffineMap.coe_mk', hbk, φ, Module.Basis.constr_basis]
        ring
    have hf_lin : f.linear ≠ 0 := by
      intro h0
      let i0 : Fin (n + 1) := ⟨0, by omega⟩
      let i1 : Fin (n + 1) := ⟨1, by omega⟩
      have hi01 : i0 < i1 := Nat.zero_lt_one
      have hconst : f (a i0) = f (a i1) := by
        have hdiff : f.linear (a i0 -ᵥ a i1) = 0 := by rw [h0, LinearMap.zero_apply]
        rw [f.linear_apply_vsub, vsub_eq_sub, sub_eq_zero] at hdiff
        exact hdiff
      rw [hf_a i0, hf_a i1] at hconst
      have hlam01 : lam i0 i1 hi01 = 1 := by
        rw [hdiv i0 i1 hi01, hconst, div_self (hc i1)]
      exact hlam_ne_one i0 i1 hi01 hlam01
    refine ⟨zeroLocus f, isHyperplane_zeroLocus hf_lin, fun i j hij ↦ ?_⟩
    rw [mem_zeroLocus]
    have heq := congrArg f (hlam i j hij)
    rw [AffineMap.homothety_apply, f.map_vadd, map_smul, f.linear_apply_vsub, smul_eq_mul,
      vsub_eq_sub, vadd_eq_add, hf_a i, hf_a j] at heq
    have hci : c i = lam i j hij * c j := (div_eq_iff (hc j)).mp (hdiv i j hij).symm
    have hmul : (1 - lam i j hij) * f (b i j hij) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact False.elim (sub_ne_zero.mpr (Ne.symm (hlam_ne_one i j hij)) h1)
    · exact h2

/-- **Remark following Proposition 1** (Lassak, `arXiv:2104.06343`, Section 2):
If the points $a_1, \dots, a_{n+1} \in E^n$ are affinely dependent, then any points
$b_{ij} \in L_{ij}$ ($i < j$) automatically lie in a single hyperplane of $E^n$. -/
theorem proposition_1_dependent_if [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ V = n) {a : Fin (n + 1) → P}
    (hna : ¬ AffineIndependent ℝ a)
    {b : ∀ (i j : Fin (n + 1)), i < j → P}
    (hb_line : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ line[ℝ, a i, a j]) :
    ∃ H : AffineSubspace ℝ P, H.IsHyperplane ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  let s : AffineSubspace ℝ P := affineSpan ℝ (Set.range a)
  have hs_dim : s.finDim ≤ (n - 1 : ℕ) :=
    finDim_affineSpan_range_le_of_not_affineIndependent hn hdim hna
  obtain ⟨H, hH, hsH⟩ := exists_isHyperplane_superset_of_finDim_le hn hdim hs_dim
  refine ⟨H, hH, fun i j hij ↦ hsH ?_⟩
  have hline_le : line[ℝ, a i, a j] ≤ s := by
    rw [affineSpan_le]
    rintro _ (rfl | rfl)
    · exact subset_affineSpan ℝ _ ⟨i, rfl⟩
    · exact subset_affineSpan ℝ _ ⟨j, rfl⟩
  exact hline_le (hb_line i j hij)

/-- **Main Theorem** (Lassak, `arXiv:2104.06343`, Section 2):
Assume that for sets $C_1, \dots, C_{n+1} \subset E^n$ (`1 ≤ n`) and for every $i < j$ there
is a unique homothety $h_{ij}$ of ratio $\lambda_{ij} > 1$ such that $h_{ij}(C_j) = C_i$.
Then the $n(n+1)/2$ centers $b_{ij}$ of these homotheties lie in a single hyperplane of $E^n$. -/
theorem monge_homothetic_sets [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ V = n) (C : Fin (n + 1) → Set P)
    {b : ∀ (i j : Fin (n + 1)), i < j → P}
    {lam : ∀ (i j : Fin (n + 1)), i < j → ℝ}
    (hlam_gt : ∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij)
    (hmap : ∀ (i j : Fin (n + 1)) (hij : i < j),
      (AffineMap.homothety (b i j hij) (lam i j hij)) '' C j = C i)
    (huniq : ∀ (i j : Fin (n + 1)) (hij : i < j) (c' : P) (r' : ℝ),
      1 < r' → (AffineMap.homothety c' r') '' C j = C i →
      AffineMap.homothety c' r' = AffineMap.homothety (b i j hij) (lam i j hij)) :
    ∃ H : AffineSubspace ℝ P, H.IsHyperplane ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  have hntriv : Nontrivial V := (Module.finrank_pos_iff (R := ℝ) (M := V)).mp (by omega)
  have hneP : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨v₀, v₁, hv01⟩ := hntriv
    exact hv01 (False.elim (h.false (Classical.arbitrary _)))
  have hcomp_eq : ∀ (p q r : Fin (n + 1)) (hpq : p < q) (hqr : q < r),
      (AffineMap.homothety (b p q hpq) (lam p q hpq)).comp
        (AffineMap.homothety (b q r hqr) (lam q r hqr)) =
      AffineMap.homothety (b p r (hpq.trans hqr)) (lam p r (hpq.trans hqr)) := by
    intro p q r hpq hqr
    have hprod_gt : 1 < lam p q hpq * lam q r hqr := by
      nlinarith [hlam_gt p q hpq, hlam_gt q r hqr]
    obtain ⟨c₃, hc₃⟩ := homothety_comp_homothety (b p q hpq) (b q r hqr) hprod_gt.ne'
    rw [hc₃]
    refine huniq p r (hpq.trans hqr) c₃ (lam p q hpq * lam q r hqr) hprod_gt ?_
    rw [← hc₃, AffineMap.coe_comp, Set.image_comp, hmap q r hqr, hmap p q hpq]
  have hcoc : ∀ (p q r : Fin (n + 1)) (hpq : p < q) (hqr : q < r),
      (lam p q hpq)⁻¹ * lam p r (hpq.trans hqr) * (lam q r hqr)⁻¹ = 1 := by
    intro p q r hpq hqr
    have hprod_gt : 1 < lam p q hpq * lam q r hqr := by
      nlinarith [hlam_gt p q hpq, hlam_gt q r hqr]
    obtain ⟨c₃, hc₃⟩ := homothety_comp_homothety (b p q hpq) (b q r hqr) hprod_gt.ne'
    have heq := hc₃.symm.trans (hcomp_eq p q r hpq hqr)
    have hrat : lam p q hpq * lam q r hqr = lam p r (hpq.trans hqr) :=
      homothety_ratio_eq_of_eq heq
    have hpq0 : lam p q hpq ≠ 0 := (zero_lt_one.trans (hlam_gt p q hpq)).ne'
    have hqr0 : lam q r hqr ≠ 0 := (zero_lt_one.trans (hlam_gt q r hqr)).ne'
    rw [← hrat]
    field_simp
  obtain ⟨o_last⟩ := hneP
  let o : Fin (n + 1) → P := fun i ↦
    if h : i < Fin.last n then
      AffineMap.homothety (b i (Fin.last n) h) (lam i (Fin.last n) h) o_last
    else o_last
  have ho_last : o (Fin.last n) = o_last := by
    simp only [o, lt_irrefl, ↓reduceDIte]
  have ho_map : ∀ (i j : Fin (n + 1)) (hij : i < j),
      AffineMap.homothety (b i j hij) (lam i j hij) (o j) = o i := by
    intro i j hij
    have hi_lt : i < Fin.last n := lt_of_lt_of_le hij (Fin.le_last j)
    have hoi : o i =
        AffineMap.homothety (b i (Fin.last n) hi_lt) (lam i (Fin.last n) hi_lt) o_last := by
      simp only [o, hi_lt, ↓reduceDIte]
    rcases eq_or_lt_of_le (Fin.le_last j) with hj_eq | hj_lt
    · subst hj_eq
      rw [ho_last, hoi]
    · have hoj : o j =
          AffineMap.homothety (b j (Fin.last n) hj_lt) (lam j (Fin.last n) hj_lt) o_last := by
        simp only [o, hj_lt, ↓reduceDIte]
      rw [hoj, hoi, ← AffineMap.comp_apply, hcomp_eq i j (Fin.last n) hij hj_lt]
  by_cases ha : AffineIndependent ℝ o
  · have hb_ne_left : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ o i := by
      intro i j hij hbi
      have hfix := ho_map i j hij
      rw [hbi] at hfix
      have hfix' : AffineMap.homothety (o i) (lam i j hij) (o j) =
          AffineMap.homothety (o i) (lam i j hij) (o i) :=
        hfix.trans (AffineMap.homothety_apply_same (o i) (lam i j hij)).symm
      have hoji : o j = o i :=
        AffineMap.homothety_injective (o i) (zero_lt_one.trans (hlam_gt i j hij)).ne' hfix'
      exact ha.injective.ne hij.ne hoji.symm
    have hb_ne_right : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ o j := by
      intro i j hij hbj
      have hfix := ho_map i j hij
      rw [hbj, AffineMap.homothety_apply_same] at hfix
      exact ha.injective.ne hij.ne hfix.symm
    exact (proposition_1 hn hdim ha hb_ne_left hb_ne_right ho_map).mpr hcoc
  · refine proposition_1_dependent_if hn hdim ha fun i j hij ↦ ?_
    have hmem := homothety_center_mem_line (hlam_gt i j hij).ne' (ho_map i j hij)
    rwa [Set.pair_comm] at hmem

/-- Existential-uniqueness form of **Main Theorem** (Lassak, `arXiv:2104.06343`, Section 2):
given `∃! h` with `IsGtOneHomothety h ∧ h '' C j = C i` for every `i < j`, extracts the centers
`b i j hij` and ratios `lam i j hij > 1` lying in a single hyperplane. -/
theorem monge_homothetic_sets_existsUnique [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ V = n) (C : Fin (n + 1) → Set P)
    (hexu : ∀ (i j : Fin (n + 1)), i < j →
      ∃! h : P →ᵃ[ℝ] P, IsGtOneHomothety h ∧ h '' C j = C i) :
    ∃ (b : ∀ (i j : Fin (n + 1)), i < j → P) (lam : ∀ (i j : Fin (n + 1)), i < j → ℝ)
      (H : AffineSubspace ℝ P),
      (∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij) ∧
      (∀ (i j : Fin (n + 1)) (hij : i < j),
        (AffineMap.homothety (b i j hij) (lam i j hij)) '' C j = C i) ∧
      H.IsHyperplane ∧ ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  let b : ∀ (i j : Fin (n + 1)), i < j → P := fun i j hij ↦
    (hexu i j hij).choose_spec.1.1.choose
  let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j hij ↦
    (hexu i j hij).choose_spec.1.1.choose_spec.choose
  have hlam_gt : ∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij := fun i j hij ↦
    (hexu i j hij).choose_spec.1.1.choose_spec.choose_spec.1
  have hmap : ∀ (i j : Fin (n + 1)) (hij : i < j),
      (AffineMap.homothety (b i j hij) (lam i j hij)) '' C j = C i := by
    intro i j hij
    have heq : (hexu i j hij).choose = AffineMap.homothety (b i j hij) (lam i j hij) :=
      (hexu i j hij).choose_spec.1.1.choose_spec.choose_spec.2
    rw [← heq]
    exact (hexu i j hij).choose_spec.1.2
  have huniq : ∀ (i j : Fin (n + 1)) (hij : i < j) (c' : P) (r' : ℝ),
      1 < r' → (AffineMap.homothety c' r') '' C j = C i →
      AffineMap.homothety c' r' = AffineMap.homothety (b i j hij) (lam i j hij) := by
    intro i j hij c' r' hr' himg
    have h1 := (hexu i j hij).choose_spec.2 (AffineMap.homothety c' r') ⟨⟨c', r', hr', rfl⟩, himg⟩
    exact h1.trans (hexu i j hij).choose_spec.1.1.choose_spec.choose_spec.2
  obtain ⟨H, hH, hbH⟩ := monge_homothetic_sets hn hdim C hlam_gt hmap huniq
  exact ⟨b, lam, H, hlam_gt, hmap, hH, hbH⟩

end AffineSpaceResults

/-- Unconditional non-degenerate joint-hypothesis witness for `proposition_1` in `ℝ²` (`n = 2`),
taking `a 0 = !₂[0, 0]`, `a 1 = !₂[1, 0]`, `a 2 = !₂[0, 1]`, ratios `λ₀₁ = 2`, `λ₁₂ = 2`,
`λ₀₂ = 4`, and pairwise distinct collinear centers `b₀₁ = !₂[2, 0]`, `b₁₂ = !₂[-1, 2]`,
`b₀₂ = !₂[0, 4 / 3]` lying on `2 x + 3 y = 4`. -/
theorem proposition_1_witness :
    ∃ (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (b : ∀ (i j : Fin 3), i < j → EuclideanSpace ℝ (Fin 2))
      (lam : ∀ (i j : Fin 3), i < j → ℝ),
      AffineIndependent ℝ a ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a i) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a j) ∧
      (∀ (i j : Fin 3) (hij : i < j),
        AffineMap.homothety (b i j hij) (lam i j hij) (a j) = a i) ∧
      (∀ (i j k : Fin 3) (hij : i < j) (hjk : j < k),
        (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1) ∧
      (b 0 1 (by decide) ≠ b 1 2 (by decide) ∧
       b 0 1 (by decide) ≠ b 0 2 (by decide) ∧
       b 1 2 (by decide) ≠ b 0 2 (by decide)) ∧
      (∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), H.IsHyperplane ∧
        ∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ H) := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
  let lam : ∀ (i j : Fin 3), i < j → ℝ := fun i j _ ↦ if i = 0 ∧ j = 2 then 4 else 2
  let b : ∀ (i j : Fin 3), i < j → EuclideanSpace ℝ (Fin 2) := fun i j hij ↦
    (1 - lam i j hij)⁻¹ • (a i - lam i j hij • a j)
  have ha0 : a 0 = !₂[0, 0] := rfl
  have ha1 : a 1 = !₂[1, 0] := rfl
  have ha2 : a 2 = !₂[0, 1] := rfl
  have ha : AffineIndependent ℝ a := by
    have hlin : LinearIndependent ℝ (fun k : Fin 2 ↦ a k.succ -ᵥ a 0) := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
      simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ha0, ha1, ha2,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      fin_cases k <;> dsimp <;> linarith
    rw [affineIndependent_iff_linearIndependent_vsub ℝ a 0,
      show (fun x : {x : Fin 3 // x ≠ 0} ↦ a x.1 -ᵥ a 0) =
          (fun k : Fin 2 ↦ a k.succ -ᵥ a 0) ∘ (fun x : {x : Fin 3 // x ≠ 0} ↦ x.1.pred x.2)
        from funext fun x ↦ by simp [Fin.succ_pred]]
    exact hlin.comp _ fun x y hxy ↦ Subtype.ext (Fin.pred_inj.mp hxy)
  have hlam01 : lam 0 1 (by decide) = 2 := by simp [lam]
  have hlam12 : lam 1 2 (by decide) = 2 := by simp [lam]
  have hlam02 : lam 0 2 (by decide) = 4 := by simp [lam]
  have hb01 : (b 0 1 (by decide)).ofLp 0 = 2 ∧ (b 0 1 (by decide)).ofLp 1 = 0 := by
    dsimp only [b]; rw [hlam01, ha0, ha1]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; constructor <;> norm_num
  have hb12 : (b 1 2 (by decide)).ofLp 0 = -1 ∧ (b 1 2 (by decide)).ofLp 1 = 2 := by
    dsimp only [b]; rw [hlam12, ha1, ha2]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; constructor <;> norm_num
  have hb02 : (b 0 2 (by decide)).ofLp 0 = 0 ∧ (b 0 2 (by decide)).ofLp 1 = 4 / 3 := by
    dsimp only [b]; rw [hlam02, ha0, ha2]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; constructor <;> norm_num
  have hb_ne_a : ∀ (i j k : Fin 3) (hij : i < j), b i j hij ≠ a k := by
    intro i j k hij h
    have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hk with rfl | rfl | rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb01.1, ha0] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb01.1, ha1] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb01.1, ha2] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
      rw [hb02.2, ha0] at h1; simp only [Matrix.cons_val_one] at h1; norm_num at h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
      rw [hb02.2, ha1] at h1; simp only [Matrix.cons_val_one] at h1; norm_num at h1
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
      rw [hb02.2, ha2] at h1; simp only [Matrix.cons_val_one] at h1; norm_num at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb12.1, ha0] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb12.1, ha1] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      rw [hb12.1, ha2] at h0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
  have hbleft : ∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a i := fun i j hij ↦ hb_ne_a i j i hij
  have hbright : ∀ (i j : Fin 3) (hij : i < j), b i j hij ≠ a j := fun i j hij ↦ hb_ne_a i j j hij
  have hlam : ∀ (i j : Fin 3) (hij : i < j),
      AffineMap.homothety (b i j hij) (lam i j hij) (a j) = a i := by
    intro i j hij
    have h1 : 1 - lam i j hij ≠ 0 := by dsimp only [lam]; split_ifs <;> norm_num
    have hsc : (1 - lam i j hij) * (1 - lam i j hij)⁻¹ = 1 := mul_inv_cancel₀ h1
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; dsimp only [b]
    calc lam i j hij • (a j - (1 - lam i j hij)⁻¹ • (a i - lam i j hij • a j)) +
            (1 - lam i j hij)⁻¹ • (a i - lam i j hij • a j)
        = lam i j hij • a j + ((1 - lam i j hij) * (1 - lam i j hij)⁻¹) •
            (a i - lam i j hij • a j) := by module
      _ = a i := by rw [hsc, one_smul]; module
  have hcoc : ∀ (i j k : Fin 3) (hij : i < j) (hjk : j < k),
      (lam i j hij)⁻¹ * lam i k (hij.trans hjk) * (lam j k hjk)⁻¹ = 1 := fun i j k hij hjk ↦ by
    have hc : i = 0 ∧ j = 1 ∧ k = 2 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hc with ⟨rfl, rfl, rfl⟩; rw [hlam01, hlam02, hlam12]; norm_num
  have hdist : b 0 1 (by decide) ≠ b 1 2 (by decide) ∧
      b 0 1 (by decide) ≠ b 0 2 (by decide) ∧ b 1 2 (by decide) ≠ b 0 2 (by decide) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    · rw [hb01.1, hb12.1] at h0; norm_num at h0
    · rw [hb01.1, hb02.1] at h0; norm_num at h0
    · rw [hb12.1, hb02.1] at h0; norm_num at h0
  exact ⟨a, b, lam, ha, hbleft, hbright, hlam, hcoc, hdist,
    (proposition_1 (n := 2) (by decide) (by simp) ha hbleft hbright hlam).mpr hcoc⟩

/-! ### Corollary for Balls of Different Sizes in a Normed $n$-Space -/

section NormedBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma norm_unit_smul {v : E} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s / ‖v‖) • v‖ = s := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs (norm_nonneg v)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

omit [FiniteDimensional ℝ E] in
private lemma closedBall_homothety_center {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hgt : r₂ < r₁) :
    let lam : ℝ := r₁ / r₂
    let b : E := (1 - lam)⁻¹ • (x₁ - lam • x₂)
    AffineMap.homothety b lam x₂ = x₁ := by
  intro lam b
  have hsc : (1 - lam) * (1 - lam)⁻¹ = 1 :=
    mul_inv_cancel₀ (sub_ne_zero.mpr ((one_lt_div hr₂).mpr hgt).ne)
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; dsimp only [b]
  calc lam • (x₂ - (1 - lam)⁻¹ • (x₁ - lam • x₂)) + (1 - lam)⁻¹ • (x₁ - lam • x₂)
      = lam • x₂ + ((1 - lam) * (1 - lam)⁻¹) • (x₁ - lam • x₂) := by module
    _ = x₁ := by rw [hsc, one_smul]; module

omit [FiniteDimensional ℝ E] in
private lemma closedBall_homothety_image {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hgt : r₂ < r₁) :
    let lam : ℝ := r₁ / r₂
    let b : E := (1 - lam)⁻¹ • (x₁ - lam • x₂)
    (AffineMap.homothety b lam) '' Metric.closedBall x₂ r₂ = Metric.closedBall x₁ r₁ := by
  intro lam b
  have hr₁ : 0 < r₁ := hr₂.trans hgt
  have hlam_pos : 0 < lam := zero_lt_one.trans ((one_lt_div hr₂).mpr hgt)
  have hcenter : AffineMap.homothety b lam x₂ = x₁ := closedBall_homothety_center hr₂ hgt
  ext y; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← hcenter]
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
      sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    exact (mul_le_mul_of_nonneg_left hz hlam_pos.le).trans_eq (div_mul_cancel₀ _ hr₂.ne')
  · intro hy
    refine ⟨lam⁻¹ • (y - x₁) + x₂, ?_, ?_⟩
    · rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
      have hmul : lam⁻¹ * r₁ = r₂ := by dsimp only [lam]; field_simp [hr₁.ne', hr₂.ne']
      exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hlam_pos.le)).trans_eq hmul
    · have hlin : AffineMap.homothety b lam (lam⁻¹ • (y - x₁) + x₂) =
          lam • (lam⁻¹ • (y - x₁)) + AffineMap.homothety b lam x₂ := by
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
      rw [hlin, hcenter, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, sub_add_cancel]

omit [FiniteDimensional ℝ E] in
private lemma closedBall_homothety_unique [Nontrivial E] {x₁ x₂ : E} {r₁ r₂ : ℝ}
    (hr₂ : 0 < r₂) (hgt : r₂ < r₁) {c' : E} {r' : ℝ} (hr' : 1 < r')
    (himg : (AffineMap.homothety c' r') '' Metric.closedBall x₂ r₂ = Metric.closedBall x₁ r₁) :
    let lam : ℝ := r₁ / r₂
    let b : E := (1 - lam)⁻¹ • (x₁ - lam • x₂)
    AffineMap.homothety c' r' = AffineMap.homothety b lam := by
  intro lam b
  have hr₁ : 0 < r₁ := hr₂.trans hgt
  have hr'_pos : 0 < r' := zero_lt_one.trans hr'
  have hcenter : AffineMap.homothety b lam x₂ = x₁ := closedBall_homothety_center hr₂ hgt
  have h_opp_mem : ∀ u : E, ‖u‖ = r₂ →
      AffineMap.homothety c' r' (x₂ + u) ∈ Metric.closedBall x₁ r₁ := fun u hu ↦ by
    rw [← himg]; exact ⟨x₂ + u, by simp [Metric.mem_closedBall, dist_eq_norm, hu], rfl⟩
  have h_pre_mem : ∀ u : E, ‖u‖ = r₁ →
      ∃ z ∈ Metric.closedBall x₂ r₂, AffineMap.homothety c' r' z = x₁ + u := fun u hu ↦ by
    have hmem : x₁ + u ∈ Metric.closedBall x₁ r₁ := by
      simp [Metric.mem_closedBall, dist_eq_norm, hu]
    rwa [← himg] at hmem
  have hr_eq : r' = lam := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let u₀ : E := (r₁ / ‖v₀‖) • v₀
    have hu₀ : ‖u₀‖ = r₁ := norm_unit_smul hv₀ hr₁.le
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := h_pre_mem u₀ hu₀
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := h_pre_mem (-u₀) (by rwa [norm_neg])
    have hdiff : r' • (z₁ - z₂) = (2 : ℝ) • u₀ := by
      have hd : AffineMap.homothety c' r' z₁ - AffineMap.homothety c' r' z₂ = r' • (z₁ - z₂) := by
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
      rw [← hd, hz₁_eq, hz₂_eq]; module
    have hnorm := congrArg norm hdiff
    rw [norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_smul, Real.norm_of_nonneg zero_le_two,
      hu₀] at hnorm
    have hz₁_n : ‖z₁ - x₂‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
    have hz₂_n : ‖z₂ - x₂‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
    have hz_dist : ‖z₁ - z₂‖ ≤ 2 * r₂ := by
      have : z₁ - z₂ = (z₁ - x₂) - (z₂ - x₂) := by abel
      rw [this]; linarith [norm_sub_le (z₁ - x₂) (z₂ - x₂)]
    have hle1 : 2 * r₁ ≤ r' * (2 * r₂) := hnorm ▸ mul_le_mul_of_nonneg_left hz_dist hr'_pos.le
    let w₀ : E := (r₂ / ‖v₀‖) • v₀
    have hw₀ : ‖w₀‖ = r₂ := norm_unit_smul hv₀ hr₂.le
    have hw1 := Metric.mem_closedBall.mp (h_opp_mem w₀ hw₀)
    have hw2 := Metric.mem_closedBall.mp (h_opp_mem (-w₀) (by rwa [norm_neg]))
    have h2w : ‖(AffineMap.homothety c' r' (x₂ + w₀) - x₁) -
        (AffineMap.homothety c' r' (x₂ + -w₀) - x₁)‖ = r' * (2 * r₂) := by
      have hv : (AffineMap.homothety c' r' (x₂ + w₀) - x₁) -
          (AffineMap.homothety c' r' (x₂ + -w₀) - x₁) = r' • ((2 : ℝ) • w₀) := by
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
      rw [hv, norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_smul,
        Real.norm_of_nonneg zero_le_two, hw₀]
    have htri := norm_sub_le (AffineMap.homothety c' r' (x₂ + w₀) - x₁)
      (AffineMap.homothety c' r' (x₂ + -w₀) - x₁)
    rw [h2w] at htri; rw [dist_eq_norm] at hw1 hw2
    have hle2 : r' * (2 * r₂) ≤ 2 * r₁ := by linarith
    dsimp only [lam]; rw [eq_div_iff hr₂.ne']; linarith
  subst hr_eq
  have hcx_eq : AffineMap.homothety c' lam x₂ = x₁ := by
    by_contra hne
    let d : E := AffineMap.homothety c' lam x₂ - x₁
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    let w : E := (r₂ / ‖d‖) • d
    have hmemw := Metric.mem_closedBall.mp (h_opp_mem w (norm_unit_smul hd0 hr₂.le))
    have hvec : AffineMap.homothety c' lam (x₂ + w) - x₁ = (1 + r₁ / ‖d‖) • d := by
      have h1 : AffineMap.homothety c' lam (x₂ + w) - x₁ = d + lam • w := by
        dsimp only [d]; simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
      have hsc : lam * (r₂ / ‖d‖) = r₁ / ‖d‖ := by dsimp only [lam]; field_simp [hr₂.ne']
      rw [h1]; dsimp only [w]; rw [smul_smul, hsc, add_smul, one_smul]
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg (by positivity [hr₁]), add_mul, one_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd0)] at hmemw
    linarith [norm_pos_iff.mpr hd0]
  ext p; simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at hcx_eq hcenter ⊢
  calc lam • (p - c') + c' = lam • (p - x₂) + (lam • (x₂ - c') + c') := by module
    _ = lam • (p - x₂) + x₁ := by rw [hcx_eq]
    _ = lam • (p - b) + b := by rw [← hcenter]; module

/-- **Normed-space balls corollary (ordered radii)** (Lassak, `arXiv:2104.06343`, Section 2):
For $n + 1$ closed balls $\overline{B}(x_i, r_i)$ in an $n$-dimensional real normed space
(`1 ≤ n`) with strictly decreasing positive radii $r_1 > r_2 > \dots > r_{n+1} > 0$, the
$n(n+1)/2$ external homothety centers
$b_{ij} = (1 - \lambda_{ij})^{-1}(x_i - \lambda_{ij} x_j)$ ($\lambda_{ij} = r_i / r_j$)
lie in a single hyperplane of $E$. -/
theorem monge_normed_balls_of_strictAnti {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (x : Fin (n + 1) → E) (r : Fin (n + 1) → ℝ)
    (hr_pos : ∀ i, 0 < r i)
    (hr_anti : ∀ (i j : Fin (n + 1)), i < j → r j < r i) :
    let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j _ ↦ r i / r j
    let b : ∀ (i j : Fin (n + 1)), i < j → E := fun i j hij ↦
      (1 - lam i j hij)⁻¹ • (x i - lam i j hij • x j)
    ∃ H : AffineSubspace ℝ E, H.IsHyperplane ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  intro lam b
  have hntriv : Nontrivial E := (Module.finrank_pos_iff (R := ℝ) (M := E)).mp (by omega)
  have hlam_gt : ∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij := fun i j hij ↦
    (one_lt_div (hr_pos j)).mpr (hr_anti i j hij)
  have hmap : ∀ (i j : Fin (n + 1)) (hij : i < j),
      (AffineMap.homothety (b i j hij) (lam i j hij)) '' Metric.closedBall (x j) (r j) =
        Metric.closedBall (x i) (r i) := fun i j hij ↦
    closedBall_homothety_image (hr_pos j) (hr_anti i j hij)
  refine monge_homothetic_sets hn hdim (fun i ↦ Metric.closedBall (x i) (r i))
    hlam_gt hmap ?_
  intro i j hij c' r' hr' himg
  exact closedBall_homothety_unique (hr_pos j) (hr_anti i j hij) hr' himg

omit [FiniteDimensional ℝ E] in
private lemma externalCenter_symm {u v : E} {ru rv : ℝ}
    (hru : ru ≠ 0) (hrv : rv ≠ 0) (hne : ru ≠ rv) :
    (1 - ru / rv)⁻¹ • (u - (ru / rv) • v) = (1 - rv / ru)⁻¹ • (v - (rv / ru) • u) := by
  have h1 : 1 - ru / rv ≠ 0 := by
    intro h; have : ru / rv = 1 := by linarith
    exact hne ((div_eq_one_iff_eq hrv).mp this)
  have h2 : 1 - rv / ru ≠ 0 := by
    intro h; have : rv / ru = 1 := by linarith
    exact hne.symm ((div_eq_one_iff_eq hru).mp this)
  refine smul_right_injective E h1 ?_
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ h1, one_smul, smul_smul]
  have hsc : (1 - ru / rv) * (1 - rv / ru)⁻¹ = -(ru / rv) := by
    rw [mul_inv_eq_iff_eq_mul₀ h2]; field_simp; ring
  have hsc2 : -(ru / rv) * (-(rv / ru)) = 1 := by field_simp
  calc u - (ru / rv) • v
      = (-(ru / rv) * (-(rv / ru))) • u - (ru / rv) • v := by rw [hsc2, one_smul]
    _ = -(ru / rv) • (v - (rv / ru) • u) := by module
    _ = ((1 - ru / rv) * (1 - rv / ru)⁻¹) • (v - (rv / ru) • u) := by rw [hsc]

/-- **Normed-space balls corollary** (Lassak, `arXiv:2104.06343`, Section 2):
For $n + 1$ closed balls $\overline{B}(x_i, r_i)$ in an $n$-dimensional real normed space
(`1 ≤ n`) with pairwise distinct positive radii $r_1, \dots, r_{n+1} > 0$, the $n(n+1)/2$
external homothety centers $b_{ij} = (1 - \lambda_{ij})^{-1}(x_i - \lambda_{ij} x_j)$
($\lambda_{ij} = r_i / r_j$) lie in a single hyperplane of $E$. -/
theorem monge_normed_balls {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (x : Fin (n + 1) → E) (r : Fin (n + 1) → ℝ)
    (hr_pos : ∀ i, 0 < r i) (hr_inj : Function.Injective r) :
    let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j _ ↦ r i / r j
    let b : ∀ (i j : Fin (n + 1)), i < j → E := fun i j hij ↦
      (1 - lam i j hij)⁻¹ • (x i - lam i j hij • x j)
    ∃ H : AffineSubspace ℝ E, H.IsHyperplane ∧
      ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  intro lam b
  let S : Finset ℝ := Finset.univ.image r
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  let e : Fin (n + 1) ≃o S := S.orderIsoOfFin hcard
  let f : Fin (n + 1) → S := fun i ↦ ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  have hf_inj : Function.Injective f := fun i j h ↦ hr_inj (congrArg Subtype.val h)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
  let σ : Fin (n + 1) ≃ Fin (n + 1) :=
    Fin.revPerm.trans (e.toEquiv.trans (Equiv.ofBijective f hf_bij).symm)
  have hrσ : ∀ k : Fin (n + 1), r (σ k) = (e k.rev : ℝ) := by
    intro k
    have hfk : f (σ k) = e k.rev :=
      (Equiv.ofBijective f hf_bij).apply_symm_apply (e (Fin.revPerm k))
    exact congrArg Subtype.val hfk
  have hr'_anti : ∀ (k₁ k₂ : Fin (n + 1)), k₁ < k₂ → (r ∘ σ) k₂ < (r ∘ σ) k₁ := by
    intro k₁ k₂ hk
    dsimp only [Function.comp_apply]
    rw [hrσ k₁, hrσ k₂]
    exact e.strictMono (Fin.rev_lt_rev.mpr hk)
  obtain ⟨H, hH, hbH⟩ :=
    monge_normed_balls_of_strictAnti hn hdim (x ∘ σ) (r ∘ σ) (fun k ↦ hr_pos (σ k)) hr'_anti
  refine ⟨H, hH, fun i j hij ↦ ?_⟩
  let k₁ : Fin (n + 1) := σ.symm i
  let k₂ : Fin (n + 1) := σ.symm j
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hij.ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hk_ne with hk | hk
  · simpa only [k₁, k₂, Function.comp_apply, σ.apply_symm_apply] using hbH k₁ k₂ hk
  · have hmem := hbH k₂ k₁ hk
    simp only [k₁, k₂, Function.comp_apply, σ.apply_symm_apply] at hmem
    dsimp only [b, lam]
    rw [externalCenter_symm (hr_pos i).ne' (hr_pos j).ne' (hr_inj.ne hij.ne)]
    exact hmem

end NormedBalls

/-- Unconditional non-degenerate joint-hypothesis witness for `monge_normed_balls_of_strictAnti`,
`monge_normed_balls`, `monge_homothetic_sets`, and `monge_homothetic_sets_existsUnique` in `ℝ²`:
three pairwise disjoint closed balls of radii `3, 2, 1` centered at `!₂[0, 0]`, `!₂[10, 0]`,
`!₂[0, 10]` admit unique homotheties of ratios `> 1` whose external centers `!₂[30, 0]`,
`!₂[-10, 20]`, `!₂[0, 15]` are pairwise distinct and lie on the line `x + 2 y = 30`. -/
theorem monge_normed_balls_witness :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧
      (∀ (i j : Fin 3), i < j → r j < r i) ∧
      Function.Injective r ∧
      Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j))) ∧
      (let lam : ∀ (i j : Fin 3), i < j → ℝ := fun i j _ ↦ r i / r j
       let b : ∀ (i j : Fin 3), i < j → EuclideanSpace ℝ (Fin 2) := fun i j hij ↦
         (1 - lam i j hij)⁻¹ • (x i - lam i j hij • x j)
       (b 0 1 (by decide) ≠ b 1 2 (by decide) ∧
        b 0 1 (by decide) ≠ b 0 2 (by decide) ∧
        b 1 2 (by decide) ≠ b 0 2 (by decide)) ∧
       (∀ (i j : Fin 3), i < j →
         ∃! h : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
           IsGtOneHomothety h ∧
             h '' Metric.closedBall (x j) (r j) = Metric.closedBall (x i) (r i)) ∧
       (∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), H.IsHyperplane ∧
         ∀ (i j : Fin 3) (hij : i < j), b i j hij ∈ H)) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[10, 0], !₂[0, 10]]
  let r : Fin 3 → ℝ := ![3, 2, 1]
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> dsimp [r] <;> norm_num
  have hr_anti : ∀ (i j : Fin 3), i < j → r j < r i := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp [r]; norm_num)
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [r] at hij; norm_num at hij)
  have hdisj : Pairwise (fun i j ↦
      Disjoint (Metric.closedBall (x i) (r i)) (Metric.closedBall (x j) (r j))) := by
    intro i j hij
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_eq_norm]
    have h0 := PiLp.norm_apply_le (x i - x j) 0
    have h1 := PiLp.norm_apply_le (x i - x j) 1
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (dsimp [x, r] at h0 h1 ⊢; norm_num at h0 h1; linarith)
  refine ⟨x, r, hr_pos, hr_anti, hr_inj, hdisj, ?_⟩
  intro lam b
  have hb_dist : b 0 1 (by decide) ≠ b 1 2 (by decide) ∧
      b 0 1 (by decide) ≠ b 0 2 (by decide) ∧
      b 1 2 (by decide) ≠ b 0 2 (by decide) := by
    have hx0 : x 0 = !₂[0, 0] := rfl
    have hx1 : x 1 = !₂[10, 0] := rfl
    have hx2 : x 2 = !₂[0, 10] := rfl
    have hr0 : r 0 = 3 := rfl
    have hr1 : r 1 = 2 := rfl
    have hr2 : r 2 = 1 := rfl
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
       dsimp only [b, lam] at h0
       simp only [hx0, hx1, hx2, hr0, hr1, hr2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
         Matrix.cons_val_zero] at h0
       norm_num at h0)
  have hexu : ∀ (i j : Fin 3), i < j →
      ∃! h : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        IsGtOneHomothety h ∧
          h '' Metric.closedBall (x j) (r j) = Metric.closedBall (x i) (r i) := by
    intro i j hij
    refine ⟨AffineMap.homothety (b i j hij) (lam i j hij),
      ⟨⟨b i j hij, lam i j hij, (one_lt_div (hr_pos j)).mpr (hr_anti i j hij), rfl⟩,
        closedBall_homothety_image (hr_pos j) (hr_anti i j hij)⟩, ?_⟩
    rintro h ⟨⟨c', r', hr', rfl⟩, himg⟩
    exact closedBall_homothety_unique (hr_pos j) (hr_anti i j hij) hr' himg
  exact ⟨hb_dist, hexu,
    monge_normed_balls_of_strictAnti (n := 2) (by decide) (by simp) x r hr_pos hr_anti⟩

end Papers.arxiv_2104_06343
