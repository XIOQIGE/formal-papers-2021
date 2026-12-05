module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.LowerBoundRank

import Papers.arxiv_2109_03703.UpperBound
import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.Tactic.FinCases

/-!
# Algebraic Lower Bound, Theorem `t:mwsat`, and Corollary `c:unordered`

This module completes Section 4 (`sec:lower`, lines 860–1016) and proves the main theorems of
`arXiv:2109.03703` (Theorem `t:mwsat`, lines 287–296, and Corollary `c:unordered`, lines 298–305)
under standard Lean axioms:

1. **Graded commutativity and block-contraction helpers**: `mul_comm_of_mem_exteriorPower`,
   `leftInteriorProduct_block_singleton_sum` (`e:lambdas`), strictly-ordered multilinear wedge
   expansion `prod_ofFn_sum_singleton_of_subset_blockSet` (`e:wedge_multilinearity_new` / `e:fJeR` /
   `e:fJieRi`), and scalar-unit factor extraction `prod_ofFn_filter_smul_one` (`e:gdfJeT`).
2. **Main technical lemma (Lemma `l:mpartite_coeff`)**: `exists_ker_orthoProjGamma_extSupp_eq`,
   verifying that `m = (g ∧ f_J) ⨼ e_R` lies in `ker Γ = U` and satisfies
   `extSupp n q m = ((partiteComplete q n).induce R).edges`.
3. **Theorem `t:mwsat`**: `wsatDirected_eq`, establishing
   `wsatDirected q n r = elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i` for all `q ≤ d`
   and `1 ≤ r i ≤ n i`.
4. **Corollary `c:unordered`**: `hasFiberSizes_of_isEmbed_partiteComplete_const` and
   `wsatNumber_partiteComplete_const_eq`, showing that for balanced patterns `K^q(r; d)` with
   `2 ≤ q ≤ d` and `1 ≤ r ≤ n i`, every embedding preserves part cardinalities and undirected weak
   saturation equals the directed formula.
5. **Concrete non-vacuity witnesses**: exact evaluations `wsatDirected 2 ![2, 2, 2] ![1, 2, 2] = 10`
   and `(partiteComplete 2 ![3, 3, 3]).wsatNumber (partiteComplete 2 (fun _ : Fin 3 ↦ 2)) = 20`.

## Main declarations

- `Papers.arxiv_2109_03703.mul_comm_of_mem_exteriorPower`
- `Papers.arxiv_2109_03703.leftInteriorProduct_block_singleton_sum`
- `Papers.arxiv_2109_03703.prod_ofFn_sum_singleton_of_subset_blockSet`,
  `Papers.arxiv_2109_03703.prod_ofFn_filter_smul_one`
- `Papers.arxiv_2109_03703.exists_ker_orthoProjGamma_extSupp_eq`
- `Papers.arxiv_2109_03703.wsatDirected_eq`
- `Papers.arxiv_2109_03703.hasFiberSizes_of_isEmbed_partiteComplete_const`,
  `Papers.arxiv_2109_03703.wsatNumber_partiteComplete_const_eq`
- `Papers.arxiv_2109_03703.wsatDirected_witness`,
  `Papers.arxiv_2109_03703.wsatNumber_partiteComplete_const_witness`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Sections 1 and 4):
  - Equations `e:lambdas`, `e:fJeR`, `e:gdfJeT`, `e:fJieRi` (lines 909–1000):
    `leftInteriorProduct_block_singleton_sum`, `prod_ofFn_sum_singleton_of_subset_blockSet`,
    `prod_ofFn_filter_smul_one`.
  - Lemma `l:mpartite_coeff` (lines 860–864, 887–1016): `exists_ker_orthoProjGamma_extSupp_eq`.
  - Theorem `t:mwsat` (lines 287–296, 878–885): `wsatDirected_eq`.
  - Corollary `c:unordered` (lines 298–305): `hasFiberSizes_of_isEmbed_partiteComplete_const`,
    `wsatNumber_partiteComplete_const_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Graded Commutativity, Block Contraction, and Multilinear Expansion Helpers -/

section ExteriorHelpers

/-- **Graded commutativity** of homogeneous elements in `ExteriorAlgebra ℝ M`: if `x ∈ ⋀[ℝ]^a M`
and `y ∈ ⋀[ℝ]^b M`, then `x * y = ((-1 : ℤˣ) ^ (a * b) : ℤ) • (y * x)`. -/
theorem mul_comm_of_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module ℝ M] {a b : ℕ}
    {x y : _root_.ExteriorAlgebra ℝ M} (hx : x ∈ ⋀[ℝ]^a M) (hy : y ∈ ⋀[ℝ]^b M) :
    x * y = ((-1 : ℤˣ) ^ (a * b) : ℤ) • (y * x) := by
  rw [_root_.ExteriorAlgebra.mul_comm_of_mem_exteriorPower hx hy, ← Int.cast_smul_eq_zsmul ℝ]
  congr 1
  simp

/-- **Block `r_i - 1` into `r_i` expansion** (`arXiv:2109.03703`, Equation `e:lambdas`, lines
909–912): for a colorful orthonormal generic basis `f`, subsets `Ji, Ri ⊆ blockSet n i` with
`#Ji + 1 = #Ri`, `f_{Ji} ⨼ e_{Ri}` expands over `v ∈ blockSet n i \ Ji` as a linear combination of
`f_{ {v} }` with strictly nonzero coefficients. -/
theorem leftInteriorProduct_block_singleton_sum {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    (hf_col : IsColorfulBasis n f) (hf_gen : IsColorfulGeneric n f)
    {i : Fin d} {Ji Ri : Finset (LexPartiteVertex n)}
    (hJi : Ji ⊆ blockSet n i) (hRi : Ri ⊆ blockSet n i) (hcard : #Ji + 1 = #Ri) :
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
        (f.ExteriorAlgebra Ji) ((stdBasis n).ExteriorAlgebra Ri) =
      ∑ v ∈ blockSet n i \ Ji,
        ((Finset.crossSign {v} Ji : ℤ) •
          (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra ({v} ∪ Ji))
            ((stdBasis n).ExteriorAlgebra Ri)) • f.ExteriorAlgebra {v} ∧
      ∀ v ∈ blockSet n i \ Ji,
        (Finset.crossSign {v} Ji : ℤ) •
          (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra ({v} ∪ Ji))
            ((stdBasis n).ExteriorAlgebra Ri) ≠ 0 := by
  constructor
  · rw [(euclidBilin n).leftInteriorProduct_basis_basis_other (bijective_euclidBilin n)
      (isSymm_euclidBilin n) (stdBasis n) f hf_orth (by omega : #Ji ≤ #Ri)]
    have hdiff : #Ri - #Ji = 1 := by omega
    rw [hdiff]
    trans ∑ v ∈ univ \ Ji,
        ((Finset.crossSign {v} Ji : ℤ) •
          (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra ({v} ∪ Ji))
            ((stdBasis n).ExteriorAlgebra Ri)) • f.ExteriorAlgebra {v}
    · symm
      refine Finset.sum_bij (fun v _ ↦ ({v} : Finset (LexPartiteVertex n)))
        (fun v hv ↦ mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (by simpa using hv),
          card_singleton v⟩)
        (fun _ _ _ _ h ↦ singleton_injective h)
        (fun S hS ↦ by
          rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
          rcases card_eq_one.mp hScard with ⟨v, rfl⟩
          exact ⟨v, by simpa using hSsub (mem_singleton_self v), rfl⟩)
        (fun _ _ ↦ by convert rfl)
    · symm
      refine Finset.sum_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl) fun v hv hvnot ↦ ?_
      have hvnotblk : v ∉ blockSet n i := fun hblk ↦
        hvnot (mem_sdiff.mpr ⟨hblk, (mem_sdiff.mp hv).2⟩)
      have hnotsub : ¬ ({v} ∪ Ji ⊆ blockSet n i) := fun hsub ↦
        hvnotblk (hsub (mem_union_left Ji (mem_singleton_self v)))
      rw [euclidBilin_exteriorAlgebra_eq_zero_of_not_subset_blockSet hf_col hRi hnotsub,
        smul_zero, zero_smul]
  · intro v hv
    rcases mem_sdiff.mp hv with ⟨hvblk, hvJi⟩
    have hsub : {v} ∪ Ji ⊆ blockSet n i := union_subset (singleton_subset_iff.mpr hvblk) hJi
    have hcard' : #({v} ∪ Ji) = #Ri := by
      rw [singleton_union, card_insert_of_notMem hvJi]; omega
    have hne := euclidBilin_exteriorAlgebra_ne_zero_of_isColorfulGeneric hf_gen hsub hRi hcard'
    rcases Int.units_eq_one_or (Finset.crossSign {v} Ji) with h1 | h1
    · simpa [h1] using hne
    · simpa [h1] using neg_ne_zero.mpr hne

private lemma prod_ofFn_sum {A α : Type*} [Semiring A] :
    ∀ {k : ℕ} (F : Fin k → Finset α) (g : Fin k → α → A),
      (List.ofFn fun j ↦ ∑ x ∈ F j, g j x).prod =
        ∑ v ∈ Fintype.piFinset F, (List.ofFn fun j ↦ g j (v j)).prod
  | 0, F, _ => by
    have huniv : Fintype.piFinset F = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
    rw [huniv]; simp
  | k + 1, F, g => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun j ↦ F j.succ) (fun j ↦ g j.succ),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (by simpa using congrFun h 0)
        (funext fun j ↦ by simpa using congrFun h j.succ))
      (fun f hf ↦ ⟨(f 0, fun j ↦ f j.succ),
        mem_product.mpr ⟨Fintype.mem_piFinset.mp hf 0,
          Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hf j.succ⟩,
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩)
      (fun p _ ↦ by rw [List.ofFn_succ, List.prod_cons]; simp)
    rcases mem_product.mp hp with ⟨h0, htail⟩
    exact Fintype.mem_piFinset.mpr fun i ↦ Fin.cases h0 (fun j ↦ Fintype.mem_piFinset.mp htail j) i

private lemma prod_ofFn_smul {A : Type*} [Semiring A] [Algebra ℝ A] :
    ∀ {k : ℕ} (c : Fin k → ℝ) (x : Fin k → A),
      (List.ofFn fun j ↦ c j • x j).prod = (∏ j : Fin k, c j) • (List.ofFn x).prod
  | 0, _, _ => by simp
  | k + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul, Fin.prod_univ_succ, List.ofFn_succ,
      List.prod_cons, smul_mul_smul_comm]

private lemma prod_ofFn_exteriorAlgebra_singleton_of_strictMono {d : ℕ} {n : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)) :
    ∀ {k : ℕ} {v : Fin k → LexPartiteVertex n}, StrictMono v →
      (List.ofFn fun j ↦ f.ExteriorAlgebra {v j}).prod = f.ExteriorAlgebra (univ.image v)
  | 0, _, _ => by simp [f.exteriorAlgebra_empty]
  | k + 1, v, hv => by
    have hsucc : StrictMono (fun j : Fin k ↦ v j.succ) := fun _ _ h ↦
      hv (Fin.succ_lt_succ_iff.mpr h)
    rw [List.ofFn_succ, List.prod_cons,
      prod_ofFn_exteriorAlgebra_singleton_of_strictMono f hsucc]
    have hlt : ∀ u ∈ univ.image (fun j : Fin k ↦ v j.succ), v 0 < u := fun u hu ↦ by
      rcases mem_image.mp hu with ⟨j, _, rfl⟩
      exact hv (Fin.succ_pos j)
    have hdisj : Disjoint ({v 0} : Finset (LexPartiteVertex n))
        (univ.image (fun j : Fin k ↦ v j.succ)) :=
      Finset.disjoint_singleton_left.mpr fun hmem ↦ lt_irrefl _ (hlt _ hmem)
    have hfilt : (univ.image (fun j : Fin k ↦ v j.succ)).filter (· < v 0) = ∅ :=
      filter_eq_empty_iff.mpr fun u hu ↦ not_lt.mpr (hlt u hu).le
    rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint hdisj, Finset.crossSign_singleton_left,
      hfilt, card_empty, pow_zero, Units.val_one, one_smul]
    congr 1
    ext x; simp [Fin.exists_fin_succ, eq_comm]

/-- **Multilinear wedge expansion over strictly ordered block subsets** (`arXiv:2109.03703`,
Equations `e:wedge_multilinearity_new`, `e:fJeR`, `e:fJieRi`): for any strictly monotone block
selection `p : Fin k ↪o Fin d`, subsets `M j ⊆ blockSet n (p j)`, and scalars `lam j x`, the
ordered product of `∑ x ∈ M j, lam j x • f_{ {x} }` expands over `v ∈ Fintype.piFinset M` with
strictly positive crossing signs `+1`. -/
theorem prod_ofFn_sum_singleton_of_subset_blockSet {d k : ℕ} {n : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (p : Fin k ↪o Fin d) (M : Fin k → Finset (LexPartiteVertex n))
    (hM : ∀ j, M j ⊆ blockSet n (p j)) (lam : Fin k → LexPartiteVertex n → ℝ) :
    (List.ofFn fun j : Fin k ↦ ∑ x ∈ M j, lam j x • f.ExteriorAlgebra {x}).prod =
      ∑ v ∈ Fintype.piFinset M,
        (∏ j : Fin k, lam j (v j)) • f.ExteriorAlgebra (univ.image v) := by
  rw [prod_ofFn_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [prod_ofFn_smul]
  have hv_mono : StrictMono v := fun j₁ j₂ hj ↦
    blockSet_lt (p.strictMono hj) (hM j₁ (Fintype.mem_piFinset.mp hv j₁))
      (hM j₂ (Fintype.mem_piFinset.mp hv j₂))
  rw [prod_ofFn_exteriorAlgebra_singleton_of_strictMono f hv_mono]

private lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: L₁, y :: L₂, h₁, h₂, h => by
    rcases List.pairwise_cons.mp h₁ with ⟨hx, h₁'⟩
    rcases List.pairwise_cons.mp h₂ with ⟨hy, h₂'⟩
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with rfl | hx₂
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with rfl | hy₁
        · rfl
        · exact (lt_asymm (hx y hy₁) (hy x hx₂)).elim
    subst hxy
    congr 1
    refine list_eq_of_pairwise_lt_of_mem_iff h₁' h₂' fun z ↦ ?_
    have hz := h z
    simp only [List.mem_cons] at hz
    exact ⟨fun hz₁ ↦ (hz.mp (Or.inr hz₁)).resolve_left fun hEq ↦ lt_irrefl _ (hEq ▸ hx z hz₁),
      fun hz₂ ↦ (hz.mpr (Or.inr hz₂)).resolve_left fun hEq ↦ lt_irrefl _ (hEq ▸ hy z hz₂)⟩

private lemma prod_map_smul_one_filter {α A : Type*} [DecidableEq α] [Ring A] [Algebra ℝ A]
    (P : Finset α) (c : α → ℝ) (a : α → A) (ha : ∀ i ∈ P, a i = c i • 1) :
    ∀ L : List α, L.Nodup →
      (L.map a).prod =
        (∏ i ∈ L.toFinset ∩ P, c i) • ((L.filter fun i ↦ decide (i ∉ P)).map a).prod
  | [], _ => by simp
  | i :: L, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hiL, hL⟩
    rw [List.map_cons, List.prod_cons, prod_map_smul_one_filter P c a ha L hL, List.filter_cons]
    by_cases hiP : i ∈ P
    · have hnot : i ∉ L.toFinset ∩ P := fun h ↦ hiL (List.mem_toFinset.mp (mem_inter.mp h).1)
      have hinter : (i :: L).toFinset ∩ P = insert i (L.toFinset ∩ P) := by
        ext x; simp [hiP]
      simp only [hiP, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ha i hiP,
        smul_mul_assoc, one_mul, smul_smul, hinter, prod_insert hnot]
    · have hinter : (i :: L).toFinset ∩ P = L.toFinset ∩ P := by
        ext x; simp only [List.toFinset_cons, mem_inter, mem_insert]
        exact ⟨fun ⟨hx, hxP⟩ ↦ ⟨hx.resolve_left fun h ↦ hiP (h ▸ hxP), hxP⟩,
          fun ⟨hx, hxP⟩ ↦ ⟨Or.inr hx, hxP⟩⟩
      simp only [hiP, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.prod_cons,
        mul_smul_comm, hinter]

/-- **Scalar-unit factor extraction from an ordered product** (`arXiv:2109.03703`, Equation
`e:gdfJeT`, lines 977–985): if `a i = c i • 1` for every `i ∈ P`, then `(List.ofFn a).prod`
factors as `(∏ i ∈ P, c i) • (List.ofFn fun j ↦ a ((univ \ P).orderEmbOfFin hP' j)).prod`. -/
theorem prod_ofFn_filter_smul_one {d s : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (P : Finset (Fin d)) (hP' : #(univ \ P) = s) (c : Fin d → ℝ) (a : Fin d → A)
    (ha : ∀ i ∈ P, a i = c i • 1) :
    (List.ofFn a).prod =
      (∏ i ∈ P, c i) •
        (List.ofFn fun j : Fin s ↦ a ((univ \ P).orderEmbOfFin hP' j)).prod := by
  have h1 := prod_map_smul_one_filter P c a ha (List.finRange d) (List.nodup_finRange d)
  have htoFin : (List.finRange d).toFinset ∩ P = P := by
    ext i; simp
  have hfilt_eq : (List.finRange d).filter (fun i ↦ decide (i ∉ P)) =
      List.ofFn ((univ \ P).orderEmbOfFin hP') := by
    refine list_eq_of_pairwise_lt_of_mem_iff
      ((List.pairwise_lt_finRange d).filter _)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ ((univ \ P).orderEmbOfFin hP').strictMono hij)
      fun i ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
    refine ⟨fun hi ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ (mem_sdiff.mp (orderEmbOfFin_mem _ hP' j)).2⟩
    let j := ((univ \ P).orderIsoOfFin hP').symm ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩
    exact ⟨j, congrArg Subtype.val (((univ \ P).orderIsoOfFin hP').apply_symm_apply _)⟩
  rw [List.ofFn_eq_map, h1, htoFin, hfilt_eq, List.map_ofFn]
  rfl

end ExteriorHelpers

/-! ### 2. Lemma `l:mpartite_coeff` -/

section MPartiteCoeff

private lemma card_toLexFinset_inter_blockSet {d : ℕ} {n : Fin d → ℕ}
    (S : Finset (PartiteVertex n)) (i : Fin d) :
    #(toLexFinset S ∩ blockSet n i) = #(S.filter fun v ↦ v.1 = i) := by
  rw [show toLexFinset S ∩ blockSet n i = toLexFinset (S.filter fun v ↦ v.1 = i) by
    ext v; simp [mem_blockSet_iff], card_toLexFinset]

private lemma zsmul_unit_ne_zero {ε : ℤˣ} {x : ℝ} (hx : x ≠ 0) : (ε : ℤ) • x ≠ 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hx
  · simpa using neg_ne_zero.mpr hx

/-- **Lemma `l:mpartite_coeff`** (`arXiv:2109.03703`, Section 4, lines 860–864, 887–1016):
for a colorful orthonormal generic basis `f`, block subsets `J, W` with `|J ∩ N_i| = r_i - 1`,
`|W ∩ N_i| = 1`, `Disjoint J W`, and any vertex subset `R` with fiber sizes `r`, the multivector
`m = (g ∧ f_J) ⨼ e_R` belongs to `ker (orthoProjGamma q n f J W)` and has exact degree-`q` support
`((partiteComplete q n).induce R).edges`. -/
theorem exists_ker_orthoProjGamma_extSupp_eq {q d : ℕ} {n r : Fin d → ℕ}
    (hq : q ≤ d) (hr : ∀ i, 1 ≤ r i)
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    (hf_col : IsColorfulBasis n f) (hf_gen : IsColorfulGeneric n f)
    {J W : Finset (LexPartiteVertex n)}
    (hJ : ∀ i, #(J ∩ blockSet n i) = r i - 1) (hW : ∀ i, #(W ∩ blockSet n i) = 1)
    (hJW : Disjoint J W) {R : Finset (PartiteVertex n)} (hR : HasFiberSizes n R r) :
    ∃ m : spanKqn q n,
      orthoProjGamma q n f J W m = 0 ∧
      extSupp n q m.1 = ((partiteComplete q n).induce R).edges := by
  let lip := (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
  let s : ℕ := d - q
  let g := gElem f W s
  let m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ) :=
    lip (g * f.ExteriorAlgebra J) ((stdBasis n).ExteriorAlgebra (toLexFinset R))
  let Ji : Fin d → Finset (LexPartiteVertex n) := fun i ↦ J ∩ blockSet n i
  let Ri : Fin d → Finset (LexPartiteVertex n) := fun i ↦ toLexFinset R ∩ blockSet n i
  have hRi_card : ∀ i, #(Ri i) = r i := fun i ↦ by
    rw [card_toLexFinset_inter_blockSet, hR i]
  have hJi_succ : ∀ i, #(Ji i) + 1 = #(Ri i) := fun i ↦ by
    rw [hJ i, hRi_card i]; have := hr i; omega
  let lam : Fin d → LexPartiteVertex n → ℝ := fun i v ↦
    (Finset.crossSign {v} (Ji i) : ℤ) •
      (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra ({v} ∪ Ji i))
        ((stdBasis n).ExteriorAlgebra (Ri i))
  have hblock : ∀ i : Fin d,
      lip (f.ExteriorAlgebra (Ji i)) ((stdBasis n).ExteriorAlgebra (Ri i)) =
        ∑ v ∈ blockSet n i \ Ji i, lam i v • f.ExteriorAlgebra {v} := fun i ↦
    (leftInteriorProduct_block_singleton_sum hf_orth hf_col hf_gen
      inter_subset_right inter_subset_right (hJi_succ i)).1
  have hlam_ne : ∀ i : Fin d, ∀ v ∈ blockSet n i \ Ji i, lam i v ≠ 0 := fun i ↦
    (leftInteriorProduct_block_singleton_sum hf_orth hf_col hf_gen
      inter_subset_right inter_subset_right (hJi_succ i)).2
  have hfJ_prod : f.ExteriorAlgebra J = (List.ofFn fun i ↦ f.ExteriorAlgebra (Ji i)).prod := by
    rw [prod_ofFn_exteriorAlgebra_of_subset_blockSet f fun _ ↦ inter_subset_right,
      biUnion_inter_blockSet]
  have heR_prod : (stdBasis n).ExteriorAlgebra (toLexFinset R) =
      (List.ofFn fun i ↦ (stdBasis n).ExteriorAlgebra (Ri i)).prod := by
    rw [prod_ofFn_exteriorAlgebra_of_subset_blockSet (stdBasis n) fun _ ↦ inter_subset_right,
      biUnion_inter_blockSet]
  have hfJi_col : ∀ i, f.ExteriorAlgebra (Ji i) ∈ colorfulPower n i (r i - 1) := fun i ↦
    hJ i ▸ exteriorAlgebra_mem_colorfulPower_of_isColorfulBasis hf_col inter_subset_right
  have heRi_col : ∀ i, (stdBasis n).ExteriorAlgebra (Ri i) ∈ colorfulPower n i (r i) := fun i ↦
    hRi_card i ▸ stdBasis_exteriorAlgebra_mem_colorfulPower inter_subset_right
  -- Part 1: `m ∈ subspaceUAmbient q n f J W` (hence `m ∈ spanKqn q n` and `Γ m = 0`).
  have hmU : m ∈ subspaceUAmbient q n f J W := by
    obtain ⟨ε, hε⟩ := leftInteriorProduct_colorful_prod (fun i ↦ r i - 1) r
      (fun i ↦ f.ExteriorAlgebra (Ji i)) (fun i ↦ (stdBasis n).ExteriorAlgebra (Ri i))
      hfJi_col heRi_col
    have hm_eq : m = (ε : ℤ) • ∑ v ∈ Fintype.piFinset (fun i ↦ blockSet n i \ Ji i),
        (∏ i : Fin d, lam i (v i)) • lip g (f.ExteriorAlgebra (univ.image v)) := by
      change (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
        (g * f.ExteriorAlgebra J) ((stdBasis n).ExteriorAlgebra (toLexFinset R)) = _
      rw [← (euclidBilin n).leftInteriorProduct_leftInteriorProduct, hfJ_prod, heR_prod, hε]
      change lip g ((ε : ℤ) • (List.ofFn fun i ↦
        lip (f.ExteriorAlgebra (Ji i)) ((stdBasis n).ExteriorAlgebra (Ri i))).prod) = _
      simp_rw [hblock]
      rw [prod_ofFn_sum_singleton_of_subset_blockSet f (OrderIso.refl (Fin d)).toOrderEmbedding
        (fun i ↦ blockSet n i \ Ji i) (fun _ ↦ sdiff_subset) lam, map_zsmul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul]
    rw [hm_eq]
    have hsum_mem : ∑ v ∈ Fintype.piFinset (fun i ↦ blockSet n i \ Ji i),
        (∏ i : Fin d, lam i (v i)) • lip g (f.ExteriorAlgebra (univ.image v)) ∈
          subspaceUAmbient q n f J W := by
      refine Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _ ?_
      have hv_mem : ∀ i, v i ∈ blockSet n i ∧ v i ∉ J := fun i ↦ by
        rcases mem_sdiff.mp (Fintype.mem_piFinset.mp hv i) with ⟨hb, hnot⟩
        exact ⟨hb, fun hJ' ↦ hnot (mem_inter.mpr ⟨hJ', hb⟩)⟩
      by_cases hs : s ≤ #(univ.image v ∩ W)
      · refine Submodule.subset_span ⟨univ.image v, mem_fullTransversals_iff.mpr ⟨?_, ?_, hs⟩, rfl⟩
        · intro i
          have hEq : univ.image v ∩ blockSet n i = {v i} := by
            ext x; simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
            refine ⟨fun ⟨⟨j, hj⟩, hx⟩ ↦ ?_, fun h ↦ ⟨⟨i, h.symm⟩, h ▸ (hv_mem i).1⟩⟩
            have hji : j = i := (mem_blockSet_iff.mp (hv_mem j).1).symm.trans
              (mem_blockSet_iff.mp (hj ▸ hx))
            exact (hji ▸ hj).symm
          rw [hEq, card_singleton]
        · rw [Finset.disjoint_left]
          intro x hx
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          exact (hv_mem i).2
      · rw [leftInteriorProduct_gElem_basis_eq_zero hf_orth (not_le.mp hs)]
        exact Submodule.zero_mem _
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using hsum_mem
    · simpa using (subspaceUAmbient q n f J W).neg_mem hsum_mem
  have hm_span : m ∈ spanKqn q n := subspaceUAmbient_le_spanKqn hf_orth hf_col hq J W hmU
  have hm_ker : orthoProjGamma q n f J W ⟨m, hm_span⟩ = 0 := by
    rw [← LinearMap.mem_ker, ker_orthoProjGamma]
    exact hmU
  -- Part 2: `extSupp n q m = ((partiteComplete q n).induce R).edges`.
  refine ⟨⟨m, hm_span⟩, hm_ker, ?_⟩
  have hpair_comm : ∀ T ∈ (partiteComplete q n).edges,
      (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset T)) m =
        ((-1 : ℤˣ) ^ (q * (s + #J)) : ℤ) •
          (euclidBilin n).exteriorAlgebra (g * f.ExteriorAlgebra J)
            (lip ((stdBasis n).ExteriorAlgebra (toLexFinset T))
              ((stdBasis n).ExteriorAlgebra (toLexFinset R))) := fun T hT ↦ by
    have hT_deg :
        (stdBasis n).ExteriorAlgebra (toLexFinset T) ∈ ⋀[ℝ]^q (LexPartiteVertex n → ℝ) := by
      have hc : #(toLexFinset T) = q := by
        rw [card_toLexFinset, (partiteComplete q n).edge_card T hT]
      exact hc ▸ (stdBasis n).exteriorAlgebra_mem_exteriorPower (toLexFinset T)
    have hgfJ_deg : g * f.ExteriorAlgebra J ∈ ⋀[ℝ]^(s + #J) (LexPartiteVertex n → ℝ) :=
      SetLike.mul_mem_graded (gElem_mem_exteriorPower f W s) (f.exteriorAlgebra_mem_exteriorPower J)
    change (euclidBilin n).exteriorAlgebra _
      ((euclidBilin n).leftInteriorProduct _ _ _ _) = _
    rw [(euclidBilin n).exteriorAlgebra_leftInteriorProduct,
      mul_comm_of_mem_exteriorPower hT_deg hgfJ_deg, map_zsmul, LinearMap.smul_apply,
      ← (euclidBilin n).exteriorAlgebra_leftInteriorProduct]
  ext T
  constructor
  · intro hT
    have hTK : T ∈ (partiteComplete q n).edges := extSupp_subset_of_mem_spanKqn hm_span hT
    have hne : (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset T)) m ≠
        0 := (mem_extSupp_iff.mp hT).2
    refine mem_induce_edges_iff.mpr ⟨hTK, by_contra fun hnot ↦ hne ?_⟩
    rw [hpair_comm T hTK]
    have hnotLex : ¬ toLexFinset T ⊆ toLexFinset R := fun h ↦
      hnot (toLexFinset_subset_toLexFinset.mp h)
    change ((-1 : ℤˣ) ^ (q * (s + #J)) : ℤ) • (euclidBilin n).exteriorAlgebra _
      ((euclidBilin n).leftInteriorProduct _ _ _ _) = 0
    rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
      (isSymm_euclidBilin n) (stdBasis n) (euclidBilin_stdBasis n), ite_eq_right hnotLex,
      map_zero, smul_zero]
  · intro hT
    rcases mem_induce_edges_iff.mp hT with ⟨hTK, hTR⟩
    refine mem_extSupp_iff.mpr ⟨(partiteComplete q n).edge_card T hTK, ?_⟩
    rw [hpair_comm T hTK]
    have hTLex : toLexFinset T ⊆ toLexFinset R := toLexFinset_subset_toLexFinset.mpr hTR
    have hstep1 :
        (euclidBilin n).exteriorAlgebra (g * f.ExteriorAlgebra J)
          (lip ((stdBasis n).ExteriorAlgebra (toLexFinset T))
            ((stdBasis n).ExteriorAlgebra (toLexFinset R))) =
        (Finset.crossSign (toLexFinset R \ toLexFinset T) (toLexFinset T) : ℤ) •
          (euclidBilin n).exteriorAlgebra g
            (lip (f.ExteriorAlgebra J)
              ((stdBasis n).ExteriorAlgebra (toLexFinset R \ toLexFinset T))) := by
      change (euclidBilin n).exteriorAlgebra _
        ((euclidBilin n).leftInteriorProduct _ _ _ _) = _
      rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
        (isSymm_euclidBilin n) (stdBasis n) (euclidBilin_stdBasis n), ite_eq_left hTLex,
        map_zsmul, ← (euclidBilin n).exteriorAlgebra_leftInteriorProduct
          (bijective_euclidBilin n) (isSymm_euclidBilin n)]
      rfl
    rw [hstep1, ← Units.val_pow_eq_pow_val]
    refine zsmul_unit_ne_zero (zsmul_unit_ne_zero ?_)
    -- Decompose `R \ T` across blocks `P = T.image Sigma.fst` and `P' = univ \ P`.
    let P : Finset (Fin d) := T.image Sigma.fst
    let P' : Finset (Fin d) := univ \ P
    have hP_card : #P = q := by
      rcases mem_edges_partiteComplete_iff_injOn.mp hTK with ⟨hTc, hTinj⟩
      rw [card_image_of_injOn hTinj, hTc]
    have hP'_card : #P' = s := by
      rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin, hP_card]
    let Si : Fin d → Finset (LexPartiteVertex n) := fun i ↦
      (toLexFinset R \ toLexFinset T) ∩ blockSet n i
    have hSi_eq : ∀ i, Si i = Ri i \ (toLexFinset T ∩ blockSet n i) := fun i ↦ by
      ext v; simp only [Si, Ri, mem_inter, mem_sdiff]; tauto
    have hSi_card : ∀ i, #(Si i) = if i ∈ P then r i - 1 else r i := fun i ↦ by
      rw [hSi_eq i]
      by_cases hi : i ∈ P
      · rcases mem_image.mp hi with ⟨u, huT, rfl⟩
        have hTi_eq : toLexFinset T ∩ blockSet n u.1 = {toLex u} := by
          ext v; simp only [mem_inter, mem_toLexFinset, mem_blockSet_iff, mem_singleton]
          exact ⟨fun ⟨hvT, hvu⟩ ↦ ofLex.injective
            ((mem_edges_partiteComplete_iff_injOn.mp hTK).2 hvT huT hvu),
            fun h ↦ h ▸ ⟨huT, rfl⟩⟩
        have huRi : {toLex u} ⊆ Ri u.1 := singleton_subset_iff.mpr
          (mem_inter.mpr ⟨mem_toLexFinset.mpr (hTR huT), mem_blockSet_iff.mpr rfl⟩)
        rw [ite_eq_left hi, hTi_eq, card_sdiff_of_subset huRi, hRi_card, card_singleton]
      · have hTi_emp : toLexFinset T ∩ blockSet n i = ∅ := eq_empty_iff_forall_notMem.mpr
          fun v hv ↦ hi (mem_image.mpr ⟨ofLex v, mem_toLexFinset.mp (mem_inter.mp hv).1,
            mem_blockSet_iff.mp (mem_inter.mp hv).2⟩)
        rw [ite_eq_right hi, hTi_emp, sdiff_empty, hRi_card]
    have hSi_notP : ∀ i ∉ P, Si i = Ri i := fun i hi ↦ by
      rw [hSi_eq i, eq_empty_iff_forall_notMem.mpr fun v hv ↦
        hi (mem_image.mpr ⟨ofLex v, mem_toLexFinset.mp (mem_inter.mp hv).1,
          mem_blockSet_iff.mp (mem_inter.mp hv).2⟩), sdiff_empty]
    have heRT_prod : (stdBasis n).ExteriorAlgebra (toLexFinset R \ toLexFinset T) =
        (List.ofFn fun i ↦ (stdBasis n).ExteriorAlgebra (Si i)).prod := by
      rw [prod_ofFn_exteriorAlgebra_of_subset_blockSet (stdBasis n) fun _ ↦ inter_subset_right,
        biUnion_inter_blockSet]
    obtain ⟨ε', hε'⟩ := leftInteriorProduct_colorful_prod (fun i ↦ r i - 1)
      (fun i ↦ if i ∈ P then r i - 1 else r i)
      (fun i ↦ f.ExteriorAlgebra (Ji i)) (fun i ↦ (stdBasis n).ExteriorAlgebra (Si i))
      hfJi_col (fun i ↦ hSi_card i ▸ stdBasis_exteriorAlgebra_mem_colorfulPower inter_subset_right)
    rw [hfJ_prod, heRT_prod, hε', map_zsmul]
    refine zsmul_unit_ne_zero ?_
    let cP : Fin d → ℝ := fun i ↦
      (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra (Ji i))
        ((stdBasis n).ExteriorAlgebra (Si i))
    have hcP_eq : ∀ i ∈ P,
        lip (f.ExteriorAlgebra (Ji i)) ((stdBasis n).ExteriorAlgebra (Si i)) = cP i • 1 :=
      fun i hi ↦ (euclidBilin n).leftInteriorProduct_basis_eq_smul_one_of_card_eq
        (bijective_euclidBilin n) (isSymm_euclidBilin n) (stdBasis n) f
        (by rw [hJ i, hSi_card i, ite_eq_left hi])
    rw [prod_ofFn_filter_smul_one P hP'_card cP _ hcP_eq, map_smul, smul_eq_mul]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_) ?_
    · exact euclidBilin_exteriorAlgebra_ne_zero_of_isColorfulGeneric hf_gen inter_subset_right
        inter_subset_right (by rw [hJ i, hSi_card i, ite_eq_left hi])
    · let p' : Fin s ↪o Fin d := P'.orderEmbOfFin hP'_card
      have hp'_notP : ∀ j : Fin s, p' j ∉ P := fun j ↦
        (mem_sdiff.mp (orderEmbOfFin_mem P' hP'_card j)).2
      have hprodP' :
          (List.ofFn fun j : Fin s ↦
              lip (f.ExteriorAlgebra (Ji (p' j))) ((stdBasis n).ExteriorAlgebra (Si (p' j)))).prod =
            ∑ v ∈ Fintype.piFinset (fun j : Fin s ↦ blockSet n (p' j) \ Ji (p' j)),
              (∏ j : Fin s, lam (p' j) (v j)) • f.ExteriorAlgebra (univ.image v) := by
        have hfn : (fun j : Fin s ↦
            lip (f.ExteriorAlgebra (Ji (p' j))) ((stdBasis n).ExteriorAlgebra (Si (p' j)))) =
            fun j : Fin s ↦
              ∑ x ∈ blockSet n (p' j) \ Ji (p' j), lam (p' j) x • f.ExteriorAlgebra {x} :=
          funext fun j ↦ by rw [hSi_notP (p' j) (hp'_notP j), hblock (p' j)]
        rw [hfn]
        exact prod_ofFn_sum_singleton_of_subset_blockSet f p'
          (fun j ↦ blockSet n (p' j) \ Ji (p' j)) (fun _ ↦ sdiff_subset) (fun j ↦ lam (p' j))
      change (euclidBilin n).exteriorAlgebra g _ ≠ 0
      rw [hprodP', map_sum]
      simp_rw [map_smul, smul_eq_mul]
      choose w₀ hw₀ using fun j : Fin s ↦ card_eq_one.mp (hW (p' j))
      have hw₀_mem : ∀ j : Fin s, w₀ j ∈ W ∧ w₀ j ∈ blockSet n (p' j) := fun j ↦
        mem_inter.mp ((hw₀ j).symm ▸ mem_singleton_self (w₀ j))
      have hw₀_pi : w₀ ∈ Fintype.piFinset (fun j : Fin s ↦ blockSet n (p' j) \ Ji (p' j)) :=
        Fintype.mem_piFinset.mpr fun j ↦ mem_sdiff.mpr ⟨(hw₀_mem j).2, fun hJ' ↦
          disjoint_left.mp hJW (mem_inter.mp hJ').1 (hw₀_mem j).1⟩
      have hv_card : ∀ v ∈ Fintype.piFinset (fun j : Fin s ↦ blockSet n (p' j) \ Ji (p' j)),
          #(univ.image v) = s := fun v hv ↦ by
        have hv_mono : StrictMono v := fun j₁ j₂ hj ↦
          blockSet_lt (p'.strictMono hj) (sdiff_subset (Fintype.mem_piFinset.mp hv j₁))
            (sdiff_subset (Fintype.mem_piFinset.mp hv j₂))
        rw [card_image_of_injective _ hv_mono.injective, card_univ, Fintype.card_fin]
      rw [Finset.sum_eq_single w₀]
      · rw [euclidBilin_gElem_basis hf_orth (hv_card w₀ hw₀_pi),
          ite_eq_left (image_subset_iff.mpr fun j _ ↦ (hw₀_mem j).1), mul_one]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
          hlam_ne (p' j) (w₀ j) (Fintype.mem_piFinset.mp hw₀_pi j)
      · intro v hv hne
        rw [euclidBilin_gElem_basis hf_orth (hv_card v hv)]
        have hnotW : ¬ univ.image v ⊆ W := fun hsub ↦ hne <| funext fun j ↦ by
          have hvW : v j ∈ W := hsub (mem_image_of_mem v (mem_univ j))
          have hvblk : v j ∈ blockSet n (p' j) := sdiff_subset (Fintype.mem_piFinset.mp hv j)
          exact card_le_one.mp (hW (p' j)).le (v j) (mem_inter.mpr ⟨hvW, hvblk⟩)
            (w₀ j) (mem_inter.mpr (hw₀_mem j))
        rw [ite_eq_right hnotW, mul_zero]
      · exact fun h ↦ (h hw₀_pi).elim

end MPartiteCoeff

/-! ### 3. Theorem `t:mwsat` and Corollary `c:unordered` -/

section MainTheorems

private lemma exists_block_partition_JW {d : ℕ} {n r : Fin d → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hrn : ∀ i, r i ≤ n i) :
    ∃ J W : Finset (LexPartiteVertex n),
      (∀ i, #(J ∩ blockSet n i) = r i - 1) ∧
      (∀ i, #(W ∩ blockSet n i) = 1) ∧
      Disjoint J W := by
  let J : Finset (LexPartiteVertex n) :=
    univ.filter fun v ↦ (ofLex v).2.1 < r (ofLex v).1 - 1
  let W : Finset (LexPartiteVertex n) :=
    univ.filter fun v ↦ (ofLex v).2.1 = r (ofLex v).1 - 1
  refine ⟨J, W, fun i ↦ ?_, fun i ↦ ?_, Finset.disjoint_left.mpr fun v hvJ hvW ↦ ?_⟩
  · rw [← Fintype.card_fin (r i - 1)]
    refine (card_bij (fun (a : Fin (r i - 1)) _ ↦
        (toLex ⟨i, ⟨a.1, by have := a.2; have := hrn i; omega⟩⟩ : LexPartiteVertex n))
      (fun a _ ↦ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, a.2⟩, mem_blockSet_iff.mpr rfl⟩)
      (fun a₁ _ a₂ _ hEq ↦ Fin.ext (by
        have := congrArg (fun v : LexPartiteVertex n ↦ (ofLex v).2.1) hEq
        simpa using this))
      (fun v hv ↦ by
        rcases mem_inter.mp hv with ⟨hvJ, hvblk⟩
        rcases v with ⟨k, ⟨m, hm⟩⟩
        have hki : k = i := mem_blockSet_iff.mp hvblk
        subst hki
        exact ⟨⟨m, (mem_filter.mp hvJ).2⟩, mem_univ _, rfl⟩)).symm
  · have hlt : r i - 1 < n i := by have := hr i; have := hrn i; omega
    have hEq : W ∩ blockSet n i = {toLex (⟨i, ⟨r i - 1, hlt⟩⟩ : PartiteVertex n)} := by
      ext v
      simp only [W, mem_inter, mem_filter, mem_univ, true_and, mem_blockSet_iff, mem_singleton]
      constructor
      · rintro ⟨hv, hvi⟩
        rcases v with ⟨k, ⟨m, hm⟩⟩
        change k = i at hvi; subst hvi
        change m = r k - 1 at hv; subst hv; rfl
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hEq, card_singleton]
  · have h1 := (mem_filter.mp hvJ).2
    have h2 := (mem_filter.mp hvW).2
    omega

/-- **Theorem `t:mwsat`** (`arXiv:2109.03703`, Section 1, lines 287–296, and Section 4, lines
878–885): for all `q ≤ d` and `1 ≤ r_i ≤ n_i`,
`wsatDirected q n r = ∑_{|I| = q} ∏_{i ∈ I} n_i - ∑_{|I| ≤ q} ∏_{i ∈ I} (n_i - r_i)`. -/
theorem wsatDirected_eq {q d : ℕ} (hq : q ≤ d) (n r : Fin d → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hrn : ∀ i, r i ≤ n i) :
    wsatDirected q n r = elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r i := by
  refine le_antisymm (wsatDirected_le_upper hq n r hr hrn) ?_
  obtain ⟨f, hf_orth, hf_col, hf_gen⟩ := exists_colorful_orthonormal_generic_basis n
  obtain ⟨J, W, hJ, hW, hJW⟩ := exists_block_partition_JW hr hrn
  exact (finrank_range_orthoProjGamma_ge f hr hJ hW hJW).trans
    (finrank_range_le_wsatDirected (orthoProjGamma q n f J W) fun _ hR ↦
      exists_ker_orthoProjGamma_extSupp_eq hq hr hf_orth hf_col hf_gen hJ hW hJW hR)

/-- For balanced complete `d`-partite `q`-graphs `K^q(r; d)` with `2 ≤ q ≤ d` and `1 ≤ r`, every
embedding of `K^q(r; d)` into `K^q_n` bijectively permutes the `d` parts and hence has fiber sizes
constant equal to `r` on `univ.image f`. -/
theorem hasFiberSizes_of_isEmbed_partiteComplete_const {q d r : ℕ} (hq2 : 2 ≤ q) (hqd : q ≤ d)
    (hr : 1 ≤ r) {n : Fin d → ℕ} {f : PartiteVertex (fun _ : Fin d ↦ r) → PartiteVertex n}
    (hf : (partiteComplete q (fun _ : Fin d ↦ r)).IsEmbed (partiteComplete q n) f) :
    HasFiberSizes n (univ.image f) (fun _ ↦ r) := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let C : Fin d → Finset (Fin d) := fun i ↦ (univ : Finset (Fin r)).image fun a ↦ (f ⟨i, a⟩).1
  have hC_pos : ∀ i : Fin d, 1 ≤ #(C i) := fun i ↦
    card_pos.mpr ⟨(f ⟨i, ⟨0, hr⟩⟩).1, mem_image_of_mem _ (mem_univ _)⟩
  have hC_disj : ∀ i j : Fin d, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    rcases mem_image.mp hki with ⟨a, _, ha⟩
    rcases mem_image.mp hkj with ⟨b, _, hb⟩
    have hcard_rest : q - 2 ≤ #(univ \ ({i, j} : Finset (Fin d))) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
      omega
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard_rest
    let I : Finset (Fin d) := {i, j} ∪ S
    have hI_card : #I = q := by
      have hdisj : Disjoint ({i, j} : Finset (Fin d)) S :=
        Finset.disjoint_left.mpr fun x hx hxS ↦ (mem_sdiff.mp (hSsub hxS)).2 hx
      rw [card_union_of_disjoint hdisj, card_pair hij, hScard]; omega
    let pick : Fin d → PartiteVertex (fun _ : Fin d ↦ r) := fun l ↦
      if l = i then ⟨i, a⟩ else if l = j then ⟨j, b⟩ else ⟨l, ⟨0, hr⟩⟩
    have hpick_fst : ∀ l : Fin d, (pick l).1 = l := fun l ↦ by
      dsimp only [pick]
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · rfl
    let e : Finset (PartiteVertex (fun _ : Fin d ↦ r)) := I.image pick
    have he_mem : e ∈ (partiteComplete q (fun _ : Fin d ↦ r)).edges := by
      rw [mem_edges_partiteComplete_iff_injOn]
      refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
      · rw [card_image_of_injective _ fun l₁ l₂ h ↦ by
          rw [← hpick_fst l₁, ← hpick_fst l₂, h], hI_card]
      · rcases mem_image.mp hu with ⟨l₁, _, rfl⟩
        rcases mem_image.mp hv with ⟨l₂, _, rfl⟩
        rw [hpick_fst, hpick_fst] at huv; rw [huv]
    have hfe := hfhom.image_mem he_mem
    have hia_e : (⟨i, a⟩ : PartiteVertex (fun _ : Fin d ↦ r)) ∈ e :=
      mem_image.mpr ⟨i, mem_union_left S (by simp), by simp [pick]⟩
    have hjb_e : (⟨j, b⟩ : PartiteVertex (fun _ : Fin d ↦ r)) ∈ e :=
      mem_image.mpr ⟨j, mem_union_left S (by simp), by simp [pick, hij.symm]⟩
    have hfeq : f ⟨i, a⟩ = f ⟨j, b⟩ :=
      (mem_edges_partiteComplete_iff_injOn.mp hfe).2
        (mem_image_of_mem f hia_e) (mem_image_of_mem f hjb_e) (ha.trans hb.symm)
    exact hij (congrArg Sigma.fst (hfinj hfeq))
  have hC_card : ∀ i : Fin d, #(C i) = 1 := by
    have hpw : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint C := fun i _ j _ hij ↦
      hC_disj i j hij
    have hsum_le : ∑ i : Fin d, #(C i) ≤ d := by
      rw [← card_biUnion hpw]
      exact (card_le_univ _).trans (by rw [Fintype.card_fin])
    intro i
    by_contra hne
    have hgt : 1 < #(C i) := lt_of_le_of_ne (hC_pos i) (Ne.symm hne)
    have hlt : ∑ _j ∈ (univ : Finset (Fin d)), 1 < ∑ j ∈ (univ : Finset (Fin d)), #(C j) :=
      sum_lt_sum (fun j _ ↦ hC_pos j) ⟨i, mem_univ i, hgt⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  let π : Fin d → Fin d := fun i ↦ (f ⟨i, ⟨0, hr⟩⟩).1
  have hπ_eq : ∀ (i : Fin d) (a : Fin r), (f ⟨i, a⟩).1 = π i := fun i a ↦
    card_le_one.mp (hC_card i).le _ (mem_image_of_mem _ (mem_univ a)) _
      (mem_image_of_mem _ (mem_univ (⟨0, hr⟩ : Fin r)))
  have hπ_inj : Function.Injective π := fun i j hij ↦ by_contra fun hne ↦ by
    have hmemi : π i ∈ C i := mem_image_of_mem _ (mem_univ (⟨0, hr⟩ : Fin r))
    have hmemj : π j ∈ C j := mem_image_of_mem _ (mem_univ (⟨0, hr⟩ : Fin r))
    exact disjoint_left.mp (hC_disj i j hne) hmemi (hij.symm ▸ hmemj)
  have hπ_surj : Function.Surjective π := (Finite.injective_iff_bijective.mp hπ_inj).2
  intro k
  obtain ⟨i, rfl⟩ := hπ_surj k
  have hfilt : (univ.image f).filter (fun v ↦ v.1 = π i) =
      (univ : Finset (Fin r)).image fun a ↦ f ⟨i, a⟩ := by
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨j, a⟩, rfl⟩, hjk⟩
      have hji : j = i := hπ_inj ((hπ_eq j a).symm.trans hjk)
      subst hji; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨i, a⟩, rfl⟩, hπ_eq i a⟩
  rw [hfilt, card_image_of_injective _ fun a b h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp (hfinj h)).2, card_univ, Fintype.card_fin]

private lemma directedSaturatingList_of_weakSaturatingList_const {q d r : ℕ} (hq2 : 2 ≤ q)
    (hqd : q ≤ d) (hr : 1 ≤ r) {n : Fin d → ℕ} {seq : List (Finset (PartiteVertex n))} :
    ∀ {G : UniformHypergraph q (PartiteVertex n)},
      G.edges ⊆ (partiteComplete q n).edges →
      (∀ e ∈ seq, e ∈ (partiteComplete q n).edges) →
      WeakSaturatingList (partiteComplete q (fun _ : Fin d ↦ r)) G seq →
      DirectedSaturatingList q n (fun _ ↦ r) G seq := by
  induction seq with
  | nil => exact fun _ _ _ ↦ directedSaturatingList_nil _ _ _ _
  | cons e tail ih =>
    intro G hG hseqK hseq
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨he, ⟨f, hf, he₀⟩, htail⟩
    have hG' : (directedAddEdge G e he).edges ⊆ (partiteComplete q n).edges :=
      insert_subset (hseqK e (by simp)) hG
    have hfK : (partiteComplete q (fun _ : Fin d ↦ r)).IsEmbed (partiteComplete q n) f := by
      rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
      exact isEmbed_iff.mpr ⟨hinj, hhom.mono_right hG'⟩
    exact directedSaturatingList_cons_iff.mpr
      ⟨he, ⟨f, hf, he₀, hasFiberSizes_of_isEmbed_partiteComplete_const hq2 hqd hr hfK⟩,
        ih hG' (fun x hx ↦ hseqK x (by simp [hx])) htail⟩

/-- **Corollary `c:unordered`** (`arXiv:2109.03703`, Section 1, lines 298–305): for all `2 ≤ q ≤ d`
and `1 ≤ r ≤ n_i`, the undirected weak saturation number of `K^q(r; d)` in `K^q_n` equals
`∑_{|I| = q} ∏_{i ∈ I} n_i - ∑_{|I| ≤ q} ∏_{i ∈ I} (n_i - r)`. -/
theorem wsatNumber_partiteComplete_const_eq {q d r : ℕ} (hq2 : 2 ≤ q) (hqd : q ≤ d) (hr : 1 ≤ r)
    (n : Fin d → ℕ) (hrn : ∀ i, r ≤ n i) :
    (partiteComplete q n).wsatNumber (partiteComplete q (fun _ : Fin d ↦ r)) =
      elemSymSum q n - powersetCardLeSum q fun i ↦ n i - r := by
  have heq : (partiteComplete q n).wsatNumber (partiteComplete q (fun _ : Fin d ↦ r)) =
      wsatDirected q n (fun _ ↦ r) := by
    refine le_antisymm (wsatNumber_partiteComplete_le_wsatDirected q n (fun _ ↦ r)) ?_
    rw [le_wsatNumber_iff]
    intro G ⟨hGF, seq, hnodup, htoFin, hseq⟩
    have hseqK : ∀ e ∈ seq, e ∈ (partiteComplete q n).edges := fun e he ↦
      (mem_sdiff.mp (htoFin ▸ List.mem_toFinset.mpr he)).1
    exact wsatDirected_le_of_isDirectedWeaklySaturated
      ⟨hGF, seq, hnodup, htoFin,
        directedSaturatingList_of_weakSaturatingList_const hq2 hqd hr hGF hseqK hseq⟩
  rw [heq]
  exact wsatDirected_eq hqd n (fun _ ↦ r) (fun _ ↦ hr) hrn

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for Theorem `t:mwsat`:
`wsatDirected 2 ![2, 2, 2] ![1, 2, 2] = 10`. -/
theorem wsatDirected_witness :
    wsatDirected 2 ![2, 2, 2] ![1, 2, 2] = 10 := by
  rw [wsatDirected_eq (by decide : (2 : ℕ) ≤ 3) ![2, 2, 2] ![1, 2, 2]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide),
    elemSymSum_def, powersetCardLeSum_def]
  decide

/-- Concrete non-vacuity witness for Corollary `c:unordered`:
`(partiteComplete 2 ![3, 3, 3]).wsatNumber (partiteComplete 2 (fun _ : Fin 3 ↦ 2)) = 20`. -/
theorem wsatNumber_partiteComplete_const_witness :
    (partiteComplete 2 ![3, 3, 3]).wsatNumber (partiteComplete 2 (fun _ : Fin 3 ↦ 2)) = 20 := by
  rw [wsatNumber_partiteComplete_const_eq (by decide : (2 : ℕ) ≤ 2) (by decide : (2 : ℕ) ≤ 3)
    (by decide : (1 : ℕ) ≤ 2) ![3, 3, 3] (fun i ↦ by fin_cases i <;> decide),
    elemSymSum_def, powersetCardLeSum_def]
  decide

end Witnesses

end Papers.arxiv_2109_03703
