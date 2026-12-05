module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Janos Nagy, Peter Pal
   Pach, "Sum-full sets are not zero-sum-free", arXiv:2101.02586 (v2),
   https://arxiv.org/abs/2101.02586. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2101_02586.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Module.ZMod.Span.Basic

/-!
# Sum-Full and Zero-Sum-Free Sets in Elementary Abelian $3$-Groups

This module formalizes Section 3 (``) of *Sum-full sets are not zero-sum-free*
(`main.tex`) directly from `Defs`, `Sidon`, `Davenport`,
`Mathlib.FieldTheory.ChevalleyWarning`, and `TauCeti.Algebra.Module.ZMod.Span.Basic`, without
importing the matrix lemma or the general abelian-group proof. It includes the combinatorial chain
lemma in arbitrary abelian groups, the Sidon-complement generating corollary, the vector-space Olson
bound (proved directly via Chevalley–Warning), the elementary abelian $3$-group theorem, non-vacuity
and sharpness witnesses, and boundary counterexamples with sharp
hypotheses for two characteristic-`2` / minimal-generating remarks in Section 3.

## Main declarations

All declarations live in `namespace Papers.arxiv_2101_02586`:

* **Combinatorial chain lemma and Sidon complement**:
  `exists_add_eq_add_ne_pair_of_isSumFull`, `addSubgroupClosure_diff_eq_top_of_isAddSidon`.
* **Linear independence and Sidon sets**:
  `not_isAddSidon_zmod_two_witness`, `linearIndepOn_isAddSidon`,
  `exists_minimalGenerating_not_isAddSidon`.
* **Olson's vector-space bound**:
  `card_le_prime_sub_one_mul_finrank_of_isZeroSumFree`,
  `card_le_prime_sub_one_mul_finrank_zmod_of_isZeroSumFree`.
* **Elementary abelian $3$-group theorem**:
  `not_isZeroSumFree_of_isSumFull_zmod_three`, `not_isZeroSumFree_of_isSumFull_elemAbelianThree`.
* **Non-vacuity and sharpness witnesses**:
  `isSumFull_zmod_three_prod_witness`, `isZeroSumFree_zmod_three_prod_sharp_witness`,
  `isZeroSumFree_not_isSumFull_witness`.

## Source correspondence

Section 3 (``) of `main.tex` (`arXiv:2101.02586v2`):
* `` (`main.tex:256-260`) — `exists_add_eq_add_ne_pair_of_isSumFull`.
* `` (`main.tex:300-304`) — `addSubgroupClosure_diff_eq_top_of_isAddSidon`.
* `` (`main.tex:315-319`) — `card_le_prime_sub_one_mul_finrank_of_isZeroSumFree`,
  `card_le_prime_sub_one_mul_finrank_zmod_of_isZeroSumFree`.
* `` (`main.tex:250-253`, proved `main.tex:327-350`) —
  `not_isZeroSumFree_of_isSumFull_zmod_three`, `not_isZeroSumFree_of_isSumFull_elemAbelianThree`.

## Formalization notes

1. **`main.tex:295-296` (linear independence implies Sidon)**: The prose states that any linearly
   independent subset of a vector space (and in particular any basis) is Sidon. This requires
   characteristic distinct from `2`: in $\mathbb{F}_2^2$, the standard basis $\{e_0, e_1\}$ is
   linearly independent yet satisfies $e_0 + e_0 = 0 = e_1 + e_1$
   (`not_isAddSidon_zmod_two_witness`). The sharp statement (`linearIndepOn_isAddSidon`) adds
   `(2 : R) ≠ 0`, which suffices over any ring `R` (including $\mathbb{F}_3$).
2. **`main.tex:302-303` (minimal generating sets and Sidon sets)**: The corollary parenthetically
   remarks "(in particular, if $B$ is minimal generating)" immediately after assuming
   $B \subseteq A$ is Sidon. In general abelian groups a minimal generating set need not be Sidon:
   in $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, $B = \{(1, 0), (1, 1)\}$ is minimal
   generating yet $(1, 0) + (1, 0) = (2, 0) = (1, 1) + (1, 1)$
   (`exists_minimalGenerating_not_isAddSidon`). Over $\mathbb{F}_3$ minimal generating sets are
   bases and `(2 : ZMod 3) ≠ 0`, so the Section 3 proof goes through verbatim.
-/

public section

namespace Papers.arxiv_2101_02586

/-! ### 1. Chain lemma and Sidon-complement generation -/

/-- In any additive abelian group, if a finite generating subset `A` is sum-full and
zero-sum-free, then for every proper subgroup `H < ⊤` there exist `a₁, a₂, a₃, a₄ ∈ A \ H`
such that `a₁ + a₂ = a₃ + a₄` and `{a₁, a₂} ≠ {a₃, a₄}`. -/
theorem exists_add_eq_add_ne_pair_of_isSumFull {G : Type*} [AddCommGroup G]
    {A : Set G} (hAfin : A.Finite) (hAgen : AddSubgroup.closure A = ⊤)
    (hAsum : IsSumFull A) (hAzsf : IsZeroSumFree A) {H : AddSubgroup G}
    (hH : H < ⊤) :
    ∃ a₁ ∈ A \ (H : Set G), ∃ a₂ ∈ A \ (H : Set G),
      ∃ a₃ ∈ A \ (H : Set G), ∃ a₄ ∈ A \ (H : Set G),
        a₁ + a₂ = a₃ + a₄ ∧ ({a₁, a₂} : Set G) ≠ {a₃, a₄} := by
  classical
  have hnot_sub : ¬ A ⊆ (H : Set G) := fun hAH ↦
    hH.not_ge (hAgen ▸ (AddSubgroup.closure_le H).mpr hAH)
  obtain ⟨a₀, ha₀A, ha₀H⟩ := Set.not_subset.mp hnot_sub
  have hstep : ∀ x : {x : G // x ∈ A \ (H : Set G)},
      ∃ y : {y : G // y ∈ A \ (H : Set G)}, ∃ b ∈ A, x.1 = y.1 + b := by
    intro ⟨x, hxA, hxH⟩
    obtain ⟨u, huA, v, hvA, huv⟩ := isSumFull_iff.mp hAsum hxA
    by_cases huH : u ∈ H
    · have hvH : v ∉ H := fun hvH ↦ hxH (huv ▸ H.add_mem huH hvH)
      exact ⟨⟨v, hvA, hvH⟩, u, huA, (add_comm u v ▸ huv).symm⟩
    · exact ⟨⟨u, huA, huH⟩, v, hvA, huv.symm⟩
  choose next b hbA hstep_eq using hstep
  let aSeq : ℕ → {x : G // x ∈ A \ (H : Set G)} :=
    Nat.rec ⟨a₀, ha₀A, ha₀H⟩ (fun _ cur ↦ next cur)
  let a : ℕ → G := fun k ↦ (aSeq k).1
  let bSeq : ℕ → G := fun k ↦ b (aSeq k)
  have ha_mem : ∀ k, a k ∈ A \ (H : Set G) := fun k ↦ (aSeq k).2
  have hb_mem : ∀ k, bSeq k ∈ A := fun k ↦ hbA (aSeq k)
  have hchain : ∀ k, a k = a (k + 1) + bSeq k := fun k ↦ hstep_eq (aSeq k)
  have hfin_sub : Finite {x : G // x ∈ A \ (H : Set G)} :=
    (hAfin.sdiff : (A \ (H : Set G)).Finite).to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite aSeq
  let p : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ i : ℕ, aSeq i = aSeq (i + d)
  have hcyc_ex : ∃ d : ℕ, p d := by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact ⟨n - m, Nat.sub_pos_of_lt hlt, m, by simpa [Nat.add_sub_cancel' hlt.le] using heq⟩
    · exact ⟨m - n, Nat.sub_pos_of_lt hlt, n, by
        simpa [Nat.add_sub_cancel' hlt.le] using heq.symm⟩
  have hp_dec : DecidablePred p := Classical.decPred p
  set d := Nat.find (p := p) hcyc_ex
  obtain ⟨hd_pos, i, hi_eq⟩ := Nat.find_spec (p := p) hcyc_ex
  have hmin : ∀ s t : ℕ, s < t → t - s < d → a s ≠ a t := by
    intro s t hst htd heqst
    have hspec : p (t - s) :=
      ⟨Nat.sub_pos_of_lt hst, s, Subtype.ext (by simpa [Nat.add_sub_cancel' hst.le] using heqst)⟩
    exact Nat.find_min (p := p) hcyc_ex htd hspec
  have hsum_zero : ∑ k ∈ Finset.Ico i (i + d), bSeq k = 0 := by
    have hb_eq : ∀ k, bSeq k = -(a (k + 1) - a k) := fun k ↦ by
      rw [hchain k]
      abel
    simp_rw [hb_eq, Finset.sum_neg_distrib, Finset.sum_Ico_sub a (Nat.le_add_right i d)]
    have hai : a (i + d) = a i := congrArg Subtype.val hi_eq.symm
    rw [hai, sub_self, neg_zero]
  have hnot_inj : ¬ Set.InjOn bSeq (Finset.Ico i (i + d)) := by
    intro hinj
    let T : Finset G := (Finset.Ico i (i + d)).image bSeq
    have hTne : T.Nonempty :=
      Finset.Nonempty.image ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hd_pos⟩⟩ bSeq
    have hTA : (T : Set G) ⊆ A := by
      intro x hx
      rw [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact hb_mem k
    have hTsum : ∑ x ∈ T, x = 0 := by
      rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      exact hsum_zero
    exact isZeroSumFree_iff.mp hAzsf T hTne hTA hTsum
  simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnot_inj
  obtain ⟨u, hu, v, hv, huv_eq, huv_ne⟩ := hnot_inj
  have hlt_pair : ∃ σ ∈ Finset.Ico i (i + d), ∃ τ ∈ Finset.Ico i (i + d),
      σ < τ ∧ bSeq σ = bSeq τ := by
    rcases lt_or_gt_of_ne huv_ne with hlt | hlt
    · exact ⟨u, hu, v, hv, hlt, huv_eq⟩
    · exact ⟨v, hv, u, hu, hlt, huv_eq.symm⟩
  obtain ⟨σ, hσ, τ, hτ, hστ, hbστ⟩ := hlt_pair
  have hσ_ico := Finset.mem_Ico.mp hσ
  have hτ_ico := Finset.mem_Ico.mp hτ
  have hadd_eq : a σ + a (τ + 1) = a (σ + 1) + a τ := by
    calc
      a σ + a (τ + 1) = (a (σ + 1) + bSeq σ) + a (τ + 1) := by rw [hchain σ]
      _ = a (σ + 1) + (a (τ + 1) + bSeq τ) := by rw [hbστ]; abel
      _ = a (σ + 1) + a τ := by rw [← hchain τ]
  refine ⟨a σ, ha_mem σ, a (τ + 1), ha_mem (τ + 1),
    a (σ + 1), ha_mem (σ + 1), a τ, ha_mem τ, hadd_eq, ?_⟩
  intro hpair
  have hmem : a σ ∈ ({a (σ + 1), a τ} : Set G) := by
    rw [← hpair]
    exact Set.mem_insert _ _
  rcases hmem with hσ_succ | hσ_τ
  · have hb0 : bSeq σ = 0 := by
      have h1 : a (σ + 1) + 0 = a (σ + 1) + bSeq σ := by
        calc
          a (σ + 1) + 0 = a σ := by rw [add_zero, hσ_succ]
          _ = a (σ + 1) + bSeq σ := hchain σ
      exact (add_left_cancel h1).symm
    exact hAzsf.zero_notMem (hb0 ▸ hb_mem σ)
  · exact hmin σ τ hστ (by omega) hσ_τ

/-- If a finite generating subset `A` of an additive abelian group is sum-full and zero-sum-free,
and `B ⊆ A` is an additive Sidon set, then `A \ B` still generates the whole group. -/
theorem addSubgroupClosure_diff_eq_top_of_isAddSidon {G : Type*} [AddCommGroup G]
    {A B : Set G} (hAfin : A.Finite) (hAgen : AddSubgroup.closure A = ⊤)
    (hAsum : IsSumFull A) (hAzsf : IsZeroSumFree A) (hBA : B ⊆ A)
    (hBsid : B.IsAddSidon) : AddSubgroup.closure (A \ B) = ⊤ := by
  by_contra hne
  let H : AddSubgroup G := AddSubgroup.closure (A \ B)
  have hH : H < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hsum, hpair⟩ :=
    exists_add_eq_add_ne_pair_of_isSumFull hAfin hAgen hAsum hAzsf hH
  have hsub : A \ (H : Set G) ⊆ B := by
    calc
      A \ (H : Set G) ⊆ A \ (A \ B) := Set.sdiff_subset_sdiff_right AddSubgroup.subset_closure
      _ = B := Set.sdiff_sdiff_cancel_left hBA
  rcases Set.isAddSidon_iff.mp hBsid (hsub ha₁) (hsub ha₂) (hsub ha₃) (hsub ha₄) hsum with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpair rfl
  · exact hpair (Set.pair_comm a₁ a₂)

/-! ### 2. Linear independence vs. Sidon sets and minimal generating counterexample -/

/-- **Characteristic-2 basis counterexample**: over $\mathbb{F}_2$, the standard basis of
`Fin 2 → ZMod 2` is linearly independent (`LinearIndepOn`) yet not an additive Sidon set, since
`e₀ + e₀ = 0 = e₁ + e₁`. -/
theorem not_isAddSidon_zmod_two_witness :
    let B : Set (Fin 2 → ZMod 2) := Set.range (Pi.basisFun (ZMod 2) (Fin 2))
    LinearIndepOn (ZMod 2) id B ∧ ¬ B.IsAddSidon := by
  intro B
  refine ⟨(Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent.linearIndepOn_id, ?_⟩
  intro hBsid
  let e₀ : Fin 2 → ZMod 2 := Pi.basisFun (ZMod 2) (Fin 2) 0
  let e₁ : Fin 2 → ZMod 2 := Pi.basisFun (ZMod 2) (Fin 2) 1
  have he₀ : e₀ ∈ B := ⟨0, rfl⟩
  have he₁ : e₁ ∈ B := ⟨1, rfl⟩
  have hsum : e₀ + e₀ = e₁ + e₁ := by
    ext i
    fin_cases i
    · change (Pi.basisFun (ZMod 2) (Fin 2) 0) 0 + (Pi.basisFun (ZMod 2) (Fin 2) 0) 0 =
        (Pi.basisFun (ZMod 2) (Fin 2) 1) 0 + (Pi.basisFun (ZMod 2) (Fin 2) 1) 0
      simp only [Pi.basisFun_apply, Pi.single_apply, Fin.isValue, ↓reduceIte]
      decide
    · change (Pi.basisFun (ZMod 2) (Fin 2) 0) 1 + (Pi.basisFun (ZMod 2) (Fin 2) 0) 1 =
        (Pi.basisFun (ZMod 2) (Fin 2) 1) 1 + (Pi.basisFun (ZMod 2) (Fin 2) 1) 1
      simp only [Pi.basisFun_apply, Pi.single_apply, Fin.isValue, ↓reduceIte]
      decide
  rcases Set.isAddSidon_iff.mp hBsid he₀ he₀ he₁ he₁ hsum with ⟨h01, _⟩ | ⟨h01, _⟩
  · have hcoord := congrFun h01 0
    simp [e₀, e₁] at hcoord
  · have hcoord := congrFun h01 0
    simp [e₀, e₁] at hcoord

/-- **Sharp characteristic ≠ 2 Sidon theorem**: in any module over a ring `R` with `(2 : R) ≠ 0`,
every linearly independent set `S` is an additive Sidon set. -/
theorem linearIndepOn_isAddSidon {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (h2 : (2 : R) ≠ 0) {S : Set V} (hS : LinearIndepOn R id S) : S.IsAddSidon := by
  classical
  rw [Set.isAddSidon_iff]
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ s₄ hs₄ hsum
  by_cases h13 : s₁ = s₃
  · exact Or.inl ⟨h13, add_left_cancel (h13 ▸ hsum)⟩
  · by_cases h14 : s₁ = s₄
    · exact Or.inr ⟨h14, add_left_cancel (h14 ▸ hsum.trans (add_comm s₃ s₄))⟩
    · exfalso
      let f : V →₀ R :=
        Finsupp.single s₁ 1 + Finsupp.single s₂ 1 - Finsupp.single s₃ 1 - Finsupp.single s₄ 1
      have hsupp : f ∈ Finsupp.supported R R S :=
        sub_mem (sub_mem (add_mem (Finsupp.single_mem_supported R 1 hs₁)
          (Finsupp.single_mem_supported R 1 hs₂)) (Finsupp.single_mem_supported R 1 hs₃))
          (Finsupp.single_mem_supported R 1 hs₄)
      have hcomb : (Finsupp.linearCombination R id) f = 0 := by
        simp only [f, map_sub, map_add, Finsupp.linearCombination_single, id_eq, one_smul]
        rw [hsum]
        abel
      have hf0 : f = 0 := linearIndepOn_iff.mp hS f hsupp hcomb
      have heval : f s₁ = 0 := by rw [hf0, Finsupp.coe_zero, Pi.zero_apply]
      have h1_ne_0 : (1 : R) ≠ 0 := fun h10 ↦ h2 (by rw [← one_add_one_eq_two, h10, add_zero])
      have hs3 : (Finsupp.single s₃ (1 : R)) s₁ = 0 := Finsupp.single_eq_of_ne h13
      have hs4 : (Finsupp.single s₄ (1 : R)) s₁ = 0 := Finsupp.single_eq_of_ne h14
      simp only [f, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_eq_same, hs3, hs4, sub_zero] at heval
      by_cases h12 : s₁ = s₂
      · rw [h12, Finsupp.single_eq_same, one_add_one_eq_two] at heval
        exact h2 heval
      · have hs2 : (Finsupp.single s₂ (1 : R)) s₁ = 0 := Finsupp.single_eq_of_ne h12
        rw [hs2, add_zero] at heval
        exact h1_ne_0 heval

/-- **Minimal generating non-Sidon counterexample**: in `ZMod 4 × ZMod 2`, the subset
`{(1, 0), (1, 1)}` is a minimal generating set of the group yet fails to be an additive Sidon set,
because `(1, 0) + (1, 0) = (2, 0) = (1, 1) + (1, 1)`. -/
theorem exists_minimalGenerating_not_isAddSidon :
    ∃ B : Set (ZMod 4 × ZMod 2),
      AddSubgroup.closure B = ⊤ ∧ (∀ C ⊂ B, AddSubgroup.closure C ≠ ⊤) ∧ ¬ B.IsAddSidon := by
  let x : ZMod 4 × ZMod 2 := (1, 0)
  let y : ZMod 4 × ZMod 2 := (1, 1)
  refine ⟨{x, y}, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hx : x ∈ AddSubgroup.closure ({x, y} : Set (ZMod 4 × ZMod 2)) :=
      AddSubgroup.subset_closure (Set.mem_insert x {y})
    have hy : y ∈ AddSubgroup.closure ({x, y} : Set (ZMod 4 × ZMod 2)) :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
    have heq : (a, b) = a.val • x + b.val • (y - x) := by
      ext <;> simp [x, y]
    rw [heq]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hx a.val)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.sub_mem _ hy hx) b.val)
  · intro C ⟨hCB, hCne⟩ hCgen
    obtain ⟨z, hzB, hzC⟩ := Set.not_subset.mp hCne
    rcases hzB with rfl | rfl
    · let φ : ZMod 4 × ZMod 2 →+ ZMod 2 :=
        (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp
          (AddMonoidHom.fst (ZMod 4) (ZMod 2)) + AddMonoidHom.snd (ZMod 4) (ZMod 2)
      have hCker : C ⊆ (φ.ker : Set (ZMod 4 × ZMod 2)) := by
        intro w hwC
        rcases hCB hwC with rfl | rfl
        · exact False.elim (hzC hwC)
        · change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 1 + (1 : ZMod 2) = 0
          rw [map_one]
          decide
      have htop_le : (⊤ : AddSubgroup (ZMod 4 × ZMod 2)) ≤ φ.ker := by
        rw [← hCgen, AddSubgroup.closure_le]
        exact hCker
      have hxker : φ x = 0 := htop_le (by trivial)
      simp [φ, x] at hxker
    · have hCker : C ⊆ ((AddMonoidHom.snd (ZMod 4) (ZMod 2)).ker : Set (ZMod 4 × ZMod 2)) := by
        intro w hwC
        rcases hCB hwC with rfl | rfl
        · change (AddMonoidHom.snd (ZMod 4) (ZMod 2)) x = 0
          simp [x]
        · exact False.elim (hzC hwC)
      have htop_le : (⊤ : AddSubgroup (ZMod 4 × ZMod 2)) ≤
          (AddMonoidHom.snd (ZMod 4) (ZMod 2)).ker := by
        rw [← hCgen, AddSubgroup.closure_le]
        exact hCker
      have hyker : (AddMonoidHom.snd (ZMod 4) (ZMod 2)) y = 0 := htop_le (by trivial)
      simp [y] at hyker
  · intro hsid
    have hx : x ∈ ({x, y} : Set (ZMod 4 × ZMod 2)) := Set.mem_insert x {y}
    have hy : y ∈ ({x, y} : Set (ZMod 4 × ZMod 2)) := Set.mem_insert_of_mem x (Set.mem_singleton y)
    have hsum : x + x = y + y := by decide
    rcases Set.isAddSidon_iff.mp hsid hx hx hy hy hsum with ⟨hxy, _⟩ | ⟨hxy, _⟩
    · exact (by decide : x ≠ y) hxy
    · exact (by decide : x ≠ y) hxy

/-! ### 3. Olson's bound for finite vector spaces -/

/-- **Olson's vector-space lemma**: any zero-sum-free finite sequence `g : Fin n → V` in a finite
vector space `V` over a `p`-element field `F` (`p` prime) satisfies `n ≤ (p - 1) * finrank F V`. -/
theorem card_le_prime_sub_one_mul_finrank_of_isZeroSumFree
    {p : ℕ} (hp : p.Prime) {F V : Type*} [Field F] (hF : Nat.card F = p)
    [AddCommGroup V] [Module F V] [Finite V]
    {n : ℕ} (g : Fin n → V) (hg : AddCommMonoid.IsZeroSumFree g) :
    n ≤ (p - 1) * Module.finrank F V := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite F := Nat.finite_of_card_ne_zero (hF ▸ hp.ne_zero)
  let _ : Fintype F := Fintype.ofFinite F
  let eF : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp (Nat.card_eq_fintype_card.symm.trans hF)
  set m := Module.finrank F V
  let b : Module.Basis (Fin m) F V := Module.finBasis F V
  let eqv : V ≃+ (Fin m → ZMod p) :=
    b.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ ↦ eF.symm.toAddEquiv)
  let v : Fin n → (Fin m → ZMod p) := fun k ↦ eqv (g k)
  have hv : AddCommMonoid.IsZeroSumFree v :=
    (AddEquiv.isZeroSumFree_comp_iff eqv).mpr hg
  by_contra! hlt
  let f : Fin m → MvPolynomial (Fin n) (ZMod p) := fun j ↦
    ∑ k : Fin n, MvPolynomial.C (v k j) * MvPolynomial.X k ^ (p - 1)
  have hdeg : ∀ j ∈ (Finset.univ : Finset (Fin m)), (f j).totalDegree ≤ p - 1 := by
    intro j _
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
    calc
      (MvPolynomial.C (v k j) * MvPolynomial.X k ^ (p - 1)).totalDegree
          ≤ (MvPolynomial.C (v k j)).totalDegree +
              (MvPolynomial.X k ^ (p - 1) : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + (p - 1) := by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
      _ = p - 1 := zero_add _
  have hsum_deg :
      (∑ j ∈ (Finset.univ : Finset (Fin m)), (f j).totalDegree) < Fintype.card (Fin n) := by
    calc
      (∑ j ∈ (Finset.univ : Finset (Fin m)), (f j).totalDegree)
          ≤ ∑ _j ∈ (Finset.univ : Finset (Fin m)), (p - 1) := Finset.sum_le_sum hdeg
      _ = (p - 1) * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ < Fintype.card (Fin n) := by simpa using hlt
  have hdvd := char_dvd_card_solutions_of_sum_lt (K := ZMod p) (σ := Fin n)
    (s := (Finset.univ : Finset (Fin m))) (f := f) p hsum_deg
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let sol := { x : Fin n → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin m)),
    MvPolynomial.eval x (f j) = 0 }
  have h0_sol : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      MvPolynomial.eval (0 : Fin n → ZMod p) (f j) = 0 := by
    intro j _
    simp [f, zero_pow hp_pos.ne']
  have hcard_pos : 0 < Fintype.card sol := Fintype.card_pos_iff.mpr ⟨⟨0, h0_sol⟩⟩
  have hcard_ge : p ≤ Fintype.card sol := by
    convert Nat.le_of_dvd (by simpa [sol] using hcard_pos) hdvd
  have htwo_le : 2 ≤ Fintype.card sol := hp.two_le.trans hcard_ge
  have : Nontrivial sol := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx_ne⟩ := exists_ne (⟨0, h0_sol⟩ : sol)
  have hx0 : x.1 ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ x.1 k ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx0
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hSsum : ∑ k ∈ S, v k = 0 := by
    ext j
    rw [Finset.sum_apply, Pi.zero_apply]
    have hj := x.2 j (Finset.mem_univ j)
    simp only [f, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at hj
    have hterm : ∀ k : Fin n,
        v k j * x.1 k ^ (p - 1) = if k ∈ S then v k j else 0 := by
      intro k
      by_cases hk : x.1 k = 0
      · have hkS : k ∉ S := by simp [S, hk]
        simp [hk, hkS, zero_pow hp_pos.ne']
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        simp [hkS, ZMod.pow_card_sub_one_eq_one hk]
    calc
      ∑ k ∈ S, v k j = ∑ k : Fin n, if k ∈ S then v k j else 0 := by
        rw [← Finset.sum_filter]
        simp [S]
      _ = ∑ k : Fin n, v k j * x.1 k ^ (p - 1) :=
        Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
      _ = 0 := hj
  exact AddCommMonoid.not_isZeroSumFree_iff.mpr ⟨S, hSne, hSsum⟩ hv

/-- Specialization of Olson's vector-space lemma to a finite `ZMod p`-module `V` for prime `p`. -/
theorem card_le_prime_sub_one_mul_finrank_zmod_of_isZeroSumFree
    {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {n : ℕ} (g : Fin n → V) (hg : AddCommMonoid.IsZeroSumFree g) :
    n ≤ (p - 1) * Module.finrank (ZMod p) V := by
  have : Fact p.Prime := ⟨hp⟩
  exact card_le_prime_sub_one_mul_finrank_of_isZeroSumFree hp (Nat.card_zmod p) g hg

/-! ### 4. Elementary abelian $3$-group theorem -/

private lemma isAddSidon_triple_of_add_eq_zmod_three {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] {a b c : V} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab0 : a + b ≠ 0) (hbc : b + c = a) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Set V).IsAddSidon := by
  have h3z : ∀ z : V, z + z + z = 0 := fun z ↦ by
    have h0 : (3 : ℕ) • z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
    rw [succ_nsmul, succ_nsmul, one_nsmul] at h0
    exact h0
  have h2_cancel : ∀ x y : V, x + x = y + y → x = y := fun x y hxy ↦ by
    have h2x : ∀ z : V, z + z = -z := fun z ↦ eq_neg_of_add_eq_zero_left (h3z z)
    rw [h2x x, h2x y] at hxy
    exact neg_inj.mp hxy
  have hab : a ≠ b := fun h ↦ hc0 (by simpa [h] using hbc)
  have hac : a ≠ c := fun h ↦ hb0 (by simpa [h] using hbc)
  have hbc_ne : b ≠ c := fun h ↦ hab0 (by
    have ha2 : a = b + b := by simpa [h] using hbc.symm
    rw [ha2]
    exact h3z b)
  have h_aa_bc : a + a ≠ b + c := fun h ↦ by
    rw [hbc] at h
    exact ha0 (by simpa using h)
  have h_aa_cb : a + a ≠ c + b := fun h ↦ h_aa_bc (h.trans (add_comm c b))
  have h_bb_ac : b + b ≠ a + c := fun h ↦ by
    have h1 : b + b = b + (c + c) := by rw [← hbc, add_assoc] at h; exact h
    have h2 : b = c + c := add_left_cancel h1
    apply ha0
    rw [← hbc, h2]
    exact h3z c
  have h_bb_ca : b + b ≠ c + a := fun h ↦ h_bb_ac (h.trans (add_comm c a))
  have h_cc_ab : c + c ≠ a + b := fun h ↦ by
    have h1 : c + c = c + (b + b) := by
      rw [← hbc] at h
      calc
        c + c = b + c + b := h
        _ = c + (b + b) := by abel
    have h2 : c = b + b := add_left_cancel h1
    apply ha0
    calc
      a = b + c := hbc.symm
      _ = b + (b + b) := by rw [h2]
      _ = b + b + b := (add_assoc b b b).symm
      _ = 0 := h3z b
  have h_cc_ba : c + c ≠ b + a := fun h ↦ h_cc_ab (h.trans (add_comm b a))
  refine ⟨hab, hac, hbc_ne, ?_⟩
  rw [Set.isAddSidon_iff]
  intro x hx y hy z hz w hw hsum
  by_cases hxz : x = z
  · exact Or.inl ⟨hxz, add_left_cancel (hxz ▸ hsum)⟩
  · by_cases hxw : x = w
    · exact Or.inr ⟨hxw, add_left_cancel (hxw ▸ hsum.trans (add_comm z w))⟩
    · by_cases hyz : y = z
      · exact Or.inr ⟨add_right_cancel (hyz ▸ hsum.trans (add_comm z w)), hyz⟩
      · by_cases hyw : y = w
        · exact Or.inl ⟨add_right_cancel (hyw ▸ hsum), hyw⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz hw
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
          all_goals first
            | exact False.elim (hxz rfl)
            | exact False.elim (hxw rfl)
            | exact False.elim (hyz rfl)
            | exact False.elim (hyw rfl)
            | exact False.elim (hab (h2_cancel _ _ hsum))
            | exact False.elim (hab (h2_cancel _ _ hsum).symm)
            | exact False.elim (hac (h2_cancel _ _ hsum))
            | exact False.elim (hac (h2_cancel _ _ hsum).symm)
            | exact False.elim (hbc_ne (h2_cancel _ _ hsum))
            | exact False.elim (hbc_ne (h2_cancel _ _ hsum).symm)
            | exact False.elim (h_aa_bc hsum)
            | exact False.elim (h_aa_bc hsum.symm)
            | exact False.elim (h_aa_cb hsum)
            | exact False.elim (h_aa_cb hsum.symm)
            | exact False.elim (h_bb_ac hsum)
            | exact False.elim (h_bb_ac hsum.symm)
            | exact False.elim (h_bb_ca hsum)
            | exact False.elim (h_bb_ca hsum.symm)
            | exact False.elim (h_cc_ab hsum)
            | exact False.elim (h_cc_ab hsum.symm)
            | exact False.elim (h_cc_ba hsum)
            | exact False.elim (h_cc_ba hsum.symm)

/-- Every finite nonempty sum-full subset `A` of a `ZMod 3`-module fails to be zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull_zmod_three
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] {A : Set V}
    (hAfin : A.Finite) (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ¬ IsZeroSumFree A := by
  classical
  intro hAzsf
  let V' : Submodule (ZMod 3) V := Submodule.span (ZMod 3) A
  have : Module.Finite (ZMod 3) V' := Module.Finite.span_of_finite (ZMod 3) hAfin
  have : Finite V' := Module.finite_of_finite (R := ZMod 3) (M := V')
  let A' : Set V' := V'.subtype ⁻¹' A
  have hA'img : V'.subtype '' A' = A := by
    ext x
    simp only [Set.mem_image, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Submodule.subset_span hx, hx⟩⟩
  have hA'fin : A'.Finite := hAfin.preimage V'.subtype_injective.injOn
  have hA'ne : A'.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨⟨a₀, Submodule.subset_span ha₀⟩, ha₀⟩
  have hA'span : Submodule.span (ZMod 3) A' = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective V')
    rw [Submodule.map_span, hA'img, Submodule.map_top, Submodule.range_subtype]
  have hA'gen : AddSubgroup.closure A' = ⊤ := by
    rw [← Set.span_zmod_eq_addSubgroupClosure (n := 3), hA'span, Submodule.top_toAddSubgroup]
  have hA'sum : IsSumFull A' := by
    rw [isSumFull_iff]
    intro x hx
    obtain ⟨b, hb, c, hc, hbc⟩ := isSumFull_iff.mp hAsum hx
    exact ⟨⟨b, Submodule.subset_span hb⟩, hb, ⟨c, Submodule.subset_span hc⟩, hc,
      Subtype.ext hbc⟩
  have hA'zsf : IsZeroSumFree A' :=
    (hA'img ▸ hAzsf).of_image_of_injective V'.subtype.toAddMonoidHom
      (Submodule.subtype_injective V')
  let FA : Finset V' := hA'fin.toFinset
  let m : ℕ := Module.finrank (ZMod 3) V'
  have hFA_coe : (FA : Set V') = A' := hA'fin.coe_toFinset
  have hn_le : FA.card ≤ 2 * m := by
    let e : FA ≃ Fin FA.card := FA.equivFin
    let g : Fin FA.card → V' := fun i ↦ (e.symm i).1
    have hg : AddCommMonoid.IsZeroSumFree g := by
      rw [AddCommMonoid.isZeroSumFree_iff]
      intro S hSne hSsum
      have hinj : Function.Injective g := Subtype.val_injective.comp e.symm.injective
      let T : Finset V' := S.image g
      have hTne : T.Nonempty := hSne.image g
      have hTA : (T : Set V') ⊆ A' := by
        intro x hx
        rw [Finset.coe_image, Set.mem_image] at hx
        obtain ⟨k, _, rfl⟩ := hx
        exact hFA_coe ▸ (e.symm k).2
      have hTsum : ∑ x ∈ T, x = 0 := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
        exact hSsum
      exact isZeroSumFree_iff.mp hA'zsf T hTne hTA hTsum
    simpa [m] using card_le_prime_sub_one_mul_finrank_zmod_of_isZeroSumFree
      Nat.prime_three g hg
  obtain ⟨a, haA⟩ := hA'ne
  obtain ⟨b, hbA, c, hcA, hbc⟩ := isSumFull_iff.mp hA'sum haA
  have hab0 : a + b ≠ 0 := by
    intro h0
    have hab : a ≠ b := fun heq ↦
      hA'zsf.zero_notMem ((by simpa [heq] using hbc : c = 0) ▸ hcA)
    have hsub : (({a, b} : Finset V') : Set V') ⊆ A' := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 : ∑ x ∈ ({a, b} : Finset V'), x = 0 := by
      rw [Finset.sum_pair hab]
      exact h0
    exact isZeroSumFree_iff.mp hA'zsf {a, b} (Finset.insert_nonempty a {b}) hsub hsum2
  obtain ⟨hab, hac, hbc_ne, hsid3⟩ := isAddSidon_triple_of_add_eq_zmod_three
    (fun h ↦ hA'zsf.zero_notMem (h ▸ haA))
    (fun h ↦ hA'zsf.zero_notMem (h ▸ hbA))
    (fun h ↦ hA'zsf.zero_notMem (h ▸ hcA)) hab0 hbc
  have h3sub : ({a, b, c} : Set V') ⊆ A' := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hdiff3_gen : AddSubgroup.closure (A' \ {a, b, c}) = ⊤ :=
    addSubgroupClosure_diff_eq_top_of_isAddSidon hA'fin hA'gen hA'sum hA'zsf h3sub hsid3
  have hdiff3_span : Submodule.span (ZMod 3) (A' \ {a, b, c}) = ⊤ :=
    Submodule.toAddSubgroup_eq_top.mp (by rw [Set.span_zmod_eq_addSubgroupClosure, hdiff3_gen])
  obtain ⟨B, hBsub, hBcard, _, hBind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn (ZMod 3) (A' \ {a, b, c})
  rw [hdiff3_span, finrank_top] at hBcard
  have hBsid : (B : Set V').IsAddSidon :=
    linearIndepOn_isAddSidon (by decide : (2 : ZMod 3) ≠ 0) hBind
  have hBA' : (B : Set V') ⊆ A' := hBsub.trans Set.sdiff_subset
  have hdiffB_gen : AddSubgroup.closure (A' \ (B : Set V')) = ⊤ :=
    addSubgroupClosure_diff_eq_top_of_isAddSidon hA'fin hA'gen hA'sum hA'zsf hBA' hBsid
  have hdiffB_span : Submodule.span (ZMod 3) (A' \ (B : Set V')) = ⊤ :=
    Submodule.toAddSubgroup_eq_top.mp (by rw [Set.span_zmod_eq_addSubgroupClosure, hdiffB_gen])
  have hBsub_FA : B ⊆ FA := fun x hx ↦ hA'fin.mem_toFinset.mpr (hBA' hx)
  have hcard_diff : (FA \ B).card ≤ m := by
    rw [Finset.card_sdiff_of_subset hBsub_FA, hBcard]
    omega
  obtain ⟨C, hCsub, hCcard, _, hCind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn (ZMod 3) (A' \ (B : Set V'))
  rw [hdiffB_span, finrank_top] at hCcard
  have ha_diff : a ∈ A' \ (B : Set V') := ⟨haA, fun haB ↦ (hBsub haB).2 (Set.mem_insert a _)⟩
  have hb_diff : b ∈ A' \ (B : Set V') :=
    ⟨hbA, fun hbB ↦ (hBsub hbB).2 (Set.mem_insert_of_mem a (Set.mem_insert b _))⟩
  have hc_diff : c ∈ A' \ (B : Set V') :=
    ⟨hcA, fun hcB ↦ (hBsub hcB).2 (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))⟩
  have hnot_all : ¬ (a ∈ C ∧ b ∈ C ∧ c ∈ C) := by
    rintro ⟨haC, hbC, hcC⟩
    have hsub_3 : ({a, b, c} : Set V') ⊆ (C : Set V') := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hlin_3 : LinearIndepOn (ZMod 3) id ({a, b, c} : Set V') := hCind.mono hsub_3
    let coeff : V' → ZMod 3 := fun x ↦ if x = a then 1 else -1
    have hsum_zero : ∑ x ∈ ({a, b, c} : Finset V'), coeff x • x = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc_ne]
      simp only [coeff, ↓reduceIte, hab.symm, hac.symm, one_smul, neg_smul]
      rw [← hbc]
      abel
    have hcoeff_a := (linearIndepOn_iff'.mp hlin_3) {a, b, c} coeff
      (by simp) hsum_zero a (Finset.mem_insert_self a {b, c})
    simp [coeff] at hcoeff_a
  have hex_miss : ∃ x ∈ FA \ B, x ∉ C := by
    by_cases haC : a ∈ C
    · by_cases hbC : b ∈ C
      · have hcC : c ∉ C := fun hcC ↦ hnot_all ⟨haC, hbC, hcC⟩
        exact ⟨c, Finset.mem_sdiff.mpr ⟨hA'fin.mem_toFinset.mpr hc_diff.1, hc_diff.2⟩, hcC⟩
      · exact ⟨b, Finset.mem_sdiff.mpr ⟨hA'fin.mem_toFinset.mpr hb_diff.1, hb_diff.2⟩, hbC⟩
    · exact ⟨a, Finset.mem_sdiff.mpr ⟨hA'fin.mem_toFinset.mpr ha_diff.1, ha_diff.2⟩, haC⟩
  obtain ⟨x, hx_diff, hx_notC⟩ := hex_miss
  have hC_sub_diff : C ⊆ FA \ B := fun y hy ↦
    Finset.mem_sdiff.mpr ⟨hA'fin.mem_toFinset.mpr (hCsub hy).1, (hCsub hy).2⟩
  have h_ins_sub : insert x C ⊆ FA \ B := Finset.insert_subset_iff.mpr ⟨hx_diff, hC_sub_diff⟩
  have hm_lt : m < (FA \ B).card := by
    calc
      m < C.card + 1 := by omega
      _ = (insert x C).card := (Finset.card_insert_of_notMem hx_notC).symm
      _ ≤ (FA \ B).card := Finset.card_le_card h_ins_sub
  omega

/-- Pure group-theoretic form: every finite nonempty sum-full subset of an elementary abelian
$3$-group fails to be zero-sum-free. -/
theorem not_isZeroSumFree_of_isSumFull_elemAbelianThree
    {G : Type*} [AddCommGroup G] (h3 : ∀ x : G, (3 : ℕ) • x = 0) {A : Set G}
    (hAfin : A.Finite) (hAne : A.Nonempty) (hAsum : IsSumFull A) :
    ¬ IsZeroSumFree A := by
  let m3 : Module (ZMod 3) G := AddCommGroup.zmodModule h3
  exact not_isZeroSumFree_of_isSumFull_zmod_three hAfin hAne hAsum

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness in the non-cyclic group `ZMod 3 × ZMod 3`:
`A = {(1, 0), (2, 0), (0, 1), (0, 2)}` is finite, nonempty, sum-full, generates `⊤`, is not
zero-sum-free, and admits a proper subgroup `H < ⊤` together with a Sidon subset `B ⊆ A`. -/
theorem isSumFull_zmod_three_prod_witness :
    let A : Set (ZMod 3 × ZMod 3) :=
      {((1 : ZMod 3), (0 : ZMod 3)), (2, 0), (0, 1), (0, 2)}
    A.Finite ∧ A.Nonempty ∧ IsSumFull A ∧ AddSubgroup.closure A = ⊤ ∧ ¬ IsZeroSumFree A ∧
      (∃ H : AddSubgroup (ZMod 3 × ZMod 3), H < ⊤) ∧
      (∃ B : Set (ZMod 3 × ZMod 3), B ⊆ A ∧ B.IsAddSidon) := by
  intro A
  let F : Finset (ZMod 3 × ZMod 3) := {((1 : ZMod 3), (0 : ZMod 3)), (2, 0), (0, 1), (0, 2)}
  have hFA : (F : Set (ZMod 3 × ZMod 3)) = A := by
    simp [F, A]
  refine ⟨hFA ▸ F.finite_toSet, ⟨(1, 0), Set.mem_insert _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hFA, isSumFull_coe_finset_iff]
    decide
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hx : ((1 : ZMod 3), (0 : ZMod 3)) ∈ AddSubgroup.closure A :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hy : ((0 : ZMod 3), (1 : ZMod 3)) ∈ AddSubgroup.closure A :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))
    have heq : (a, b) = a.val • ((1 : ZMod 3), (0 : ZMod 3)) +
        b.val • ((0 : ZMod 3), (1 : ZMod 3)) := by
      ext <;> simp
    rw [heq]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hx a.val)
      (AddSubgroup.nsmul_mem _ hy b.val)
  · rw [not_isZeroSumFree_iff]
    refine ⟨{((1 : ZMod 3), (0 : ZMod 3)), (2, 0)}, by decide, ?_, by decide⟩
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · refine ⟨(AddMonoidHom.fst (ZMod 3) (ZMod 3)).ker, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
    have hmem : ((1 : ZMod 3), (0 : ZMod 3)) ∈ (AddMonoidHom.fst (ZMod 3) (ZMod 3)).ker := by
      rw [htop]
      exact AddSubgroup.mem_top _
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_fst] at hmem
    exact (by decide : (1 : ZMod 3) ≠ 0) hmem
  · refine ⟨{((1 : ZMod 3), (0 : ZMod 3))}, Set.singleton_subset_iff.mpr (Set.mem_insert _ _),
      Set.isAddSidon_singleton _⟩

/-- Sharpness witness for Olson's vector-space lemma in `ZMod 3 × ZMod 3`:
the sequence `![(1, 0), (1, 0), (0, 1), (0, 1)]` of length `4` is zero-sum-free and achieves
equality `4 = (3 - 1) * finrank (ZMod 3) (ZMod 3 × ZMod 3)`. -/
theorem isZeroSumFree_zmod_three_prod_sharp_witness :
    let g : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (1, 0), (0, 1), (0, 1)]
    AddCommMonoid.IsZeroSumFree g ∧
      4 = (3 - 1) * Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) := by
  intro g
  refine ⟨?_, ?_⟩
  · rw [AddCommMonoid.isZeroSumFree_iff]
    decide
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Module.finrank_prod, Module.finrank_self]

/-- Non-vacuity witness showing that `(F : Set ℤ).Finite`, `AddSubgroup.closure (F : Set ℤ) = ⊤`,
`IsZeroSumFree (F : Set ℤ)`, `∃ H < ⊤`, and `∃ B ⊆ (F : Set ℤ), B.IsAddSidon` hold on
`F = {1, 2} : Finset ℤ` while `IsSumFull (F : Set ℤ)` fails. -/
theorem isZeroSumFree_not_isSumFull_witness :
    let F : Finset ℤ := {1, 2}
    (F : Set ℤ).Finite ∧ AddSubgroup.closure (F : Set ℤ) = ⊤ ∧
      IsZeroSumFree (F : Set ℤ) ∧ ¬ IsSumFull (F : Set ℤ) ∧
      (∃ H : AddSubgroup ℤ, H < ⊤) ∧
      (∃ B : Set ℤ, B ⊆ (F : Set ℤ) ∧ B.IsAddSidon) := by
  intro F
  refine ⟨F.finite_toSet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro n _
    have h1 : (1 : ℤ) ∈ AddSubgroup.closure (F : Set ℤ) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self 1 {2}))
    have hz := AddSubgroup.zsmul_mem _ h1 n
    rwa [Int.zsmul_eq_mul, mul_one] at hz
  · rw [isZeroSumFree_iff]
    intro S hSne hSA hsum
    have hpos : ∀ x ∈ S, (0 : ℤ) < x := by
      intro x hx
      have hxF : x ∈ (F : Set ℤ) := hSA hx
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hxF
      rcases hxF with rfl | rfl <;> omega
    have hgt : 0 < ∑ x ∈ S, x := Finset.sum_pos hpos hSne
    omega
  · rw [isSumFull_coe_finset_iff]
    push Not
    refine ⟨1, by decide, ?_⟩
    intro b hb c hc
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  · refine ⟨AddSubgroup.zmultiples (2 : ℤ), lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
    have hmem : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := by
      rw [htop]
      exact AddSubgroup.mem_top _
    simp only [AddSubgroup.mem_zmultiples_iff, Int.zsmul_eq_mul] at hmem
    obtain ⟨k, hk⟩ := hmem
    omega
  · refine ⟨{(1 : ℤ)}, Set.singleton_subset_iff.mpr ?_, Set.isAddSidon_singleton 1⟩
    exact Finset.mem_coe.mpr (Finset.mem_insert_self 1 {2})

end Papers.arxiv_2101_02586

end
