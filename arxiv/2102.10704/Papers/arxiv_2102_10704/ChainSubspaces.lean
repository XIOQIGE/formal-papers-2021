module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl and Janos Pach, "On
   well-connected sets of strings", arXiv:2102.10704 (v2), https://arxiv.org/abs/2102.10704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10704.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# String-Set Indicator Chains and $\mathrm{GF}(2)$ Span Subspaces

Indicator chains of sets of strings in the top-dimensional $\mathrm{GF}(2)$ join chain space
$V_n$, dimension formulas for the span subspaces $V(T) = \mathrm{span}_{\mathrm{GF}(2)}\{v_x :
x \in T\}$ from `main.tex` Section 2 (Theorem 6), and the
odd-well-connectedness characterization of $\ker(\partial_n)$ used in Section 3 (Lemma 7,
`arXiv:2102.10704v2`).

## Main declarations

- `Papers.arxiv_2102_10704.stringSetChain`, `Papers.arxiv_2102_10704.stringSetChain_def`,
  `Papers.arxiv_2102_10704.stringSetChain_injective`,
  `Papers.arxiv_2102_10704.stringSetChain_eq_zero_iff`: indicator chain $\sum_{x \in W} v_x$ of a
  set of strings $W \subseteq \prod_{i=1}^n X_i$ and its basic evaluation and support lemmas.
- `Papers.arxiv_2102_10704.stringSetChain_mem_span`,
  `Papers.arxiv_2102_10704.mem_span_joinBasisVec_image_iff`,
  `Papers.arxiv_2102_10704.finrank_span_joinBasisVec_image`: membership and
  $\mathrm{GF}(2)$-dimension $\dim_{\mathrm{GF}(2)} V(T) = |T|$ of the subspace
  $V(T) = \mathrm{span}_{\mathrm{GF}(2)}\{v_x : x \in T\}$.
- `Papers.arxiv_2102_10704.joinBoundary_stringSetChain_eq_sum`,
  `Papers.arxiv_2102_10704.joinBoundary_succ_stringSetChain_apply_eraseCoordSimplex`,
  `Papers.arxiv_2102_10704.joinBoundary_stringSetChain_eq_zero_iff`,
  `Papers.arxiv_2102_10704.linearIndepOn_joinBoundary_iff`: boundary evaluation of indicator
  chains, equivalence between $\partial_n(\sum_{x \in W} v_x) = 0$ and odd-well-connectedness
  of $W$, and linear independence of $(\partial_n v_x)_{x \in T}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10704

open AlgebraicTopology

section StringSetChain

private lemma zmod2_ne_zero_iff_eq_one {c : ZMod 2} : c ≠ 0 ↔ c = 1 := by
  rcases c with ⟨m, hm⟩
  rcases m with _ | _ | m
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.symm one_ne_zero⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · exact False.elim (Nat.not_lt_zero m (Nat.lt_of_add_lt_add_right hm))

private def evalChainAt {n k : ℕ} {X : Fin n → Type*} (B : JoinSimplex X k) :
    JoinChain X k →ₗ[ZMod 2] ZMod 2 where
  toFun u := u B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Finite (X i)]

/-- The indicator chain $\sum_{x \in W} v_x$ in `JoinChain X n` associated with a set of strings
`W`. -/
noncomputable def stringSetChain (W : Set ((i : Fin n) → X i)) : JoinChain X n :=
  ∑ x ∈ (Set.toFinite W).toFinset, joinBasisVec (stringEquivJoinSimplex X x)

theorem stringSetChain_def (W : Set ((i : Fin n) → X i)) :
    stringSetChain W =
      ∑ x ∈ (Set.toFinite W).toFinset, joinBasisVec (stringEquivJoinSimplex X x) := (rfl)

/-- Evaluating `stringSetChain W` at the top simplex of a member `x ∈ W` yields `1`. -/
theorem stringSetChain_apply_of_mem {W : Set ((i : Fin n) → X i)} {x : (i : Fin n) → X i}
    (hx : x ∈ W) : stringSetChain W (stringEquivJoinSimplex X x) = 1 := by
  classical
  rw [stringSetChain_def]
  change evalChainAt (stringEquivJoinSimplex X x) _ = 1
  rw [map_sum, Finset.sum_eq_single x]
  · exact indexedJoinBasisVec_apply_self _
  · exact fun x' _ hx' ↦
      indexedJoinBasisVec_apply_of_ne ((stringEquivJoinSimplex X).injective.ne hx')
  · exact fun hx_notMem ↦ absurd ((Set.Finite.mem_toFinset _).mpr hx) hx_notMem

/-- Evaluating `stringSetChain W` at the top simplex of a non-member `x ∉ W` yields `0`. -/
theorem stringSetChain_apply_of_notMem {W : Set ((i : Fin n) → X i)} {x : (i : Fin n) → X i}
    (hx : x ∉ W) : stringSetChain W (stringEquivJoinSimplex X x) = 0 := by
  classical
  rw [stringSetChain_def]
  change evalChainAt (stringEquivJoinSimplex X x) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun x' hx' ↦ ?_
  have hne : x' ≠ x := fun h ↦ hx (h ▸ (Set.Finite.mem_toFinset _).mp hx')
  exact indexedJoinBasisVec_apply_of_ne ((stringEquivJoinSimplex X).injective.ne hne)

@[simp, grind =]
theorem stringSetChain_apply_eq_one_iff {W : Set ((i : Fin n) → X i)} {x : (i : Fin n) → X i} :
    stringSetChain W (stringEquivJoinSimplex X x) = 1 ↔ x ∈ W := by
  by_cases hx : x ∈ W
  · simp [stringSetChain_apply_of_mem hx, hx]
  · simp [stringSetChain_apply_of_notMem hx, hx]

@[simp, grind =]
theorem stringSetChain_apply_eq_zero_iff {W : Set ((i : Fin n) → X i)} {x : (i : Fin n) → X i} :
    stringSetChain W (stringEquivJoinSimplex X x) = 0 ↔ x ∉ W := by
  by_cases hx : x ∈ W
  · simp [stringSetChain_apply_of_mem hx, hx]
  · simp [stringSetChain_apply_of_notMem hx, hx]

@[grind =]
theorem mem_support_stringSetChain_iff {W : Set ((i : Fin n) → X i)} {A : JoinSimplex X n} :
    A ∈ (stringSetChain W).support ↔ (stringEquivJoinSimplex X).symm A ∈ W := by
  rw [Finsupp.mem_support_iff, ne_eq]
  nth_rw 1 [← (stringEquivJoinSimplex X).apply_symm_apply A]
  rw [stringSetChain_apply_eq_zero_iff, not_not]

@[simp]
theorem stringSetChain_empty : stringSetChain (∅ : Set ((i : Fin n) → X i)) = 0 := by
  simp [stringSetChain_def]

@[simp]
theorem stringSetChain_singleton (x : (i : Fin n) → X i) :
    stringSetChain ({x} : Set ((i : Fin n) → X i)) = joinBasisVec (stringEquivJoinSimplex X x) := by
  ext A
  nth_rw 1 [← (stringEquivJoinSimplex X).apply_symm_apply A]
  nth_rw 2 [← (stringEquivJoinSimplex X).apply_symm_apply A]
  by_cases hx : (stringEquivJoinSimplex X).symm A = x
  · rw [hx, stringSetChain_apply_of_mem (Set.mem_singleton x), indexedJoinBasisVec_apply_self]
  · rw [stringSetChain_apply_of_notMem hx,
      indexedJoinBasisVec_apply_of_ne ((stringEquivJoinSimplex X).injective.ne (Ne.symm hx))]

/-- The indicator-chain map `stringSetChain` is injective. -/
theorem stringSetChain_injective : Function.Injective (stringSetChain (X := X)) := by
  intro W₁ W₂ h
  ext x
  rw [← stringSetChain_apply_eq_one_iff (X := X), h, stringSetChain_apply_eq_one_iff]

@[simp, grind =]
theorem stringSetChain_eq_zero_iff {W : Set ((i : Fin n) → X i)} :
    stringSetChain W = 0 ↔ W = ∅ := by
  rw [← stringSetChain_empty (X := X), stringSetChain_injective.eq_iff]

theorem stringSetChain_ne_zero_iff {W : Set ((i : Fin n) → X i)} :
    stringSetChain W ≠ 0 ↔ W.Nonempty := by
  rw [ne_eq, stringSetChain_eq_zero_iff, Set.nonempty_iff_ne_empty]

/-- For `W ⊆ T`, `stringSetChain W` belongs to the `ZMod 2`-span of `{v_x : x ∈ T}`. -/
theorem stringSetChain_mem_span {W T : Set ((i : Fin n) → X i)} (hWT : W ⊆ T) :
    stringSetChain W ∈
      Submodule.span (ZMod 2) ((fun x ↦ joinBasisVec (stringEquivJoinSimplex X x)) '' T) := by
  rw [stringSetChain_def]
  exact sum_mem fun x hx ↦ Submodule.subset_span ⟨x, hWT ((Set.Finite.mem_toFinset _).mp hx), rfl⟩

/-- A top-dimensional chain belongs to $\mathrm{span}_{\mathrm{GF}(2)}\{v_x : x \in T\}$ if and
only if it equals `stringSetChain W` for some subset `W ⊆ T`. -/
theorem mem_span_joinBasisVec_image_iff {T : Set ((i : Fin n) → X i)} {v : JoinChain X n} :
    v ∈ Submodule.span (ZMod 2) ((fun x ↦ joinBasisVec (stringEquivJoinSimplex X x)) '' T) ↔
      ∃ W ⊆ T, v = stringSetChain W := by
  constructor
  · intro hv
    have hv_outside : ∀ x : (i : Fin n) → X i, x ∉ T → v (stringEquivJoinSimplex X x) = 0 := by
      intro x hxT
      have hle :
          Submodule.span (ZMod 2) ((fun y ↦ joinBasisVec (stringEquivJoinSimplex X y)) '' T) ≤
            LinearMap.ker (evalChainAt (stringEquivJoinSimplex X x)) := by
        rw [Submodule.span_le]
        rintro _ ⟨y, hyT, rfl⟩
        exact indexedJoinBasisVec_apply_of_ne
          ((stringEquivJoinSimplex X).injective.ne fun h ↦ hxT (h ▸ hyT))
      exact hle hv
    let W : Set ((i : Fin n) → X i) := {x | v (stringEquivJoinSimplex X x) ≠ 0}
    refine ⟨W, fun x hx ↦ by_contra fun hxT ↦ hx (hv_outside x hxT), ?_⟩
    ext A
    rw [← (stringEquivJoinSimplex X).apply_symm_apply A]
    by_cases hxW : (stringEquivJoinSimplex X).symm A ∈ W
    · rw [zmod2_ne_zero_iff_eq_one.mp hxW, stringSetChain_apply_of_mem hxW]
    · rw [not_ne_iff.mp hxW, stringSetChain_apply_of_notMem hxW]
  · rintro ⟨W, hWT, rfl⟩
    exact stringSetChain_mem_span hWT

/-- The $\mathrm{GF}(2)$-dimension of $\mathrm{span}_{\mathrm{GF}(2)}\{v_x : x \in T\}$ equals
`T.ncard`. -/
theorem finrank_span_joinBasisVec_image (T : Set ((i : Fin n) → X i)) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ((fun x ↦ joinBasisVec (stringEquivJoinSimplex X x)) '' T)) =
      T.ncard := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let b : T → JoinChain X n := fun x ↦ joinBasisVec (stringEquivJoinSimplex X x.1)
  have hb_lin : LinearIndependent (ZMod 2) b := by
    have hbasis : LinearIndependent (ZMod 2)
        (Finsupp.basisSingleOne : Module.Basis (JoinSimplex X n) (ZMod 2) (JoinChain X n)) :=
      Finsupp.basisSingleOne.linearIndependent
    have hinj : Function.Injective (fun x : T ↦ stringEquivJoinSimplex X x.1) :=
      (stringEquivJoinSimplex X).injective.comp Subtype.val_injective
    simpa [b, indexedJoinBasisVec_def, Function.comp_def] using hbasis.comp _ hinj
  have hrange : Set.range b = (fun x ↦ joinBasisVec (stringEquivJoinSimplex X x)) '' T := by
    ext v; simp [b]
  rw [← hrange, finrank_span_eq_card hb_lin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The boundary of `stringSetChain W` expands as $\sum_{x \in W} \partial_n(v_x)$. -/
theorem joinBoundary_stringSetChain_eq_sum (W : Set ((i : Fin n) → X i)) :
    joinBoundary X n (stringSetChain W) =
      ∑ x ∈ (Set.toFinite W).toFinset,
        joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x)) := by
  rw [stringSetChain_def, map_sum]

/-- Evaluating $\partial_{m+1}(\mathrm{stringSetChain}\;W)$ at the codimension-one simplex
`eraseCoordSimplex x i` yields the modulo-$2$ count of strings in $W$ agreeing with $x$ outside
coordinate $i$. -/
theorem joinBoundary_succ_stringSetChain_apply_eraseCoordSimplex {m : ℕ}
    {X : Fin (m + 1) → Type*} [∀ i, Finite (X i)]
    (W : Set ((j : Fin (m + 1)) → X j)) (x : (j : Fin (m + 1)) → X j) (i : Fin (m + 1)) :
    joinBoundary X (m + 1) (stringSetChain W) (eraseCoordSimplex x i) =
      ({x' ∈ W | ∀ j : Fin (m + 1), j ≠ i → x' j = x j}.ncard : ZMod 2) := by
  rw [indexedJoinBoundary_succ_apply_eq_ncard]
  congr 1
  have himg :
      {A : JoinSimplex X (m + 1) |
          stringSetChain W A ≠ 0 ∧ (eraseCoordSimplex x i).1 ⊆ A.1} =
        (stringEquivJoinSimplex X) ''
          {x' ∈ W | ∀ j : Fin (m + 1), j ≠ i → x' j = x j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hne, hsub⟩
      refine ⟨(stringEquivJoinSimplex X).symm A, ?_, (stringEquivJoinSimplex X).apply_symm_apply A⟩
      have hA : A = stringEquivJoinSimplex X ((stringEquivJoinSimplex X).symm A) :=
        ((stringEquivJoinSimplex X).apply_symm_apply A).symm
      rw [hA, ne_eq, stringSetChain_apply_eq_zero_iff, not_not] at hne
      rw [hA, eraseCoordIndexedJoinSimplex_subset_piEquiv_iff] at hsub
      exact ⟨hne, hsub⟩
    · rintro ⟨x', ⟨hx'W, hsame⟩, rfl⟩
      rw [ne_eq, stringSetChain_apply_eq_zero_iff, not_not,
        eraseCoordIndexedJoinSimplex_subset_piEquiv_iff]
      exact ⟨hx'W, hsame⟩
  rw [himg, Set.ncard_image_of_injective _ (stringEquivJoinSimplex X).injective]

/-- For a set of strings `W`, the indicator chain `stringSetChain W` lies in
`ker (joinBoundary X n)` if and only if `W` is odd-well-connected. -/
theorem joinBoundary_stringSetChain_eq_zero_iff (W : Set ((i : Fin n) → X i)) :
    joinBoundary X n (stringSetChain W) = 0 ↔ IsOddWellConnected W := by
  rw [isOddWellConnected_def]
  rcases n with _ | m
  · simp only [joinBoundary_zero, LinearMap.zero_apply, true_iff]
    exact fun _ _ i ↦ Fin.elim0 i
  · constructor
    · intro hzero x hx i
      have heval : joinBoundary X (m + 1) (stringSetChain W) (eraseCoordSimplex x i) = 0 := by
        rw [hzero]; rfl
      rwa [joinBoundary_succ_stringSetChain_apply_eraseCoordSimplex,
        ZMod.natCast_eq_zero_iff_even, even_ncard_sameExcept_iff_odd_coordNeighbors hx] at heval
    · intro hodd
      ext B
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hex : ∃ x ∈ W, B.1 ⊆ (stringEquivJoinSimplex X x).1
      · obtain ⟨x, hxW, hsub⟩ := hex
        obtain ⟨i, rfl⟩ := subset_piEquiv_iff_exists_eraseCoordIndexedJoinSimplex.mp hsub
        rw [joinBoundary_succ_stringSetChain_apply_eraseCoordSimplex,
          ZMod.natCast_eq_zero_iff_even, even_ncard_sameExcept_iff_odd_coordNeighbors hxW]
        exact hodd x hxW i
      · rw [indexedJoinBoundary_succ_apply_eq_ncard]
        have hempty :
            {A : JoinSimplex X (m + 1) | stringSetChain W A ≠ 0 ∧ B.1 ⊆ A.1} = ∅ := by
          ext A
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hne hsub
          exact hex ⟨(stringEquivJoinSimplex X).symm A,
            mem_support_stringSetChain_iff.mp (Finsupp.mem_support_iff.mpr hne),
            by simpa using hsub⟩
        rw [hempty, Set.ncard_empty, Nat.cast_zero]

/-- Over $\mathrm{GF}(2)$, the family $(\partial_n v_x)_{x \in T}$ is linearly independent if and
only if no nonempty subset $W \subseteq T$ satisfies $\partial_n(\mathrm{stringSetChain}\;W) = 0$.
-/
theorem linearIndepOn_joinBoundary_iff (T : Set ((i : Fin n) → X i)) :
    LinearIndepOn (ZMod 2)
        (fun x ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x))) T ↔
      ∀ W ⊆ T, joinBoundary X n (stringSetChain W) = 0 → W = ∅ := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  rw [LinearIndepOn, linearIndependent_iff]
  constructor
  · intro hlin W hWT hzero
    let l : T →₀ ZMod 2 :=
      Finsupp.onFinset Finset.univ (fun x : T ↦ if x.1 ∈ W then 1 else 0)
        (fun _ _ ↦ Finset.mem_univ _)
    have hl_comb :
        Finsupp.linearCombination (ZMod 2)
          (fun x : T ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1))) l =
          joinBoundary X n (stringSetChain W) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, joinBoundary_stringSetChain_eq_sum]
      have hsupp : l.support = Finset.univ.filter (fun x : T ↦ x.1 ∈ W) := by ext x; simp [l]
      rw [hsupp]
      refine Finset.sum_bij (fun (x : T) _ ↦ x.1)
        (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hWT ((Set.Finite.mem_toFinset _).mp hy)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).mp hy⟩, rfl⟩)
        fun x hx ↦ ?_
      have hxW : x.1 ∈ W := (Finset.mem_filter.mp hx).2
      have hlx : l x = 1 := by simp [l, hxW]
      rw [hlx, one_smul]
    have hl0 : l = 0 := hlin l (hl_comb.trans hzero)
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hyW
    have hly : l ⟨y, hWT hyW⟩ = 0 := by rw [hl0]; rfl
    simp [l, hyW] at hly
  · intro htriv l hl
    let W : Set ((i : Fin n) → X i) := {y | ∃ hy : y ∈ T, l ⟨y, hy⟩ ≠ 0}
    have hWT : W ⊆ T := fun _ ⟨hy, _⟩ ↦ hy
    have hl_comb :
        joinBoundary X n (stringSetChain W) =
          Finsupp.linearCombination (ZMod 2)
            (fun x : T ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1))) l := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, joinBoundary_stringSetChain_eq_sum]
      refine Finset.sum_bij (fun y hy ↦ (⟨y, hWT ((Set.Finite.mem_toFinset _).mp hy)⟩ : T))
        (fun y hy ↦ Finsupp.mem_support_iff.mpr ((Set.Finite.mem_toFinset _).mp hy).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr ⟨x.2, Finsupp.mem_support_iff.mp hx⟩,
          Subtype.ext rfl⟩)
        fun y hy ↦ ?_
      obtain ⟨hyT, hne⟩ := (Set.Finite.mem_toFinset _).mp hy
      rw [zmod2_ne_zero_iff_eq_one.mp hne, one_smul]
    have hW_empty : W = ∅ := htriv W hWT (hl_comb.trans hl)
    ext x
    by_contra hne
    have hxW : x.1 ∈ W := ⟨x.2, hne⟩
    rw [hW_empty] at hxW
    exact hxW

end StringSetChain

end Papers.arxiv_2102_10704
