module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.BilinearStructure
public import Papers.arxiv_2101_09597.Defs
public import Papers.arxiv_2101_09597.ExamplesCharTwo
public import Papers.arxiv_2101_09597.Preparations

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09597.GraphTheory

/-!
# Almost Orthogonal Subsets over $\mathbb{F}_2$ (Section 6 and Theorem 2.2)

This module formalizes Section 6 and Theorem 2.2 (`thm:q2even`) of `arXiv:2101.09597` (Ali
Mohammadi and Giorgis Petridis, *Almost orthogonal subsets of vector spaces over finite fields*),
all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.two_mul_card_selfOrthNeigh_le`: Lemma 6.1 (`lem:Rv`), proving
  $2 |R_{\bm{v}}| \le |V_{\bm{v}}|$ over $\mathbb{F}_2$.
* `Papers.arxiv_2101_09597.card_nonOrthNeigh_zmod_two_le_of_dim_le`,
  `Papers.arxiv_2101_09597.card_nonOrthNeigh_dotProductForm_zmod_two_le`, and
  `Papers.arxiv_2101_09597.card_nonOrthNeigh_blockHyperbolic_zmod_two_le`: Lemma 6.2 (`lem:Sv`)
  and parameterized neighbourhood upper bounds over $\mathbb{F}_2$.
* `Papers.arxiv_2101_09597.card_le_blockHyperbolic_zmod_two`: Proposition 6.3 (`prop:Hy`),
  proving $|S| \le 2^{m + 1} - 2$ for $m \ge 1$ and $\mathcal{H}_m$.
* `Papers.arxiv_2101_09597.card_le_dotProductForm_zmod_two_of_forall_selfOrth`: Proposition 6.4
  (`prop:q2evenI`), covering subsets consisting entirely of self-orthogonal vectors.
* `Papers.arxiv_2101_09597.card_le_weak_zmod_two`: Lemma 6.5 (`lem:weak`), giving weak global
  upper bounds for arbitrary non-degenerate symmetric bilinear forms over $\mathbb{F}_2$.
* `Papers.arxiv_2101_09597.prop6_even_step_counterexample`,
  `Papers.arxiv_2101_09597.prop6_odd_step_counterexample`, and
  `Papers.arxiv_2101_09597.card_le_dotProductForm_zmod_two_of_exists_nonSelfOrth`: proof-step
  errata counterexamples and repaired proof of Proposition 6.6 (`prop:q2evenII`).
* `Papers.arxiv_2101_09597.card_le_dotProductForm_zmod_two`,
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_dotProductForm_zmod_two_eq`, and
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_blockHyperbolic_zmod_two_eq`: Theorem 2.2
  (`thm:q2even`) and exact values of $\mathcal{S}_{3,2}(2, n, \mathcal{B})$.

## Source correspondence

* Section 2 (`main.tex` lines 286–306): Theorem 2.2 `` and exact formulas for
  $\mathcal{S}_{3,2}(2, n, \mathcal{B})$.
* Section 6 (`main.tex` lines 979–1214): ``, ``, ``,
  ``, ``, and ``.

## Formalization Notes

* Proposition 6.6 (`main.tex` lines 1158–1167, even $n$): line 1160 states
  $2^{\lfloor (n - 1 - t)/2 \rfloor - 1} + t \le 2^{n/2 - 2} + 1$, which fails already at
  $n = 6, t = 2$ (and at $n = 12, t = 2$; sharp maximum for even $n \ge 10$ is
  $2^{n/2 - 2} + 2$), and line 1166 states $2^{n/2 - 2} \ge (n - 2)(n - 1)/2$ for $n \ge 18$,
  which fails at $n = 18$ ($128 < 136$). Certified by `prop6_even_step_counterexample`; repaired
  at $n = 18$ using $R(3, 16) \le 127$ (`cliqueRamsey_three_sixteen_le`) and for even
  $n \ge 20$ using $2^{n/2 - 2} \ge (n - 2)(n - 1)/2 + 1$.
* Proposition 6.6 (`main.tex` lines 1181–1184, odd $n$): line 1183 claims
  $|S_{\bm{z}}| = |S_{\bm{z}} \cap S_{\bm{x}\bm{y}}| \le 1 + 2^{(n-1)/2 - 2}$ when
  $R_{\bm{x}}, R_{\bm{y}}, R_{\bm{z}}$ are pairwise disjoint, which fails when $T_{\bm{z}}$
  meets $S_{\bm{x}} \cup S_{\bm{y}}$ (already in $\mathbb{F}_2^7$, certified by
  `prop6_odd_step_counterexample`). Repaired using $\dim V_{\bm{z}} \le (n - 3)/2$ from
  `dim_selfOrthSpan_le_pred_of_orth_pair`, yielding $|S_{\bm{z}}| \le 2^{(n-1)/2 - 2} + 3$ for
  all odd $n \ge 11$.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)

/-! ### Characteristic-$2$ linear-algebra and isometry-transfer helpers -/

section CharTwoHelpers

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact absurd rfl hx; rfl]

private lemma pow_two_shifts (k : ℕ) :
    2 ^ (k + 1) = 2 * 2 ^ k ∧ 2 ^ (k + 2) = 4 * 2 ^ k ∧ 2 ^ (k + 3) = 8 * 2 ^ k := by
  refine ⟨by rw [pow_succ'], by rw [pow_succ', pow_succ']; ring,
    by rw [pow_succ', pow_succ', pow_succ']; ring⟩

private lemma eq_zero_of_three_nonOrth {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {u v w : V} (hu : u ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hBuv : B u v ≠ 0)
    (hBuw : B u w ≠ 0) : B v w = 0 := by
  classical
  by_contra hBvw
  obtain ⟨U, hUT, hUcard, hUpair⟩ := (isKLOrthogonal_iff.mp hS).2 {u, v, w} (fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw])
  obtain ⟨p, q, hpq, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have hpT : p ∈ ({u, v, w} : Finset V) := hUT (by simp [hUeq])
  have hqT : q ∈ ({u, v, w} : Finset V) := hUT (by simp [hUeq])
  have hBpq : B p q = 0 := hUpair (by simp [hUeq]) (by simp [hUeq]) hpq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpT hqT
  rcases hpT with rfl | rfl | rfl <;> rcases hqT with rfl | rfl | rfl <;>
    first | exact hpq rfl | exact hBuv hBpq | exact hBuw hBpq | exact hBvw hBpq |
      exact hBuv (by rwa [hBsymm.eq]) | exact hBuw (by rwa [hBsymm.eq]) |
      exact hBvw (by rwa [hBsymm.eq])

private lemma linearIndependent_pair_of_ne_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) :
    LinearIndependent (ZMod 2) ![v, w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1
  · fin_cases i <;> assumption
  · simp only [h0, h1, zero_smul, one_smul, zero_add, Matrix.cons_val_zero] at hc
    exact absurd hc hw
  · simp only [h0, h1, zero_smul, one_smul, add_zero, Matrix.cons_val_zero] at hc
    exact absurd hc hv
  · exfalso; simp only [h0, h1, one_smul, Matrix.cons_val_zero] at hc
    have hww : w + w = 0 := by
      rw [← one_smul (ZMod 2) w, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    exact hvw (by rw [← add_zero v, ← hww, ← add_assoc, hc, zero_add])

private lemma two_dim_third_eq_add_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hdim : Module.finrank (ZMod 2) V = 2) {a b z : V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hz : z ≠ 0) (hza : z ≠ a) (hzb : z ≠ b) :
    z = a + b := by
  have hli := linearIndependent_pair_of_ne_zmod_two ha hb hab
  have hspan : Submodule.span (ZMod 2) (Set.range ![a, b]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])
  have hz_mem : z ∈ Submodule.span (ZMod 2) (Set.range ![a, b]) := hspan.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem; obtain ⟨c, hc⟩ := hz_mem
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1 <;> simp only [h0, h1, zero_smul, one_smul,
      zero_add, add_zero] at hc
  exacts [absurd hc.symm hz, absurd hc.symm hzb, absurd hc.symm hza, hc.symm]

private lemma card_le_two_pow_half_sub_one_of_isOrthogonalSet_of_forall_selfOrth {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {B : BilinForm (ZMod 2) V}
    (hBnd : B.Nondegenerate) {S : Finset V} (hS : IsOrthogonalSet B (S : Set V))
    (hself : ∀ v ∈ S, B v v = 0) :
    S.card ≤ 2 ^ (Module.finrank (ZMod 2) V / 2) - 1 := by
  classical
  obtain ⟨hne0, -⟩ := isOrthogonalSet_iff.mp hS
  obtain ⟨W, -, -, hsub, -, h2dim⟩ := orthogonalSet_structure hBnd hS
  have hTempty : nonSelfOrthSubset B S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (mem_nonSelfOrthSubset_iff.mp hx).2 (hself x (mem_nonSelfOrthSubset_iff.mp hx).1)
  rw [hTempty, Finset.card_empty, add_zero] at h2dim
  have _ : Finite V := Module.finite_of_finite (ZMod 2)
  let _ : Fintype W := Fintype.ofFinite W
  let emb : ↥S ↪ W := ⟨fun x ↦ ⟨x.1, (hsub x.2).resolve_right (by simp [hTempty])⟩,
    fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : W → V) h)⟩
  have hsub_er : S.attach.map emb ⊆ Finset.univ.erase 0 := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun h ↦ by
      obtain ⟨x, -, hx0⟩ := Finset.mem_map.mp (h ▸ hu)
      exact hne0 x.1 x.2 (congr_arg Subtype.val hx0), Finset.mem_univ u⟩
  have hle := Finset.card_le_card hsub_er
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, Finset.card_map,
    Finset.card_attach] at hle
  have hpow : 2 ^ Module.finrank (ZMod 2) W ≤ 2 ^ (Module.finrank (ZMod 2) V / 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma exists_finset_subsetOrthogonal_singleton {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] (B : BilinForm F V) {A : Finset V} {z : V}
    (hAz : ∀ x ∈ A, B x z = 0) :
    ∃ A' : Finset (subsetOrthogonal B ({z} : Set V)),
      A'.card = A.card ∧ A'.map (Function.Embedding.subtype _) = A ∧
      ∀ {k l : ℕ}, IsKLOrthogonal B k l (A : Set V) →
        IsKLOrthogonal (B.restrict (subsetOrthogonal B ({z} : Set V))) k l
          (A' : Set (subsetOrthogonal B ({z} : Set V))) := by
  let U := subsetOrthogonal B ({z} : Set V)
  have hmemU : ∀ x : ↥A, x.1 ∈ U := fun x ↦
    mem_subsetOrthogonal_iff.mpr fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hAz x.1 x.2
  let A' : Finset U := A.attach.map ⟨fun x ↦ ⟨x.1, hmemU x⟩,
    fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : U → V) h)⟩
  have hmap : A'.map (Function.Embedding.subtype _) = A := by
    ext v; simp only [A', Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.subtype_apply]
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2,
      fun hv ↦ ⟨⟨v, hmemU ⟨v, hv⟩⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩⟩
  refine ⟨A', by simp [A'], hmap, fun {k l} hA ↦ ?_⟩
  classical
  obtain ⟨hne0, hkl⟩ := isKLOrthogonal_iff.mp hA
  refine isKLOrthogonal_iff.mpr ⟨fun u hu hu0 ↦
    hne0 u.1 (hmap ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩) (congr_arg Subtype.val hu0),
    fun T hTA' hTcard ↦ ?_⟩
  obtain ⟨W_V, hWT, hWcard, hWpair⟩ := hkl (T.map (Function.Embedding.subtype (· ∈ U)))
    (fun v hv ↦ by
      obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact hmap ▸ Finset.mem_map.mpr ⟨u, hTA' huT, rfl⟩) (by simp [hTcard])
  let W : Finset U := T.filter fun u ↦ u.1 ∈ W_V
  have hW_map : W.map (Function.Embedding.subtype _) = W_V := by
    ext v; simp only [W, Finset.mem_map, Finset.mem_filter, Function.Embedding.subtype_apply]
    exact ⟨by rintro ⟨_, ⟨-, huW⟩, rfl⟩; exact huW, fun hvW ↦ by
      obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp (hWT hvW); exact ⟨u, ⟨huT, hvW⟩, rfl⟩⟩
  exact ⟨W, Finset.filter_subset _ T, by
    rw [← Finset.card_map (Function.Embedding.subtype _), hW_map, hWcard],
    fun u₁ hu₁ u₂ hu₂ hu12 ↦ hWpair (Finset.mem_filter.mp hu₁).2
      (Finset.mem_filter.mp hu₂).2 (Subtype.coe_ne_coe.mpr hu12)⟩

private lemma exists_finset_subset_map_isometry {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂] {B₁ : BilinForm (ZMod 2) V₁}
    {B₂ : BilinForm (ZMod 2) V₂} (e : B₁.IsometryEquiv B₂) (S : Finset V₁) :
    let S' : Finset V₂ := S.map e.toLinearEquiv.toEmbedding
    S'.card = S.card ∧
      (IsKLOrthogonal B₁ 3 2 (S : Set V₁) → IsKLOrthogonal B₂ 3 2 (S' : Set V₂)) ∧
      ((∀ x ∈ S, B₁ x x = 0) → ∀ y ∈ S', B₂ y y = 0) := by
  dsimp only
  refine ⟨Finset.card_map _, fun hS ↦ (isKLOrthogonal_map_iff_of_isometryEquiv e).mpr hS,
    fun hself y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change B₂ (e x) (e x) = 0; rw [e.map_app]; exact hself x hx

end CharTwoHelpers

/-! ### Lemma 6.1: Bound on $R_{\bm{v}}$ (``) -/

section LemmaRv

/-- Lemma 6.1 (``, `main.tex` lines 986–989): for any bilinear form $B$ over
$\mathbb{F}_2$, finite subset $S$, and $v$, $2 |R_{\bm{v}}| \le |V_{\bm{v}}| =
2^{\dim V_{\bm{v}}}$. -/
theorem two_mul_card_selfOrthNeigh_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : BilinForm (ZMod 2) V) (S : Finset V) (v : V) :
    2 * (selfOrthNeigh B S v).card ≤ 2 ^ Module.finrank (ZMod 2) (selfOrthSpan B S v) := by
  classical
  have _ : Finite V := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (selfOrthSpan B S v) := Fintype.ofFinite _
  rcases (selfOrthNeigh B S v).eq_empty_or_nonempty with hRempty | ⟨r₀, hr₀⟩
  · simp [hRempty]
  · have hmem : ∀ r : ↥(selfOrthNeigh B S v), r.1 ∈ selfOrthSpan B S v := fun r ↦ by
      rw [selfOrthSpan_def]; exact Submodule.subset_span r.2
    have hr₀_mem : r₀ ∈ selfOrthSpan B S v := by
      rw [selfOrthSpan_def]; exact Submodule.subset_span hr₀
    let A₁ : Finset (selfOrthSpan B S v) := (selfOrthNeigh B S v).attach.map
      ⟨fun r ↦ ⟨r.1, hmem r⟩,
        fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : selfOrthSpan B S v → V) h)⟩
    let A₂ : Finset (selfOrthSpan B S v) := (selfOrthNeigh B S v).attach.map
      ⟨fun r ↦ ⟨r₀ + r.1, (selfOrthSpan B S v).add_mem hr₀_mem (hmem r)⟩, fun _ _ h ↦
        Subtype.ext (add_left_cancel (congr_arg (Subtype.val : selfOrthSpan B S v → V) h))⟩
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨r₁, -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨r₂, -, hxeq⟩ := Finset.mem_map.mp hx₂
      have hr₀_one := zmod_two_eq_one_of_ne_zero (mem_selfOrthNeigh_iff.mp hr₀).2.2.1
      have hr₂_one := zmod_two_eq_one_of_ne_zero (mem_selfOrthNeigh_iff.mp r₂.2).2.2.1
      have hsum_zero : B (r₀ + r₂.1) v = 0 := by rw [BilinForm.add_left, hr₀_one, hr₂_one]; rfl
      exact (mem_selfOrthNeigh_iff.mp r₁.2).2.2.1 (congr_arg Subtype.val hxeq ▸ hsum_zero)
    have hcard_union : (A₁ ∪ A₂).card ≤ Fintype.card (selfOrthSpan B S v) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_attach, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2] at hcard_union
    omega

/-- `Fintype.card` version of Lemma 6.1 (``):
$2 |R_{\bm{v}}| \le |V_{\bm{v}}|$. -/
theorem two_mul_card_selfOrthNeigh_le_card {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : BilinForm (ZMod 2) V) (S : Finset V) (v : V)
    [Fintype (selfOrthSpan B S v)] :
    2 * (selfOrthNeigh B S v).card ≤ Fintype.card (selfOrthSpan B S v) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  exact two_mul_card_selfOrthNeigh_le B S v

end LemmaRv

/-! ### Lemma 6.2: Neighbourhood upper bounds (``) -/

section LemmaSv

private lemma card_selfOrthNeigh_le_half_pow {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : BilinForm (ZMod 2) V) (S : Finset V) (v : V) :
    (selfOrthNeigh B S v).card ≤
      if Module.finrank (ZMod 2) (selfOrthSpan B S v) = 0 then 0
      else 2 ^ (Module.finrank (ZMod 2) (selfOrthSpan B S v) - 1) := by
  have h := two_mul_card_selfOrthNeigh_le B S v
  rcases eq_or_ne (Module.finrank (ZMod 2) (selfOrthSpan B S v)) 0 with hd0 | hd0
  · simp only [hd0, ↓reduceIte, pow_zero] at h ⊢; omega
  · simp only [hd0, ↓reduceIte]
    have hpow : 2 ^ Module.finrank (ZMod 2) (selfOrthSpan B S v) =
        2 * 2 ^ (Module.finrank (ZMod 2) (selfOrthSpan B S v) - 1) := by
      conv_lhs => rw [show Module.finrank (ZMod 2) (selfOrthSpan B S v) =
        (Module.finrank (ZMod 2) (selfOrthSpan B S v) - 1) + 1 by omega, pow_succ']
    omega

private lemma half_pow_add_codim_le_max {n d dMax : ℕ} (hd : d ≤ dMax) (h2d : 2 * dMax ≤ n) :
    (if d = 0 then 0 else 2 ^ (d - 1)) + (n - 2 * d) ≤
      max n ((if dMax = 0 then 0 else 2 ^ (dMax - 1)) + (n - 2 * dMax)) := by
  have hmono : ∀ a b : ℕ, 3 ≤ a → a ≤ b → 2 * b ≤ n →
      2 ^ (a - 1) + (n - 2 * a) ≤ 2 ^ (b - 1) + (n - 2 * b) := by
    intro a b ha3 hab h2b; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have h4 : 4 ≤ 2 ^ (a + k - 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ a + k - 1)
      have hpow : 2 ^ (a + (k + 1) - 1) = 2 * 2 ^ (a + k - 1) := by
        rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega, pow_succ']
      omega
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
      exact le_max_of_le_left (by omega)
    · simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      exact le_max_of_le_left (by omega)
  · simp only [show d ≠ 0 by omega, show dMax ≠ 0 by omega, ↓reduceIte]
    exact le_max_of_le_right (hmono d dMax hd3 hd h2d)

/-- Parameterized Lemma 6.2 (``): if $\dim V_{\bm{v}} \le d_{\max}$ with
$2 d_{\max} \le \dim V$, then $|S_{\bm{v}}| \le \max(\dim V, f(d_{\max}) + (\dim V - 2 d_{\max}))$
where $f(0) = 0$ and $f(d) = 2^{d - 1}$ for $d \ge 1$. -/
theorem card_nonOrthNeigh_zmod_two_le_of_dim_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V}
    (hv : v ∈ S) {dMax : ℕ} (hd : Module.finrank (ZMod 2) (selfOrthSpan B S v) ≤ dMax)
    (h2d : 2 * dMax ≤ Module.finrank (ZMod 2) V) :
    (nonOrthNeigh B S v).card ≤
      max (Module.finrank (ZMod 2) V)
        ((if dMax = 0 then 0 else 2 ^ (dMax - 1)) + (Module.finrank (ZMod 2) V - 2 * dMax)) := by
  have hadd := card_nonOrthNeigh_eq_add B S v
  have hR := card_selfOrthNeigh_le_half_pow B S v
  have h2dim := (nonOrthNeigh_structure hBsymm hBnd hS hv).2.2.2.2.2
  have hmono := half_pow_add_codim_le_max hd h2d
  omega

private lemma two_mul_le_two_pow_sub_one {k : ℕ} (hk4 : 4 ≤ k) : 2 * k ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk4
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (4 + (m + 1) - 1) = 2 * 2 ^ (4 + m - 1) := by
      rw [show 4 + (m + 1) - 1 = (4 + m - 1) + 1 by omega, pow_succ']
    omega

/-- General vector-space form of Lemma 6.2 (``, `main.tex` lines 1002–1016):
for any non-degenerate symmetric bilinear form $B$ over $\mathbb{F}_2$ on $V$ of dimension
$n \ge 2$, $|S_{\bm{v}}| \le n$ if $n \le 7$, $1 + 2^{(n-1)/2 - 1}$ if $n \ge 9$ is odd, and
$2^{n/2 - 1}$ if $n \ge 8$ is even. -/
theorem card_nonOrthNeigh_finrank_zmod_two_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hn2 : 2 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hv : v ∈ S) :
    (nonOrthNeigh B S v).card ≤
      if Module.finrank (ZMod 2) V ≤ 7 then Module.finrank (ZMod 2) V
      else if Odd (Module.finrank (ZMod 2) V) then
        1 + 2 ^ ((Module.finrank (ZMod 2) V - 1) / 2 - 1)
      else 2 ^ (Module.finrank (ZMod 2) V / 2 - 1) := by
  set n := Module.finrank (ZMod 2) V
  have h2dim := (nonOrthNeigh_structure hBsymm hBnd hS hv).2.2.2.2.2
  change 2 * Module.finrank (ZMod 2) (selfOrthSpan B S v) + _ ≤ n at h2dim
  have hbound := card_nonOrthNeigh_zmod_two_le_of_dim_le hBsymm hBnd hS hv
    (show Module.finrank (ZMod 2) (selfOrthSpan B S v) ≤ n / 2 by omega) (by omega)
  change (nonOrthNeigh B S v).card ≤ max n ((if n / 2 = 0 then 0 else 2 ^ (n / 2 - 1)) +
    (n - 2 * (n / 2))) at hbound
  simp only [show n / 2 ≠ 0 by omega, ↓reduceIte] at hbound
  by_cases hn7 : n ≤ 7
  · simp only [hn7, ↓reduceIte]
    have hle : 2 ^ (n / 2 - 1) + (n - 2 * (n / 2)) ≤ n := by
      rcases (by omega : n / 2 = 1 ∨ n / 2 = 2 ∨ n / 2 = 3) with h | h | h <;>
        rw [h] <;> norm_num <;> omega
    omega
  · simp only [hn7, ↓reduceIte]
    rcases Nat.even_or_odd n with hev | hod
    · obtain ⟨k, hk⟩ := hev
      have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
      simp only [hne, ↓reduceIte]
      have hle := two_mul_le_two_pow_sub_one (k := k) (by omega)
      rw [show n / 2 = k by omega] at hbound ⊢
      rw [show n - 2 * k = 0 by omega] at hbound; omega
    · obtain ⟨k, hk⟩ := hod
      have hodd : Odd n := ⟨k, hk⟩
      simp only [hodd, ↓reduceIte]
      have hle := two_mul_le_two_pow_sub_one (k := k) (by omega)
      rw [show n / 2 = k by omega, show n - 2 * k = 1 by omega] at hbound
      rw [show (n - 1) / 2 - 1 = k - 1 by omega]; omega

/-- Coordinate form of Lemma 6.2 (``) for `dotProductForm (ZMod 2) n`. -/
theorem card_nonOrthNeigh_dotProductForm_zmod_two_le {n : ℕ} (hn2 : 2 ≤ n)
    {S : Finset (Fin n → ZMod 2)}
    (hS : IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (S : Set (Fin n → ZMod 2)))
    {v : Fin n → ZMod 2} (hv : v ∈ S) :
    (nonOrthNeigh (dotProductForm (ZMod 2) n) S v).card ≤
      if n ≤ 7 then n
      else if Odd n then 1 + 2 ^ ((n - 1) / 2 - 1)
      else 2 ^ (n / 2 - 1) := by
  have h := card_nonOrthNeigh_finrank_zmod_two_le (V := Fin n → ZMod 2)
    (by simpa [Module.finrank_fin_fun] using hn2) (isSymm_dotProductForm n)
    (nondegenerate_dotProductForm (ZMod 2) n) hS hv
  simpa [Module.finrank_fin_fun] using h

/-- General vector-space form of Lemma 6.2 (``) when every element of $S$ is
self-orthogonal (in particular, when $B$ is alternating):
$|S_{\bm{v}}| \le 2^{\lfloor n / 2 \rfloor - 1}$ for all $n \ge 2$. -/
theorem card_nonOrthNeigh_finrank_zmod_two_le_of_forall_selfOrth {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] (hn2 : 2 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) (hself : ∀ x ∈ S, B x x = 0) {v : V} (hv : v ∈ S) :
    (nonOrthNeigh B S v).card ≤ 2 ^ (Module.finrank (ZMod 2) V / 2 - 1) := by
  have hTempty : nonSelfOrthNeigh B S v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (mem_nonSelfOrthNeigh_iff.mp hx).2.2.2 (hself x (mem_nonSelfOrthNeigh_iff.mp hx).1)
  have hadd := card_nonOrthNeigh_eq_add B S v
  have hR := card_selfOrthNeigh_le_half_pow B S v
  have h2dim := (nonOrthNeigh_structure hBsymm hBnd hS hv).2.2.2.2.2
  rw [hTempty, Finset.card_empty, add_zero] at hadd; rw [hadd]
  rcases eq_or_ne (Module.finrank (ZMod 2) (selfOrthSpan B S v)) 0 with hd0 | hd0
  · simp only [hd0, ↓reduceIte] at hR; exact hR.trans (Nat.zero_le _)
  · simp only [hd0, ↓reduceIte] at hR
    exact hR.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Lemma 6.2 (``) for the hyperbolic form
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)` ($m \ge 1$):
$|S_{\bm{v}}| \le 2^{m - 1}$. -/
theorem card_nonOrthNeigh_blockHyperbolic_zmod_two_le {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m) → ZMod 2)}
    (hS : IsKLOrthogonal (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2
      (S : Set (Fin (2 * m) → ZMod 2)))
    {v : Fin (2 * m) → ZMod 2} (hv : v ∈ S) :
    (nonOrthNeigh (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) S v).card ≤
      2 ^ (m - 1) := by
  have h := card_nonOrthNeigh_finrank_zmod_two_le_of_forall_selfOrth (V := Fin (2 * m) → ZMod 2)
    (by simpa [Module.finrank_fin_fun] using show 2 ≤ 2 * m by omega)
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_blockHyperbolic (ZMod 2) m))
    (Matrix.nondegenerate_toBilin'_blockHyperbolic (ZMod 2) m) hS
    (fun x _ ↦ Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m x) hv
  rw [Module.finrank_fin_fun, show 2 * m / 2 = m by omega] at h; exact h

private lemma card_nonOrthNeigh_le_of_even_of_one_le_nonSelfOrth {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hev : Even (Module.finrank (ZMod 2) V)) (hn10 : 10 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hv : v ∈ S)
    (ht : 1 ≤ (nonSelfOrthNeigh B S v).card) :
    (nonOrthNeigh B S v).card ≤ 2 ^ (Module.finrank (ZMod 2) V / 2 - 2) + 2 := by
  set n := Module.finrank (ZMod 2) V
  have h2dim := (nonOrthNeigh_structure hBsymm hBnd hS hv).2.2.2.2.2
  change 2 * Module.finrank (ZMod 2) (selfOrthSpan B S v) + _ ≤ n at h2dim
  obtain ⟨k, hk⟩ := hev; change n = k + k at hk
  have hbound := card_nonOrthNeigh_zmod_two_le_of_dim_le hBsymm hBnd hS hv
    (show Module.finrank (ZMod 2) (selfOrthSpan B S v) ≤ k - 1 by omega) (by omega)
  change (nonOrthNeigh B S v).card ≤ max n ((if k - 1 = 0 then 0 else 2 ^ (k - 1 - 1)) +
    (n - 2 * (k - 1))) at hbound
  have hle := two_mul_le_two_pow_sub_one (k := k - 1) (by omega)
  simp only [show k - 1 ≠ 0 by omega, ↓reduceIte] at hbound
  rw [show k - 1 - 1 = n / 2 - 2 by omega] at hbound hle
  rw [show n - 2 * (k - 1) = 2 by omega] at hbound
  omega

private lemma card_nonOrthNeigh_le_of_odd_of_dim_le {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hod : Odd (Module.finrank (ZMod 2) V)) (hn11 : 11 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hv : v ∈ S)
    (hd_le : Module.finrank (ZMod 2) (selfOrthSpan B S v) ≤
      (Module.finrank (ZMod 2) V - 3) / 2) :
    (nonOrthNeigh B S v).card ≤ 2 ^ ((Module.finrank (ZMod 2) V - 1) / 2 - 2) + 3 := by
  set n := Module.finrank (ZMod 2) V
  obtain ⟨k, hk⟩ := hod; change n = 2 * k + 1 at hk
  have hbound := card_nonOrthNeigh_zmod_two_le_of_dim_le hBsymm hBnd hS hv hd_le (by omega)
  change (nonOrthNeigh B S v).card ≤ max n
    ((if (n - 3) / 2 = 0 then 0 else 2 ^ ((n - 3) / 2 - 1)) + (n - 2 * ((n - 3) / 2))) at hbound
  have hle := two_mul_le_two_pow_sub_one (k := k - 1) (by omega)
  simp only [show (n - 3) / 2 ≠ 0 by omega, ↓reduceIte] at hbound
  rw [show (n - 3) / 2 - 1 = (n - 1) / 2 - 2 by omega, show n - 2 * ((n - 3) / 2) = 3 by omega]
    at hbound
  rw [show k - 1 - 1 = (n - 1) / 2 - 2 by omega] at hle; omega

private lemma card_nonOrthNeigh_le_of_odd_of_two_le_nonSelfOrth {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hod : Odd (Module.finrank (ZMod 2) V)) (hn11 : 11 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hv : v ∈ S)
    (ht : 2 ≤ (nonSelfOrthNeigh B S v).card) :
    (nonOrthNeigh B S v).card ≤ 2 ^ ((Module.finrank (ZMod 2) V - 1) / 2 - 2) + 3 := by
  have h2dim := (nonOrthNeigh_structure hBsymm hBnd hS hv).2.2.2.2.2
  have ⟨k, hk⟩ := hod
  exact card_nonOrthNeigh_le_of_odd_of_dim_le hod hn11 hBsymm hBnd hS hv (by omega)

end LemmaSv

/-! ### Proposition 6.3: Hyperbolic bound over $\mathbb{F}_2$ (``) -/

section PropHy

private lemma card_le_of_forall_self_eq_zero_aux :
    ∀ k : ℕ, 1 ≤ k →
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
      Module.finrank (ZMod 2) V = 2 * k →
      ∀ {B : BilinForm (ZMod 2) V}, B.IsSymm → B.Nondegenerate → (∀ x : V, B x x = 0) →
      ∀ {S : Finset V}, IsKLOrthogonal B 3 2 (S : Set V) →
      S.card ≤ 2 ^ (k + 1) - 2
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, V, _, _, _, hn, B, hBsymm, hBnd, hself, S, hS => by
    classical
    obtain ⟨hne0, -⟩ := isKLOrthogonal_iff.mp hS
    by_cases hex : ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ B v w ≠ 0
    · obtain ⟨v, hvS, w, hwS, hvw, hBvw⟩ := hex
      have hsub : S ⊆ {v, w} := fun z hzS ↦ by
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hzvw := two_dim_third_eq_add_zmod_two hn (hne0 v hvS) (hne0 w hwS) hvw
          (hne0 z hzS) hnot.1 hnot.2
        have hBzv : B z v ≠ 0 := by rwa [hzvw, BilinForm.add_left, hself v, zero_add, hBsymm.eq w v]
        have hBzw : B z w ≠ 0 := by rwa [hzvw, BilinForm.add_left, hself w, add_zero]
        exact hBvw (eq_zero_of_three_nonOrth hBsymm hS hzS hvS hwS hnot.1 hnot.2 hvw hBzv hBzw)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two |>.trans (by norm_num)
    · push Not at hex
      have hSorth : IsOrthogonalSet B (S : Set V) :=
        isOrthogonalSet_iff.mpr ⟨hne0, fun x hx y hy hxy ↦ hex x hx y hy hxy⟩
      have hle := card_le_two_pow_half_sub_one_of_isOrthogonalSet_of_forall_selfOrth hBnd hSorth
        (fun x _ ↦ hself x)
      rw [hn] at hle; norm_num at hle ⊢; omega
  | k + 2, _, V, _, _, _, hn, B, hBsymm, hBnd, hself, S, hS => by
    classical
    obtain ⟨hne0, -⟩ := isKLOrthogonal_iff.mp hS
    by_cases hex : ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ B v w ≠ 0
    · obtain ⟨v, hvS, w, hwS, hvw, hBvw⟩ := hex
      have hli := linearIndependent_pair_of_ne_zmod_two (hne0 v hvS) (hne0 w hwS) hvw
      have hdet : B v w ^ 2 ≠ B v v * B w w := by rw [hself v, zero_mul]; exact pow_ne_zero 2 hBvw
      obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hli hdet
      have hdimU : Module.finrank (ZMod 2) (subsetOrthogonal B ({v, w} : Set V)) = 2 * (k + 1) := by
        have h := finrank_subsetOrthogonal_pair hBsymm hBnd hli; omega
      obtain ⟨S', hS'_card, -, hS'_kl⟩ := exists_finset_subsetOrthogonal_of_pairOrthSubset B S v w
      have hih := card_le_of_forall_self_eq_zero_aux (k + 1) (by omega) hdimU hsymmU hndU
        (fun x ↦ hself x.1) (hS'_kl hS)
      rw [hS'_card] at hih
      have hN : ∀ {u}, u ∈ S → (nonOrthNeigh B S u).card ≤ 2 ^ (k + 1) := fun hu ↦ by
        have h := card_nonOrthNeigh_finrank_zmod_two_le_of_forall_selfOrth
          (by omega : 2 ≤ Module.finrank (ZMod 2) V) hBsymm hBnd hS (fun x _ ↦ hself x) hu
        rwa [hn, show 2 * (k + 2) / 2 - 1 = k + 1 by omega] at h
      have hSv := hN hvS; have hSw := hN hwS
      have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hvw hBvw
      obtain ⟨hp1, hp2, -⟩ := pow_two_shifts (k + 1)
      have hpos := Nat.one_le_pow (k + 1) 2 (by omega)
      rw [show k + 2 + 1 = k + 1 + 2 by omega]; omega
    · push Not at hex
      have hSorth : IsOrthogonalSet B (S : Set V) :=
        isOrthogonalSet_iff.mpr ⟨hne0, fun x hx y hy hxy ↦ hex x hx y hy hxy⟩
      have hle := card_le_two_pow_half_sub_one_of_isOrthogonalSet_of_forall_selfOrth hBnd hSorth
        (fun x _ ↦ hself x)
      rw [hn, show 2 * (k + 2) / 2 = k + 2 by omega] at hle
      have hp1 := (pow_two_shifts (k + 2)).1
      have hpos := Nat.one_le_pow (k + 2) 2 (by omega); omega

/-- General vector-space form of Proposition 6.3 (``): over $\mathbb{F}_2$, if
$\dim V = n \ge 2$ is even and $B$ is alternating and non-degenerate, then any
$(3, 2)$-orthogonal set $S \subseteq V$ satisfies $|S| \le 2^{n/2 + 1} - 2$. -/
theorem card_le_finrank_of_forall_self_eq_zero_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] (hev : Even (Module.finrank (ZMod 2) V))
    (hn2 : 2 ≤ Module.finrank (ZMod 2) V) {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (hself : ∀ x : V, B x x = 0) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 ^ (Module.finrank (ZMod 2) V / 2 + 1) - 2 := by
  obtain ⟨k, hk⟩ := hev
  have h := card_le_of_forall_self_eq_zero_aux k (by omega)
    (show Module.finrank (ZMod 2) V = 2 * k by omega) hBsymm hBnd hself hS
  rwa [show Module.finrank (ZMod 2) V / 2 = k by omega]

/-- Proposition 6.3 (``, `main.tex` lines 1034–1040): for $m \ge 1$, every
$(3, 2)$-orthogonal subset $S \subseteq \mathbb{F}_2^{2m}$ with respect to
`Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)` satisfies $|S| \le 2^{m + 1} - 2$. -/
theorem card_le_blockHyperbolic_zmod_two {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (2 * m) → ZMod 2)}
    (hS : IsKLOrthogonal (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2
      (S : Set (Fin (2 * m) → ZMod 2))) :
    S.card ≤ 2 ^ (m + 1) - 2 := by
  have h := card_le_finrank_of_forall_self_eq_zero_zmod_two (V := Fin (2 * m) → ZMod 2)
    (by rw [Module.finrank_fin_fun]; exact ⟨m, by omega⟩)
    (by rw [Module.finrank_fin_fun]; omega)
    (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_blockHyperbolic (ZMod 2) m))
    (Matrix.nondegenerate_toBilin'_blockHyperbolic (ZMod 2) m)
    (Matrix.isAlt_toBilin'_blockHyperbolic CharTwo.two_eq_zero m) hS
  rw [Module.finrank_fin_fun, show 2 * m / 2 = m by omega] at h; exact h

end PropHy

/-! ### Proposition 6.4: Purely self-orthogonal subsets (``) -/

section PropQ2EvenI

/-- Proposition 6.4 (``, `main.tex` lines 1058–1067): for $n \ge 1$, any
$(3, 2)$-orthogonal subset $S \subseteq \mathbb{F}_2^n$ with respect to
`dotProductForm (ZMod 2) n` consisting entirely of self-orthogonal vectors satisfies
$|S| \le 2^{(n+1)/2} - 2$ when $n$ is odd and $|S| \le 2^{n/2 + 1} - 3$ when $n$ is even. -/
theorem card_le_dotProductForm_zmod_two_of_forall_selfOrth :
    ∀ n : ℕ, 1 ≤ n →
      ∀ {S : Finset (Fin n → ZMod 2)},
      IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (S : Set (Fin n → ZMod 2)) →
      (∀ v ∈ S, dotProductForm (ZMod 2) n v v = 0) →
      S.card ≤ if Odd n then 2 ^ ((n + 1) / 2) - 2 else 2 ^ (n / 2 + 1) - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 S hS hself
    classical
    obtain ⟨hne0, -⟩ := isKLOrthogonal_iff.mp hS
    match n with
    | 0 => omega
    | 1 =>
      have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have hvv := hself v hv; rw [dotProductForm_apply, Fin.sum_univ_one] at hvv
        have hv0 : v 0 = 0 := by rcases zmod_two_eq_zero_or_one (v 0) with h | h <;> simp_all
        exact hne0 v hv (funext fun i ↦ by fin_cases i; exact hv0)
      simp [hSempty]
    | 2 =>
      have hsub : S ⊆ {![1, 1]} := fun v hv ↦ Finset.mem_singleton.mpr <| by
        have hv0 := hne0 v hv; have hvv := hself v hv
        rw [dotProductForm_apply, Fin.sum_univ_two] at hvv
        rcases zmod_two_eq_zero_or_one (v 0) with h0 | h0 <;>
          rcases zmod_two_eq_zero_or_one (v 1) with h1 | h1
        · exact absurd (funext fun j ↦ by fin_cases j <;> assumption) hv0
        · exfalso; rw [h0, h1] at hvv; revert hvv; decide
        · exfalso; rw [h0, h1] at hvv; revert hvv; decide
        · ext i; fin_cases i <;> assumption
      exact (Finset.card_le_card hsub).trans (by decide)
    | n + 3 =>
      let B := dotProductForm (ZMod 2) (n + 3)
      have hBsymm : B.IsSymm := isSymm_dotProductForm (n + 3)
      have hBnd : B.Nondegenerate := nondegenerate_dotProductForm (ZMod 2) (n + 3)
      by_cases hex : ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ B v w ≠ 0
      · obtain ⟨v, hvS, w, hwS, hvw, hBvw⟩ := hex
        have hli := linearIndependent_pair_of_ne_zmod_two (hne0 v hvS) (hne0 w hwS) hvw
        have hva : B v v = 0 := hself v hvS; have hwc : B w w = 0 := hself w hwS
        have hdet : B v w ^ 2 ≠ B v v * B w w := by rw [hwc, mul_zero]; exact pow_ne_zero 2 hBvw
        obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hli hdet
        have hdimU : Module.finrank (ZMod 2) (subsetOrthogonal B ({v, w} : Set _)) = n + 1 := by
          have h := finrank_subsetOrthogonal_pair hBsymm hBnd hli
          rw [Module.finrank_fin_fun] at h; omega
        obtain ⟨S', hS'_card, hS'_map, hS'_kl⟩ :=
          exists_finset_subsetOrthogonal_of_pairOrthSubset B S v w
        have hS'_self : ∀ u ∈ S', (B.restrict (subsetOrthogonal B ({v, w} : Set _))) u u = 0 :=
          fun u hu ↦ hself u.1 (mem_pairOrthSubset_iff.mp (hS'_map ▸ Finset.mem_map.mpr
            ⟨u, hu, rfl⟩)).1
        have hN : ∀ {u}, u ∈ S → (nonOrthNeigh B S u).card ≤ 2 ^ ((n + 3) / 2 - 1) := fun hu ↦ by
          have h := card_nonOrthNeigh_finrank_zmod_two_le_of_forall_selfOrth
            (by rw [Module.finrank_fin_fun]; omega) hBsymm hBnd hS hself hu
          rwa [Module.finrank_fin_fun] at h
        have hSv := hN hvS; have hSw := hN hwS
        have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hvw hBvw
        rcases Nat.even_or_odd (n + 3) with hev | hod
        · have ⟨k, hk⟩ := hev; have hev_sub : Even (n + 1) := ⟨k - 1, by omega⟩
          obtain ⟨eU⟩ := (equivalent_dotProductForm_iff_restrict_subsetOrthogonal_pair hev
            (by omega : 4 ≤ n + 3) hBsymm hBnd hli hBvw hva hwc).mp (BilinForm.Equivalent.refl B)
          have hS'' := exists_finset_subset_map_isometry eU S'
          have hih := ih (n + 1) (by omega) (by omega) (hS''.2.1 (hS'_kl hS)) (hS''.2.2 hS'_self)
          have hne_sub : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev_sub
          have hne_n : ¬ Odd (n + 3) := Nat.not_odd_iff_even.mpr hev
          simp only [hne_sub, ↓reduceIte] at hih; simp only [hne_n, ↓reduceIte]
          rw [hS''.1, hS'_card, show (n + 1) / 2 + 1 = k by omega] at hih
          rw [show (n + 3) / 2 - 1 = k - 1 by omega] at hSv hSw
          rw [show (n + 3) / 2 + 1 = k + 1 by omega]
          obtain ⟨hp1, hp2, -⟩ := pow_two_shifts (k - 1)
          rw [show (k - 1) + 1 = k by omega] at hp1
          rw [show (k - 1) + 2 = k + 1 by omega] at hp2
          have hpos : 2 ≤ 2 ^ (k - 1) := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k - 1)
          change S.card ≤ _ at hdec; omega
        · have ⟨k, hk⟩ := hod; have hod_sub : Odd (n + 1) := ⟨k - 1, by omega⟩
          obtain ⟨B', ⟨e₁⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq hdimU
            (B.restrict (subsetOrthogonal B ({v, w} : Set _)))
          obtain ⟨e₂⟩ :=
            charTwo_equivalent_dotProductForm_of_odd hod_sub (hB'symm hsymmU) (hB'nd hndU)
          have hS'' := exists_finset_subset_map_isometry (e₁.trans e₂) S'
          have hih := ih (n + 1) (by omega) (by omega) (hS''.2.1 (hS'_kl hS)) (hS''.2.2 hS'_self)
          simp only [hod_sub, ↓reduceIte] at hih; simp only [hod, ↓reduceIte]
          rw [hS''.1, hS'_card, show (n + 1 + 1) / 2 = k by omega] at hih
          rw [show (n + 3) / 2 - 1 = k - 1 by omega] at hSv hSw
          rw [show (n + 3 + 1) / 2 = k + 1 by omega]
          obtain ⟨hp1, hp2, -⟩ := pow_two_shifts (k - 1)
          rw [show (k - 1) + 1 = k by omega] at hp1
          rw [show (k - 1) + 2 = k + 1 by omega] at hp2
          have hpos := Nat.one_le_pow (k - 1) 2 (by omega)
          change S.card ≤ _ at hdec; omega
      · push Not at hex
        have hle := card_le_two_pow_half_sub_one_of_isOrthogonalSet_of_forall_selfOrth hBnd
          (isOrthogonalSet_iff.mpr ⟨hne0, fun x hx y hy hxy ↦ hex x hx y hy hxy⟩) hself
        rw [Module.finrank_fin_fun] at hle
        rcases Nat.even_or_odd (n + 3) with hev | hod
        · have hne : ¬ Odd (n + 3) := Nat.not_odd_iff_even.mpr hev; simp only [hne, ↓reduceIte]
          have hpow := (pow_two_shifts ((n + 3) / 2)).1
          have h4 : 4 ≤ 2 ^ ((n + 3) / 2) := by
            obtain ⟨k, hk⟩ := hev
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ (n + 3) / 2)
          omega
        · simp only [hod, ↓reduceIte]
          have hdiv : (n + 3 + 1) / 2 = (n + 3) / 2 + 1 := by obtain ⟨k, hk⟩ := hod; omega
          have hpow : 2 ^ ((n + 3 + 1) / 2) = 2 * 2 ^ ((n + 3) / 2) := by rw [hdiv, pow_succ']
          have h2 := Nat.one_le_pow ((n + 3) / 2) 2 (by omega)
          omega

end PropQ2EvenI

/-! ### Lemma 6.5: Weak global bounds over $\mathbb{F}_2$ (``) -/

section LemmaWeak

/-- Lemma 6.5 (``, `main.tex` lines 1103–1114): weak upper bound for any
$(3, 2)$-orthogonal subset $S \subseteq \mathbb{F}_2^n$ ($n \ge 1$) with respect to any
non-degenerate symmetric bilinear form $B$. -/
theorem card_le_weak_zmod_two {n : ℕ} (hn1 : 1 ≤ n)
    {B : BilinForm (ZMod 2) (Fin n → ZMod 2)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → ZMod 2)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → ZMod 2))) :
    S.card ≤
      if Odd n then
        if n ≤ 3 then 2 ^ ((n + 1) / 2) + 2 * n - 2
        else 2 ^ ((n + 1) / 2) + n * (n + 1) / 2 - 3
      else
        if n ≤ 4 then 2 ^ (n / 2 + 1) + 2 * n - 3
        else 2 ^ (n / 2 + 1) + n * (n + 1) / 2 - 4 := by
  classical
  let bound : ℕ :=
    if Odd n then
      if n ≤ 3 then 2 ^ ((n + 1) / 2) + 2 * n - 2
      else 2 ^ ((n + 1) / 2) + n * (n + 1) / 2 - 3
    else
      if n ≤ 4 then 2 ^ (n / 2 + 1) + 2 * n - 3
      else 2 ^ (n / 2 + 1) + n * (n + 1) / 2 - 4
  change S.card ≤ bound
  have hdot_bound : ∀ {T : Finset (Fin n → ZMod 2)},
      IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (T : Set _) → T.card ≤ bound := by
    intro T hT; set D := nonSelfOrthSubset (dotProductForm (ZMod 2) n) T
    have hDS : D ⊆ T := fun x hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1
    have hTcard : T.card = (T \ D).card + D.card := (Finset.card_sdiff_add_card_eq_card hDS).symm
    have hR_le := card_le_dotProductForm_zmod_two_of_forall_selfOrth n hn1
      (hT.mono Finset.sdiff_subset) fun v hv ↦ not_not.mp fun hne ↦ (Finset.mem_sdiff.mp hv).2
        (mem_nonSelfOrthSubset_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hne⟩)
    have hD_le := card_nonSelfOrthSubset_le_piecewise (isSymm_dotProductForm n) hT
    rw [Module.finrank_fin_fun] at hD_le
    change (T \ D).card ≤ _ at hR_le; change D.card ≤ _ at hD_le; dsimp only [bound]
    rcases Nat.even_or_odd n with hev | hod
    · have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr hev; simp only [hne, ↓reduceIte] at hR_le ⊢
      have h2pow : 4 ≤ 2 ^ (n / 2 + 1) := by
        obtain ⟨k, hk⟩ := hev
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ n / 2 + 1)
      have htri : 1 ≤ n * (n + 1) / 2 :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by nlinarith)
      by_cases hn4 : n ≤ 4 <;> simp only [hn4, ↓reduceIte] at hD_le ⊢ <;> omega
    · simp only [hod, ↓reduceIte] at hR_le ⊢
      have h2pow : 2 ≤ 2 ^ ((n + 1) / 2) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ (n + 1) / 2)
      have hn34 : n ≤ 3 ↔ n ≤ 4 := by obtain ⟨k, rfl⟩ := hod; omega
      have htri : 1 ≤ n * (n + 1) / 2 :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by nlinarith)
      by_cases hn3 : n ≤ 3
      · simp only [hn3, hn34.mp hn3, ↓reduceIte] at hD_le ⊢; omega
      · simp only [hn3, mt hn34.mpr hn3, ↓reduceIte] at hD_le ⊢; omega
  rcases Nat.even_or_odd n with hev | hod
  · rcases (charTwo_isometryEquiv_dotProduct_or_blockHyperbolic_of_even hev hBsymm hBnd).1 with
        h | h
    · obtain ⟨e⟩ := h
      have hS' := exists_finset_subset_map_isometry e S
      rw [← hS'.1]; exact hdot_bound (hS'.2.1 hS)
    · obtain ⟨e⟩ := h
      have hS' := exists_finset_subset_map_isometry e S
      have hHy := card_le_blockHyperbolic_zmod_two
        (by obtain ⟨k, rfl⟩ := hev; omega : 1 ≤ n / 2) (hS'.2.1 hS)
      rw [hS'.1] at hHy; dsimp only [bound]
      have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr hev; simp only [hne, ↓reduceIte]
      have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hev; omega
      by_cases hn4 : n ≤ 4
      · simp only [hn4, ↓reduceIte]; omega
      · have h6 : 6 ≤ n := by obtain ⟨k, rfl⟩ := hev; omega
        have htri : 4 ≤ n * (n + 1) / 2 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by nlinarith)
        simp only [hn4, ↓reduceIte]; omega
  · obtain ⟨e⟩ := charTwo_equivalent_dotProductForm_of_odd hod hBsymm hBnd
    have hS' := exists_finset_subset_map_isometry e S
    rw [← hS'.1]; exact hdot_bound (hS'.2.1 hS)

/-- Coordinate-free vector-space version of Lemma 6.5 (``). -/
theorem card_le_weak_finrank_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hn1 : 1 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤
      if Odd (Module.finrank (ZMod 2) V) then
        if Module.finrank (ZMod 2) V ≤ 3 then
          2 ^ ((Module.finrank (ZMod 2) V + 1) / 2) + 2 * Module.finrank (ZMod 2) V - 2
        else
          2 ^ ((Module.finrank (ZMod 2) V + 1) / 2) +
            Module.finrank (ZMod 2) V * (Module.finrank (ZMod 2) V + 1) / 2 - 3
      else
        if Module.finrank (ZMod 2) V ≤ 4 then
          2 ^ (Module.finrank (ZMod 2) V / 2 + 1) + 2 * Module.finrank (ZMod 2) V - 3
        else
          2 ^ (Module.finrank (ZMod 2) V / 2 + 1) +
            Module.finrank (ZMod 2) V * (Module.finrank (ZMod 2) V + 1) / 2 - 4 := by
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq rfl B
  obtain ⟨hScard, hSkl, -⟩ := exists_finset_subset_map_isometry e S
  rw [← hScard]
  exact card_le_weak_zmod_two hn1 (hB'symm hBsymm) (hB'nd hBnd) (hSkl hS)

end LemmaWeak

/-! ### Proposition 6.6: Proof-step errata (``) -/

section PropQ2EvenII

private lemma isKLOrthogonal_three_two_of_vec {n N : ℕ} (v : Fin N → Fin n → ZMod 2)
    (hne0 : ∀ i : Fin N, v i ≠ 0) (hinj : Function.Injective v)
    (htri : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      (∑ r : Fin n, v i r * v j r) = 0 ∨ (∑ r : Fin n, v i r * v k r) = 0 ∨
        (∑ r : Fin n, v j r * v k r) = 0) :
    IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2
      ((Finset.univ.image v : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) := by
  classical
  refine isKLOrthogonal_iff.mpr ⟨fun w hw ↦ ?_, fun T hTS hTc ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw; exact hne0 i
  · let I : Finset (Fin N) := Finset.univ.filter fun i ↦ v i ∈ T
    have hIT : I.image v = T := by
      ext w; simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hw ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hTS hw); exact ⟨i, hw, rfl⟩
    obtain ⟨a, b, c, hab, hac, hbc, hI⟩ := Finset.card_eq_three.mp
      (by rw [← Finset.card_image_of_injective I hinj, hIT, hTc])
    have hpair : ∀ {x y : Fin N}, x ∈ I → y ∈ I → x ≠ y →
        (∑ r : Fin n, v x r * v y r) = 0 → ∃ U ⊆ T, U.card = 2 ∧
          (U : Set (Fin n → ZMod 2)).Pairwise fun p q ↦ dotProductForm (ZMod 2) n p q = 0 :=
      fun {x y} hx hy hxy h0 ↦ ⟨{v x, v y}, fun z hz ↦ (Finset.mem_insert.mp hz).elim
          (fun h ↦ h ▸ (Finset.mem_filter.mp hx).2)
          (fun h ↦ (Finset.mem_singleton.mp h) ▸ (Finset.mem_filter.mp hy).2),
        Finset.card_pair (hinj.ne hxy), fun p hp q hq hpq ↦ by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
            simp only [dotProductForm_apply]
          exacts [absurd rfl hpq, h0, by simpa [mul_comm] using h0, absurd rfl hpq]⟩
    have ha : a ∈ I := by rw [hI]; simp
    have hb : b ∈ I := by rw [hI]; simp
    have hc : c ∈ I := by rw [hI]; simp
    rcases htri a b c hab hac hbc with h0 | h0 | h0
    exacts [hpair ha hb hab h0, hpair ha hc hac h0, hpair hb hc hbc h0]

private lemma nonOrthNeigh_image_eq {n N : ℕ} (v : Fin N → Fin n → ZMod 2)
    (hinj : Function.Injective v) (i₀ : Fin N) :
    nonOrthNeigh (dotProductForm (ZMod 2) n) (Finset.univ.image v) (v i₀) =
      (Finset.univ.filter fun i ↦ i ≠ i₀ ∧ ∑ r : Fin n, v i r * v i₀ r ≠ 0).image v := by
  ext u; simp only [mem_nonOrthNeigh_iff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, dotProductForm_apply]
  exact ⟨by rintro ⟨⟨i, rfl⟩, hne, hd⟩; exact ⟨i, ⟨fun h ↦ hne (h ▸ rfl), hd⟩, rfl⟩,
    by rintro ⟨i, ⟨hne, hd⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hinj.ne hne, hd⟩⟩

private lemma selfOrthNeigh_image_eq {n N : ℕ} (v : Fin N → Fin n → ZMod 2)
    (hinj : Function.Injective v) (i₀ : Fin N) :
    selfOrthNeigh (dotProductForm (ZMod 2) n) (Finset.univ.image v) (v i₀) =
      (Finset.univ.filter fun i ↦ i ≠ i₀ ∧ (∑ r : Fin n, v i r * v i₀ r ≠ 0) ∧
        ∑ r : Fin n, v i r * v i r = 0).image v := by
  ext u; simp only [mem_selfOrthNeigh_iff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, dotProductForm_apply]
  exact ⟨by rintro ⟨⟨i, rfl⟩, hne, hd, hs⟩; exact ⟨i, ⟨fun h ↦ hne (h ▸ rfl), hd, hs⟩, rfl⟩,
    by rintro ⟨i, ⟨hne, hd, hs⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hinj.ne hne, hd, hs⟩⟩

private lemma nonSelfOrthNeigh_image_eq {n N : ℕ} (v : Fin N → Fin n → ZMod 2)
    (hinj : Function.Injective v) (i₀ : Fin N) :
    nonSelfOrthNeigh (dotProductForm (ZMod 2) n) (Finset.univ.image v) (v i₀) =
      (Finset.univ.filter fun i ↦ i ≠ i₀ ∧ (∑ r : Fin n, v i r * v i₀ r ≠ 0) ∧
        ∑ r : Fin n, v i r * v i r ≠ 0).image v := by
  ext u; simp only [mem_nonSelfOrthNeigh_iff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter, dotProductForm_apply]
  exact ⟨by rintro ⟨⟨i, rfl⟩, hne, hd, hs⟩; exact ⟨i, ⟨fun h ↦ hne (h ▸ rfl), hd, hs⟩, rfl⟩,
    by rintro ⟨i, ⟨hne, hd, hs⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hinj.ne hne, hd, hs⟩⟩

private lemma isKLOrthogonal_insert_of_isOrthogonalSet {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] [DecidableEq V] {B : BilinForm F V} {v : V} (hv0 : v ≠ 0) (hvv : B v v = 0)
    {A : Finset V} (hA : IsOrthogonalSet B (A : Set V)) (hvA : ∀ x ∈ A, B x v ≠ 0) :
    IsKLOrthogonal B 3 2 ((insert v A : Finset V) : Set V) ∧
      v ∉ A ∧ nonOrthNeigh B (insert v A) v = A := by
  have hvnot : v ∉ A := fun hv ↦ hvA v hv hvv
  obtain ⟨hA0, hApair⟩ := isOrthogonalSet_iff.mp hA
  refine ⟨isKLOrthogonal_iff.mpr ⟨fun u hu ↦ ?_, fun T hTS hT ↦ ?_⟩, hvnot, ?_⟩
  · exact (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hv0) (hA0 u)
  · have hTe_sub : T.erase v ⊆ A := fun u hu ↦
      (Finset.mem_insert.mp (hTS (Finset.mem_of_mem_erase hu))).elim
        (fun h ↦ absurd h (Finset.mem_erase.mp hu).1) id
    have hTsub : T ⊆ insert v (T.erase v) := fun x hx ↦ by by_cases hxv : x = v <;> simp [hxv, hx]
    have hcard_ins := (Finset.card_le_card hTsub).trans (Finset.card_insert_le _ _)
    obtain ⟨U, hUTe, hUcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ (T.erase v).card by omega)
    exact ⟨U, hUTe.trans (Finset.erase_subset v T), hUcard,
      hApair.mono (Finset.coe_subset.mpr (hUTe.trans hTe_sub))⟩
  · ext x; simp only [mem_nonOrthNeigh_iff, Finset.mem_insert]
    exact ⟨fun ⟨hx, hne, _⟩ ↦ hx.elim (fun h ↦ absurd h hne) id,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ hvnot (h ▸ hx), hvA x hx⟩⟩

private lemma card_nonOrthNeigh_le_of_odd_of_orth_pair {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hod : Odd (Module.finrank (ZMod 2) V)) (hn11 : 11 ≤ Module.finrank (ZMod 2) V)
    {B : BilinForm (ZMod 2) V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s y w : V} (hs : s ∈ S) (hyS : y ∈ S) (hwS : w ∈ S)
    (hyy : B y y ≠ 0) (hww : B w w ≠ 0) (hwy : B w y = 0)
    (h_orth : ∀ z ∈ selfOrthNeigh B S s, B z y = 0 ∧ B z w = 0) :
    (nonOrthNeigh B S s).card ≤ 2 ^ ((Module.finrank (ZMod 2) V - 1) / 2 - 2) + 3 := by
  classical
  have hyw : y ≠ w := fun h ↦ hyy (h ▸ hwy)
  have hne0 := (isKLOrthogonal_iff.mp hS).1
  let A : Finset V := selfOrthNeigh B S s ∪ {y, w}
  have hR_pair := (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hs)).2
  have hA_orth : IsOrthogonalSet B (A : Set V) := by
    refine isOrthogonalSet_iff.mpr ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ ha12 ↦ ?_⟩
    · simp only [A, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at ha
      rcases ha with haR | rfl | rfl
      exacts [hne0 a (mem_selfOrthNeigh_iff.mp haR).1, hne0 a hyS, hne0 a hwS]
    · simp only [A, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at ha₁ ha₂
      rcases ha₁ with h1 | rfl | rfl <;> rcases ha₂ with h2 | rfl | rfl
      exacts [hR_pair (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl h1))
          (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl h2)) ha12,
        (h_orth a₁ h1).1, (h_orth a₁ h1).2, (hBsymm.eq a₁ a₂).trans (h_orth a₂ h2).1,
        (ha12 rfl).elim, (hBsymm.eq a₁ a₂).trans hwy, (hBsymm.eq a₁ a₂).trans (h_orth a₂ h2).2,
        hwy, (ha12 rfl).elim]
  have hstruct := orthogonalSet_span_structure hBnd hA_orth
  have hset_self : {z : V | z ∈ A ∧ B z z = 0} = (selfOrthNeigh B S s : Set V) := by
    ext z
    simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, SetLike.mem_coe]
    exact ⟨by rintro ⟨hzR | rfl | rfl, hz0⟩; exacts [hzR, (hyy hz0).elim, (hww hz0).elim],
      fun hzR ↦ ⟨Or.inl hzR, (mem_selfOrthNeigh_iff.mp hzR).2.2.2⟩⟩
  have hT_eq : nonSelfOrthSubset B A = {y, w} := by
    ext z; simp only [mem_nonSelfOrthSubset_iff, A, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨by rintro ⟨hzR | rfl | rfl, hzne⟩
              exacts [(hzne (mem_selfOrthNeigh_iff.mp hzR).2.2.2).elim, Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), hyy⟩, ⟨Or.inr (Or.inr rfl), hww⟩]⟩
  dsimp only at hstruct
  rw [hset_self, ← selfOrthSpan_def, hT_eq, Finset.card_pair hyw] at hstruct
  have h2dim := hstruct.2.2.2.2.2.2; have ⟨k, hk⟩ := hod
  exact card_nonOrthNeigh_le_of_odd_of_dim_le hod hn11 hBsymm hBnd hS hs (by omega)

private lemma quad_le_two_pow : ∀ m : ℕ, 8 ≤ m → (2 * m + 3) * (m + 2) + 2 ≤ 2 ^ m
  | 0, h => by omega
  | m + 1, h => by
    rcases (by omega : m = 7 ∨ 8 ≤ m) with rfl | hm8
    · norm_num
    · have ih := quad_le_two_pow m hm8
      have hstep : (2 * (m + 1) + 3) * (m + 1 + 2) + 2 ≤
          2 * ((2 * m + 3) * (m + 2) + 2) := by nlinarith
      rw [pow_succ']; omega

/-- Proof-step erratum witness for the even case of Proposition 6.6 (`main.tex` lines 1158–1167):
certifies that $|S_{\bm{v}}| \le 2^{\lfloor (n - 1 - t)/2 \rfloor - 1} + t \le 2^{n/2 - 2} + 1$
fails already at $n = 6, t = 2$ and at $n = 12, t = 2$, and that
$2^{n/2 - 2} \ge (n - 2)(n - 1)/2$ fails at $n = 18$. -/
theorem prop6_even_step_counterexample :
    (∃ (S : Finset (Fin 6 → ZMod 2)) (v z : Fin 6 → ZMod 2),
      let B := dotProductForm (ZMod 2) 6
      IsKLOrthogonal B 3 2 (S : Set (Fin 6 → ZMod 2)) ∧
      v ∈ S ∧ B v v = 0 ∧ z ∈ nonSelfOrthNeigh B S v ∧
      2 ^ ((6 - 1 - (nonSelfOrthNeigh B S v).card) / 2 - 1) +
        (nonSelfOrthNeigh B S v).card < (nonOrthNeigh B S v).card ∧
      2 ^ (6 / 2 - 2) + 1 < (nonOrthNeigh B S v).card) ∧
    (∃ (S : Finset (Fin 12 → ZMod 2)) (v z : Fin 12 → ZMod 2),
      let B := dotProductForm (ZMod 2) 12
      IsKLOrthogonal B 3 2 (S : Set (Fin 12 → ZMod 2)) ∧
      v ∈ S ∧ B v v = 0 ∧ z ∈ nonSelfOrthNeigh B S v ∧
      2 ^ ((12 - 1 - (nonSelfOrthNeigh B S v).card) / 2 - 1) +
        (nonSelfOrthNeigh B S v).card < (nonOrthNeigh B S v).card ∧
      2 ^ (12 / 2 - 2) + 1 < (nonOrthNeigh B S v).card) ∧
    (2 ^ (18 / 2 - 2) < (18 - 2) * (18 - 1) / 2) := by
  classical
  refine ⟨?_, ?_, by norm_num⟩
  · let vec6 : Fin 5 → Fin 6 → ZMod 2 :=
      ![![1, 1, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
        ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1]]
    have hinj6 : Function.Injective vec6 := by decide
    have hcSv : (nonOrthNeigh (dotProductForm (ZMod 2) 6) (Finset.univ.image vec6)
        (vec6 0)).card = 4 := by
      rw [nonOrthNeigh_image_eq vec6 hinj6 0, Finset.card_image_of_injective _ hinj6]; decide
    have hcTv : (nonSelfOrthNeigh (dotProductForm (ZMod 2) 6) (Finset.univ.image vec6)
        (vec6 0)).card = 2 := by
      rw [nonSelfOrthNeigh_image_eq vec6 hinj6 0, Finset.card_image_of_injective _ hinj6]; decide
    exact ⟨Finset.univ.image vec6, vec6 0, vec6 1,
      isKLOrthogonal_three_two_of_vec vec6 (by decide) hinj6 (by decide),
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, by rw [dotProductForm_apply]; decide,
      mem_nonSelfOrthNeigh_iff.mpr ⟨Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩,
        by decide, by rw [dotProductForm_apply]; decide, by rw [dotProductForm_apply]; decide⟩,
      by rw [hcSv, hcTv]; norm_num, by rw [hcSv]; norm_num⟩
  · let B12 := dotProductForm (ZMod 2) 12
    have hsym12 : B12.IsSymm := isSymm_dotProductForm 12
    have h12 : ∀ F : Fin 12 → ZMod 2, (∑ i : Fin 12, F i) = F 0 + (F 1 + (F 2 + (F 3 + (F 4 +
        (F 5 + (F 6 + (F 7 + (F 8 + (F 9 + (F 10 + F 11)))))))))) := fun F ↦ by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    let v12 : Fin 12 → ZMod 2 := ![1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0]
    let t₁ : Fin 12 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let t₂ : Fin 12 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let f12 : (Fin 4 → ZMod 2) → (Fin 12 → ZMod 2) := fun c ↦
      ![0, 0, 1 + c 0 + c 1 + c 2, 1 + c 0 + c 1 + c 2, c 0, c 0, c 1, c 1, c 2, c 2, c 3, c 3]
    have hf12_inj : Function.Injective f12 := fun c₁ c₂ h ↦ funext fun j ↦ by
      fin_cases j <;> [simpa [f12] using congr_fun h 4; simpa [f12] using congr_fun h 6;
        simpa [f12] using congr_fun h 8; simpa [f12] using congr_fun h 10]
    have h2 : (2 : ZMod 2) = 0 := rfl; have h4 : (4 : ZMod 2) = 0 := rfl
    have hf12_pair : ∀ c₁ c₂ : Fin 4 → ZMod 2, B12 (f12 c₁) (f12 c₂) = 0 := fun c₁ c₂ ↦ by
      rw [dotProductForm_apply, h12]
      simp only [f12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; simp [h2, h4]
    have hf12_v : ∀ c : Fin 4 → ZMod 2, B12 (f12 c) v12 = 1 := fun c ↦ by
      rw [dotProductForm_apply, h12]
      simp only [f12, v12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf; simp [h2]
    have h_ev : B12 t₁ v12 = 1 ∧ B12 t₂ v12 = 1 ∧ B12 t₁ t₁ = 1 ∧ B12 t₂ t₂ = 1 ∧
        B12 t₁ t₂ = 0 ∧ B12 v12 v12 = 0 := by simp only [B12, dotProductForm_apply]; decide
    have hf12_t1 : ∀ c, B12 (f12 c) t₁ = 0 := fun c ↦ by
      rw [dotProductForm_apply, h12]; simp [f12, t₁]
    have hf12_t2 : ∀ c, B12 (f12 c) t₂ = 0 := fun c ↦ by
      rw [dotProductForm_apply, h12]; simp [f12, t₂]
    let R12 : Finset (Fin 12 → ZMod 2) := Finset.univ.image f12
    let Sv12 : Finset (Fin 12 → ZMod 2) := insert t₁ (insert t₂ R12)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hSv12_orth : IsOrthogonalSet B12 (Sv12 : Set (Fin 12 → ZMod 2)) := by
      refine isOrthogonalSet_iff.mpr ⟨fun u hu h0 ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · simp only [Sv12, Finset.mem_coe, Finset.mem_insert, R12, Finset.mem_image,
          Finset.mem_univ, true_and] at hu
        rcases hu with rfl | rfl | ⟨c, rfl⟩
        · exact h10 (by simpa [t₁] using congr_fun h0 0)
        · exact h10 (by simpa [t₂] using congr_fun h0 1)
        · have hv := hf12_v c; rw [h0, map_zero, LinearMap.zero_apply] at hv; exact h10 hv.symm
      · simp only [Sv12, Finset.mem_coe, Finset.mem_insert, R12, Finset.mem_image,
          Finset.mem_univ, true_and] at hx hy
        rcases hx with rfl | rfl | ⟨cx, rfl⟩ <;> rcases hy with rfl | rfl | ⟨cy, rfl⟩
        exacts [absurd rfl hxy, h_ev.2.2.2.2.1, hsym12.eq _ _ ▸ hf12_t1 cy,
          hsym12.eq _ _ ▸ h_ev.2.2.2.2.1, absurd rfl hxy, hsym12.eq _ _ ▸ hf12_t2 cy,
          hf12_t1 cx, hf12_t2 cx, hf12_pair cx cy]
    have hvSv12 : ∀ x ∈ Sv12, B12 x v12 ≠ 0 := fun x hx ↦ by
      simp only [Sv12, Finset.mem_insert, R12, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | ⟨c, rfl⟩ <;> simp [h_ev.1, h_ev.2.1, hf12_v]
    obtain ⟨hkl12, -, hN12⟩ := isKLOrthogonal_insert_of_isOrthogonalSet (by decide : v12 ≠ 0)
      h_ev.2.2.2.2.2 hSv12_orth hvSv12
    have ht12_ne : t₁ ≠ t₂ := by decide
    have ht1R : t₁ ∉ R12 := fun h ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp h
      h10 (by simpa [f12, t₁] using congr_fun hc.symm 0)
    have ht2R : t₂ ∉ R12 := fun h ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp h
      h10 (by simpa [f12, t₂] using congr_fun hc.symm 1)
    have hSv12_card : (nonOrthNeigh B12 (insert v12 Sv12) v12).card = 18 := by
      rw [hN12]; dsimp only [Sv12]
      rw [Finset.card_insert_of_notMem (by simp [ht12_ne, ht1R]),
        Finset.card_insert_of_notMem ht2R, Finset.card_image_of_injective _ hf12_inj,
        Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      norm_num
    have hTv12 : nonSelfOrthNeigh B12 (insert v12 Sv12) v12 = {t₁, t₂} := by
      ext u
      have hN : u ∈ nonOrthNeigh B12 (insert v12 Sv12) v12 ↔ u ∈ Sv12 := by rw [hN12]
      rw [mem_nonSelfOrthNeigh_iff]
      constructor
      · rintro ⟨hu, hne, huv, huu⟩
        have hSv := hN.mp (mem_nonOrthNeigh_iff.mpr ⟨hu, hne, huv⟩)
        simp only [Sv12, Finset.mem_insert, R12, Finset.mem_image, Finset.mem_univ,
          true_and] at hSv
        rcases hSv with rfl | rfl | ⟨c, rfl⟩
        exacts [Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), absurd (hf12_pair c c) huu]
      · rintro h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by decide,
            by simp [h_ev.1], by simp [h_ev.2.2.1]⟩
        · rw [Finset.mem_singleton.mp h]
          exact ⟨Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            by decide, by simp [h_ev.2.1], by simp [h_ev.2.2.2.1]⟩
    have hcTv12 : (nonSelfOrthNeigh B12 (insert v12 Sv12) v12).card = 2 := by
      rw [hTv12, Finset.card_pair ht12_ne]
    exact ⟨insert v12 Sv12, v12, t₁, hkl12, Finset.mem_insert_self _ _, h_ev.2.2.2.2.2,
      by rw [hTv12]; simp, by rw [hSv12_card, hcTv12]; norm_num, by rw [hSv12_card]; norm_num⟩

/-- Proof-step erratum witness for the odd case of Proposition 6.6 (`main.tex` lines 1181–1184):
exhibits a $7$-element $(3, 2)$-orthogonal set $S \subset \mathbb{F}_2^7$ with pairwise
orthogonal $\bm{x}, \bm{y}, \bm{z} \in D$ and pairwise disjoint $R_{\bm{x}}, R_{\bm{y}},
R_{\bm{z}}$ such that $S_{\bm{z}} \neq S_{\bm{z}} \cap S_{\bm{x}\bm{y}}$ and
$|S_{\bm{z}}| = 4 > 1 + 2^{(7-1)/2 - 2}$. -/
theorem prop6_odd_step_counterexample :
    ∃ (S : Finset (Fin 7 → ZMod 2)) (x y z : Fin 7 → ZMod 2),
      let B := dotProductForm (ZMod 2) 7
      IsKLOrthogonal B 3 2 (S : Set (Fin 7 → ZMod 2)) ∧
      x ∈ nonSelfOrthSubset B S ∧ y ∈ nonSelfOrthSubset B S ∧ z ∈ nonSelfOrthSubset B S ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ B x y = 0 ∧ B x z = 0 ∧ B y z = 0 ∧
      Disjoint (selfOrthNeigh B S x) (selfOrthNeigh B S y) ∧
      Disjoint (selfOrthNeigh B S x) (selfOrthNeigh B S z) ∧
      Disjoint (selfOrthNeigh B S y) (selfOrthNeigh B S z) ∧
      nonOrthNeigh B S z ≠ nonOrthNeigh B S z ∩ pairOrthSubset B S x y ∧
      1 + 2 ^ ((7 - 1) / 2 - 2) < (nonOrthNeigh B S z).card := by
  classical
  let vec7 : Fin 7 → Fin 7 → ZMod 2 :=
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 1],
      ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 1, 0, 0, 0],
      ![0, 1, 0, 0, 1, 1, 0]]
  have hinj7 : Function.Injective vec7 := by decide
  let S := Finset.univ.image vec7; let B := dotProductForm (ZMod 2) 7
  have hmem : ∀ i, vec7 i ∈ S := fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hRx : selfOrthNeigh B S (vec7 0) = ∅ := by
    rw [selfOrthNeigh_image_eq vec7 hinj7 0]; exact Finset.image_eq_empty.mpr (by decide)
  have hRy : selfOrthNeigh B S (vec7 1) = ∅ := by
    rw [selfOrthNeigh_image_eq vec7 hinj7 1]; exact Finset.image_eq_empty.mpr (by decide)
  have hcSz : (nonOrthNeigh B S (vec7 2)).card = 4 := by
    rw [nonOrthNeigh_image_eq vec7 hinj7 2, Finset.card_image_of_injective _ hinj7]; decide
  have hneq : nonOrthNeigh B S (vec7 2) ≠
      nonOrthNeigh B S (vec7 2) ∩ pairOrthSubset B S (vec7 0) (vec7 1) := by
    intro h
    have hm1 : vec7 5 ∈ nonOrthNeigh B S (vec7 2) :=
      mem_nonOrthNeigh_iff.mpr ⟨hmem 5, by decide, by rw [dotProductForm_apply]; decide⟩
    have hm2 := (mem_pairOrthSubset_iff.mp (Finset.mem_inter.mp (h ▸ hm1)).2).2.1
    rw [dotProductForm_apply] at hm2; exact absurd hm2 (by decide)
  refine ⟨S, vec7 0, vec7 1, vec7 2,
    isKLOrthogonal_three_two_of_vec vec7 (by decide) hinj7 (by decide),
    mem_nonSelfOrthSubset_iff.mpr ⟨hmem 0, by rw [dotProductForm_apply]; decide⟩,
    mem_nonSelfOrthSubset_iff.mpr ⟨hmem 1, by rw [dotProductForm_apply]; decide⟩,
    mem_nonSelfOrthSubset_iff.mpr ⟨hmem 2, by rw [dotProductForm_apply]; decide⟩,
    by decide, by decide, by decide, by rw [dotProductForm_apply]; decide,
    by rw [dotProductForm_apply]; decide, by rw [dotProductForm_apply]; decide,
    by rw [hRx]; simp, by rw [hRx]; simp, by rw [hRy]; simp, hneq, by rw [hcSz]; norm_num⟩

/-- Proposition 6.6 (``, `main.tex` lines 1125–1211): if
$S \subseteq \mathbb{F}_2^n$ is $(3, 2)$-orthogonal with respect to `dotProductForm (ZMod 2) n`
and contains at least one non-self-orthogonal vector, then $|S| \le 2^{(n+1)/2} + 1$ for odd
$n \ge 21$ and $|S| \le 2^{n/2 + 1} - 3$ for even $n \ge 18$. -/
theorem card_le_dotProductForm_zmod_two_of_exists_nonSelfOrth {n : ℕ}
    (hn : (Odd n ∧ 21 ≤ n) ∨ (Even n ∧ 18 ≤ n)) {S : Finset (Fin n → ZMod 2)}
    (hS : IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (S : Set (Fin n → ZMod 2)))
    (hD : ∃ v ∈ S, dotProductForm (ZMod 2) n v v ≠ 0) :
    S.card ≤ if Odd n then 2 ^ ((n + 1) / 2) + 1 else 2 ^ (n / 2 + 1) - 3 := by
  classical
  let B := dotProductForm (ZMod 2) n
  have hBsymm : B.IsSymm := isSymm_dotProductForm n
  have hBnd : B.Nondegenerate := nondegenerate_dotProductForm (ZMod 2) n
  obtain ⟨hne0, -⟩ := isKLOrthogonal_iff.mp hS
  let D := nonSelfOrthSubset B S
  have hDS : D ⊆ S := fun x hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1
  have hS_split : S.card = (S \ D).card + D.card := (Finset.card_sdiff_add_card_eq_card hDS).symm
  have hSD_self : ∀ v ∈ S \ D, B v v = 0 := fun v hv ↦ not_not.mp fun hne ↦
    (Finset.mem_sdiff.mp hv).2 (mem_nonSelfOrthSubset_iff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hne⟩)
  have hpair_weak : ∀ {u w : Fin n → ZMod 2}, u ∈ S → w ∈ S → u ≠ w →
      B u w ^ 2 ≠ B u u * B w w → 7 ≤ n → (pairOrthSubset B S u w).card ≤
        if Odd (n - 2) then 2 ^ ((n - 1) / 2) + (n - 2) * (n - 1) / 2 - 3
        else 2 ^ (n / 2) + (n - 2) * (n - 1) / 2 - 4 := by
    intro u w huS hwS huw hdet hn7
    have hli := linearIndependent_pair_of_ne_zmod_two (hne0 u huS) (hne0 w hwS) huw
    obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hli hdet
    have hdimU : Module.finrank (ZMod 2) (subsetOrthogonal B ({u, w} : Set _)) = n - 2 := by
      have h := finrank_subsetOrthogonal_pair hBsymm hBnd hli
      rw [Module.finrank_fin_fun] at h; omega
    obtain ⟨S', hS'_card, -, hS'_kl⟩ := exists_finset_subsetOrthogonal_of_pairOrthSubset B S u w
    have hwk := card_le_weak_finrank_zmod_two (by omega : 1 ≤ Module.finrank (ZMod 2) _)
      hsymmU hndU (hS'_kl hS)
    rw [hdimU, hS'_card] at hwk
    by_cases hod2 : Odd (n - 2)
    · simp only [hod2, show ¬ n - 2 ≤ 3 by omega, ↓reduceIte] at hwk ⊢
      rwa [show (n - 2 + 1) / 2 = (n - 1) / 2 by omega, show n - 2 + 1 = n - 1 by omega] at hwk
    · simp only [hod2, show ¬ n - 2 ≤ 4 by omega, ↓reduceIte] at hwk ⊢
      rwa [show (n - 2) / 2 + 1 = n / 2 by omega, show n - 2 + 1 = n - 1 by omega] at hwk
  rcases hn with ⟨hod, hn21⟩ | ⟨hev, hn18⟩
  · simp only [hod, ↓reduceIte]
    by_cases hD3 : D.card ≤ 3
    · have hSD_le := card_le_dotProductForm_zmod_two_of_forall_selfOrth n (by omega)
        (hS.mono Finset.sdiff_subset) hSD_self
      simp only [hod, ↓reduceIte] at hSD_le
      have h2pos : 2 ≤ 2 ^ ((n + 1) / 2) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ (n + 1) / 2)
      omega
    · have hod2 : Odd (n - 2) := by obtain ⟨k, rfl⟩ := hod; exact ⟨k - 1, by omega⟩
      have hneigh_all : ∀ {u : Fin n → ZMod 2}, u ∈ S →
          (nonOrthNeigh B S u).card ≤ 1 + 2 ^ ((n - 1) / 2 - 1) := fun {u} huS ↦ by
        have h := card_nonOrthNeigh_dotProductForm_zmod_two_le (by omega) hS huS
        simpa [show ¬ n ≤ 7 by omega, hod] using h
      have harith : ∀ x y z : ℕ, x ≤ 1 + 2 ^ ((n - 1) / 2 - 1) →
          y ≤ 2 ^ ((n - 1) / 2 - 2) + 3 →
          z ≤ 2 ^ ((n - 1) / 2) + (n - 2) * (n - 1) / 2 - 3 →
          x + y + z + 2 ≤ 2 ^ ((n + 1) / 2) + 1 := fun x y z hx hy hz ↦ by
        set k := (n - 1) / 2 - 2; have ⟨r, hr⟩ := hod
        have hq := quad_le_two_pow k (by change 8 ≤ (n - 1) / 2 - 2; omega)
        have hm_prod : (n - 2) * (n - 1) = 2 * ((2 * k + 3) * (k + 2)) := by
          rw [show n - 2 = 2 * k + 3 by omega, show n - 1 = 2 * (k + 2) by omega]; ring
        have htri3 : 3 ≤ (n - 2) * (n - 1) / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
          (by nlinarith [show 19 ≤ n - 2 by omega, show 20 ≤ n - 1 by omega])
        rw [show (n - 1) / 2 - 1 = k + 1 by omega] at hx
        rw [show (n - 1) / 2 = k + 2 by omega] at hz
        rw [show (n + 1) / 2 = k + 3 by omega]
        have ⟨hp1, hp2, hp3⟩ := pow_two_shifts k; omega
      have htwo_T : ∀ {v p q : Fin n → ZMod 2}, p ∈ D → q ∈ D → p ≠ q → p ≠ v → q ≠ v →
          B p v ≠ 0 → B q v ≠ 0 → 2 ≤ (nonSelfOrthNeigh B S v).card := by
        intro v p q hpD hqD hpq hpv hqv hBpv hBqv
        obtain ⟨hpS, hpp⟩ := mem_nonSelfOrthSubset_iff.mp hpD
        obtain ⟨hqS, hqq⟩ := mem_nonSelfOrthSubset_iff.mp hqD
        have hsub : {p, q} ⊆ nonSelfOrthNeigh B S v := Finset.insert_subset_iff.mpr
          ⟨mem_nonSelfOrthNeigh_iff.mpr ⟨hpS, hpv, hBpv, hpp⟩, Finset.singleton_subset_iff.mpr
            (mem_nonSelfOrthNeigh_iff.mpr ⟨hqS, hqv, hBqv, hqq⟩)⟩
        simpa [Finset.card_pair hpq] using Finset.card_le_card hsub
      have hdecomp_edge : ∀ {a v : Fin n → ZMod 2}, a ∈ D → v ∈ selfOrthNeigh B S a →
          2 ≤ (nonSelfOrthNeigh B S v).card → S.card ≤ 2 ^ ((n + 1) / 2) + 1 := by
        intro a v haD hvR hTv2
        have haS := (mem_nonSelfOrthSubset_iff.mp haD).1
        obtain ⟨hvS, hva, hBva, hvv⟩ := mem_selfOrthNeigh_iff.mp hvR
        have hBav : B a v ≠ 0 := by rwa [hBsymm.eq]
        have hdet : B a v ^ 2 ≠ B a a * B v v := by rw [hvv, mul_zero]; exact pow_ne_zero 2 hBav
        have hp := hpair_weak haS hvS hva.symm hdet (by omega)
        simp only [hod2, ↓reduceIte] at hp
        have hSv := card_nonOrthNeigh_le_of_odd_of_two_le_nonSelfOrth
          (by rw [Module.finrank_fin_fun]; exact hod) (by rw [Module.finrank_fin_fun]; omega)
          hBsymm hBnd hS hvS hTv2
        rw [Module.finrank_fin_fun] at hSv
        have hdec := card_le_firstDecomp_of_ne_zero hBsymm haS hvS hva.symm hBav
        have hsum := harith _ _ _ (hneigh_all haS) hSv hp; omega
      have hdecomp_nonedge : ∀ {a b : Fin n → ZMod 2}, a ∈ D → b ∈ D → a ≠ b → B a b = 0 →
          (nonOrthNeigh B S a).card ≤ 2 ^ ((n - 1) / 2 - 2) + 3 →
          S.card ≤ 2 ^ ((n + 1) / 2) + 1 := by
        intro a b haD hbD hab hBab hSa
        obtain ⟨haS, haa⟩ := mem_nonSelfOrthSubset_iff.mp haD
        obtain ⟨hbS, hbb⟩ := mem_nonSelfOrthSubset_iff.mp hbD
        have hdet : B a b ^ 2 ≠ B a a * B b b := by
          rw [hBab, zmod_two_eq_one_of_ne_zero haa, zmod_two_eq_one_of_ne_zero hbb]; decide
        have hp := hpair_weak haS hbS hab hdet (by omega); simp only [hod2, ↓reduceIte] at hp
        have hdec := card_le_firstDecomp B haS hbS
        have hsum := harith _ _ _ (hneigh_all hbS) hSa hp; omega
      have hcommon : ∀ {p q : Fin n → ZMod 2}, p ∈ D → q ∈ D → p ≠ q →
          (∃ v, v ∈ selfOrthNeigh B S p ∧ v ∈ selfOrthNeigh B S q) →
          S.card ≤ 2 ^ ((n + 1) / 2) + 1 := fun hpD hqD hpq ⟨v, hvp, hvq⟩ ↦
        hdecomp_edge hpD hvp (htwo_T hpD hqD hpq (mem_selfOrthNeigh_iff.mp hvp).2.1.symm
          (mem_selfOrthNeigh_iff.mp hvq).2.1.symm
          (by have := (mem_selfOrthNeigh_iff.mp hvp).2.2.1; rwa [hBsymm.eq])
          (by have := (mem_selfOrthNeigh_iff.mp hvq).2.2.1; rwa [hBsymm.eq]))
      have hzero_edge : ∀ {a b c : Fin n → ZMod 2}, a ∈ D → b ∈ D → c ∈ D →
          a ≠ b → a ≠ c → b ≠ c → B a b = 0 → B a c = 0 → B b c = 0 →
          S.card ≤ 2 ^ ((n + 1) / 2) + 1 := by
        intro a b c haD hbD hcD hab hac hbc hBab hBac hBbc
        by_cases h2 : ∃ v, v ∈ selfOrthNeigh B S a ∧ v ∈ selfOrthNeigh B S c
        · exact hcommon haD hcD hac h2
        · by_cases h3 : ∃ v, v ∈ selfOrthNeigh B S b ∧ v ∈ selfOrthNeigh B S c
          · exact hcommon hbD hcD hbc h3
          · push Not at h2 h3
            obtain ⟨haS, haa⟩ := mem_nonSelfOrthSubset_iff.mp haD
            obtain ⟨hbS, hbb⟩ := mem_nonSelfOrthSubset_iff.mp hbD
            obtain ⟨hcS, -⟩ := mem_nonSelfOrthSubset_iff.mp hcD
            have hSc := card_nonOrthNeigh_le_of_odd_of_orth_pair
              (by rw [Module.finrank_fin_fun]; exact hod)
              (by rw [Module.finrank_fin_fun]; omega) hBsymm hBnd hS hcS haS hbS haa hbb
              (by rwa [hBsymm.eq]) fun z hzRc ↦ by
                obtain ⟨hzS, -, -, hzz⟩ := mem_selfOrthNeigh_iff.mp hzRc
                exact ⟨not_not.mp fun hBza ↦ h2 z (mem_selfOrthNeigh_iff.mpr
                    ⟨hzS, fun h ↦ haa (h ▸ hzz), hBza, hzz⟩) hzRc,
                  not_not.mp fun hBzb ↦ h3 z (mem_selfOrthNeigh_iff.mpr
                    ⟨hzS, fun h ↦ hbb (h ▸ hzz), hBzb, hzz⟩) hzRc⟩
            rw [Module.finrank_fin_fun] at hSc
            exact hdecomp_nonedge hcD haD hac.symm (by rwa [hBsymm.eq]) hSc
      have hone_edge : ∀ {a b c : Fin n → ZMod 2}, a ∈ D → b ∈ D → c ∈ D →
          a ≠ b → a ≠ c → b ≠ c → B a b ≠ 0 → B a c = 0 → B b c = 0 →
          S.card ≤ 2 ^ ((n + 1) / 2) + 1 := by
        intro a b c haD hbD hcD hab hac hbc hBab hBac hBbc
        obtain ⟨haS, -⟩ := mem_nonSelfOrthSubset_iff.mp haD
        obtain ⟨hbS, hbb⟩ := mem_nonSelfOrthSubset_iff.mp hbD
        obtain ⟨hcS, hcc⟩ := mem_nonSelfOrthSubset_iff.mp hcD
        by_cases hv : ∃ v ∈ selfOrthNeigh B S a, B c v ≠ 0
        · obtain ⟨v, hvRa, hBcv⟩ := hv
          obtain ⟨-, hva, hBva, hvv⟩ := mem_selfOrthNeigh_iff.mp hvRa
          exact hdecomp_edge haD hvRa (htwo_T haD hcD hac hva.symm
            (fun h ↦ hcc (h ▸ hvv)) (by rwa [hBsymm.eq]) hBcv)
        · push Not at hv
          have horth_Sa := (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS haS)).2
          have hbSa : b ∈ nonOrthNeigh B S a :=
            mem_nonOrthNeigh_iff.mpr ⟨hbS, hab.symm, by rwa [hBsymm.eq]⟩
          have hSa := card_nonOrthNeigh_le_of_odd_of_orth_pair
            (by rw [Module.finrank_fin_fun]; exact hod) (by rw [Module.finrank_fin_fun]; omega)
            hBsymm hBnd hS haS hbS hcS hbb hcc (by rwa [hBsymm.eq]) fun z hzRa ↦
            ⟨horth_Sa (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hzRa)) hbSa
              (fun h ↦ hbb (h ▸ (mem_selfOrthNeigh_iff.mp hzRa).2.2.2)),
              (hBsymm.eq z c).trans (hv z hzRa)⟩
          rw [Module.finrank_fin_fun] at hSa
          exact hdecomp_nonedge haD hcD hac hBac hSa
      have htwo_edge : ∀ {a b c : Fin n → ZMod 2}, a ∈ D → b ∈ D → c ∈ D →
          a ≠ b → a ≠ c → b ≠ c → B a b ≠ 0 → B a c ≠ 0 → B b c = 0 →
          S.card ≤ 2 ^ ((n + 1) / 2) + 1 := by
        intro a b c haD hbD hcD hab hac hbc hBab hBac hBbc
        obtain ⟨haS, -⟩ := mem_nonSelfOrthSubset_iff.mp haD
        obtain ⟨hbS, -⟩ := mem_nonSelfOrthSubset_iff.mp hbD
        obtain ⟨hcS, -⟩ := mem_nonSelfOrthSubset_iff.mp hcD
        have hlt4 : ({a, b, c} : Finset (Fin n → ZMod 2)).card < D.card := by
          have h1 := Finset.card_insert_le a {b, c}
          have h2 := Finset.card_pair hbc; omega
        obtain ⟨w, hwD, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        rcases hw_not with ⟨hwa, hwb, hwc⟩
        obtain ⟨hwS, -⟩ := mem_nonSelfOrthSubset_iff.mp hwD
        by_cases hBwa : B w a = 0
        · have hSa := card_nonOrthNeigh_le_of_odd_of_two_le_nonSelfOrth
            (by rw [Module.finrank_fin_fun]; exact hod) (by rw [Module.finrank_fin_fun]; omega)
            hBsymm hBnd hS haS (htwo_T hbD hcD hbc hab.symm hac.symm
              (by rwa [hBsymm.eq]) (by rwa [hBsymm.eq]))
          rw [Module.finrank_fin_fun] at hSa
          exact hdecomp_nonedge haD hwD (Ne.symm hwa) (by rwa [hBsymm.eq]) hSa
        · have hBaw : B a w ≠ 0 := by rwa [hBsymm.eq]
          have hBbw := eq_zero_of_three_nonOrth hBsymm hS haS hbS hwS hab (Ne.symm hwa)
            (Ne.symm hwb) hBab hBaw
          have hBcw := eq_zero_of_three_nonOrth hBsymm hS haS hcS hwS hac (Ne.symm hwa)
            (Ne.symm hwc) hBac hBaw
          exact hzero_edge hbD hcD hwD hbc (Ne.symm hwb) (Ne.symm hwc) hBbc hBbw hBcw
      obtain ⟨T, hTD, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ D.card by omega)
      obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hTc
      have hxD : x ∈ D := hTD (by simp [hTeq]); have hyD : y ∈ D := hTD (by simp [hTeq])
      have hzD : z ∈ D := hTD (by simp [hTeq])
      by_cases hBxy : B x y = 0 <;> by_cases hBxz : B x z = 0 <;> by_cases hByz : B y z = 0
      · exact hzero_edge hxD hyD hzD hxy hxz hyz hBxy hBxz hByz
      · exact hone_edge hyD hzD hxD hyz hxy.symm hxz.symm hByz (by rwa [hBsymm.eq])
          (by rwa [hBsymm.eq])
      · exact hone_edge hxD hzD hyD hxz hxy hyz.symm hBxz hBxy (by rwa [hBsymm.eq])
      · exact htwo_edge hzD hxD hyD hxz.symm hyz.symm hxy (by rwa [hBsymm.eq])
          (by rwa [hBsymm.eq]) hBxy
      · exact hone_edge hxD hyD hzD hxy hxz hyz hBxy hBxz hByz
      · exact htwo_edge hyD hxD hzD hxy.symm hyz hxz (by rwa [hBsymm.eq]) hByz hBxz
      · exact htwo_edge hxD hyD hzD hxy hxz hyz hBxy hBxz hByz
      · exact absurd (eq_zero_of_three_nonOrth hBsymm hS (hDS hxD) (hDS hyD) (hDS hzD)
          hxy hxz hyz hBxy hBxz) hByz
  · have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr hev; simp only [hne, ↓reduceIte]
    obtain ⟨z, hzS, hzz⟩ := hD
    by_cases hex : ∃ v ∈ S \ D, B v z ≠ 0
    · obtain ⟨v, hvSD, hBvz⟩ := hex
      have hvS := (Finset.mem_sdiff.mp hvSD).1; have hvv : B v v = 0 := hSD_self v hvSD
      have hvz : v ≠ z := fun h ↦ hzz (h ▸ hvv)
      have hdet : B v z ^ 2 ≠ B v v * B z z := by rw [hvv, zero_mul]; exact pow_ne_zero 2 hBvz
      have hSz : (nonOrthNeigh B S z).card ≤ 2 ^ (n / 2 - 1) := by
        have h := card_nonOrthNeigh_dotProductForm_zmod_two_le (by omega) hS hzS
        simpa [show ¬ n ≤ 7 by omega, hne] using h
      have hzTv : z ∈ nonSelfOrthNeigh B S v :=
        mem_nonSelfOrthNeigh_iff.mpr ⟨hzS, hvz.symm, by rwa [hBsymm.eq], hzz⟩
      have hSv : (nonOrthNeigh B S v).card ≤ 2 ^ (n / 2 - 2) + 2 := by
        have h := card_nonOrthNeigh_le_of_even_of_one_le_nonSelfOrth
          (by rw [Module.finrank_fin_fun]; exact hev) (by rw [Module.finrank_fin_fun]; omega)
          hBsymm hBnd hS hvS (Finset.card_pos.mpr ⟨z, hzTv⟩)
        simpa [Module.finrank_fin_fun] using h
      have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hzS hvz hBvz
      by_cases hn18_eq : n = 18
      · subst hn18_eq
        have hli := linearIndependent_pair_of_ne_zmod_two (hne0 v hvS) (hne0 z hzS) hvz
        obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hli hdet
        have hdim16 : Module.finrank (ZMod 2) (subsetOrthogonal B ({v, z} : Set _)) = 16 := by
          have h := finrank_subsetOrthogonal_pair hBsymm hBnd hli
          rw [Module.finrank_fin_fun] at h; omega
        obtain ⟨S', hS'_card, -, hS'_kl⟩ :=
          exists_finset_subsetOrthogonal_of_pairOrthSubset B S v z
        obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq hdim16
          (B.restrict (subsetOrthogonal B ({v, z} : Set _)))
        have hS'16 : S'.card ≤ 635 := by
          rcases (charTwo_equivalent_dotProduct_or_blockHyperbolic 8
              (hB'symm hsymmU) (hB'nd hndU)).1 with h | h
          · obtain ⟨e2⟩ := h
            let T16 := S'.map (e.trans e2).toLinearEquiv.toEmbedding
            have hT := exists_finset_subset_map_isometry (e.trans e2) S'
            have hT_card : T16.card = S'.card := hT.1
            have hTkl : IsKLOrthogonal (dotProductForm (ZMod 2) 16) 3 2 (T16 : Set _) :=
              hT.2.1 (hS'_kl hS)
            let DT := nonSelfOrthSubset (dotProductForm (ZMod 2) 16) T16
            have hDT_sub : DT ⊆ T16 := fun x hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1
            have hDT_ram := card_le_max_two_mul_ramsey_of_anisotropic (isSymm_dotProductForm 16)
              (hTkl.mono hDT_sub) (fun x hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).2)
            rw [Module.finrank_fin_fun] at hDT_ram
            have hR16 := cliqueRamsey_three_sixteen_le; have hDT_le : DT.card ≤ 126 := by omega
            have hSD_T := card_le_dotProductForm_zmod_two_of_forall_selfOrth 16 (by omega)
              (hTkl.mono (Finset.sdiff_subset : T16 \ DT ⊆ T16)) fun x hx ↦ not_not.mp fun h ↦
                (Finset.mem_sdiff.mp hx).2 (mem_nonSelfOrthSubset_iff.mpr
                  ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
            have hT_split := (Finset.card_sdiff_add_card_eq_card hDT_sub).symm
            change (T16 \ DT).card ≤ _ at hSD_T
            simp only [show ¬ Odd 16 by decide, ↓reduceIte] at hSD_T
            norm_num at hSD_T; omega
          · obtain ⟨e2⟩ := h
            have hT := exists_finset_subset_map_isometry (e.trans e2) S'
            have hHy := card_le_blockHyperbolic_zmod_two (m := 8) (by omega) (hT.2.1 (hS'_kl hS))
            norm_num at hHy; omega
        rw [hS'_card] at hS'16; norm_num at hSv hSz ⊢; omega
      · obtain ⟨r, hr⟩ := hev
        have hwk := hpair_weak hvS hzS hvz hdet (by omega)
        have hne2 : ¬ Odd (n - 2) := Nat.not_odd_iff_even.mpr ⟨r - 1, by omega⟩
        simp only [hne2, ↓reduceIte] at hwk
        set k := n / 2 - 2; have hk8 : 8 ≤ k := by change 8 ≤ n / 2 - 2; omega
        have hq := quad_le_two_pow k hk8
        have hm_prod : (n - 2) * (n - 1) ≤ 2 * ((2 * k + 3) * (k + 2)) := by
          have h_eq : 2 * ((2 * k + 3) * (k + 2)) = (2 * (k + 2)) * (2 * k + 3) := by ring
          rw [h_eq, show n - 2 = 2 * (k + 1) by omega, show n - 1 = 2 * k + 3 by omega]
          exact Nat.mul_le_mul_right _ (by omega)
        have htri4 : 4 ≤ (n - 2) * (n - 1) / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
          (by nlinarith [show 18 ≤ n - 2 by omega, show 19 ≤ n - 1 by omega])
        rw [show n / 2 - 1 = k + 1 by omega] at hSz; rw [show n / 2 = k + 2 by omega] at hwk
        rw [show n / 2 + 1 = k + 3 by omega]
        have ⟨hp1, hp2, hp3⟩ := pow_two_shifts k
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        change S.card ≤ _ at hdec; omega
    · push Not at hex
      obtain ⟨R', hR'_card, hR'_map, hR'_kl⟩ :=
        exists_finset_subsetOrthogonal_singleton B (A := S \ D) (z := z) hex
      obtain ⟨hndU, hdimU⟩ := nondegenerate_restrict_subsetOrthogonal_singleton hBsymm hBnd hzz
      rw [Module.finrank_fin_fun] at hdimU
      have hsymmU : (B.restrict (subsetOrthogonal B ({z} : Set _))).IsSymm :=
        ⟨fun x y ↦ hBsymm.eq x.1 y.1⟩
      obtain ⟨B', ⟨e₁⟩, hB'symm, hB'nd, -⟩ := exists_isometryEquiv_pi_of_finrank_eq
        (by omega : Module.finrank (ZMod 2) (subsetOrthogonal B ({z} : Set _)) = n - 1)
        (B.restrict (subsetOrthogonal B ({z} : Set _)))
      obtain ⟨k, hk⟩ := hev; have hod1 : Odd (n - 1) := ⟨k - 1, by omega⟩
      obtain ⟨e₂⟩ := charTwo_equivalent_dotProductForm_of_odd hod1 (hB'symm hsymmU) (hB'nd hndU)
      have hR'' := exists_finset_subset_map_isometry (e₁.trans e₂) R'
      have hR'_self : ∀ u ∈ R', (B.restrict (subsetOrthogonal B ({z} : Set _))) u u = 0 :=
        fun u hu ↦ hSD_self u.1 (hR'_map ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      have hSD_le := card_le_dotProductForm_zmod_two_of_forall_selfOrth (n - 1) (by omega)
        (hR''.2.1 (hR'_kl (hS.mono Finset.sdiff_subset))) (hR''.2.2 hR'_self)
      rw [hR''.1, hR'_card] at hSD_le
      obtain ⟨hdiv, hdiv1⟩ : n / 2 = k ∧ (n - 1 + 1) / 2 = k := by omega
      simp only [hod1, ↓reduceIte, hdiv1] at hSD_le
      have hD_le := card_nonSelfOrthSubset_le_piecewise hBsymm hS
      rw [Module.finrank_fin_fun] at hD_le; simp only [show ¬ n ≤ 4 by omega, ↓reduceIte] at hD_le
      change D.card ≤ n * (n + 1) / 2 - 1 at hD_le
      have hq := quad_le_two_pow (k - 1) (by omega)
      have hm_prod : n * (n + 1) ≤ 2 * ((2 * (k - 1) + 3) * (k - 1 + 2)) := by
        have h_eq : 2 * ((2 * (k - 1) + 3) * (k - 1 + 2)) = (2 * (k + 1)) * (n + 1) := by
          rw [show 2 * (k - 1) + 3 = n + 1 by omega, show k - 1 + 2 = k + 1 by omega]; ring
        rw [h_eq]; exact Nat.mul_le_mul_right _ (by omega)
      have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hpow := (pow_two_shifts k).1
      have hpos : 4 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ k)
      have htri1 : 1 ≤ n * (n + 1) / 2 :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by nlinarith)
      rw [hdiv]; omega

end PropQ2EvenII

/-! ### Theorem 2.2: Exact $(3, 2)$-orthogonal bounds over $\mathbb{F}_2$ (``)
-/

section ThmQ2Even

/-- Theorem 2.2 (``, `main.tex` lines 286–299), dot-product case: any
$(3, 2)$-orthogonal subset $S \subseteq \mathbb{F}_2^n$ with respect to
`dotProductForm (ZMod 2) n` satisfies $|S| \le 2^{(n+1)/2} + 1$ for odd $n \ge 21$ and
$|S| \le 2^{n/2 + 1} - 3$ for even $n \ge 18$. -/
theorem card_le_dotProductForm_zmod_two {n : ℕ}
    (hn : (Odd n ∧ 21 ≤ n) ∨ (Even n ∧ 18 ≤ n)) {S : Finset (Fin n → ZMod 2)}
    (hS : IsKLOrthogonal (dotProductForm (ZMod 2) n) 3 2 (S : Set (Fin n → ZMod 2))) :
    S.card ≤ if Odd n then 2 ^ ((n + 1) / 2) + 1 else 2 ^ (n / 2 + 1) - 3 := by
  by_cases hD : ∃ v ∈ S, dotProductForm (ZMod 2) n v v ≠ 0
  · exact card_le_dotProductForm_zmod_two_of_exists_nonSelfOrth hn hS hD
  · push Not at hD
    have hn1 : 1 ≤ n := by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hle := card_le_dotProductForm_zmod_two_of_forall_selfOrth n hn1 hS hD
    split_ifs at hle ⊢ with hod
    · exact hle.trans ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    · exact hle

/-- Exact extremal cardinality $\mathcal{S}_{3,2}(2, n, \cdot)$ (`main.tex` lines 301–306):
$2^{(n+1)/2} + 1$ for odd $n \ge 21$ and $2^{n/2 + 1} - 3$ for even $n \ge 18$. -/
theorem maxKLOrthogonalCard_dotProductForm_zmod_two_eq {n : ℕ}
    (hn : (Odd n ∧ 21 ≤ n) ∨ (Even n ∧ 18 ≤ n)) :
    maxKLOrthogonalCard (dotProductForm (ZMod 2) n) 3 2 =
      if Odd n then 2 ^ ((n + 1) / 2) + 1 else 2 ^ (n / 2 + 1) - 3 := by
  apply le_antisymm
  · rw [maxKLOrthogonalCard_le_iff (by rcases hn with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)]
    intro S hS; exact card_le_dotProductForm_zmod_two hn hS
  · rcases hn with ⟨hod, hn21⟩ | ⟨hev, hn18⟩
    · simp only [hod, ↓reduceIte]
      exact le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_odd hod (by omega)
    · have hne : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
      simp only [hne, ↓reduceIte]
      exact le_maxKLOrthogonalCard_dotProductForm_zmod_two_of_even hev (by omega)

/-- Exact extremal cardinality $\mathcal{S}_{3,2}(2, 2m, \mathcal{H}_m) = 2^{m + 1} - 2$ for all
$m \ge 1$ (`main.tex` lines 295–306). -/
theorem maxKLOrthogonalCard_blockHyperbolic_zmod_two_eq {m : ℕ} (hm : 1 ≤ m) :
    maxKLOrthogonalCard (Matrix.toBilin' (Matrix.blockHyperbolic (ZMod 2) m)) 3 2 =
      2 ^ (m + 1) - 2 :=
  le_antisymm
    ((maxKLOrthogonalCard_le_iff (by omega)).mpr fun _ hS ↦
      card_le_blockHyperbolic_zmod_two hm hS)
    (le_maxKLOrthogonalCard_blockHyperbolic_zmod_two m)

end ThmQ2Even

end Papers.arxiv_2101_09597
