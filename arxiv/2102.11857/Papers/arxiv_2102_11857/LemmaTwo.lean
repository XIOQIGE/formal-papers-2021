module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "Bounded conjugacy
   classes, commutators, and approximate subgroups", arXiv:2102.11857,
   https://arxiv.org/abs/2102.11857, DOI: https://doi.org/10.1093/qmath/haab049. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11857.LemmaOneThree

import Mathlib.GroupTheory.IndexNormal

/-!
# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups: Lemma Two

This module formalizes the local and coset-refined global replacements for `` in
Section 4 of Pavel Shumyatsky's paper *Bounded conjugacy classes, commutators, and approximate
subgroups* (`arXiv:2102.11857`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_11857.commutator_zpowers_commutatorElement_le_of_mem_normalCore`:
  normal-core commutator inclusion lemma lifting `[H, zpowers ⁅g, b⁆] ≤ [H, [G, x₀]]` from a
  covered conjugacy class `⁅g, x₀⁆^H`.
- `Papers.arxiv_2102_11857.commutator_commutator_normalCore_inf_closure_le`:
  subgroup-restricted form `[H, [V₀, V₀ ⊓ closure A]] ≤ S` of ``, where
  `H = [G, closure A]`, `V₀` is the normal core of the centralizer of a maximal-class cover for
  `⁅h₀, a₀⁆^H`, and `S = [H, [G, a₀]]`.
- `Papers.arxiv_2102_11857.cosetRefinedIndexBound`,
  `Papers.arxiv_2102_11857.cosetRefinedIndexBound_def`,
  `Papers.arxiv_2102_11857.one_le_cosetRefinedIndexBound`,
  `Papers.arxiv_2102_11857.cosetRefinedOrderBound`,
  `Papers.arxiv_2102_11857.cosetRefinedOrderBound_def`,
  `Papers.arxiv_2102_11857.one_le_cosetRefinedOrderBound`,
  `Papers.arxiv_2102_11857.exists_normal_commutator_inf_closure_le`:
  coset-refined global form of ``, producing a normal subgroup `W ≤ V₀` of explicit
  `n`-bounded finite index and a normal subgroup `S_*` (`S ≤ S_* ≤ H`) of explicit `n`-bounded
  finite order satisfying `[H, [G, W ⊓ closure A]] ≤ S_*`.

## Source correspondence

- `main.tex` (`arXiv:2102.11857`), Section 4, ``
  (repaired):
  - `Papers.arxiv_2102_11857.commutator_commutator_normalCore_inf_closure_le`,
  - `Papers.arxiv_2102_11857.cosetRefinedIndexBound`,
  - `Papers.arxiv_2102_11857.cosetRefinedIndexBound_def`,
  - `Papers.arxiv_2102_11857.one_le_cosetRefinedIndexBound`,
  - `Papers.arxiv_2102_11857.cosetRefinedOrderBound`,
  - `Papers.arxiv_2102_11857.cosetRefinedOrderBound_def`,
  - `Papers.arxiv_2102_11857.one_le_cosetRefinedOrderBound`,
  - `Papers.arxiv_2102_11857.exists_normal_commutator_inf_closure_le`.

## Formalization Notes

In Section 4 of `arXiv:2102.11857` (`main.tex`), ``
states $[H, [G, V_0 \cap \langle A \rangle]] \le S$ for $S = [H, [G, a_0]]$ and
$V_0 = \bigcap_{g \in G} C_G(h_1, \dots, h_m)^g$, where $(h_0, a_0)$ maximizes
$|[h_0, a_0]^H| = m$ and $[h_0, a_0]^H = \{[h_0, a_0]^{h_i}\}_{i=1}^m$. In the proof of
``, `` is invoked on $[g, a_0 b] = [g, b][g, a_0]^b$ for arbitrary
$g \in G$; however, for $g$ outside the coset $h_0 V_0$, $|[g, a_0]^H|$ may be strictly smaller
than $m$ or not covered by $\{h_1, \dots, h_m\}$, and the literal inclusion
$[H, [G, V_0 \cap \langle A \rangle]] \le S$ does not hold in general (a finite-group
counterexample satisfying all standing hypotheses is formalized in
`Papers.arxiv_2102_11857.Errata`). This module provides the two sharp replacements above:
1. `Papers.arxiv_2102_11857.commutator_commutator_normalCore_inf_closure_le` establishes
   $[H, [V_0, V_0 \cap \langle A \rangle]] \le S$ by comparing $h_0$ and $h_0 v$ ($v \in V_0$).
2. `Papers.arxiv_2102_11857.exists_normal_commutator_inf_closure_le` refines $V_0$ across a
   finite left transversal of $V_0$ in $G$, producing normal $W \le V_0$ of explicit $n$-bounded
   index and normal $S_* \ge S$ of explicit $n$-bounded finite order with
   $[H, [G, W \cap \langle A \rangle]] \le S_*$.
-/

namespace Papers.arxiv_2102_11857

public section

open Subgroup
open scoped Nat Pointwise commutatorElement

section LemmaTwoRepaired

private lemma commutatorElement_mul_right_eq {G : Type*} [Group G] (g u v : G) :
    ⁅g, u * v⁆ = ⁅g, u⁆ * (u * ⁅g, v⁆ * u⁻¹) := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp only [mul_assoc]

/-- If `⁅g, x₀⁆ ∈ H` has `H`-conjugacy class of size `m` covered by `u : Fin m → ↥H`,
`b` lies in the normal core of `centralizer (Set.range fun i : Fin m ↦ (u i : G))` with
`⁅g, b⁆ ∈ H`, and `⁅g, b * x₀⁆ ∈ H` has a finite `H`-conjugacy class of size at most `m`, then
`⁅H, zpowers ⁅g, b⁆⁆ ≤ ⁅H, ⁅(⊤ : Subgroup G), zpowers x₀⁆⁆`. -/
theorem commutator_zpowers_commutatorElement_le_of_mem_normalCore {G : Type*} [Group G]
    {H : Subgroup G} [hH : H.Normal] {m : ℕ} {g x₀ : G} (hx₀H : ⁅g, x₀⁆ ∈ H)
    {u : Fin m → ↥H}
    (hx₀_card : (ConjClasses.mk (⟨⁅g, x₀⁆, hx₀H⟩ : ↥H)).carrier.ncard = m)
    (hu_cover : (ConjClasses.mk (⟨⁅g, x₀⁆, hx₀H⟩ : ↥H)).carrier =
      Set.range fun i : Fin m ↦ u i * ⟨⁅g, x₀⁆, hx₀H⟩ * (u i)⁻¹)
    {b : G} (hbH : ⁅g, b⁆ ∈ H)
    (hb_core : b ∈ (centralizer (Set.range fun i : Fin m ↦ (u i : G))).normalCore)
    (hbx₀H : ⁅g, b * x₀⁆ ∈ H)
    (hbx₀_bound : (ConjClasses.mk (⟨⁅g, b * x₀⁆, hbx₀H⟩ : ↥H)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, b * x₀⁆, hbx₀H⟩ : ↥H)).carrier.ncard ≤ m) :
    ⁅H, zpowers ⁅g, b⁆⁆ ≤ ⁅H, ⁅(⊤ : Subgroup G), zpowers x₀⁆⁆ := by
  let U : Subgroup G := centralizer (Set.range fun i : Fin m ↦ (u i : G))
  let U₀ : Subgroup G := U.normalCore
  have hU₀_norm : U₀.Normal := U.normalCore_normal
  have hbU : b ∈ U := U.normalCore_le hb_core
  have hgb_U : ⁅g, b⁆ ∈ U := by
    rw [commutatorElement_def]
    exact U.normalCore_le (U₀.mul_mem (hU₀_norm.conj_mem _ hb_core g) (U₀.inv_mem hb_core))
  have hx_H : b * ⁅g, x₀⁆ * b⁻¹ ∈ H := hH.conj_mem _ hx₀H b
  let yH : ↥H := ⟨⁅g, b⁆, hbH⟩
  let xH : ↥H := ⟨b * ⁅g, x₀⁆ * b⁻¹, hx_H⟩
  have hyx_eq : yH * xH = ⟨⁅g, b * x₀⁆, hbx₀H⟩ :=
    Subtype.ext (commutatorElement_mul_right_eq g b x₀).symm
  have hxH_card : (ConjClasses.mk xH).carrier.ncard = m :=
    (conjClass_subgroup_conj_finite_and_ncard hx₀H b).2.trans hx₀_card
  have hxH_cover : (ConjClasses.mk xH).carrier =
      Set.range fun i : Fin m ↦ u i * xH * (u i)⁻¹ := by
    rw [conjClass_subgroup_conj_eq hx₀H b, hu_cover, ← Set.range_comp]
    refine congrArg Set.range (funext fun i ↦ ?_)
    have hbu : (u i : G) * b = b * (u i : G) := mem_centralizer_iff.mp hbU (u i : G) ⟨i, rfl⟩
    apply Subtype.ext
    change b * ((u i : G) * ⁅g, x₀⁆ * (u i : G)⁻¹) * b⁻¹ =
      (u i : G) * (b * ⁅g, x₀⁆ * b⁻¹) * (u i : G)⁻¹
    calc
      b * ((u i : G) * ⁅g, x₀⁆ * (u i : G)⁻¹) * b⁻¹
          = (b * (u i : G)) * ⁅g, x₀⁆ * (b * (u i : G))⁻¹ := by group
      _ = ((u i : G) * b) * ⁅g, x₀⁆ * ((u i : G) * b)⁻¹ := by rw [hbu]
      _ = (u i : G) * (b * ⁅g, x₀⁆ * b⁻¹) * (u i : G)⁻¹ := by group
  have hyH_cent : yH ∈ centralizer (Set.range u) := by
    rw [mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact Subtype.ext (mem_centralizer_iff.mp hgb_U (u i : G) ⟨i, rfl⟩)
  have hmap : ⁅H, zpowers ⁅g, b⁆⁆ ≤ ⁅H, zpowers (b * ⁅g, x₀⁆ * b⁻¹)⁆ := by
    simpa only [map_commutator, Subgroup.map_top, H.range_subtype, MonoidHom.map_zpowers,
      H.coe_subtype] using map_mono (f := H.subtype)
        (commutator_top_zpowers_le_of_conj_cover hxH_card (hyx_eq ▸ hbx₀_bound.1)
          (hyx_eq ▸ hbx₀_bound.2) hxH_cover hyH_cent)
  have hKx₀_norm : (⁅(⊤ : Subgroup G), zpowers x₀⁆).Normal := commutator_top_normal (zpowers x₀)
  have hx_mem : b * ⁅g, x₀⁆ * b⁻¹ ∈ ⁅(⊤ : Subgroup G), zpowers x₀⁆ :=
    hKx₀_norm.conj_mem _ (commutator_mem_commutator (mem_top g) (mem_zpowers x₀)) b
  exact hmap.trans (commutator_mono_right (zpowers_le.mpr hx_mem))

/-- **Subgroup-restricted commutator inclusion (repaired ``, local form).** Let
`H = ⁅(⊤ : Subgroup G), closure A⁆`, let `a₀ ∈ A` and `h₀ ∈ G` satisfy `|⁅h₀, a₀⁆^H| = m` with
`H`-conjugacy class covered by `h : Fin m → ↥H`, let
`V₀ = (centralizer (Set.range fun i : Fin m ↦ (h i : G))).normalCore`, and suppose every
`⁅g, b⁆` (`g ∈ G`, `b ∈ closure A`) has a finite `H`-conjugacy class of size at most `m`. Then
`⁅H, ⁅V₀, V₀ ⊓ closure A⁆⁆ ≤ ⁅H, ⁅(⊤ : Subgroup G), zpowers a₀⁆⁆`. -/
theorem commutator_commutator_normalCore_inf_closure_le {m : ℕ} {G : Type*} [Group G]
    {A : Set G} {h₀ a₀ : G} (ha₀ : a₀ ∈ A)
    {h : Fin m → ↥⁅(⊤ : Subgroup G), closure A⁆}
    (ha₀_card : (ConjClasses.mk (⟨⁅h₀, a₀⁆,
      commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard = m)
    (hh_cover : (ConjClasses.mk (⟨⁅h₀, a₀⁆,
      commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier =
      Set.range fun i : Fin m ↦
        h i * ⟨⁅h₀, a₀⁆, commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ * (h i)⁻¹)
    (hm_closure : ∀ (g b : G) (hb : b ∈ closure A),
      (ConjClasses.mk (⟨⁅g, b⁆, commutator_mem_commutator (mem_top g) hb⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.Finite ∧
        (ConjClasses.mk (⟨⁅g, b⁆, commutator_mem_commutator (mem_top g) hb⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard ≤ m) :
    let V₀ := (centralizer (Set.range fun i : Fin m ↦ (h i : G))).normalCore
    ⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅V₀, V₀ ⊓ closure A⁆⁆ ≤
      ⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a₀⁆⁆ := by
  intro V₀
  let H : Subgroup G := ⁅(⊤ : Subgroup G), closure A⁆
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  let S : Subgroup G := ⁅H, ⁅(⊤ : Subgroup G), zpowers a₀⁆⁆
  have hKa₀_norm : (⁅(⊤ : Subgroup G), zpowers a₀⁆).Normal := commutator_top_normal (zpowers a₀)
  have hS_norm : S.Normal := commutator_normal H ⁅(⊤ : Subgroup G), zpowers a₀⁆
  let V : Subgroup G := centralizer (Set.range fun i : Fin m ↦ (h i : G))
  have hV₀_norm : V₀.Normal := V.normalCore_normal
  have ha₀_cl : a₀ ∈ closure A := subset_closure ha₀
  rw [commutator_commutator_le_iff]
  intro v hvV₀ b ⟨hbV₀, hbA⟩
  have h_h₀b : ⁅H, zpowers ⁅h₀, b⁆⁆ ≤ S :=
    commutator_zpowers_commutatorElement_le_of_mem_normalCore
      (commutator_mem_commutator (mem_top h₀) ha₀_cl) ha₀_card hh_cover
      (commutator_mem_commutator (mem_top h₀) hbA) hbV₀
      (commutator_mem_commutator (mem_top h₀) (mul_mem hbA ha₀_cl))
      (hm_closure h₀ (b * a₀) (mul_mem hbA ha₀_cl))
  have hva₀_V₀ : ⁅v, a₀⁆ ∈ V₀ := by
    have hid : ⁅v, a₀⁆ = v * (a₀ * v⁻¹ * a₀⁻¹) := by simp only [commutatorElement_def]; group
    exact hid ▸ V₀.mul_mem hvV₀ (hV₀_norm.conj_mem _ (V₀.inv_mem hvV₀) a₀)
  let yG : G := h₀ * ⁅v, a₀⁆ * h₀⁻¹
  have hy_V : yG ∈ V := V.normalCore_le (hV₀_norm.conj_mem _ hva₀_V₀ h₀)
  let yH : ↥H := ⟨yG, hH_norm.conj_mem _ (commutator_mem_commutator (mem_top v) ha₀_cl) h₀⟩
  let x₀H : ↥H := ⟨⁅h₀, a₀⁆, commutator_mem_commutator (mem_top h₀) ha₀_cl⟩
  let x₁H : ↥H := ⟨⁅h₀ * v, a₀⁆, commutator_mem_commutator (mem_top (h₀ * v)) ha₀_cl⟩
  let R : Set ↥H := Set.range fun i : Fin m ↦ h i * x₁H * (h i)⁻¹
  have hR_sub : R ⊆ (ConjClasses.mk x₁H).carrier := by
    rintro _ ⟨i, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨(h i)⁻¹, by group⟩
  have hR_img : R = (yH * ·) '' (ConjClasses.mk x₀H).carrier := by
    rw [hh_cover, ← Set.range_comp]
    refine congrArg Set.range (funext fun i ↦ ?_)
    have hhy : (h i : G) * yG = yG * (h i : G) := mem_centralizer_iff.mp hy_V (h i : G) ⟨i, rfl⟩
    apply Subtype.ext
    change (h i : G) * ⁅h₀ * v, a₀⁆ * (h i : G)⁻¹ = yG * ((h i : G) * ⁅h₀, a₀⁆ * (h i : G)⁻¹)
    rw [commutatorElement_mul_left_eq_conj_mul h₀ v a₀]
    calc
      (h i : G) * (yG * ⁅h₀, a₀⁆) * (h i : G)⁻¹
          = ((h i : G) * yG) * ⁅h₀, a₀⁆ * (h i : G)⁻¹ := by group
      _ = yG * ((h i : G) * ⁅h₀, a₀⁆ * (h i : G)⁻¹) := by rw [hhy]; group
  have hR_card : R.ncard = m := by
    rw [hR_img, Set.ncard_image_of_injective _ (mul_right_injective yH), ha₀_card]
  have hx₁_bnd := hm_closure (h₀ * v) a₀ ha₀_cl
  have hx₁_cover : (ConjClasses.mk x₁H).carrier = R :=
    (Set.eq_of_subset_of_ncard_le hR_sub (hx₁_bnd.2.trans_eq hR_card.symm) hx₁_bnd.1).symm
  have hx₁_card : (ConjClasses.mk x₁H).carrier.ncard = m := by rw [hx₁_cover, hR_card]
  have h_h₀vb : ⁅H, zpowers ⁅h₀ * v, b⁆⁆ ≤ S :=
    commutator_zpowers_commutatorElement_le_of_mem_normalCore
      (commutator_mem_commutator (mem_top (h₀ * v)) ha₀_cl) hx₁_card hx₁_cover
      (commutator_mem_commutator (mem_top (h₀ * v)) hbA) hbV₀
      (commutator_mem_commutator (mem_top (h₀ * v)) (mul_mem hbA ha₀_cl))
      (hm_closure (h₀ * v) (b * a₀) (mul_mem hbA ha₀_cl))
  have hconj_eq : h₀ * ⁅v, b⁆ * h₀⁻¹ = ⁅h₀ * v, b⁆ * ⁅h₀, b⁆⁻¹ := by
    rw [commutatorElement_mul_left_eq_conj_mul h₀ v b]; group
  exact (commutator_zpowers_conj_le_iff h₀ ⁅v, b⁆).mp
    (hconj_eq ▸ commutator_zpowers_mul_le h_h₀vb (commutator_zpowers_inv_le h_h₀b))

/-- Explicit `n`-dependent upper bound on the index of the coset-refined normal subgroup `W ≤ V₀`
in `exists_normal_commutator_inf_closure_le`. -/
def cosetRefinedIndexBound (n : ℕ) : ℕ :=
  let L := (n ^ ((n - 1) * n))!
  L ^ (L + 1)

/-- Unfolding of `cosetRefinedIndexBound`. -/
lemma cosetRefinedIndexBound_def (n : ℕ) :
    cosetRefinedIndexBound n =
      let L := (n ^ ((n - 1) * n))!
      L ^ (L + 1) := by
  rfl

/-- `cosetRefinedIndexBound n` is always at least `1`. -/
theorem one_le_cosetRefinedIndexBound (n : ℕ) : 1 ≤ cosetRefinedIndexBound n := by
  rw [cosetRefinedIndexBound_def]
  exact Nat.one_le_pow _ _ (Nat.factorial_pos _)

/-- Explicit `n`-dependent upper bound on the order of the normal subgroup `S_* ≥ S` in
`exists_normal_commutator_inf_closure_le`. -/
def cosetRefinedOrderBound (n : ℕ) : ℕ :=
  (singleCommutatorBound n) ^ ((n ^ ((n - 1) * n))! + 1)

/-- Unfolding of `cosetRefinedOrderBound`. -/
lemma cosetRefinedOrderBound_def (n : ℕ) :
    cosetRefinedOrderBound n =
      (singleCommutatorBound n) ^ ((n ^ ((n - 1) * n))! + 1) := by
  rfl

/-- `cosetRefinedOrderBound n` is always at least `1`. -/
theorem one_le_cosetRefinedOrderBound (n : ℕ) : 1 ≤ cosetRefinedOrderBound n := by
  rw [cosetRefinedOrderBound_def]
  exact Nat.one_le_pow _ _ (one_le_singleCommutatorBound n)

/-- **Coset-refined global commutator inclusion (repaired ``, global form).** Under the
Section 4 setup (`A⁻¹ = A`, `A * A ⊆ E * A`, `|⁅g, a⁆^G| ≤ n` for `a ∈ A`, `[G, ⟨E⟩]` centralizing
`H = [G, ⟨A⟩]`, `a₀ ∈ A` and `h₀ ∈ G` maximizing `|⁅h₀, a₀⁆^H| = m` with short `X`-word
conjugacy-class cover `h₁, ..., hₘ`, `V₀ = (C_G(h₁, ..., hₘ)).normalCore`, and
`S = [H, [G, a₀]]`), there exist a normal subgroup `W ≤ V₀` of finite index at most
`cosetRefinedIndexBound n` and a finite normal subgroup `S_*` (`S ≤ S_* ≤ H`) of order at most
`cosetRefinedOrderBound n` such that `⁅H, ⁅(⊤ : Subgroup G), W ⊓ closure A⁆⁆ ≤ S_*`. -/
theorem exists_normal_commutator_inf_closure_le {m n : ℕ} {G : Type*} [Group G]
    {A E : Set G} (hSymm : A⁻¹ = A) (hCov : A * A ⊆ E * A)
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n)
    (hE_cent : ⁅(⊤ : Subgroup G), closure E⁆ ≤
      centralizer ((⁅(⊤ : Subgroup G), closure A⁆ : Subgroup G) : Set G))
    {h₀ a₀ : G} (ha₀ : a₀ ∈ A)
    {h : Fin m → ↥⁅(⊤ : Subgroup G), closure A⁆}
    (ha₀_card : (ConjClasses.mk (⟨⁅h₀, a₀⁆,
      commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard = m)
    (hh_cover : (ConjClasses.mk (⟨⁅h₀, a₀⁆,
      commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier =
      Set.range fun i : Fin m ↦
        h i * ⟨⁅h₀, a₀⁆, commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ * (h i)⁻¹)
    (hh_len : ∀ i : Fin m,
      Monoid.setWordLength (Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c})
        (h i : G) ≤ m - 1)
    (hm_bound : ∀ (g a : G) (ha : a ∈ A),
      (ConjClasses.mk (⟨⁅g, a⁆,
        commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, a⁆,
        commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard ≤ m) :
    let H := ⁅(⊤ : Subgroup G), closure A⁆
    let V₀ := (centralizer (Set.range fun i : Fin m ↦ (h i : G))).normalCore
    let S := ⁅H, ⁅(⊤ : Subgroup G), zpowers a₀⁆⁆
    ∃ (W S_star : Subgroup G),
      W ≤ V₀ ∧ S ≤ S_star ∧ S_star ≤ H ∧
      W.Normal ∧ W.FiniteIndex ∧ W.index ≤ cosetRefinedIndexBound n ∧
      S_star.Normal ∧ Finite ↥S_star ∧ Nat.card ↥S_star ≤ cosetRefinedOrderBound n ∧
      ⁅H, ⁅(⊤ : Subgroup G), W ⊓ closure A⁆⁆ ≤ S_star := by
  classical
  intro H V₀ S
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  have hA_ne : A.Nonempty := ⟨a₀, ha₀⟩
  have hn : 1 ≤ n :=
    (Nat.succ_le_of_lt
      ((Set.ncard_pos (hConj 1 a₀ ha₀).1).mpr ⟨⁅1, a₀⁆, ConjClasses.mem_carrier_mk⟩)).trans
      (hConj 1 a₀ ha₀).2
  have hm_le_n : m ≤ n := by
    rw [← ha₀_card]
    exact (conjClass_subgroup_finite_and_ncard_le H
      (commutator_mem_commutator (mem_top h₀) (subset_closure ha₀))
      (hConj h₀ a₀ ha₀).1).2.trans (hConj h₀ a₀ ha₀).2
  let X : Set G := Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c}
  have hX_symm : X⁻¹ = X := commutatorConjSet_symm hSymm
  have hX_gen : closure X = H := commutatorConjSet_closure A
  have hX_conj := commutatorConjSet_conjClass hConj
  let V : Subgroup G := centralizer (Set.range fun i : Fin m ↦ (h i : G))
  obtain ⟨hV_fin, hV_idx_m⟩ := centralizer_finiteIndex_and_index_le_of_setWordLength_le
    hn hX_symm hX_conj (fun i ↦ hX_gen ▸ (h i).2) hh_len
  have hV_idx : V.index ≤ n ^ ((n - 1) * n) :=
    hV_idx_m.trans (Nat.pow_le_pow_right hn
      (Nat.mul_le_mul (Nat.sub_le_sub_right hm_le_n 1) hm_le_n))
  let L : ℕ := (n ^ ((n - 1) * n))!
  have hV₀_norm : V₀.Normal := V.normalCore_normal
  have hV₀_fin : V₀.FiniteIndex := inferInstance
  have hV₀_idx : V₀.index ≤ L :=
    V.index_normalCore_le_factorial_index.trans (Nat.factorial_le hV_idx)
  have hm_closure : ∀ (g b : G) (hb : b ∈ closure A),
      (ConjClasses.mk (⟨⁅g, b⁆,
          commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.Finite ∧
        (ConjClasses.mk (⟨⁅g, b⁆,
          commutator_mem_commutator (mem_top g) hb⟩ : ↥H)).carrier.ncard ≤ m :=
    fun g _ hb ↦ conjClass_commutator_closure_finite_and_ncard_le hA_ne hSymm hCov hE_cent
      hm_bound g hb
  have hlocal : ⁅H, ⁅V₀, V₀ ⊓ closure A⁆⁆ ≤ S :=
    commutator_commutator_normalCore_inf_closure_le ha₀ ha₀_card hh_cover hm_closure
  obtain ⟨C, -, hC_card, hC_cov⟩ := exists_finset_subset_covBySMul_subgroup Set.univ V₀
  choose b_max hbm_le hbm_max using fun c : C ↦
    exists_max_nat_image (ι := ↥(V₀ ⊓ closure A))
      (fun b ↦ (ConjClasses.mk
        (⟨⁅c.1, b.1⁆, commutator_mem_commutator (mem_top c.1) b.2.2⟩ : ↥H)).carrier.ncard)
      fun b ↦ (hm_closure c.1 b.1 b.2.2).2.trans hm_le_n
  let mc : C → ℕ := fun c ↦
    (ConjClasses.mk (⟨⁅c.1, (b_max c).1⁆,
      commutator_mem_commutator (mem_top c.1) (b_max c).2.2⟩ : ↥H)).carrier.ncard
  choose uc huc_cov _ hUc_fin hUc_idx using fun c : C ↦
    exists_conj_cover_and_centralizer_of_symm_gen hn (hbm_le c) hX_symm hX_gen hX_conj
      (commutator_mem_commutator (mem_top c.1) (b_max c).2.2)
      (hm_closure c.1 (b_max c).1 (b_max c).2.2).1 rfl
  let Uc : C → Subgroup G := fun c ↦ centralizer (Set.range fun i : Fin (mc c) ↦ (uc c i : G))
  let Nc : C → Subgroup G := fun c ↦ (Uc c).normalCore
  have hNc_norm : ∀ c : C, (Nc c).Normal := fun c ↦ (Uc c).normalCore_normal
  have hNc_fin : ∀ c : C, (Nc c).FiniteIndex := fun _ ↦ inferInstance
  let W : Subgroup G := V₀ ⊓ ⨅ c : C, Nc c
  have hInf_norm : (⨅ c : C, Nc c).Normal := normal_iInf_normal hNc_norm
  have hW_norm : W.Normal := inferInstance
  have hInf_fin : (⨅ c : C, Nc c).FiniteIndex := finiteIndex_iInf hNc_fin
  have hW_fin : W.FiniteIndex := inferInstance
  have hW_idx : W.index ≤ cosetRefinedIndexBound n := by
    rw [cosetRefinedIndexBound_def]
    calc
      W.index ≤ V₀.index * (⨅ c : C, Nc c).index := index_inf_le
      _ ≤ V₀.index * ∏ c : C, (Nc c).index := Nat.mul_le_mul_left _ (index_iInf_le Nc)
      _ ≤ L * ∏ _c : C, L := Nat.mul_le_mul hV₀_idx (Finset.prod_le_prod fun c _ ↦
            (Uc c).index_normalCore_le_factorial_index.trans (Nat.factorial_le (hUc_idx c)))
      _ = L * L ^ C.card := by simp
      _ ≤ L * L ^ L := Nat.mul_le_mul_left L
            (Nat.pow_le_pow_right (Nat.factorial_pos _) (hC_card.trans hV₀_idx))
      _ = L ^ (L + 1) := by rw [pow_succ, mul_comm]
  choose ec hec ac hac hbc_eq using fun c : C ↦
    Set.mem_mul.mp (closure_subset_closure_mul_self hA_ne hSymm hCov (b_max c).2.2)
  let Tc : C → Subgroup G := fun c ↦ ⁅H, ⁅(⊤ : Subgroup G), zpowers (ac c)⁆⁆
  have hTc_norm : ∀ c : C, (Tc c).Normal := fun c ↦ by
    have : (⁅(⊤ : Subgroup G), zpowers (ac c)⁆).Normal := commutator_top_normal (zpowers (ac c))
    exact commutator_normal H _
  have hbc_le_Tc : ∀ c : C, ⁅H, ⁅(⊤ : Subgroup G), zpowers (b_max c).1⁆⁆ ≤ Tc c := by
    intro c
    rw [commutator_top_zpowers_le_iff]
    intro g
    have hb_eq : (b_max c).1 = ec c * ac c := (hbc_eq c).symm
    rw [hb_eq, commutatorElement_mul_right_eq]
    have hge_le : ⁅H, zpowers ⁅g, ec c⁆⁆ ≤ Tc c := by
      rw [commutator_zpowers_le_iff_forall]
      intro h' hh'
      have hcent := hE_cent (commutator_mem_commutator (mem_top g) (hec c))
      have h1 : ⁅h', ⁅g, ec c⁆⁆ = 1 :=
        commutatorElement_eq_one_iff_commute.mpr (mem_centralizer_iff.mp hcent h' hh')
      exact h1 ▸ one_mem (Tc c)
    have hga_le : ⁅H, zpowers ⁅g, ac c⁆⁆ ≤ Tc c :=
      commutator_mono_right (zpowers_le.mpr
        (commutator_mem_commutator (mem_top g) (mem_zpowers (ac c))))
    exact commutator_zpowers_mul_le hge_le
      ((commutator_zpowers_conj_le_iff (ec c) ⁅g, ac c⁆).mpr hga_le)
  obtain ⟨hSC_norm, hSC_le_H, hSC_fin, hSC_card'⟩ :=
    finite_iSup_normal_and_card_pow_le (Finset.univ : Finset C) H Tc
      (one_le_singleCommutatorBound n) (by simpa using hC_card.trans hV₀_idx)
      (fun _ _ ↦ commutator_le_left H _) (fun c _ ↦ hTc_norm c)
      (fun c _ ↦ finite_and_card_commutator_commutator_top_zpowers_le hConj (hac c))
  have hKa₀_norm : (⁅(⊤ : Subgroup G), zpowers a₀⁆).Normal := commutator_top_normal (zpowers a₀)
  have hS_norm : S.Normal := commutator_normal H ⁅(⊤ : Subgroup G), zpowers a₀⁆
  obtain ⟨hS_fin, hS_card⟩ := finite_and_card_commutator_commutator_top_zpowers_le hConj ha₀
  let S_star : Subgroup G := S ⊔ ⨆ c ∈ (Finset.univ : Finset C), Tc c
  have hSstar_norm : S_star.Normal := sup_normal S _
  obtain ⟨hSstar_fin, hSstar_card_mul⟩ := finite_le_sup_normal_and_card_le
    (commutator_le_left H ⁅(⊤ : Subgroup G), zpowers a₀⁆) le_rfl hS_card hSC_card'
  have hSstar_card : Nat.card ↥S_star ≤ cosetRefinedOrderBound n := by
    refine hSstar_card_mul.trans ?_
    rw [cosetRefinedOrderBound_def, pow_succ, mul_comm]
  have hcomm_W : ⁅H, ⁅(⊤ : Subgroup G), W ⊓ closure A⁆⁆ ≤ S_star := by
    rw [commutator_commutator_le_iff]
    intro g _ b ⟨hbW, hbA⟩
    obtain ⟨d, hdC, hgd⟩ := Set.mem_iUnion₂.mp (hC_cov (Set.mem_univ g))
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hgd
    let c : C := ⟨d, hdC⟩
    have hprod_mem : b * (b_max c).1 ∈ V₀ ⊓ closure A :=
      ⟨V₀.mul_mem hbW.1 (b_max c).2.1, mul_mem hbA (b_max c).2.2⟩
    have hc_le : ⁅H, zpowers ⁅c.1, b⁆⁆ ≤ Tc c :=
      (commutator_zpowers_commutatorElement_le_of_mem_normalCore
        (commutator_mem_commutator (mem_top c.1) (b_max c).2.2) rfl (huc_cov c)
        (commutator_mem_commutator (mem_top c.1) hbA) (mem_iInf.mp hbW.2 c)
        (commutator_mem_commutator (mem_top c.1) hprod_mem.2)
        ⟨(hm_closure c.1 (b * (b_max c).1) hprod_mem.2).1,
          hbm_max c ⟨b * (b_max c).1, hprod_mem⟩⟩).trans (hbc_le_Tc c)
    have hlocal_v : ⁅H, zpowers ⁅d⁻¹ * g, b⁆⁆ ≤ S :=
      (commutator_commutator_le_iff.mp hlocal) (d⁻¹ * g) hgd b ⟨hbW.1, hbA⟩
    rw [show g = c.1 * (d⁻¹ * g) from (mul_inv_cancel_left d g).symm,
      commutatorElement_mul_left_eq_conj_mul]
    exact commutator_zpowers_mul_le
      ((commutator_zpowers_conj_le_iff c.1 ⁅d⁻¹ * g, b⁆).mpr (hlocal_v.trans le_sup_left))
      (hc_le.trans ((le_biSup Tc (Finset.mem_univ c)).trans le_sup_right))
  exact ⟨W, S_star, inf_le_left, le_sup_left, sup_le (commutator_le_left H _) hSC_le_H,
    hW_norm, hW_fin, hW_idx, hSstar_norm, hSstar_fin, hSstar_card, hcomm_W⟩

end LemmaTwoRepaired

end

end Papers.arxiv_2102_11857
