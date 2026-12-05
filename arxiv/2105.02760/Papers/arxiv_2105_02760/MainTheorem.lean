module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Sharply transitive sets in
   $\mathrm{PGL}_2(K)$", arXiv:2105.02760, https://arxiv.org/abs/2105.02760, DOI:
   https://doi.org/10.1515/advgeom-2021-0029. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.SharplyTransitive
public import Papers.arxiv_2105_02760.ProjectiveLineOps

import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Papers.arxiv_2105_02760.TangentLemma

/-!
# Bader–Lunardon–Thas Theorem for Sharply Transitive Subsets of $\mathrm{PGL}(2, K)$

Formalization of Sean Eberhard's direct finite-field proof of the Bader–Lunardon–Thas theorem on
sharply transitive (regular) subsets of $\mathrm{PGL}(2, K)$ acting on $\mathbb{P}_K(K^2)$, its
abstract coset corollary, and intended-domain non-vacuity witnesses (universal non-split tori,
shifted cosets, and concrete $\mathbb{F}_3$ and $\mathbb{F}_2$ instantiations).

## Main declarations

* `Papers.arxiv_2105_02760.mul_mem_of_isSharplyTransitive_one_mem`: multiplicative closure of a
  $1$-containing sharply transitive subset of $\mathrm{PGL}(2, K)$ over a finite field $K$.
* `Papers.arxiv_2105_02760.exists_subgroup_eq_of_isSharplyTransitive_one_mem`: the
  Bader–Lunardon–Thas theorem (subgroup form).
* `Papers.arxiv_2105_02760.exists_regular_subgroup_eq_of_isSharplyTransitive_one_mem`: the
  Bader–Lunardon–Thas theorem (simply transitive subgroup form).
* `Papers.arxiv_2105_02760.exists_leftCoset_subgroup_of_isSharplyTransitive`,
  `Papers.arxiv_2105_02760.exists_rightCoset_subgroup_of_isSharplyTransitive`,
  `Papers.arxiv_2105_02760.exists_leftCoset_and_rightCoset_subgroup_of_isSharplyTransitive`,
  `Papers.arxiv_2105_02760.isSharplyTransitive_iff_exists_leftCoset_regularSubgroup`:
  left-coset, right-coset, dual, and biconditional forms of the Abstract Corollary.
* `Papers.arxiv_2105_02760.isSharplyTransitive_nonSplitTorusPGL`,
  `Papers.arxiv_2105_02760.isSimplyTransitive_nonSplitTorusPGL`,
  `Papers.arxiv_2105_02760.upperUnit_mul_nonSplitTorusPGL_witness`: universal
  quadratic-extension non-split torus and shifted non-subgroup coset witnesses.
* `Papers.arxiv_2105_02760.zmodThree_nonSplitTorus_witness`,
  `Papers.arxiv_2105_02760.zmodTwo_nonSplitTorus_witness`: concrete finite-field witnesses over
  $\mathbb{F}_3$ and $\mathbb{F}_2$ exercising the main theorem, coset corollary, and tangent
  lemma jointly.

## Source correspondence

* `P1.tex`:
  - `` (lines 161–165, proof lines 225–269):
    `Papers.arxiv_2105_02760.mul_mem_of_isSharplyTransitive_one_mem`,
    `Papers.arxiv_2105_02760.exists_subgroup_eq_of_isSharplyTransitive_one_mem`,
    `Papers.arxiv_2105_02760.exists_regular_subgroup_eq_of_isSharplyTransitive_one_mem`.
  - Abstract (lines 136–137):
    `Papers.arxiv_2105_02760.exists_leftCoset_subgroup_of_isSharplyTransitive`,
    `Papers.arxiv_2105_02760.exists_rightCoset_subgroup_of_isSharplyTransitive`,
    `Papers.arxiv_2105_02760.exists_leftCoset_and_rightCoset_subgroup_of_isSharplyTransitive`,
    `Papers.arxiv_2105_02760.isSharplyTransitive_iff_exists_leftCoset_regularSubgroup`.
  - Intended-domain non-vacuity witnesses:
    `Papers.arxiv_2105_02760.isSharplyTransitive_nonSplitTorusPGL`,
    `Papers.arxiv_2105_02760.isSimplyTransitive_nonSplitTorusPGL`,
    `Papers.arxiv_2105_02760.upperUnit_mul_nonSplitTorusPGL_witness`,
    `Papers.arxiv_2105_02760.zmodThree_nonSplitTorus_witness`,
    `Papers.arxiv_2105_02760.zmodTwo_nonSplitTorus_witness`.

## Formalization Notes

None. (Line 143 of `P1.tex` has a minor prose typo writing
"unique $g \in G$" where "unique $g \in S$" is intended; this does not affect any formal claim.)
-/

public section

namespace Papers.arxiv_2105_02760

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix Matrix.ProjGenLinGroup CircleGeometry PaperLib

section MainTheorem

private lemma prod_eq_upperUnitPGL_of_entries {K : Type*} [Field K]
    {M₁ M₂ M₄ : GL (Fin 2) K} (s : K)
    (hM₁ : M₁ 0 0 = 0) (hM₂ : M₂ 0 1 = 0) (hM₄ : M₄ 1 1 = 0)
    (hkey : M₁ 0 1 * M₂ 1 1 * 1 * M₄ 1 0 = M₁ 1 0 * M₂ 0 0 * 1 * M₄ 0 1) :
    ∃ w : K,
      (mk M₄ : PGL(2, K)) * (mk M₂)⁻¹ * mk M₁ * (upperUnitPGL s)⁻¹ = upperUnitPGL w := by
  have hM₂_ne := gl_ne_zero_of_zero_one_eq_zero hM₂
  have ha₂ : M₂ 0 0 ≠ 0 := hM₂_ne.1
  have hd₂ : M₂ 1 1 ≠ 0 := hM₂_ne.2
  let N₂ : GL (Fin 2) K :=
    { val := Matrix.of fun
        | 0, 0 => (M₂ 0 0)⁻¹
        | 0, 1 => 0
        | 1, 0 => -M₂ 1 0 / (M₂ 0 0 * M₂ 1 1)
        | 1, 1 => (M₂ 1 1)⁻¹
      inv := (M₂ : Matrix (Fin 2) (Fin 2) K)
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ha₂]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂]
        · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
          field_simp; ring
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂, hd₂]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂, ha₂]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂]
        · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
          field_simp; ring
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hd₂] }
  have hM₂_inv : M₂⁻¹ = N₂ := mul_eq_one_iff_inv_eq.mp (Units.ext N₂.inv_val)
  let P : GL (Fin 2) K := M₄ * N₂ * M₁ * upperUnitGL (-s)
  have hP10 : P 1 0 = 0 := by
    simp [P, N₂, Matrix.mul_apply, Fin.sum_univ_two, hM₁, hM₄]
  have hP00 : P 0 0 = M₄ 0 1 * (M₂ 1 1)⁻¹ * M₁ 1 0 := by
    simp [P, N₂, Matrix.mul_apply, Fin.sum_univ_two, hM₁]
  have hP11 : P 1 1 = M₄ 1 0 * (M₂ 0 0)⁻¹ * M₁ 0 1 := by
    simp [P, N₂, Matrix.mul_apply, Fin.sum_univ_two, hM₁, hM₄]
  have hP00_11 : P 0 0 = P 1 1 := by
    rw [hP00, hP11]
    field_simp
    linear_combination -hkey
  have hP11_ne : P 1 1 ≠ 0 := (gl_ne_zero_of_one_zero_eq_zero hP10).2
  let c : Kˣ := Units.mk0 (P 1 1) hP11_ne
  let w : K := P 0 1 / P 1 1
  have hP_eq : P = upperUnitGL w * GeneralLinearGroup.scalar (Fin 2) c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c, w, hP00_11, hP10, div_mul_cancel₀ _ hP11_ne, Matrix.mul_diagonal]
  refine ⟨w, ?_⟩
  calc (mk M₄ : PGL(2, K)) * (mk M₂)⁻¹ * mk M₁ * (upperUnitPGL s)⁻¹
    _ = mk M₄ * mk M₂⁻¹ * mk M₁ * mk (upperUnitGL (-s)) := by
      rw [map_inv, upperUnitPGL_inv, upperUnitPGL_def]
    _ = mk P := by
      rw [hM₂_inv]
      simp only [P, map_mul]
    _ = mk (upperUnitGL w * GeneralLinearGroup.scalar (Fin 2) c) := by rw [hP_eq]
    _ = upperUnitPGL w := by
      rw [map_mul, mk_scalar, mul_one, upperUnitPGL_def]

/-- Main closure step for Eberhard's proof of the Bader–Lunardon–Thas theorem: if $K$ is a
finite field and $S \subseteq \mathrm{PGL}(2, K)$ is sharply transitive on $\mathbb{P}_K(K^2)$
with $1 \in S$, then $S$ is closed under multiplication. -/
theorem mul_mem_of_isSharplyTransitive_one_mem {K : Type*} [Field K] [Finite K]
    {S : Set PGL(2, K)} (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S)
    (h1 : (1 : PGL(2, K)) ∈ S) {g h : PGL(2, K)} (hg : g ∈ S) (hh : h ∈ S) :
    g * h ∈ S := by
  by_cases hg1 : g = 1
  · rw [hg1, one_mul]; exact hh
  by_cases hh1 : h = 1
  · rw [hh1, mul_one]; exact hg
  classical
  have hP_fin : Finite (ℙ K (Fin 2 → K)) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_projLine]; omega)
  have hS_fin : Finite S := Finite.of_equiv _ (MulAction.equivOfBasepoint hS (projInfty K)).symm
  let _ := Fintype.ofFinite (ℙ K (Fin 2 → K))
  let _ := Fintype.ofFinite S
  let kfn : ℙ K (Fin 2 → K) → S := fun p ↦
    ⟨(hS.exists_mem_smul_eq (h⁻¹ • p) (g • p)).choose,
      (hS.exists_mem_smul_eq (h⁻¹ • p) (g • p)).choose_spec.1⟩
  have hkfn_smul (p : ℙ K (Fin 2 → K)) : (kfn p : PGL(2, K)) • (h⁻¹ • p) = g • p :=
    (hS.exists_mem_smul_eq (h⁻¹ • p) (g • p)).choose_spec.2
  have hne (p : ℙ K (Fin 2 → K)) : (kfn p : PGL(2, K)) ≠ h := by
    intro hkh
    have hp : g • p = p := by
      calc g • p = (kfn p : PGL(2, K)) • (h⁻¹ • p) := (hkfn_smul p).symm
      _ = h • (h⁻¹ • p) := by rw [hkh]
      _ = p := smul_inv_smul h p
    exact hS.smul_ne_self_of_one_mem h1 hg hg1 p hp
  let f : ℙ K (Fin 2 → K) → {s : S // s ≠ (⟨h, hh⟩ : S)} :=
    fun p ↦ ⟨kfn p, fun hs ↦ hne p (congrArg Subtype.val hs)⟩
  have hcard_lt :
      Fintype.card {s : S // s ≠ (⟨h, hh⟩ : S)} < Fintype.card (ℙ K (Fin 2 → K)) := by
    have hcard_S : Fintype.card S = Fintype.card (ℙ K (Fin 2 → K)) :=
      Fintype.card_congr (MulAction.equivOfBasepoint hS (projInfty K))
    have hpos : 0 < Fintype.card S :=
      Fintype.card_pos_iff.mpr ⟨⟨h, hh⟩⟩
    rw [Fintype.card_subtype_compl (p := (· = (⟨h, hh⟩ : S))),
      Fintype.card_subtype_eq, hcard_S]
    omega
  obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let k : PGL(2, K) := (kfn x).1
  have hk : k ∈ S := (kfn x).2
  have hkx : k • (h⁻¹ • x) = g • x := hkfn_smul x
  have hky : k • (h⁻¹ • y) = g • y := by
    have hkeq : kfn x = kfn y := congrArg Subtype.val hfxy
    simpa only [k, hkeq] using hkfn_smul y
  have hfix_x : (h * k⁻¹ * g) • x = x := by
    rw [mul_smul, mul_smul, ← hkx, inv_smul_smul, smul_inv_smul]
  have hfix_y : (h * k⁻¹ * g) • y = y := by
    rw [mul_smul, mul_smul, ← hky, inv_smul_smul, smul_inv_smul]
  have hx_gx : x ≠ g • x := (hS.smul_ne_self_of_one_mem h1 hg hg1 x).symm
  obtain ⟨t, htx, htgx⟩ := exists_pgl_smul_projInfty_projZero hx_gx
  let S' : Set PGL(2, K) := (fun m ↦ t⁻¹ * m * t) '' S
  have hS' : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S' := by
    simpa only [inv_inv] using hS.image_conj t⁻¹
  let g' : PGL(2, K) := t⁻¹ * g * t
  let h' : PGL(2, K) := t⁻¹ * h * t
  let k' : PGL(2, K) := t⁻¹ * k * t
  let y' : ℙ K (Fin 2 → K) := t⁻¹ • y
  have h1' : (1 : PGL(2, K)) ∈ S' := ⟨1, h1, by simp⟩
  have hg' : g' ∈ S' := ⟨g, hg, rfl⟩
  have hh' : h' ∈ S' := ⟨h, hh, rfl⟩
  have hk' : k' ∈ S' := ⟨k, hk, rfl⟩
  have hy'_ne : y' ≠ projInfty K := fun hy' ↦ hxy.symm <| by
    calc y = t • y' := (smul_inv_smul t y).symm
    _ = t • projInfty K := by rw [hy']
    _ = x := htx
  have hg'_smul : g' • projInfty K = projZero K := by
    rw [mul_smul, mul_smul, htx, ← htgx, inv_smul_smul]
  have hk'_smul : k' • (h'⁻¹ • projInfty K) = projZero K := by
    calc k' • (h'⁻¹ • projInfty K)
      _ = (t⁻¹ * k * h⁻¹ * t) • projInfty K := by
        rw [← mul_smul]; congr 1; dsimp only [k', h']; group
      _ = t⁻¹ • (k • (h⁻¹ • (t • projInfty K))) := by simp only [mul_smul]
      _ = t⁻¹ • (k • (h⁻¹ • x)) := by rw [htx]
      _ = t⁻¹ • (g • x) := by rw [hkx]
      _ = projZero K := by rw [← htgx, inv_smul_smul]
  have hh'_ne : h' • projInfty K ≠ projInfty K := by
    have hh'1 : h' ≠ 1 := fun h_eq ↦ hh1 (by
      calc h = t * h' * t⁻¹ := by dsimp only [h']; group
      _ = 1 := by rw [h_eq]; group)
    exact hS'.smul_ne_self_of_one_mem h1' hh' hh'1 (projInfty K)
  have hconj_prod : h' * k'⁻¹ * g' = t⁻¹ * (h * k⁻¹ * g) * t := by
    dsimp only [h', k', g']; group
  have hprod_fix_inf : (h' * k'⁻¹ * g') • projInfty K = projInfty K := by
    rw [hconj_prod, mul_smul, mul_smul, htx, hfix_x, ← htx, inv_smul_smul]
  have hprod_fix_y' : (h' * k'⁻¹ * g') • y' = y' := by
    rw [hconj_prod, mul_smul, mul_smul, smul_inv_smul, hfix_y]
  obtain ⟨s, hs⟩ := exists_upperUnitPGL_mul_smul_projZero_eq_projInfty hh'_ne
  let u : PGL(2, K) := upperUnitPGL s
  have hu_smul_inf : u • projInfty K = projInfty K := upperUnitPGL_smul_projInfty s
  have hku_smul : (k' * u) • projZero K = projZero K := by
    have hu0 : u • projZero K = h'⁻¹ • projInfty K :=
      eq_inv_smul_iff.mpr (by rw [← mul_smul]; exact hs)
    rw [mul_smul, hu0, hk'_smul]
  let S'' : Set PGL(2, K) := (· * u) '' S'
  have hS'' : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S'' := hS'.image_mul_right u
  have hg'' : g' * u ∈ S'' := ⟨g', hg', rfl⟩
  have hk'' : k' * u ∈ S'' := ⟨k', hk', rfl⟩
  have hu'' : u ∈ S'' := ⟨1, h1', one_mul u⟩
  have hh'' : h' * u ∈ S'' := ⟨h', hh', rfl⟩
  obtain ⟨M₁, hM₁_mk, hM₁_00, -, -⟩ := exists_gl_of_smul_projInfty_eq_projZero
    (by rw [mul_smul, hu_smul_inf, hg'_smul] : (g' * u) • projInfty K = projZero K)
  obtain ⟨M₂, hM₂_mk, hM₂_01, -, -⟩ := exists_gl_of_smul_projZero_eq_projZero hku_smul
  let M₃ : GL (Fin 2) K := upperUnitGL s
  have hM₃_mk : (mk M₃ : PGL(2, K)) = u := (upperUnitPGL_def s).symm
  have hM₃_10 : M₃ 1 0 = 0 := upperUnitGL_apply_one_zero s
  obtain ⟨M₄, hM₄_mk, hM₄_11, -, -⟩ := exists_gl_of_smul_projZero_eq_projInfty hs
  have hkey := eberhard_key_lemma hS'' (hM₁_mk.symm ▸ hg'') (hM₂_mk.symm ▸ hk'')
    (hM₃_mk.symm ▸ hu'') (hM₄_mk.symm ▸ hh'') hM₁_00 hM₂_01 hM₃_10 hM₄_11
  rw [upperUnitGL_apply_zero_zero, upperUnitGL_apply_one_one] at hkey
  obtain ⟨w, hw⟩ := prod_eq_upperUnitPGL_of_entries s hM₁_00 hM₂_01 hM₄_11 hkey
  have hprod_eq_u : h' * k'⁻¹ * g' = upperUnitPGL w := by
    calc h' * k'⁻¹ * g'
      _ = (h' * u) * (k' * u)⁻¹ * (g' * u) * u⁻¹ := by group
      _ = (mk M₄ : PGL(2, K)) * (mk M₂)⁻¹ * mk M₁ * (upperUnitPGL s)⁻¹ := by
        rw [hM₁_mk, hM₂_mk, hM₄_mk]
      _ = upperUnitPGL w := hw
  obtain hy_inf | ⟨r, hr⟩ := projLine_eq_projInfty_or_exists_projChart y'
  · exact (hy'_ne hy_inf).elim
  have hw_one : upperUnitPGL w = 1 :=
    upperUnitPGL_eq_one_of_smul_projChart_eq_self (hr ▸ hprod_eq_u ▸ hprod_fix_y')
  have hprod_one : h * k⁻¹ * g = 1 := by
    have hconj1 : t⁻¹ * (h * k⁻¹ * g) * t = 1 := by rw [← hconj_prod, hprod_eq_u, hw_one]
    calc h * k⁻¹ * g = t * (t⁻¹ * (h * k⁻¹ * g) * t) * t⁻¹ := by group
    _ = 1 := by rw [hconj1]; group
  have hghk : g * h = k := by
    have hk_inv_g : k⁻¹ * g = h⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hprod_one)
    calc g * h = k * (k⁻¹ * g) * h := by group
    _ = k * h⁻¹ * h := by rw [hk_inv_g]
    _ = k := by group
  exact hghk ▸ hk

/-- **Bader–Lunardon–Thas theorem** (Eberhard's direct proof): if $K$ is a finite field and
$S \subseteq \mathrm{PGL}(2, K)$ is sharply transitive on $\mathbb{P}_K(K^2)$ with $1 \in S$, then
$S$ is the underlying set of a subgroup $H \le \mathrm{PGL}(2, K)$. -/
theorem exists_subgroup_eq_of_isSharplyTransitive_one_mem {K : Type*} [Field K] [Finite K]
    {S : Set PGL(2, K)} (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S)
    (h1 : (1 : PGL(2, K)) ∈ S) :
    ∃ H : Subgroup PGL(2, K), (H : Set PGL(2, K)) = S :=
  hS.exists_subgroup_eq_of_mul_closed h1
    fun _ _ hg hh ↦ mul_mem_of_isSharplyTransitive_one_mem hS h1 hg hh

/-- **Bader–Lunardon–Thas theorem** (regular-subgroup form): if $K$ is a finite field and
$S \subseteq \mathrm{PGL}(2, K)$ is sharply transitive on $\mathbb{P}_K(K^2)$ with $1 \in S$, then
$S$ is the underlying set of a subgroup $H \le \mathrm{PGL}(2, K)$ acting simply transitively on
$\mathbb{P}_K(K^2)$. -/
theorem exists_regular_subgroup_eq_of_isSharplyTransitive_one_mem {K : Type*} [Field K] [Finite K]
    {S : Set PGL(2, K)} (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S)
    (h1 : (1 : PGL(2, K)) ∈ S) :
    ∃ H : Subgroup PGL(2, K),
      (H : Set PGL(2, K)) = S ∧ MulAction.IsSimplyTransitive H (ℙ K (Fin 2 → K)) := by
  obtain ⟨H, hH⟩ := exists_subgroup_eq_of_isSharplyTransitive_one_mem hS h1
  exact ⟨H, hH, MulAction.isSharplyTransitive_coe_subgroup_iff.mp (hH ▸ hS)⟩

end MainTheorem

section AbstractCorollary

/-- **Abstract Corollary** (left-coset form): every sharply transitive subset of
$\mathrm{PGL}(2, K)$ over a finite field $K$ is a left coset of a simply transitive subgroup of
$\mathrm{PGL}(2, K)$. -/
theorem exists_leftCoset_subgroup_of_isSharplyTransitive {K : Type*} [Field K] [Finite K]
    {S : Set PGL(2, K)} (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S) :
    ∃ g₀ ∈ S, ∃ H : Subgroup PGL(2, K),
      (g₀ * ·) '' (H : Set PGL(2, K)) = S ∧ MulAction.IsSimplyTransitive H (ℙ K (Fin 2 → K)) := by
  obtain ⟨g₀, hg₀⟩ := hS.nonempty_of_nonempty
  exact ⟨g₀, hg₀, MulAction.exists_leftCoset_subgroup_of_mem hS hg₀
    fun _ hT h1 ↦ exists_subgroup_eq_of_isSharplyTransitive_one_mem hT h1⟩

/-- **Abstract Corollary** (right-coset form): every sharply transitive subset of
$\mathrm{PGL}(2, K)$ over a finite field $K$ is a right coset of a simply transitive subgroup of
$\mathrm{PGL}(2, K)$. -/
theorem exists_rightCoset_subgroup_of_isSharplyTransitive {K : Type*} [Field K] [Finite K]
    {S : Set PGL(2, K)} (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S) :
    ∃ g₀ ∈ S, ∃ H : Subgroup PGL(2, K),
      (· * g₀) '' (H : Set PGL(2, K)) = S ∧ MulAction.IsSimplyTransitive H (ℙ K (Fin 2 → K)) := by
  obtain ⟨g₀, hg₀⟩ := hS.nonempty_of_nonempty
  exact ⟨g₀, hg₀, MulAction.exists_rightCoset_subgroup_of_mem hS hg₀
    fun _ hT h1 ↦ exists_subgroup_eq_of_isSharplyTransitive_one_mem hT h1⟩

/-- **Abstract Corollary** (simultaneous left- and right-coset form): every sharply transitive
subset of $\mathrm{PGL}(2, K)$ over a finite field $K$ admits $g_0 \in S$ and simply transitive
subgroups $H, H' \le \mathrm{PGL}(2, K)$ with $S = g_0 H = H' g_0$. -/
theorem exists_leftCoset_and_rightCoset_subgroup_of_isSharplyTransitive
    {K : Type*} [Field K] [Finite K] {S : Set PGL(2, K)}
    (hS : MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S) :
    ∃ g₀ ∈ S,
      (∃ H : Subgroup PGL(2, K),
        (g₀ * ·) '' (H : Set PGL(2, K)) = S ∧ MulAction.IsSimplyTransitive H (ℙ K (Fin 2 → K))) ∧
      (∃ H' : Subgroup PGL(2, K),
        (· * g₀) '' (H' : Set PGL(2, K)) = S ∧
          MulAction.IsSimplyTransitive H' (ℙ K (Fin 2 → K))) :=
  MulAction.exists_leftCoset_and_rightCoset_subgroup hS
    fun _ hT h1 ↦ exists_subgroup_eq_of_isSharplyTransitive_one_mem hT h1

/-- **Abstract Corollary** (biconditional characterization): a subset
$S \subseteq \mathrm{PGL}(2, K)$ over a finite field $K$ is sharply transitive on
$\mathbb{P}_K(K^2)$ if and only if it is a left coset of a simply transitive subgroup. -/
theorem isSharplyTransitive_iff_exists_leftCoset_regularSubgroup
    {K : Type*} [Field K] [Finite K] (S : Set PGL(2, K)) :
    MulAction.IsSharplyTransitive (ℙ K (Fin 2 → K)) S ↔
      ∃ g₀ : PGL(2, K), ∃ H : Subgroup PGL(2, K),
        (g₀ * ·) '' (H : Set PGL(2, K)) = S ∧ MulAction.IsSimplyTransitive H (ℙ K (Fin 2 → K)) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨g₀, -, H, hcoset, hH⟩ := exists_leftCoset_subgroup_of_isSharplyTransitive hS
    exact ⟨g₀, H, hcoset, hH⟩
  · rintro ⟨g₀, H, hcoset, hH⟩
    rw [← hcoset]
    exact (MulAction.isSharplyTransitive_coe_subgroup_iff.mpr hH).image_mul_left g₀

end AbstractCorollary

section Witnesses

/-- Over any field $F$ and quadratic extension $E/F$, the non-split torus subgroup
`nonSplitTorusPGL F E` is sharply transitive on $\mathbb{P}_F(F^2)$. -/
theorem isSharplyTransitive_nonSplitTorusPGL {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    MulAction.IsSharplyTransitive (ℙ F (Fin 2 → F)) (nonSplitTorusPGL F E : Set PGL(2, F)) :=
  fun p q ↦ forall_existsUnique_nonSplitTorusPGL_smul_eq p q

/-- Over any field $F$ and quadratic extension $E/F$, the non-split torus subgroup
`nonSplitTorusPGL F E` acts simply transitively on $\mathbb{P}_F(F^2)$. -/
theorem isSimplyTransitive_nonSplitTorusPGL {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    MulAction.IsSimplyTransitive (nonSplitTorusPGL F E) (ℙ F (Fin 2 → F)) :=
  MulAction.isSharplyTransitive_coe_subgroup_iff.mp isSharplyTransitive_nonSplitTorusPGL

/-- For any quadratic field extension $E/F$, shifting `nonSplitTorusPGL F E` on the left by
`upperUnitPGL (1 : F)` yields a sharply transitive subset of $\mathrm{PGL}(2, F)$ that does not
contain $1$ and is not a subgroup. -/
theorem upperUnit_mul_nonSplitTorusPGL_witness {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    let S : Set PGL(2, F) :=
      (upperUnitPGL (1 : F) * ·) '' (nonSplitTorusPGL F E : Set PGL(2, F))
    MulAction.IsSharplyTransitive (ℙ F (Fin 2 → F)) S ∧
      (1 : PGL(2, F)) ∉ S ∧
      ¬ ∃ H : Subgroup PGL(2, F), (H : Set PGL(2, F)) = S := by
  intro S
  have hS : MulAction.IsSharplyTransitive (ℙ F (Fin 2 → F)) S :=
    (isSharplyTransitive_nonSplitTorusPGL (F := F) (E := E)).image_mul_left (upperUnitPGL (1 : F))
  have h1 : (1 : PGL(2, F)) ∉ S := by
    rintro ⟨g, hg, hmul⟩
    have hg_inv : g = (upperUnitPGL (1 : F))⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hu_mem : upperUnitPGL (1 : F) ∈ nonSplitTorusPGL F E := by
      have : g⁻¹ ∈ nonSplitTorusPGL F E := (nonSplitTorusPGL F E).inv_mem hg
      simpa [hg_inv] using this
    exact upperUnitPGL_one_notMem_nonSplitTorusPGL hu_mem
  have hnot : ¬ ∃ H : Subgroup PGL(2, F), (H : Set PGL(2, F)) = S := by
    rintro ⟨H, hH⟩
    exact h1 (hH ▸ H.one_mem)
  exact ⟨hS, h1, hnot⟩

private lemma exists_tangent_quadruple_nonSplitTorus_coset {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    let S' : Set PGL(2, F) :=
      (upperUnitPGL (1 : F) * ·) '' (nonSplitTorusPGL F E : Set PGL(2, F))
    ∃ M₁ M₂ M₃ M₄ : GL (Fin 2) F,
      mk M₁ ∈ S' ∧ mk M₂ ∈ S' ∧ mk M₃ ∈ S' ∧ mk M₄ ∈ S' ∧
        mk M₂ ≠ mk M₃ ∧
        M₁ 0 0 = 0 ∧ M₂ 0 1 = 0 ∧ M₃ 1 0 = 0 ∧ M₄ 1 1 = 0 ∧
        M₁ 0 1 * M₂ 1 1 * M₃ 0 0 * M₄ 1 0 = M₁ 1 0 * M₂ 0 0 * M₃ 1 1 * M₄ 0 1 := by
  intro S'
  have hH : MulAction.IsSharplyTransitive (ℙ F (Fin 2 → F))
      (nonSplitTorusPGL F E : Set PGL(2, F)) := isSharplyTransitive_nonSplitTorusPGL
  have hS' : MulAction.IsSharplyTransitive (ℙ F (Fin 2 → F)) S' :=
    hH.image_mul_left (upperUnitPGL (1 : F))
  obtain ⟨g₁, hg₁, hg₁_smul⟩ := hS'.exists_mem_smul_eq (projInfty F) (projZero F)
  obtain ⟨g₂, hg₂, hg₂_smul⟩ := hS'.exists_mem_smul_eq (projZero F) (projZero F)
  obtain ⟨g₃, hg₃, hg₃_smul⟩ := hS'.exists_mem_smul_eq (projInfty F) (projInfty F)
  obtain ⟨g₄, hg₄, hg₄_smul⟩ := hS'.exists_mem_smul_eq (projZero F) (projInfty F)
  obtain ⟨M₁, hM₁_mk, hM₁_00, -, -⟩ := exists_gl_of_smul_projInfty_eq_projZero hg₁_smul
  obtain ⟨M₂, hM₂_mk, hM₂_01, -, -⟩ := exists_gl_of_smul_projZero_eq_projZero hg₂_smul
  obtain ⟨M₃, hM₃_mk, hM₃_10, -, -⟩ := exists_gl_of_smul_projInfty_eq_projInfty hg₃_smul
  obtain ⟨M₄, hM₄_mk, hM₄_11, -, -⟩ := exists_gl_of_smul_projZero_eq_projInfty hg₄_smul
  have hg₂₃ : g₂ ≠ g₃ := by
    intro heq
    obtain ⟨h₀, hh₀, hh₀_eq⟩ := hg₃
    dsimp only at hh₀_eq
    have hh₀_fix : h₀ • projInfty F = projInfty F := by
      apply MulAction.injective (upperUnitPGL (1 : F))
      dsimp only
      rw [← mul_smul, hh₀_eq, hg₃_smul, upperUnitPGL_smul_projInfty]
    have hh₀_one : h₀ = 1 :=
      hH.eq_one_of_mem_of_smul_eq_self (nonSplitTorusPGL F E).one_mem hh₀ hh₀_fix
    have hg₃_eq : g₃ = upperUnitPGL (1 : F) := by rw [← hh₀_eq, hh₀_one, mul_one]
    have h01 : (0 : F) = 1 := projChart_injective <| by
      rw [projChart_zero, ← hg₂_smul, heq, hg₃_eq, upperUnitPGL_smul_projZero]
    exact zero_ne_one h01
  have hM₁_mem : (mk M₁ : PGL(2, F)) ∈ S' := hM₁_mk.symm ▸ hg₁
  have hM₂_mem : (mk M₂ : PGL(2, F)) ∈ S' := hM₂_mk.symm ▸ hg₂
  have hM₃_mem : (mk M₃ : PGL(2, F)) ∈ S' := hM₃_mk.symm ▸ hg₃
  have hM₄_mem : (mk M₄ : PGL(2, F)) ∈ S' := hM₄_mk.symm ▸ hg₄
  have hkey := eberhard_key_lemma hS' hM₁_mem hM₂_mem hM₃_mem hM₄_mem
    hM₁_00 hM₂_01 hM₃_10 hM₄_11
  exact ⟨M₁, M₂, M₃, M₄, hM₁_mem, hM₂_mem, hM₃_mem, hM₄_mem,
    by rw [hM₂_mk, hM₃_mk]; exact hg₂₃, hM₁_00, hM₂_01, hM₃_10, hM₄_11, hkey⟩

/-- Concrete odd-characteristic witness over $\mathbb{F}_3$: using the quadratic field extension
`QuadraticAlgebra (ZMod 3) 2 0`, exhibits a sharply transitive regular subgroup
$H \le \mathrm{PGL}(2, \mathbb{F}_3)$ of size $4$, a shifted sharply transitive non-subgroup left
coset $S'$, and a quadruple $(M_1, M_2, M_3, M_4)$ in $S'$ with $M_2 \neq M_3$ in
$\mathrm{PGL}(2, \mathbb{F}_3)$ jointly realizing Eberhard's key tangent lemma. -/
theorem zmodThree_nonSplitTorus_witness :
    ∃ H : Subgroup PGL(2, ZMod 3),
      let S' : Set PGL(2, ZMod 3) :=
        (upperUnitPGL (1 : ZMod 3) * ·) '' (H : Set PGL(2, ZMod 3))
      MulAction.IsSharplyTransitive (ℙ (ZMod 3) (Fin 2 → ZMod 3)) (H : Set PGL(2, ZMod 3)) ∧
        (1 : PGL(2, ZMod 3)) ∈ (H : Set PGL(2, ZMod 3)) ∧
        Nat.card (H : Set PGL(2, ZMod 3)) = 4 ∧
        MulAction.IsSharplyTransitive (ℙ (ZMod 3) (Fin 2 → ZMod 3)) S' ∧
        (1 : PGL(2, ZMod 3)) ∉ S' ∧
        (¬ ∃ K : Subgroup PGL(2, ZMod 3), (K : Set PGL(2, ZMod 3)) = S') ∧
        ∃ M₁ M₂ M₃ M₄ : GL (Fin 2) (ZMod 3),
          mk M₁ ∈ S' ∧ mk M₂ ∈ S' ∧ mk M₃ ∈ S' ∧ mk M₄ ∈ S' ∧
            mk M₂ ≠ mk M₃ ∧
            M₁ 0 0 = 0 ∧ M₂ 0 1 = 0 ∧ M₃ 1 0 = 0 ∧ M₄ 1 1 = 0 ∧
            M₁ 0 1 * M₂ 1 1 * M₃ 0 0 * M₄ 1 0 = M₁ 1 0 * M₂ 0 0 * M₃ 1 1 * M₄ 0 1 := by
  have : Fact (¬ IsSquare (2 : ZMod 3)) := ⟨by decide⟩
  let E := QuadraticAlgebra (ZMod 3) 2 0
  let H := nonSplitTorusPGL (ZMod 3) E
  have hH : MulAction.IsSharplyTransitive (ℙ (ZMod 3) (Fin 2 → ZMod 3))
      (H : Set PGL(2, ZMod 3)) := isSharplyTransitive_nonSplitTorusPGL
  have hcard : Nat.card (H : Set PGL(2, ZMod 3)) = 4 := by
    rw [hH.natCard_eq, natCard_projLine, Nat.card_zmod]
  obtain ⟨hS', h1_not, hnot⟩ :=
    upperUnit_mul_nonSplitTorusPGL_witness (F := ZMod 3) (E := E)
  exact ⟨H, hH, H.one_mem, hcard, hS', h1_not, hnot,
    exists_tangent_quadruple_nonSplitTorus_coset (F := ZMod 3) (E := E)⟩

/-- Concrete characteristic-$2$ witness over $\mathbb{F}_2$: using the quadratic field extension
`QuadraticAlgebra (ZMod 2) 1 1`, exhibits a sharply transitive subset
$S \subseteq \mathrm{PGL}(2, \mathbb{F}_2)$ of size $3$ containing $1$ (together with its shifted
non-subgroup coset $S'$). -/
theorem zmodTwo_nonSplitTorus_witness :
    ∃ S : Set PGL(2, ZMod 2),
      let S' : Set PGL(2, ZMod 2) := (upperUnitPGL (1 : ZMod 2) * ·) '' S
      MulAction.IsSharplyTransitive (ℙ (ZMod 2) (Fin 2 → ZMod 2)) S ∧
        (1 : PGL(2, ZMod 2)) ∈ S ∧
        Nat.card S = 3 ∧
        MulAction.IsSharplyTransitive (ℙ (ZMod 2) (Fin 2 → ZMod 2)) S' ∧
        (1 : PGL(2, ZMod 2)) ∉ S' ∧
        ¬ ∃ K : Subgroup PGL(2, ZMod 2), (K : Set PGL(2, ZMod 2)) = S' := by
  have : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩
  let E := QuadraticAlgebra (ZMod 2) 1 1
  let H := nonSplitTorusPGL (ZMod 2) E
  have hH : MulAction.IsSharplyTransitive (ℙ (ZMod 2) (Fin 2 → ZMod 2))
      (H : Set PGL(2, ZMod 2)) := isSharplyTransitive_nonSplitTorusPGL
  have hcard : Nat.card (H : Set PGL(2, ZMod 2)) = 3 := by
    rw [hH.natCard_eq, natCard_projLine, Nat.card_zmod]
  obtain ⟨hS', h1_not, hnot⟩ :=
    upperUnit_mul_nonSplitTorusPGL_witness (F := ZMod 2) (E := E)
  exact ⟨(H : Set PGL(2, ZMod 2)), hH, H.one_mem, hcard, hS', h1_not, hnot⟩

end Witnesses

end Papers.arxiv_2105_02760
