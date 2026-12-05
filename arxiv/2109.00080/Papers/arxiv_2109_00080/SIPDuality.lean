module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080, https://arxiv.org/abs/2109.00080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00080.Defs
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Infinite Programming Duality, Carathéodory Bounds, and Generalized-Slater Conic Duality

Convex-analytic and duality infrastructure for linear copositive programming under standard Lean
axioms: bipolar closure, conic and $\mathcal{CP}^p$ Carathéodory bounds with
$\dim \mathcal{S}(p) = p(p+1)/2$, closedness of finitely generated cones and conic sums, SIP
Farkas and Carathéodory KKT optimality, and generalized-Slater conic strong duality.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Bipolar Closure Theorem for Convex Cones -/

private noncomputable def pointedConeClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : PointedCone ℝ E) : ProperCone ℝ E where
  carrier := closure (C : Set E)
  zero_mem' := subset_closure C.zero_mem
  add_mem' {x y} hx hy := by
    rw [mem_closure_iff_seq_limit] at hx hy ⊢
    rcases hx with ⟨u, hu, hux⟩; rcases hy with ⟨v, hv, hvy⟩
    exact ⟨fun k ↦ u k + v k, fun k ↦ C.add_mem (hu k) (hv k), hux.add hvy⟩
  smul_mem' c {x} hx := by
    rw [mem_closure_iff_seq_limit] at hx ⊢
    rcases hx with ⟨u, hu, hux⟩
    exact ⟨fun k ↦ c • u k, fun k ↦ C.smul_mem c.2 (hu k), hux.const_smul c.1⟩
  isClosed' := isClosed_closure

private lemma innerDual_pointedConeClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (C : PointedCone ℝ E) :
    ProperCone.innerDual (pointedConeClosure C : Set E) = ProperCone.innerDual (C : Set E) := by
  ext y; simp only [ProperCone.mem_innerDual]
  refine ⟨fun h x hx ↦ h (subset_closure hx), fun h x hx ↦ ?_⟩
  have hclosed : IsClosed {z : E | 0 ≤ inner ℝ z y} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  exact (closure_minimal (fun z hz ↦ h hz) hclosed) hx

/-- Bipolar closure theorem: in a finite-dimensional real inner product space, the double dual
cone of any pointed convex cone equals its topological closure. -/
theorem innerDual_innerDual_eq_closure_pointedCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : PointedCone ℝ E) :
    (ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) : Set E) =
      closure (C : Set E) := by
  let K : ProperCone ℝ E := pointedConeClosure C
  rw [← innerDual_pointedConeClosure C]; ext x
  change x ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) ↔ x ∈ K
  have hpp : x ∈ K ↔ x ∈ K.polar.polar := by rw [ProperCone.polar_polar]
  rw [hpp, ProperCone.mem_innerDual, ProperCone.mem_polar_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hpos := hx (ProperCone.mem_polar_iff_neg_mem_innerDual.mp hy)
    rw [inner_neg_left] at hpos; linarith
  · have hle := hx (-y) (by rw [ProperCone.mem_polar_iff_neg_mem_innerDual, neg_neg]; exact hy)
    rw [inner_neg_left] at hle; linarith

/-! ### 2. Conic Carathéodory Theorem and Dimension of $\mathcal{S}(p)$ -/

private lemma mem_pointedCone_hull_iff_exists_pos_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {y : E} :
    y ∈ PointedCone.hull ℝ S ↔
      ∃ (m : ℕ) (v : Fin m → E) (c : Fin m → ℝ),
        (∀ i, v i ∈ S) ∧ (∀ i, 0 < c i) ∧ y = ∑ i, c i • v i := by
  refine ⟨fun hy ↦ ?_, fun ⟨m, v, c, hv, hc, h⟩ ↦ h ▸ Submodule.sum_mem _ fun i _ ↦
    (PointedCone.hull ℝ S).smul_mem (hc i).le (PointedCone.subset_hull (hv i))⟩
  refine Submodule.span_induction (p := fun z _ ↦ ∃ (m : ℕ) (v : Fin m → E) (c : Fin m → ℝ),
      (∀ i, v i ∈ S) ∧ (∀ i, 0 < c i) ∧ z = ∑ i, c i • v i)
    (fun x hx ↦ ⟨1, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ hx, fun _ ↦ zero_lt_one, by simp⟩)
    ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩ ?_ ?_ hy
  · rintro _ _ _ _ ⟨m₁, v₁, c₁, hv₁, hc₁, rfl⟩ ⟨m₂, v₂, c₂, hv₂, hc₂, rfl⟩
    exact ⟨m₁ + m₂, Fin.append v₁ v₂, Fin.append c₁ c₂,
      Fin.addCases (fun j ↦ by simpa using hv₁ j) (fun j ↦ by simpa using hv₂ j),
      Fin.addCases (fun j ↦ by simpa using hc₁ j) (fun j ↦ by simpa using hc₂ j),
      by rw [Fin.sum_univ_add]; simp⟩
  · rintro ⟨r, hr⟩ _ _ ⟨m, v, c, hv, hc, rfl⟩
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
    · refine ⟨m, v, fun i ↦ r * c i, hv, fun i ↦ mul_pos hrpos (hc i), ?_⟩
      change r • (∑ i, c i • v i) = ∑ i, (r * c i) • v i
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul ..).symm

/-- Conic Carathéodory theorem: every element of `PointedCone.hull ℝ S` in a finite-dimensional
real vector space is a positive linear combination of at most `Module.finrank ℝ E` elements of
`S`. -/
theorem exists_conic_caratheodory {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {y : E} (hy : y ∈ PointedCone.hull ℝ S) :
    ∃ (k : ℕ) (v : Fin k → E) (c : Fin k → ℝ),
      k ≤ Module.finrank ℝ E ∧ (∀ i, v i ∈ S) ∧ (∀ i, 0 < c i) ∧ y = ∑ i, c i • v i := by
  classical
  rcases mem_pointedCone_hull_iff_exists_pos_sum.mp hy with ⟨m, v, c, hv, hc, rfl⟩
  suffices h : ∀ m (v : Fin m → E) (c : Fin m → ℝ), (∀ i, v i ∈ S) → (∀ i, 0 < c i) →
      ∃ (k : ℕ) (v' : Fin k → E) (c' : Fin k → ℝ), k ≤ Module.finrank ℝ E ∧
        (∀ i, v' i ∈ S) ∧ (∀ i, 0 < c' i) ∧ ∑ i, c i • v i = ∑ i, c' i • v' i from h m v c hv hc
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v c hv hc
    by_cases hle : m ≤ Module.finrank ℝ E
    · exact ⟨m, v, c, hle, hv, hc, rfl⟩
    · have hdep : ¬ LinearIndependent ℝ v := fun hli ↦
        hle (by simpa using hli.fintype_card_le_finrank)
      rcases Fintype.not_linearIndependent_iff.mp hdep with ⟨a₀, ha₀_sum, i₁, hi₁⟩
      have ⟨a, ha_sum, i₂, hi₂⟩ : ∃ a : Fin m → ℝ, (∑ i, a i • v i = 0) ∧ ∃ i, 0 < a i := by
        rcases lt_or_gt_of_ne hi₁ with hneg | hpos
        · exact ⟨-a₀, by simp [neg_smul, Finset.sum_neg_distrib, ha₀_sum], i₁, neg_pos.mpr hneg⟩
        · exact ⟨a₀, ha₀_sum, i₁, hpos⟩
      rcases Finset.exists_min_image (Finset.univ.filter fun i ↦ 0 < a i) (fun i ↦ c i / a i)
          ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂⟩⟩ with ⟨i₀, hi₀, hmin⟩
      have ha_i₀ : 0 < a i₀ := (Finset.mem_filter.mp hi₀).2
      set t : ℝ := c i₀ / a i₀; let c' : Fin m → ℝ := fun i ↦ c i - t * a i
      have hc'_nn : ∀ i, 0 ≤ c' i := fun i ↦ by
        by_cases hai : 0 < a i
        · have := (le_div_iff₀ hai).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩))
          dsimp [c']; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos (div_pos (hc i₀) ha_i₀).le (not_lt.mp hai)
          dsimp [c']; linarith [hc i]
      have hc'_i₀ : c' i₀ = 0 := by dsimp [c', t]; rw [div_mul_cancel₀ _ ha_i₀.ne', sub_self]
      have hsum_eq : ∑ i, c' i • v i = ∑ i, c i • v i := by
        have h1 : ∑ i, c' i • v i = ∑ i, c i • v i - t • ∑ i, a i • v i := by
          simp only [c', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
        rw [h1, ha_sum, smul_zero, sub_zero]
      let supp : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < c' i
      have hssub : supp ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦ by
        have := heq ▸ Finset.mem_univ i₀; simp [supp, hc'_i₀] at this
      have hcard_lt : supp.card < m := by simpa using Finset.card_lt_card hssub
      let e : Fin supp.card ≃ supp := supp.equivFin.symm
      have hsum_supp : ∑ j : Fin supp.card, c' (e j).1 • v (e j).1 = ∑ i, c i • v i := by
        rw [← hsum_eq, ← Finset.sum_subset (Finset.subset_univ supp) (fun i _ hi ↦ by
          simp [le_antisymm (by simpa [supp] using hi) (hc'_nn i)]),
          ← Finset.sum_coe_sort supp (fun i ↦ c' i • v i)]
        exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rcases ih supp.card hcard_lt (fun j ↦ v (e j).1) (fun j ↦ c' (e j).1)
        (fun j ↦ hv (e j).1) (fun j ↦ (Finset.mem_filter.mp (e j).2).2) with
        ⟨k, v', c'', hk, hv', hc'', heq⟩
      exact ⟨k, v', c'', hk, hv', hc'', hsum_supp.symm.trans heq⟩

private def symmMatOfUpper {p : ℕ} (f : {q : Fin p × Fin p // q.1 ≤ q.2} → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩

private lemma isSymm_symmMatOfUpper {p : ℕ} (f : {q : Fin p × Fin p // q.1 ≤ q.2} → ℝ) :
    (symmMatOfUpper f).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symmMatOfUpper]
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · have heq : i = j := le_antisymm hij hji; subst heq; simp
    · simp [hij, hji]
  · simp [hij, le_of_not_ge hij]

private def symmFrobeniusEquivUpper (p : ℕ) :
    Matrix.SymmFrobenius (Fin p) ≃ₗ[ℝ] ({q : Fin p × Fin p // q.1 ≤ q.2} → ℝ) where
  toFun X q := X.toMatrix q.1.1 q.1.2
  map_add' _ _ := by ext q; simp
  map_smul' _ _ := by ext q; simp
  invFun f := Matrix.SymmFrobenius.ofIsSymm (symmMatOfUpper f) (isSymm_symmMatOfUpper f)
  left_inv X := by
    apply Matrix.SymmFrobenius.ext; intro i j
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; simp only [symmMatOfUpper]
    split_ifs <;> [rfl; exact X.toMatrix_apply_comm j i]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    change (Matrix.SymmFrobenius.ofIsSymm (symmMatOfUpper f) _).toMatrix i j = f ⟨(i, j), hij⟩
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; simp [symmMatOfUpper, hij]

/-- Dimension formula for the space of real symmetric `p × p` matrices:
$\dim_{\mathbb{R}} \mathcal{S}(p) = p(p+1)/2$. -/
theorem finrank_symmFrobenius (p : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2 := by
  rw [(symmFrobeniusEquivUpper p).finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  let U : Finset (Fin p × Fin p) := Finset.univ.filter fun q ↦ q.1 ≤ q.2
  let L : Finset (Fin p × Fin p) := Finset.univ.filter fun q ↦ q.2 ≤ q.1
  have hUL : U.card = L.card :=
    Finset.card_bij (fun q _ ↦ q.swap) (fun _ hq ↦ by simpa [U, L] using hq)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun q hq ↦ ⟨q.swap, by simpa [U, L] using hq, Prod.swap_swap q⟩)
  have hsum := Finset.card_union_add_card_inter U L
  have hUL_inter : U ∩ L = Finset.univ.image (fun i : Fin p ↦ (i, i)) := by
    ext ⟨i, j⟩; simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩, fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; simp⟩
  rw [show U ∪ L = Finset.univ by ext q; simp [U, L, le_total q.1 q.2], hUL_inter,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)] at hsum
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  change U.card = p * (p + 1) / 2; have h2 : 2 * U.card = p * (p + 1) := by nlinarith
  omega

/-- Carathéodory representation of nonzero completely positive matrices (`main.tex:643`): every
nonzero $Y \in \mathcal{CP}^p$ is a sum of $k$ rank-one outer products $t_i t_i^\top$ with
$0 < k \le p(p+1)/2$, $t_i \in \mathbb{R}^p_+ \setminus \{0\}$. -/
theorem exists_cp_caratheodory_rep {p : ℕ} {Y : Matrix.SymmFrobenius (Fin p)}
    (hY : Y ∈ completelyPositiveCone (Fin p)) (hY0 : Y ≠ 0) :
    ∃ (k : ℕ) (t : Fin k → Fin p → ℝ),
      0 < k ∧ k ≤ p * (p + 1) / 2 ∧ (∀ i, (∀ j, 0 ≤ t i j) ∧ t i ≠ 0) ∧
      Y = ∑ i : Fin k, Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (t i)) := by
  let S : Set (Matrix.SymmFrobenius (Fin p)) :=
    {M | ∃ u : Fin p → ℝ, (∀ j, 0 ≤ u j) ∧ u ≠ 0 ∧
      M = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 u)}
  have hY_hull : Y ∈ PointedCone.hull ℝ S := by
    rcases ProperCone.mem_completelyPositiveCone_iff_exists_sum_outerSelf.mp hY with
      ⟨m, v, hv_nn, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hvi : v i = 0
    · rw [hvi, Matrix.SymmFrobenius.outerSelf_zero]; exact (PointedCone.hull ℝ S).zero_mem
    · exact PointedCone.subset_hull ⟨(v i).ofLp, hv_nn i,
        fun h0 ↦ hvi (by ext j; exact congrFun h0 j), rfl⟩
  rcases exists_conic_caratheodory hY_hull with ⟨k, w, c, hk, hw, hc, hY_eq⟩
  rw [finrank_symmFrobenius] at hk; choose u hu_nn hu_ne hu_eq using hw
  let t : Fin k → Fin p → ℝ := fun i ↦ Real.sqrt (c i) • u i
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    subst hk0; exact hY0 (by simpa using hY_eq)
  refine ⟨k, t, hk_pos, hk, fun i ↦ ⟨fun j ↦ mul_nonneg (Real.sqrt_nonneg _) (hu_nn i j),
      smul_ne_zero (Real.sqrt_pos.mpr (hc i)).ne' (hu_ne i)⟩, hY_eq.trans ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hu_eq i, show WithLp.toLp 2 (t i) = Real.sqrt (c i) • WithLp.toLp 2 (u i) from rfl,
    Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (hc i).le]

/-! ### 3. Closedness of Finitely Generated Cones and Conic Sums -/

/-- Every finitely generated pointed cone in a finite-dimensional real inner product space is
closed. -/
theorem isClosed_pointedCone_of_fg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : PointedCone ℝ E} (hC : C.FG) : IsClosed (C : Set E) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  rcases Submodule.FG.exists_cone_dual_nonneg_and_lt_zero hC hx with ⟨f, hfC, hfx⟩
  exact ⟨f ⁻¹' Set.Iio 0, fun y hy hyC ↦ absurd (hfC y hyC) (not_le_of_gt hy),
    isOpen_Iio.preimage f.continuous_of_finiteDimensional, hfx⟩

private lemma mem_pointedCone_hull_iff_exists_smul_convexHull {E : Type*} [AddCommGroup E]
    [Module ℝ E] {S : Set E} (hSne : S.Nonempty) {u : E} :
    u ∈ PointedCone.hull ℝ S ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ k ∈ convexHull ℝ S, u = r • k := by
  refine ⟨fun hu ↦ ?_, fun ⟨r, hr, k, hk, h⟩ ↦ h ▸ (PointedCone.hull ℝ S).smul_mem hr
    (convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ S).convex hk)⟩
  rcases mem_pointedCone_hull_iff_exists_pos_sum.mp hu with ⟨m, v, c, hv, hc, rfl⟩
  by_cases hm : m = 0
  · subst hm; rcases hSne with ⟨s₀, hs₀⟩; exact ⟨0, le_rfl, s₀, subset_convexHull ℝ S hs₀, by simp⟩
  · set r : ℝ := ∑ i : Fin m, c i
    have hr_pos : 0 < r :=
      Finset.sum_pos (fun i _ ↦ hc i) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    refine ⟨r, hr_pos.le, ∑ i : Fin m, (c i / r) • v i, (convex_convexHull ℝ S).sum_mem
      (fun i _ ↦ div_nonneg (hc i).le hr_pos.le) (by rw [← Finset.sum_div, div_self hr_pos.ne'])
      (fun i _ ↦ subset_convexHull ℝ S (hv i)), ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']

/-- Closedness of the conic sum $\mathrm{cone}(a(\Omega)) + C_{\mathrm{lin}}$ when $\Omega$ is
compact, $a$ is continuous on $\Omega$, $C_{\mathrm{lin}}$ is closed, and there exists a
Slater-type direction $\bar{z}$ strictly positive on $a(\Omega)$ and nonnegative on
$C_{\mathrm{lin}}$. -/
theorem isClosed_conic_add_fg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hΩ : IsCompact Ω) {a : α → E} (ha : ContinuousOn a Ω) (Clin : PointedCone ℝ E)
    (hClin_closed : IsClosed (Clin : Set E)) (zBar : E)
    (hz_sip : ∀ t ∈ Ω, 0 < inner ℝ zBar (a t)) (hz_lin : ∀ v ∈ Clin, 0 ≤ inner ℝ zBar v) :
    IsClosed (((PointedCone.hull ℝ (a '' Ω) : PointedCone ℝ E) ⊔ Clin : PointedCone ℝ E) :
      Set E) := by
  by_cases hΩe : Ω = ∅
  · subst hΩe
    rw [show (PointedCone.hull ℝ (a '' (∅ : Set α)) : PointedCone ℝ E) = ⊥ by
      simp [PointedCone.hull], bot_sup_eq]; exact hClin_closed
  · have hΩne : Ω.Nonempty := Set.nonempty_iff_ne_empty.mpr hΩe
    have hImg_ne : (a '' Ω).Nonempty := hΩne.image a; let K : Set E := convexHull ℝ (a '' Ω)
    have hcont_in : ContinuousOn (fun t ↦ inner ℝ zBar (a t)) Ω :=
      (continuous_const.inner continuous_id).comp_continuousOn ha
    rcases hΩ.exists_isMinOn hΩne hcont_in with ⟨t₀, ht₀, hmin⟩
    set δ : ℝ := inner ℝ zBar (a t₀); have hδ_pos : 0 < δ := hz_sip t₀ ht₀
    have hK_lb : ∀ k ∈ K, δ ≤ inner ℝ zBar k :=
      convexHull_min (show a '' Ω ⊆ {x : E | δ ≤ inner ℝ zBar x} by
        rintro _ ⟨t, ht, rfl⟩; exact hmin ht) fun x hx y hy r s hr hs hrs ↦ by
        simp only [mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢; nlinarith
    rw [← isSeqClosed_iff_isClosed]; intro w w₀ hw_mem hw_lim
    have hdecomp : ∀ m : ℕ, ∃ r : ℝ, 0 ≤ r ∧ ∃ k ∈ K, ∃ v ∈ Clin, w m = r • k + v := fun m ↦ by
      rcases Submodule.mem_sup.mp (hw_mem m) with ⟨u, hu, v, hv, hsum⟩
      rcases (mem_pointedCone_hull_iff_exists_smul_convexHull hImg_ne).mp hu with
        ⟨r, hr, k, hk, rfl⟩
      exact ⟨r, hr, k, hk, v, hv, hsum.symm⟩
    choose r hr k hk v hv hw_eq using hdecomp
    have hin_lim : Filter.Tendsto (fun m ↦ inner ℝ zBar (w m)) Filter.atTop
        (nhds (inner ℝ zBar w₀)) := ((continuous_const.inner continuous_id).tendsto w₀).comp hw_lim
    rcases hin_lim.bddAbove_range with ⟨B, hB⟩
    have hr_bound : ∀ m, r m ∈ Set.Icc (0 : ℝ) (B / δ) := fun m ↦
      ⟨hr m, (le_div_iff₀ hδ_pos).mpr <| by
        have h1 : r m * δ ≤ inner ℝ zBar (r m • k m) := by
          rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (hK_lb (k m) (hk m)) (hr m)
        have h2 : inner ℝ zBar (w m) = inner ℝ zBar (r m • k m) + inner ℝ zBar (v m) := by
          rw [hw_eq m, inner_add_right]
        linarith [hz_lin (v m) (hv m), hB ⟨m, rfl⟩]⟩
    rcases (isCompact_Icc.prod (hΩ.image_of_continuousOn ha).convexHull).tendsto_subseq
        (x := fun m ↦ (r m, k m)) (fun m ↦ ⟨hr_bound m, hk m⟩) with
      ⟨⟨r₀, k₀⟩, ⟨hr₀, hk₀⟩, φ, hφ_mono, hφ_lim⟩
    have hv_lim : Filter.Tendsto (fun m ↦ v (φ m)) Filter.atTop (nhds (w₀ - r₀ • k₀)) := by
      rw [show (fun m ↦ v (φ m)) = fun m ↦ w (φ m) - r (φ m) • k (φ m) from
        funext fun m ↦ by rw [hw_eq (φ m), add_sub_cancel_left]]
      exact (hw_lim.comp hφ_mono.tendsto_atTop).sub
        (((continuous_fst.tendsto _).comp hφ_lim).smul ((continuous_snd.tendsto _).comp hφ_lim))
    exact Submodule.mem_sup.mpr ⟨r₀ • k₀,
      (mem_pointedCone_hull_iff_exists_smul_convexHull hImg_ne).mpr ⟨r₀, hr₀.1, k₀, hk₀, rfl⟩,
      w₀ - r₀ • k₀,
      hClin_closed.mem_of_tendsto hv_lim (Filter.Eventually.of_forall fun m ↦ hv (φ m)),
      add_sub_cancel _ _⟩

/-! ### 4. Linear SIP Farkas Lemma and Carathéodory Optimality Conditions -/

private noncomputable def sipEmbed {d : ℕ} (s : ℝ) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) s u)

private lemma inner_sipEmbed {d : ℕ} (s₁ s₂ : ℝ) (u₁ u₂ : Fin d → ℝ) :
    inner ℝ (sipEmbed s₁ u₁) (sipEmbed s₂ u₂) = s₁ * s₂ + dotProduct u₁ u₂ := by
  rw [sipEmbed, sipEmbed, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact congrArg₂ (· + ·) (mul_comm s₂ s₁) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma continuousOn_sipEmbed {d : ℕ} {α : Type*} [TopologicalSpace α] {Ω : Set α}
    {a₀ : α → ℝ} {a : α → Fin d → ℝ} (ha₀ : ContinuousOn a₀ Ω) (ha : ContinuousOn a Ω) :
    ContinuousOn (fun t ↦ sipEmbed (a₀ t) (a t)) Ω :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp_continuousOn <|
    continuousOn_pi.mpr <| Fin.cases (by simpa using ha₀) fun i ↦
      (continuous_apply i).comp_continuousOn ha

private lemma mem_hull_insert_range_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (e₀ : E) (B : ι → E) {u : E} :
    u ∈ PointedCone.hull ℝ (insert e₀ (Set.range B)) ↔
      ∃ (η₀ : ℝ) (η : ι → ℝ), 0 ≤ η₀ ∧ (∀ i, 0 ≤ η i) ∧ u = η₀ • e₀ + ∑ i, η i • B i := by
  classical
  refine ⟨fun hu ↦ ?_, fun ⟨η₀, η, hη₀, hη, h⟩ ↦ h ▸ (PointedCone.hull ℝ _).add_mem
    ((PointedCone.hull ℝ _).smul_mem hη₀ (PointedCone.subset_hull (Set.mem_insert e₀ _)))
    (Submodule.sum_mem _ fun i _ ↦ (PointedCone.hull ℝ _).smul_mem (hη i)
      (PointedCone.subset_hull (Set.mem_insert_of_mem e₀ ⟨i, rfl⟩)))⟩
  refine Submodule.span_induction (p := fun w _ ↦ ∃ (η₀ : ℝ) (η : ι → ℝ),
      0 ≤ η₀ ∧ (∀ i, 0 ≤ η i) ∧ w = η₀ • e₀ + ∑ i, η i • B i) ?_
    ⟨0, 0, le_rfl, fun _ ↦ le_rfl, by simp⟩ ?_ ?_ hu
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, 0, zero_le_one, fun _ ↦ le_rfl, by simp⟩
    · exact ⟨0, Pi.single i (1 : ℝ), le_rfl,
        fun j ↦ by simp [Pi.single_apply]; split_ifs <;> linarith, by simp⟩
  · rintro _ _ _ _ ⟨η₀, η, hη₀, hη, rfl⟩ ⟨μ₀, μ, hμ₀, hμ, rfl⟩
    exact ⟨η₀ + μ₀, fun i ↦ η i + μ i, add_nonneg hη₀ hμ₀, fun i ↦ add_nonneg (hη i) (hμ i),
      by simp only [add_smul, Finset.sum_add_distrib]; abel⟩
  · rintro ⟨r, hr⟩ _ _ ⟨η₀, η, hη₀, hη, rfl⟩
    refine ⟨r * η₀, fun i ↦ r * η i, mul_nonneg hr hη₀, fun i ↦ mul_nonneg hr (hη i), ?_⟩
    change r • (η₀ • e₀ + ∑ i, η i • B i) = (r * η₀) • e₀ + ∑ i, (r * η i) • B i
    rw [smul_add, Finset.smul_sum, mul_smul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ (mul_smul ..).symm)

/-- General linear SIP Farkas / strong duality lemma under a Slater-type condition on compact
index set $\Omega$ together with finitely many linear inequalities. -/
theorem sip_farkas_of_slater {d : ℕ} {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hΩ : IsCompact Ω) {a : α → (Fin d → ℝ)} {a₀ : α → ℝ}
    (ha : ContinuousOn a Ω) (ha₀ : ContinuousOn a₀ Ω)
    {ι : Type*} [Fintype ι] {b : ι → (Fin d → ℝ)} {b₀ : ι → ℝ} {zBar : Fin d → ℝ}
    (hz_sip : ∀ t ∈ Ω, 0 < a₀ t + dotProduct (a t) zBar)
    (hz_lin : ∀ i : ι, 0 ≤ b₀ i + dotProduct (b i) zBar) {c : Fin d → ℝ} {v : ℝ}
    (hopt : ∀ z : Fin d → ℝ, (∀ t ∈ Ω, 0 ≤ a₀ t + dotProduct (a t) z) →
      (∀ i : ι, 0 ≤ b₀ i + dotProduct (b i) z) → v ≤ dotProduct c z) :
    ∃ (m : ℕ) (t : Fin m → α) (γ : Fin m → ℝ) (η : ι → ℝ),
      (∀ r, t r ∈ Ω) ∧ (∀ r, 0 < γ r) ∧ (∀ i, 0 ≤ η i) ∧
      c = ∑ r : Fin m, γ r • a (t r) + ∑ i : ι, η i • b i ∧
      v ≤ -(∑ r : Fin m, γ r * a₀ (t r) + ∑ i : ι, η i * b₀ i) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1)); let A : α → E := fun t ↦ sipEmbed (a₀ t) (a t)
  let e₀ : E := sipEmbed 1 0; let B : ι → E := fun i ↦ sipEmbed (b₀ i) (b i)
  let Clin : PointedCone ℝ E := PointedCone.hull ℝ (insert e₀ (Set.range B))
  let C : PointedCone ℝ E := PointedCone.hull ℝ (A '' Ω) ⊔ Clin
  have hClin_closed : IsClosed (Clin : Set E) :=
    isClosed_pointedCone_of_fg ⟨insert e₀ (Finset.univ.image B), by simp [Clin, PointedCone.hull]⟩
  have hC_closed : IsClosed (C : Set E) :=
    isClosed_conic_add_fg hΩ (continuousOn_sipEmbed ha₀ ha) Clin hClin_closed (sipEmbed 1 zBar)
      (fun t ht ↦ by rw [inner_sipEmbed, one_mul, dotProduct_comm]; exact hz_sip t ht)
      (fun w hw ↦ by
        rcases (mem_hull_insert_range_iff e₀ B).mp hw with ⟨η₀, η, hη₀, hη, rfl⟩
        rw [inner_add_right, real_inner_smul_right, inner_sum]
        refine add_nonneg (by rw [inner_sipEmbed, mul_one, dotProduct_zero, add_zero]; positivity)
          (Finset.sum_nonneg fun i _ ↦ ?_)
        rw [real_inner_smul_right, inner_sipEmbed, one_mul, dotProduct_comm]
        exact mul_nonneg (hη i) (hz_lin i))
  let target : E := sipEmbed (-v) c
  have htarget_bipolar :
      target ∈ (ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) : Set E) := by
    change target ∈ ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E)
    rw [ProperCone.mem_innerDual]; intro W hW
    change W ∈ ProperCone.innerDual (C : Set E) at hW; rw [ProperCone.mem_innerDual] at hW
    let z₀ : ℝ := W.ofLp 0; let z : Fin d → ℝ := fun j ↦ W.ofLp j.succ
    have hW_eq : W = sipEmbed z₀ z := by
      ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [sipEmbed, z₀, z]
    have hz₀_nn : 0 ≤ z₀ := by
      have h0 := hW (Submodule.mem_sup_right (PointedCone.subset_hull (Set.mem_insert e₀ _)))
      rw [hW_eq, inner_sipEmbed, one_mul, zero_dotProduct, add_zero] at h0; exact h0
    have hW_sip : ∀ t ∈ Ω, 0 ≤ z₀ * a₀ t + dotProduct (a t) z := fun t ht ↦ by
      have h0 := hW (Submodule.mem_sup_left (PointedCone.subset_hull ⟨t, ht, rfl⟩))
      rw [hW_eq, inner_sipEmbed] at h0; linarith
    have hW_lin : ∀ i : ι, 0 ≤ z₀ * b₀ i + dotProduct (b i) z := fun i ↦ by
      have h0 := hW (Submodule.mem_sup_right
        (PointedCone.subset_hull (Set.mem_insert_of_mem e₀ ⟨i, rfl⟩)))
      rw [hW_eq, inner_sipEmbed] at h0; linarith
    have hgoal : z₀ * v ≤ dotProduct c z := by
      rcases eq_or_lt_of_le hz₀_nn with hz₀_zero | hz₀_pos
      · rw [← hz₀_zero, zero_mul]; by_contra hneg; push Not at hneg
        set M : ℝ := max 1 ((dotProduct c zBar - v + 1) / (-dotProduct c z))
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hv_le := hopt (zBar + M • z) (fun t ht ↦ by
            have ht0 := hW_sip t ht; rw [← hz₀_zero, zero_mul, zero_add] at ht0
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [hz_sip t ht])
          (fun i ↦ by
            have hi0 := hW_lin i; rw [← hz₀_zero, zero_mul, zero_add] at hi0
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [hz_lin i])
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hv_le
        have hmul : dotProduct c zBar - v + 1 ≤ M * (-dotProduct c z) :=
          (div_le_iff₀ (neg_pos.mpr hneg)).mp (le_max_right _ _)
        linarith
      · have hscale : ∀ {s : ℝ} {u : Fin d → ℝ}, 0 ≤ z₀ * s + dotProduct u z →
            0 ≤ s + dotProduct u (z₀⁻¹ • z) := fun h ↦ by
          rw [dotProduct_smul, smul_eq_mul]
          have h1 := mul_nonneg (inv_nonneg.mpr hz₀_pos.le) h
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hz₀_pos.ne', one_mul] at h1; exact h1
        have hv_le := hopt (z₀⁻¹ • z) (fun t ht ↦ hscale (hW_sip t ht)) (fun i ↦ hscale (hW_lin i))
        rw [dotProduct_smul, smul_eq_mul] at hv_le
        have h1 := mul_le_mul_of_nonneg_left hv_le hz₀_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hz₀_pos.ne', one_mul] at h1; exact h1
    rw [hW_eq, inner_sipEmbed, dotProduct_comm]; linarith
  rw [innerDual_innerDual_eq_closure_pointedCone C, hC_closed.closure_eq] at htarget_bipolar
  rcases Submodule.mem_sup.mp htarget_bipolar with ⟨u_sip, hu_sip, u_lin, hu_lin, hsum⟩
  rcases mem_pointedCone_hull_iff_exists_pos_sum.mp hu_sip with ⟨m, w, γ, hw, hγ, rfl⟩
  choose t ht hw_eq using hw
  rcases (mem_hull_insert_range_iff e₀ B).mp hu_lin with ⟨η₀, η, hη₀, hη, rfl⟩
  have hsum_fst : (∑ r : Fin m, γ r * a₀ (t r)) + (η₀ + ∑ i : ι, η i * b₀ i) = -v := by
    have h := congrArg (inner ℝ (sipEmbed 1 (0 : Fin d → ℝ))) hsum
    simp only [inner_add_right, inner_sum, real_inner_smul_right] at h
    have h1 : ∀ r : Fin m, inner ℝ (sipEmbed 1 (0 : Fin d → ℝ)) (w r) = a₀ (t r) := fun r ↦ by
      rw [← hw_eq r, inner_sipEmbed, one_mul, zero_dotProduct, add_zero]
    simpa only [h1, e₀, B, target, inner_sipEmbed, one_mul, zero_dotProduct, add_zero, mul_one]
      using h
  have hsum_snd : (∑ r : Fin m, γ r • a (t r)) + ∑ i : ι, η i • b i = c := by
    ext j; have hj := congrArg (inner ℝ (sipEmbed 0 (Pi.single j (1 : ℝ)))) hsum
    simp only [inner_add_right, inner_sum, real_inner_smul_right] at hj
    have h1 : ∀ r : Fin m, inner ℝ (sipEmbed 0 (Pi.single j (1 : ℝ))) (w r) = a (t r) j :=
      fun r ↦ by
        rw [← hw_eq r, inner_sipEmbed, zero_mul, zero_add]; simp [dotProduct, Pi.single_apply]
    simp only [h1, e₀, B, target, inner_sipEmbed, zero_mul, zero_add, dotProduct_zero,
      mul_zero] at hj
    simpa [dotProduct, Pi.single_apply] using hj
  exact ⟨m, t, γ, η, ht, hγ, hη, hsum_snd.symm, by linarith⟩

/-- Carathéodory-bounded optimality conditions for $SIP_0$ and $SIP_m$ (`main.tex:697-772`):
yields $1 \le k \le n + 1$ active indices in $\Omega$ with positive weights summing to $1$ and
dual multipliers $\eta \ge 0$ satisfying the KKT equations. -/
theorem sip_optimality_caratheodory {n : ℕ} {α : Type*} [TopologicalSpace α] {Ω : Set α}
    (hΩ : IsCompact Ω) {a : α → (Fin n → ℝ)} {a₀ : α → ℝ}
    (ha : ContinuousOn a Ω) (ha₀ : ContinuousOn a₀ Ω) (ha₀_nn : ∀ t ∈ Ω, 0 ≤ a₀ t)
    {ι : Type*} [Fintype ι] {b : ι → (Fin n → ℝ)} {b₀ : ι → ℝ} (hb₀_nn : ∀ i : ι, 0 ≤ b₀ i)
    (hopt : ∀ (x : Fin n → ℝ) (μ : ℝ), (∀ t ∈ Ω, 0 ≤ a₀ t + dotProduct (a t) x + μ) →
      (∀ i : ι, 0 ≤ b₀ i + dotProduct (b i) x) → 0 ≤ μ) :
    ∃ (k : ℕ) (τ : Fin k → α) (γ : Fin k → ℝ) (η : ι → ℝ),
      1 ≤ k ∧ k ≤ n + 1 ∧ (∀ r, τ r ∈ Ω) ∧ (∀ r, 0 < γ r) ∧ (∑ r : Fin k, γ r = 1) ∧
      (∀ i, 0 ≤ η i) ∧ (∀ r, a₀ (τ r) = 0) ∧
      (∑ r : Fin k, γ r * a₀ (τ r) + ∑ i : ι, η i * b₀ i = 0) ∧
      (∑ r : Fin k, γ r • a (τ r) + ∑ i : ι, η i • b i = 0) := by
  let a' : α → Fin (n + 1) → ℝ := fun t ↦ Fin.snoc (a t) (1 : ℝ)
  let b' : ι → Fin (n + 1) → ℝ := fun i ↦ Fin.snoc (b i) (0 : ℝ)
  let c' : Fin (n + 1) → ℝ := Fin.snoc (0 : Fin n → ℝ) (1 : ℝ)
  have hdot_snoc : ∀ (u x : Fin n → ℝ) (r μ : ℝ),
      dotProduct (Fin.snoc u r) (Fin.snoc x μ) = dotProduct u x + r * μ := fun _ _ _ _ ↦ by
    simp [dotProduct, Fin.sum_univ_castSucc]
  have ha' : ContinuousOn a' Ω := continuousOn_pi.mpr <|
    Fin.lastCases (by simpa [a'] using continuousOn_const) fun i ↦ by
      rw [show (fun t ↦ a' t i.castSucc) = fun t ↦ a t i from funext fun _ ↦ by simp [a']]
      exact (continuous_apply i).comp_continuousOn ha
  rcases sip_farkas_of_slater (b := b') (b₀ := b₀) (zBar := c') (c := c') (v := 0) hΩ ha' ha₀
      (fun t ht ↦ by
        dsimp [a', c']; rw [hdot_snoc, dotProduct_zero, zero_add, mul_one]; linarith [ha₀_nn t ht])
      (fun i ↦ by simpa [b', c', hdot_snoc] using hb₀_nn i)
      (fun z hzs hzl ↦ by
        rw [← Fin.snoc_init_self z] at hzs hzl ⊢
        dsimp [c']; rw [hdot_snoc, zero_dotProduct, zero_add, one_mul]
        refine hopt (Fin.init z) (z (Fin.last n)) (fun t ht ↦ ?_) (fun i ↦ ?_)
        · have h := hzs t ht; dsimp [a'] at h; rw [hdot_snoc, one_mul] at h; linarith
        · have h := hzl i; dsimp [b'] at h; rw [hdot_snoc, zero_mul, add_zero] at h; exact h) with
    ⟨m, t, γ, η, ht, hγ, hη, hc_eq, hv_le⟩
  have hsum_γ : ∑ r : Fin m, γ r = 1 := by
    have h := congrFun hc_eq (Fin.last n)
    simp only [c', a', b', Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_last, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h; exact h.symm
  have hsum_x : ∑ r : Fin m, γ r • a (t r) + ∑ i : ι, η i • b i = 0 := by
    ext j; simpa [c', a', b'] using (congrFun hc_eq j.castSucc).symm
  have ha₀_nn' : ∀ r : Fin m, 0 ≤ γ r * a₀ (t r) := fun r ↦ mul_nonneg (hγ r).le (ha₀_nn _ (ht r))
  have hsum_a₀_nn : 0 ≤ ∑ r : Fin m, γ r * a₀ (t r) := Finset.sum_nonneg fun r _ ↦ ha₀_nn' r
  have hsum_b₀_nn : 0 ≤ ∑ i : ι, η i * b₀ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη i) (hb₀_nn i)
  have hsum_a₀_zero : ∑ r : Fin m, γ r * a₀ (t r) = 0 := by linarith
  have hsum_b₀_zero : ∑ i : ι, η i * b₀ i = 0 := by linarith
  have ha₀_t_zero : ∀ r : Fin m, a₀ (t r) = 0 := fun r ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha₀_nn' j).mp
      hsum_a₀_zero r (Finset.mem_univ r))).resolve_left (hγ r).ne'
  let S : Set (ℝ × (Fin n → ℝ)) := {p | ∃ r : Fin m, p = ((1 : ℝ), a (t r))}
  let target : ℝ × (Fin n → ℝ) := (1, ∑ r : Fin m, γ r • a (t r))
  have htarget_hull : target ∈ PointedCone.hull ℝ S := by
    rw [show target = ∑ r : Fin m, γ r • ((1 : ℝ), a (t r)) from
      Prod.ext (by simp [target, Prod.fst_sum, hsum_γ]) (by simp [target, Prod.snd_sum])]
    exact Submodule.sum_mem _ fun r _ ↦
      (PointedCone.hull ℝ S).smul_mem (hγ r).le (PointedCone.subset_hull ⟨r, rfl⟩)
  rcases exists_conic_caratheodory htarget_hull with ⟨k, v', γ', hk, hv', hγ', htarget_eq⟩
  rw [show Module.finrank ℝ (ℝ × (Fin n → ℝ)) = n + 1 by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]; simp [add_comm]] at hk
  choose idx hidx using hv'; let τ : Fin k → α := fun r ↦ t (idx r)
  have hsum_γ' : ∑ r : Fin k, γ' r = 1 := by
    simpa [target, Prod.fst_sum, hidx] using (congrArg Prod.fst htarget_eq).symm
  have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ by subst hk0; simp at hsum_γ'
  have hsum_a' : ∑ r : Fin k, γ' r • a (τ r) = ∑ r : Fin m, γ r • a (t r) := by
    simpa [target, τ, Prod.snd_sum, hidx] using (congrArg Prod.snd htarget_eq).symm
  refine ⟨k, τ, γ', η, hk_ge, hk, fun r ↦ ht (idx r), hγ', hsum_γ', hη,
    fun r ↦ ha₀_t_zero (idx r), ?_, by rw [hsum_a', hsum_x]⟩
  rw [Finset.sum_eq_zero fun r _ ↦ by rw [ha₀_t_zero (idx r), mul_zero], hsum_b₀_zero, add_zero]

/-! ### 5. Conic Programming Values, Weak Duality, and Generalized-Slater Strong Duality -/

section ConicDuality

variable {n p : ℕ}

/-- Primal feasible set $\{x \in \mathbb{R}^n : \mathcal{A}(x) \in K\}$ for a cone $K$. -/
def LinearCoP.conicPrimalFeasible (P : LinearCoP n p) (K : Set (Matrix.SymmFrobenius (Fin p))) :
    Set (Fin n → ℝ) := {x | P.eval x ∈ K}
lemma LinearCoP.conicPrimalFeasible_def (P : LinearCoP n p) (K) :
    P.conicPrimalFeasible K = {x | P.eval x ∈ K} := by rfl
@[simp] lemma LinearCoP.mem_conicPrimalFeasible_iff (P : LinearCoP n p)
    {K : Set (Matrix.SymmFrobenius (Fin p))} {x : Fin n → ℝ} :
    x ∈ P.conicPrimalFeasible K ↔ P.eval x ∈ K := by rfl

/-- Dual feasible set $\{U \in K^* : A_j \bullet U = c_j \ \forall j\}$ (Eqs. (10), (18)). -/
def LinearCoP.conicDualFeasible (P : LinearCoP n p) (Kstar : Set (Matrix.SymmFrobenius (Fin p))) :
    Set (Matrix.SymmFrobenius (Fin p)) :=
  {U | (∀ j : Fin n, inner ℝ (P.A j) U = P.c j) ∧ U ∈ Kstar}
lemma LinearCoP.conicDualFeasible_def (P : LinearCoP n p) (Kstar) :
    P.conicDualFeasible Kstar = {U | (∀ j : Fin n, inner ℝ (P.A j) U = P.c j) ∧ U ∈ Kstar} := by
  rfl
@[simp] lemma LinearCoP.mem_conicDualFeasible_iff (P : LinearCoP n p)
    {Kstar : Set (Matrix.SymmFrobenius (Fin p))} {U : Matrix.SymmFrobenius (Fin p)} :
    U ∈ P.conicDualFeasible Kstar ↔
      (∀ j : Fin n, inner ℝ (P.A j) U = P.c j) ∧ U ∈ Kstar := by rfl

/-- Dual objective value $-A_0 \bullet U$ (Eqs. (10), (18)). -/
noncomputable def LinearCoP.conicDualObj (P : LinearCoP n p) (U : Matrix.SymmFrobenius (Fin p)) :
    ℝ := -inner ℝ P.A₀ U
lemma LinearCoP.conicDualObj_def (P : LinearCoP n p) (U) :
    P.conicDualObj U = -inner ℝ P.A₀ U := by rfl

/-- Conic primal optimal value $\inf \{c^\top x : \mathcal{A}(x) \in K\}$. -/
noncomputable def LinearCoP.conicPrimalVal (P : LinearCoP n p)
    (K : Set (Matrix.SymmFrobenius (Fin p))) : EReal :=
  ⨅ x ∈ P.conicPrimalFeasible K, (P.obj x : EReal)
lemma LinearCoP.conicPrimalVal_def (P : LinearCoP n p) (K) :
    P.conicPrimalVal K = ⨅ x ∈ P.conicPrimalFeasible K, (P.obj x : EReal) := by rfl

/-- Conic dual optimal value $\sup \{-A_0 \bullet U : U \in K^*, A_j \bullet U = c_j\}$. -/
noncomputable def LinearCoP.conicDualVal (P : LinearCoP n p)
    (Kstar : Set (Matrix.SymmFrobenius (Fin p))) : EReal :=
  ⨆ U ∈ P.conicDualFeasible Kstar, (P.conicDualObj U : EReal)
lemma LinearCoP.conicDualVal_def (P : LinearCoP n p) (Kstar) :
    P.conicDualVal Kstar = ⨆ U ∈ P.conicDualFeasible Kstar, (P.conicDualObj U : EReal) := by rfl

/-- Pointwise weak duality: $-A_0 \bullet U \le c^\top x$ when $K^* \subseteq K^*_{\mathrm{in}}$.
-/
theorem LinearCoP.conicDualObj_le_obj (P : LinearCoP n p)
    {K Kstar : Set (Matrix.SymmFrobenius (Fin p))}
    (hsub : Kstar ⊆ (ProperCone.innerDual K : Set (Matrix.SymmFrobenius (Fin p))))
    {x : Fin n → ℝ} (hx : x ∈ P.conicPrimalFeasible K)
    {U : Matrix.SymmFrobenius (Fin p)} (hU : U ∈ P.conicDualFeasible Kstar) :
    P.conicDualObj U ≤ P.obj x := by
  have hinner : 0 ≤ inner ℝ (P.eval x) U := (ProperCone.mem_innerDual.mp (hsub hU.2)) hx
  rw [LinearCoP.eval_def, inner_add_left, sum_inner] at hinner
  have hsum : ∑ j : Fin n, inner ℝ (x j • P.A j) U = P.obj x := by
    rw [LinearCoP.obj_def, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, hU.1 j, mul_comm]
  rw [hsum] at hinner; rw [LinearCoP.conicDualObj_def]; linarith

/-- Weak duality for conic optimal values: $v_D(K^*) \le v_P(K)$. -/
theorem LinearCoP.conicDualVal_le_conicPrimalVal (P : LinearCoP n p)
    {K Kstar : Set (Matrix.SymmFrobenius (Fin p))}
    (hsub : Kstar ⊆ (ProperCone.innerDual K : Set (Matrix.SymmFrobenius (Fin p)))) :
    P.conicDualVal Kstar ≤ P.conicPrimalVal K := by
  rw [LinearCoP.conicDualVal_def, LinearCoP.conicPrimalVal_def]
  exact iSup₂_le fun U hU ↦ le_iInf₂ fun x hx ↦
    EReal.coe_le_coe_iff.mpr (P.conicDualObj_le_obj hsub hx hU)

private lemma coe_affineSpan_eq_coe_span_pointedCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) :
    (affineSpan ℝ (K : Set E) : Set E) = (Submodule.span ℝ (K : Set E) : Set E) := by
  ext x
  refine ⟨fun hx ↦ (affineSpan_le.mpr Submodule.subset_span :
      affineSpan ℝ (K : Set E) ≤ (Submodule.span ℝ (K : Set E)).toAffineSubspace) hx, fun hx ↦ ?_⟩
  have hdir : x ∈ (affineSpan ℝ (K : Set E)).direction := by
    rw [direction_affineSpan]
    exact (Submodule.span_le.mpr fun k hk ↦ by simpa using vsub_mem_vectorSpan ℝ hk K.zero_mem) hx
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ K.zero_mem)

private lemma exists_conicDualFeasible_ge_of_mem_intrinsicInterior (P : LinearCoP n p)
    (K : PointedCone ℝ (Matrix.SymmFrobenius (Fin p))) {xBar : Fin n → ℝ}
    (hxBar : P.eval xBar ∈ intrinsicInterior ℝ (K : Set (Matrix.SymmFrobenius (Fin p))))
    {v : ℝ} (hv : ∀ x : Fin n → ℝ, P.eval x ∈ K → v ≤ P.obj x) :
    ∃ U ∈ P.conicDualFeasible (ProperCone.innerDual (K : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))), v ≤ P.conicDualObj U := by
  let E := Matrix.SymmFrobenius (Fin p); let L : Submodule ℝ E := Submodule.span ℝ (K : Set E)
  let K_L : Set L := ((↑) : L → E) ⁻¹' (K : Set E)
  have hBarK : P.eval xBar ∈ K := intrinsicInterior_subset hxBar
  let y₀ : L := ⟨P.eval xBar, Submodule.subset_span hBarK⟩
  have hy₀_int : y₀ ∈ interior K_L := by
    rcases mem_intrinsicInterior.mp hxBar with ⟨z, hz_int, hz_eq⟩
    rcases isOpen_induced_iff.mp (isOpen_interior
        (s := ((↑) ⁻¹' (K : Set E) : Set (affineSpan ℝ (K : Set E))))) with ⟨U, hU_open, hU_eq⟩
    have hU_mem : P.eval xBar ∈ U := by
      have : z ∈ ((↑) ⁻¹' U : Set (affineSpan ℝ (K : Set E))) := hU_eq ▸ hz_int
      simpa [hz_eq] using this
    refine mem_interior.mpr ⟨((↑) : L → E) ⁻¹' U, fun w hw ↦ ?_,
      hU_open.preimage continuous_subtype_val, hU_mem⟩
    have hw_aff : (w : E) ∈ (affineSpan ℝ (K : Set E) : Set E) :=
      coe_affineSpan_eq_coe_span_pointedCone K ▸ w.2
    have hw_int : (⟨(w : E), hw_aff⟩ : affineSpan ℝ (K : Set E)) ∈
        interior ((↑) ⁻¹' (K : Set E) : Set (affineSpan ℝ (K : Set E))) := hU_eq.symm ▸ hw
    have hw_mem := interior_subset hw_int; exact hw_mem
  have hy₀_add_int : ∀ w ∈ K_L, y₀ + w ∈ interior K_L := fun w hw ↦ by
    rcases mem_interior.mp hy₀_int with ⟨V, hVK, hVopen, hy₀V⟩
    exact mem_interior.mpr ⟨(· + w) '' V, by rintro _ ⟨u, hu, rfl⟩; exact K.add_mem (hVK hu) hw,
      (Homeomorph.addRight w).isOpenMap V hVopen, ⟨y₀, hy₀V, rfl⟩⟩
  have hy₀_smul_int : ∀ {δ : ℝ}, 0 < δ → δ • y₀ ∈ interior K_L := fun {δ} hδ ↦ by
    rcases mem_interior.mp hy₀_int with ⟨V, hVK, hVopen, hy₀V⟩
    exact mem_interior.mpr ⟨(δ • ·) '' V, by rintro _ ⟨u, hu, rfl⟩; exact K.smul_mem hδ.le (hVK hu),
      (Homeomorph.smulOfNeZero δ hδ.ne').isOpenMap V hVopen, ⟨y₀, hy₀V, rfl⟩⟩
  let S₂ : Set (ℝ × L) := {q | ∃ x : Fin n → ℝ, q.1 = P.obj x ∧ (q.2 : E) = P.eval x}
  have hS₂_conv : Convex ℝ S₂ := by
    rintro ⟨r₁, y₁⟩ ⟨x₁, hr₁, hy₁⟩ ⟨r₂, y₂⟩ ⟨x₂, hr₂, hy₂⟩ a b ha hb hab
    dsimp only at hr₁ hy₁ hr₂ hy₂
    exact ⟨a • x₁ + b • x₂, by simp [hr₁, hr₂, LinearCoP.obj_def, dotProduct_add, dotProduct_smul],
      by simp [hy₁, hy₂, P.eval_add_smul x₁ x₂ a b hab]⟩
  have hdisj : Disjoint (Set.Iio v ×ˢ interior K_L) S₂ := by
    rw [Set.disjoint_left]; rintro ⟨r, y⟩ ⟨hr, hy⟩ ⟨x, hr_eq, hx⟩
    dsimp only at hr_eq hx; linarith [Set.mem_Iio.mp hr, hv x (hx ▸ (interior_subset hy : y ∈ K_L))]
  rcases geometric_hahn_banach_open ((convex_Iio v).prod
      (K.convex.linear_preimage L.subtype).interior) (isOpen_Iio.prod isOpen_interior)
      hS₂_conv hdisj with ⟨f, u, hf₁, hf₂⟩
  let α : ℝ := f (1, 0); let g : L →L[ℝ] ℝ := -(f.comp (ContinuousLinearMap.inr ℝ ℝ L))
  have hf_eq : ∀ (r : ℝ) (y : L), f (r, y) = α * r - g y := fun r y ↦ by
    rw [show (r, y) = r • ((1 : ℝ), (0 : L)) + ContinuousLinearMap.inr ℝ ℝ L y by ext <;> simp,
      map_add, map_smul, smul_eq_mul, mul_comm]; simp [α, g]
  have hα_pos : 0 < α := by
    have h1 := hf₁ (v - 1, y₀) ⟨Set.mem_Iio.mpr (by linarith), hy₀_int⟩
    have h2 := hf₂ (P.obj xBar, y₀) ⟨xBar, rfl, rfl⟩
    rw [hf_eq] at h1 h2; nlinarith [hv xBar hBarK]
  have hg_nn : ∀ y ∈ K_L, 0 ≤ g y := fun y hy ↦ by
    by_contra hneg; push Not at hneg
    set M : ℝ := max 0 ((u - α * (v - 1) + g y₀ + 1) / (-g y))
    have hlt := hf₁ (v - 1, y₀ + M • y)
      ⟨Set.mem_Iio.mpr (by linarith), hy₀_add_int (M • y) (K.smul_mem (le_max_left _ _) hy)⟩
    rw [hf_eq, map_add, map_smul, smul_eq_mul] at hlt
    have hmul : u - α * (v - 1) + g y₀ + 1 ≤ M * (-g y) :=
      (div_le_iff₀ (neg_pos.mpr hneg)).mp (le_max_right _ _)
    rw [mul_neg] at hmul; linarith
  have hu_ge : α * v ≤ u := by
    by_contra hlt; push Not at hlt; have hgy₀ : 0 ≤ g y₀ := hg_nn y₀ hBarK
    set ε : ℝ := (α * v - u) / (3 * α); set δ : ℝ := (α * v - u) / (3 * (g y₀ + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    have hsep := hf₁ (v - ε, δ • y₀) ⟨Set.mem_Iio.mpr (by linarith), hy₀_smul_int hδ⟩
    rw [hf_eq, map_smul, smul_eq_mul] at hsep
    have h1 : α * ε = (α * v - u) / 3 := by dsimp [ε]; field_simp [hα_pos.ne']
    have h2 : δ * g y₀ ≤ δ * (g y₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h3 : δ * (g y₀ + 1) = (α * v - u) / 3 := by
      dsimp [δ]; field_simp [show (g y₀ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  let h : L →ₗ[ℝ] ℝ := α⁻¹ • g.toLinearMap
  have hh_nn : ∀ y ∈ K_L, 0 ≤ h y := fun y hy ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) (hg_nn y hy)
  have hh_opt : ∀ (x : Fin n → ℝ) (y : L), (y : E) = P.eval x → v ≤ P.obj x - h y := fun x y hy ↦ by
    have h2 := hf₂ (P.obj x, y) ⟨x, rfl, hy⟩; rw [hf_eq] at h2
    have h4 := mul_le_mul_of_nonneg_left (show α * v ≤ α * P.obj x - g y by linarith)
      (inv_nonneg.mpr hα_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hα_pos.ne', one_mul] at h4; exact h4
  let T : (Fin n → ℝ) →ₗ[ℝ] E :=
    { toFun := fun d ↦ ∑ j : Fin n, d j • P.A j
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hT_compat : ∀ (d : Fin n → ℝ) (hd : T d ∈ L), dotProduct P.c d = h ⟨T d, hd⟩ := fun d hd ↦ by
    have hline : ∀ t : ℝ, v ≤ (P.obj xBar - h y₀) + t * (dotProduct P.c d - h ⟨T d, hd⟩) := by
      intro t
      have heval : P.eval (xBar + t • d) = (y₀ + t • ⟨T d, hd⟩ : L) := by
        simp only [LinearCoP.eval_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, Submodule.coe_add, Submodule.coe_smul_of_tower, y₀, T,
          LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, mul_smul]; abel
      have hstep := hh_opt (xBar + t • d) (y₀ + t • ⟨T d, hd⟩) heval.symm
      rw [P.obj_add, LinearCoP.obj_def, LinearCoP.obj_def, dotProduct_smul, smul_eq_mul,
        map_add, map_smul, smul_eq_mul] at hstep; rw [LinearCoP.obj_def]; linarith
    by_contra hne
    have hbad := hline (-(P.obj xBar - h y₀ - v + 1) / (dotProduct P.c d - h ⟨T d, hd⟩))
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at hbad; linarith
  let Φ : L × (Fin n → ℝ) →ₗ[ℝ] E := L.subtype.coprod T
  let Ψ : L × (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    h.coprod ⟨⟨fun d ↦ dotProduct P.c d, fun _ _ ↦ dotProduct_add ..⟩,
      fun _ _ ↦ by simp [dotProduct_smul]⟩
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    rintro ⟨y, d⟩ hq; rw [LinearMap.mem_ker] at hq ⊢
    have hTd : T d = -(y : E) := eq_neg_of_add_eq_zero_right hq
    have hTdL : T d ∈ L := hTd ▸ L.neg_mem y.2; have hceq := hT_compat d hTdL
    rw [show (⟨T d, hTdL⟩ : L) = -y from Subtype.ext hTd, map_neg] at hceq
    change h y + dotProduct P.c d = 0; linarith
  let M : Submodule ℝ E := LinearMap.range Φ
  let H₀ : M →ₗ[ℝ] ℝ := ((LinearMap.ker Φ).liftQ Ψ hker).comp Φ.quotKerEquivRange.symm.toLinearMap
  let H : E →L[ℝ] ℝ := (H₀.comp M.orthogonalProjectionOnto.toLinearMap).toContinuousLinearMap
  let U : E := (InnerProductSpace.toDual ℝ E).symm H
  have hinner_U : ∀ Z : E, inner ℝ Z U = H Z := fun Z ↦ by
    rw [real_inner_comm]
    exact congrArg (fun φ : StrongDual ℝ E ↦ φ Z)
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply H)
  have hH_on_M : ∀ (y : L) (d : Fin n → ℝ), H ((y : E) + T d) = h y + dotProduct P.c d := by
    intro y d; have hm : (y : E) + T d ∈ M := ⟨(y, d), rfl⟩
    change H₀ (M.orthogonalProjectionOnto ((y : E) + T d)) = h y + dotProduct P.c d
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(y : E) + T d, hm⟩]
    change ((LinearMap.ker Φ).liftQ Ψ hker)
      (Φ.quotKerEquivRange.symm (Φ.quotKerEquivRange (Submodule.Quotient.mk (y, d)))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  refine ⟨U, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · classical
    rw [hinner_U, show P.A j = ((0 : L) : E) + T (Pi.single j (1 : ℝ)) by simp [T], hH_on_M,
      map_zero, zero_add]; simp [dotProduct, Pi.single_apply]
  · change U ∈ ProperCone.innerDual (K : Set E); rw [ProperCone.mem_innerDual]
    intro Z hZ; have hZL : Z ∈ L := Submodule.subset_span hZ
    rw [hinner_U, show Z = (⟨Z, hZL⟩ : L) + T 0 by simp [T], hH_on_M, dotProduct_zero, add_zero]
    exact hh_nn ⟨Z, hZL⟩ hZ
  · rw [LinearCoP.conicDualObj_def, hinner_U]
    have hA₀ : P.A₀ = (y₀ : E) + T (-xBar) := by
      simp only [y₀, LinearCoP.eval_def, T, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
        neg_smul, Finset.sum_neg_distrib]; abel
    rw [hA₀, hH_on_M, dotProduct_neg]
    have hbar := hh_opt xBar y₀ rfl; rw [LinearCoP.obj_def] at hbar; linarith

/-- Generalized-Slater strong duality and dual attainment for linear conic programs (Section 3.1,
Eqs. (9)–(10)): whenever $\mathcal{A}(\bar{x}) \in \mathrm{relint}\, K$ for a pointed convex cone
$K$, the duality gap vanishes and whenever the primal value is finite (i.e., $> -\infty$), the
dual optimum is attained. -/
theorem LinearCoP.strong_duality_of_mem_intrinsicInterior (P : LinearCoP n p)
    (K : PointedCone ℝ (Matrix.SymmFrobenius (Fin p))) {xBar : Fin n → ℝ}
    (hxBar : P.eval xBar ∈ intrinsicInterior ℝ (K : Set (Matrix.SymmFrobenius (Fin p)))) :
    P.conicDualVal (ProperCone.innerDual (K : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) = P.conicPrimalVal (K : Set _) ∧
    (⊥ < P.conicPrimalVal (K : Set _) →
      ∃ U ∈ P.conicDualFeasible (ProperCone.innerDual (K : Set (Matrix.SymmFrobenius (Fin p))) :
          Set (Matrix.SymmFrobenius (Fin p))),
        (P.conicDualObj U : EReal) = P.conicPrimalVal (K : Set _)) := by
  let Kstar : Set (Matrix.SymmFrobenius (Fin p)) :=
    (ProperCone.innerDual (K : Set (Matrix.SymmFrobenius (Fin p))) : Set _)
  have hweak := P.conicDualVal_le_conicPrimalVal (K := (K : Set _)) (Kstar := Kstar) Subset.rfl
  have hval_lt_top : P.conicPrimalVal (K : Set _) < ⊤ := lt_of_le_of_lt
    (iInf₂_le xBar ((P.mem_conicPrimalFeasible_iff).mpr (intrinsicInterior_subset hxBar)))
    (EReal.coe_lt_top (P.obj xBar))
  by_cases hbot : P.conicPrimalVal (K : Set _) = ⊥
  · exact ⟨le_antisymm hweak (hbot ▸ bot_le), fun hlt ↦ (lt_irrefl _ (hbot ▸ hlt)).elim⟩
  · set v : ℝ := (P.conicPrimalVal (K : Set _)).toReal
    have hv_eq : (v : EReal) = P.conicPrimalVal (K : Set _) := EReal.coe_toReal hval_lt_top.ne hbot
    have hv_lb : ∀ x : Fin n → ℝ, P.eval x ∈ K → v ≤ P.obj x := fun x hx ↦ by
      rw [← EReal.coe_le_coe_iff, hv_eq]; exact iInf₂_le x hx
    rcases exists_conicDualFeasible_ge_of_mem_intrinsicInterior P K hxBar hv_lb with ⟨U, hU, hUv⟩
    have hU_le_dual : (P.conicDualObj U : EReal) ≤ P.conicDualVal Kstar :=
      le_iSup₂_of_le U hU le_rfl
    have hU_eq : (P.conicDualObj U : EReal) = P.conicPrimalVal (K : Set _) :=
      le_antisymm (hU_le_dual.trans hweak) (hv_eq ▸ EReal.coe_le_coe_iff.mpr hUv)
    exact ⟨le_antisymm hweak (hU_eq ▸ hU_le_dual), fun _ ↦ ⟨U, hU, hU_eq⟩⟩

end ConicDuality

end Papers.arxiv_2109_00080
