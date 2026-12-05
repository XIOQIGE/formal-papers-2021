module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.MonotoneTriangulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5: Structural Theorems 5.1 & 5.2 for Additive Polygon Triangulation

Formalization of Theorems 5.1 and 5.2 (`main.tex:667-691`) for the additive triangle-weight
function `additiveWeight`, together with verified counterexamples and repairs:

1. **Theorem 5.1 (`main.tex:679-686`)**: Necessary condition for `s(v₂, v₃)` to appear in optimal
   additive triangulations — `w v₂ + w v₃ ≤ w v₁ + w v₄` if `s(v₂, v₃)` lies in *some* optimal
   triangulation (`theorem_5_1_le_of_optimal`), strictly `w v₁ + w v₄ > w v₂ + w v₃` if `s(v₂, v₃)`
   lies in *every* optimal triangulation (`theorem_5_1_strict_of_forall_optimal`), tie witness
   `![1, 2, 4, 3]` (`theorem_5_1_tie_counterexample`), non-sufficiency witness
   `![1, 10, 30, 31, 20]` (`theorem_5_1_not_sufficient`), and the "moreover" clause
   `s(v₂, v₃) ∉ T.diags → s(v₁, v₄) ∈ T.diags` (`theorem_5_1_else_v1v4`).
2. **Theorem 5.2 (`main.tex:688-691`)**: The literal statement (`w v_m > w v_p ∧ w v_m > w v_q`)
   is refuted for both additive and multiplicative weights on `![1, 10, 12, 11]`
   (`theorem_5_2_literal_counterexample`). The sharp repair (`theorem_5_2_repaired`) under
   `w v_p + w v_q < w v₁ + w v_m` (matching Algorithm 1 line 704) guarantees
   `s(v_p, v_q) ∈ T.diags` in every optimal additive triangulation.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Reflection Weight Identity & Auxiliary Additive Helpers -/

/-- Shifting by `n - r % n` then by `r` is the identity on `Fin n` (`n ≥ 1`). -/
theorem cwShift_inv {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (u : Fin n) :
    cwShift r (cwShift (n - r % n) u) = u := by
  rw [cwShift_add]
  ext
  rw [cwShift_val]
  have h1 : n - r % n + r = n + (r / n) * n := by
    have hdiv := Nat.div_add_mod r n
    have hmod : r % n < n := Nat.mod_lt r (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  rw [h1, show u.val + (n + r / n * n) = u.val + (r / n + 1) * n by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]

/-- Casting a triangulation across `a = b` composes the weight function with `Fin.cast`. -/
theorem triangulationWeight_cast {a b : ℕ} (h : a = b) (f : TriangleWeightFn)
    (w : Fin b → ℝ) (T : Triangulation a) :
    triangulationWeight f w (h ▸ T) = triangulationWeight f (w ∘ Fin.cast h) T := by
  subst h; rfl

/-- Reflecting a triangulation reverses every sorted triangle `(a, b, c) ↦ (n-1-c, n-1-b, n-1-a)`
and preserves total triangulation weight under `w ∘ polyReflect`. -/
theorem triangulationWeight_reflect {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (T : Triangulation n) :
    triangulationWeight f (w ∘ polyReflect) T.reflect = triangulationWeight f w T := by
  rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum]
  let revTri : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n :=
    fun t ↦ (polyReflect t.2.2, polyReflect t.2.1, polyReflect t.1)
  have hsymm : ∀ {T' : Triangulation n} {u v : Fin n}, T'.isEdge u v → T'.isEdge v u := by
    intro T' u v h
    rw [Triangulation.isEdge_iff] at h ⊢
    rcases h with hb | hd
    · left; rw [isBoundaryAdj_iff] at hb ⊢; exact hb.symm
    · exact Or.inr (by rwa [Sym2.eq_swap])
  have hbij : T.reflect.triangles = T.triangles.image revTri := by
    ext ⟨x, y, z⟩
    rw [Triangulation.mem_triangles_iff, Finset.mem_image]
    constructor
    · rintro ⟨hxy, hyz, e1, e2, e3⟩
      refine ⟨(polyReflect z, polyReflect y, polyReflect x), ?_, ?_⟩
      · rw [Triangulation.mem_triangles_iff]
        refine ⟨polyReflect_lt_iff.mpr hyz, polyReflect_lt_iff.mpr hxy, ?_, ?_, ?_⟩
        · exact hsymm ((Triangulation.isEdge_reflect T _ _).mp (by
            simpa only [polyReflect_polyReflect] using e2))
        · exact hsymm ((Triangulation.isEdge_reflect T _ _).mp (by
            simpa only [polyReflect_polyReflect] using e1))
        · exact hsymm ((Triangulation.isEdge_reflect T _ _).mp (by
            simpa only [polyReflect_polyReflect] using e3))
      · exact Prod.ext (polyReflect_polyReflect x)
          (Prod.ext (polyReflect_polyReflect y) (polyReflect_polyReflect z))
    · rintro ⟨⟨a, b, c⟩, ht, heq⟩
      rw [Triangulation.mem_triangles_iff] at ht
      rcases ht with ⟨hab, hbc, e1, e2, e3⟩
      simp only [revTri, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨polyReflect_lt_iff.mpr hbc, polyReflect_lt_iff.mpr hab, ?_, ?_, ?_⟩
      · exact hsymm ((Triangulation.isEdge_reflect T b c).mpr e2)
      · exact hsymm ((Triangulation.isEdge_reflect T a b).mpr e1)
      · exact hsymm ((Triangulation.isEdge_reflect T a c).mpr e3)
  have hinj : Set.InjOn revTri T.triangles := by
    intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ h
    simp only [revTri, Prod.mk.injEq, polyReflect_injective.eq_iff] at h
    exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
  rw [hbij, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
  simp only [revTri, Function.comp_apply, polyReflect_polyReflect]
  exact f.symm₁₃ (w c) (w b) (w a)

theorem Triangulation.IsOptimal.reflect {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    {T : Triangulation n} (hopt : IsOptimal f w T) :
    IsOptimal f (w ∘ polyReflect) T.reflect := by
  rw [isOptimal_iff]
  intro T'
  rw [triangulationWeight_reflect]
  have h := (isOptimal_iff.mp hopt) T'.reflect
  have hr : (w ∘ polyReflect) ∘ polyReflect = w := funext fun x ↦ by
    simp [Function.comp, polyReflect_polyReflect]
  have hEq : triangulationWeight f w T'.reflect = triangulationWeight f (w ∘ polyReflect) T' := by
    have h2 := triangulationWeight_reflect f (w ∘ polyReflect) T'
    rwa [hr] at h2
  linarith

/-- Additive weight difference when replacing vertex `0`'s weight on a triangulation `T`. -/
theorem additiveWeight_replace_zero {n : ℕ} (w₁ w₂ : Fin n → ℝ) (hn : 3 ≤ n)
    (T : Triangulation n) (hagree : ∀ i : Fin n, i.val ≠ 0 → w₁ i = w₂ i) :
    triangulationWeight additiveWeight w₁ T - triangulationWeight additiveWeight w₂ T =
      (T.triangleCount ⟨0, by omega⟩ : ℝ) * (w₁ ⟨0, by omega⟩ - w₂ ⟨0, by omega⟩) := by
  rw [Triangulation.additiveWeight_eq_sum_triangleCount,
    Triangulation.additiveWeight_eq_sum_triangleCount, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · ring
  · intro b _ hb
    have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
    rw [hagree b hb0]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every vertex of a triangulation of an `n`-gon (`n ≥ 3`) belongs to at least one triangle. -/
theorem one_le_triangleCount {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (v : Fin n) :
    1 ≤ T.triangleCount v := by
  rw [Triangulation.triangleCount_eq_internalDegree_add_one hn]
  omega

/-- Additive weight of `fan 3` is `w 0 + w 1 + w 2`. -/
theorem triangulationWeight_fan_three (w : Fin 3 → ℝ) :
    triangulationWeight additiveWeight w (Triangulation.fan 3 (by omega)) =
      w 0 + w 1 + w 2 := by
  rw [triangulationWeight_eq_sum]
  have ht : (Triangulation.fan 3 (by omega)).triangles = {(0, 1, 2)} := by
    ext ⟨a, b, c⟩
    rw [Triangulation.mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hbc, _⟩
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;>
        exact Triangulation.isEdge_iff.mpr (Or.inl (by
          rw [isBoundaryAdj_iff]; first
          | (left; rw [cwDist_of_le (by decide)]; decide)
          | (right; rw [cwDist_of_lt_symm (by decide)]; decide)))
  rw [ht, Finset.sum_singleton]; rfl

/-- If `s(cwPrev v, cwNext v) ∈ T.diags` (`n ≥ 4`), then `v` is an external vertex of `T`. -/
theorem isExternal_of_neighbors_diag {n : ℕ} (hn : 4 ≤ n) (T : Triangulation n) (v : Fin n)
    (hdiag : s(cwPrev v, cwNext v) ∈ T.diags) : T.IsExternal v := by
  rw [Triangulation.isExternal_iff]
  intro b hd
  have hc := T.nonCrossing s(cwPrev v, cwNext v) hdiag s(v, b) hd
  apply hc
  have hi := T.isInternal _ hd
  rw [isInternalEdge_mk_iff] at hi
  have hne_p : b ≠ cwPrev v := fun h ↦ by
    subst h; rw [cwDist_cwPrev_self (by omega)] at hi; omega
  have hne_n : b ≠ cwNext v := fun h ↦ by
    subst h; rw [cwDist_cwNext (by omega)] at hi; omega
  have hne_a : b ≠ v := hi.1.symm
  have hpn : cwDist (cwPrev v) (cwNext v) = 2 := Triangulation.cwDist_prev_next (by omega) v
  have hne_pn : cwPrev v ≠ cwNext v := fun h ↦ by rw [h, cwDist_self] at hpn; omega
  rw [crosses_mk, crossesPair_iff_strictArc hne_pn]
  left
  refine ⟨inStrictArc_iff.mpr ⟨by rw [cwDist_cwPrev_self (by omega)]; omega,
    by rw [cwDist_cwPrev_self (by omega), hpn]; omega⟩, ?_⟩
  have hnot_cw : b ∉ cwArc (cwPrev v) (cwNext v) := by
    rw [mem_cwArc, hpn]
    have h2 : cwDist (cwPrev v) b ≠ 0 := fun h ↦ hne_p (cwDist_eq_zero_iff.mp h).symm
    have h3 : cwDist (cwPrev v) b ≠ 1 := fun h ↦ hne_a (by
      have := (cwDist_eq_one_iff (by omega)).mp h
      rwa [cwNext_cwPrev] at this)
    have h4 : cwDist (cwPrev v) b ≠ 2 := fun h ↦ hne_n (by
      have h' : cwDist (cwPrev v) b = cwDist (cwPrev v) (cwNext v) := h.trans hpn.symm
      rw [← cwShift_cwDist (cwPrev v) b, h', cwShift_cwDist])
    omega
  exact (mem_cwArc_or_inStrictArc hne_pn b).resolve_left hnot_cw

/-- Helper: every triangulation of a 4-gon is either `fan 4` (diagonal `s(0, 2)`) or
`(fan 4).rotate 1` (diagonal `s(1, 3)`). -/
theorem triangulation_four_cases (T : Triangulation 4) :
    T = Triangulation.fan 4 (by omega) ∨ T = (Triangulation.fan 4 (by omega)).rotate 1 := by
  have hcard : T.diags.card = 1 := T.card_diags (by omega)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ T.diags := by rw [he]; exact Finset.mem_singleton_self e
  have hint := T.isInternal e he_mem
  have he_eq : e = s((0 : Fin 4), 2) ∨ e = s((1 : Fin 4), 3) := by
    induction e using Sym2.ind with
    | _ a b =>
      revert hint
      fin_cases a <;> fin_cases b <;> decide
  rcases he_eq with rfl | rfl
  · left; ext d; rw [he, Triangulation.diags_fan]
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨2, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; have hk2 : k = 2 := Fin.ext (by omega); rw [hk2]; rfl
  · right; ext d; rw [he, Triangulation.diags_rotate, Triangulation.diags_fan]
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      refine ⟨s(0, 2), ⟨2, by omega, rfl⟩, ?_⟩
      rw [Sym2.map_mk]; rfl
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hk2 : k = 2 := Fin.ext (by omega); rw [hk2, Sym2.map_mk]; rfl

/-- Additive weight of `fan 4` is `2 * w 0 + w 1 + 2 * w 2 + w 3`. -/
theorem additiveWeight_fan_four (w : Fin 4 → ℝ) :
    triangulationWeight additiveWeight w (Triangulation.fan 4 (by omega)) =
      2 * w 0 + w 1 + 2 * w 2 + w 3 := by
  rw [Triangulation.additiveWeight_eq_sum_triangleCount, Fin.sum_univ_four]
  have hd : ∀ v : Fin 4, (Triangulation.fan 4 (by omega)).triangleCount v =
      (Triangulation.fan 4 (by omega)).internalDegree v + 1 :=
    fun v ↦ Triangulation.triangleCount_eq_internalDegree_add_one (by omega) _ v
  have hdiags : (Triangulation.fan 4 (by omega)).diags = {s(0, 2)} := by
    ext d; rw [Triangulation.diags_fan]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩; have hk2 : k = 2 := Fin.ext (by omega); rw [hk2]; rfl
    · rintro rfl; exact ⟨2, by omega, rfl⟩
  have hdeg : ∀ v : Fin 4, (Triangulation.fan 4 (by omega)).internalDegree v =
      ((Finset.univ : Finset (Fin 4)).filter (fun u ↦ s(v, u) ∈ ({s((0 : Fin 4), 2)} :
        Finset (Sym2 (Fin 4))))).card := fun v ↦ by
    rw [Triangulation.internalDegree_eq_card, hdiags]
  have h0 : (Triangulation.fan 4 (by omega)).triangleCount 0 = 2 := by rw [hd, hdeg]; decide
  have h1 : (Triangulation.fan 4 (by omega)).triangleCount 1 = 1 := by rw [hd, hdeg]; decide
  have h2 : (Triangulation.fan 4 (by omega)).triangleCount 2 = 2 := by rw [hd, hdeg]; decide
  have h3 : (Triangulation.fan 4 (by omega)).triangleCount 3 = 1 := by rw [hd, hdeg]; decide
  rw [h0, h1, h2, h3]; push_cast; ring

/-- Additive weight of `(fan 4).rotate 1` is `w 0 + 2 * w 1 + w 2 + 2 * w 3`. -/
theorem additiveWeight_fan_four_rot1 (w : Fin 4 → ℝ) :
    triangulationWeight additiveWeight w ((Triangulation.fan 4 (by omega)).rotate 1) =
      w 0 + 2 * w 1 + w 2 + 2 * w 3 := by
  rw [Triangulation.triangulationWeight_rotate, additiveWeight_fan_four]
  have h0 : cwShift 1 (0 : Fin 4) = 1 := by decide
  have h1 : cwShift 1 (1 : Fin 4) = 2 := by decide
  have h2 : cwShift 1 (2 : Fin 4) = 3 := by decide
  have h3 : cwShift 1 (3 : Fin 4) = 0 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3]; ring

/-- Multiplicative weight of `fan 4` is `w 0 * w 1 * w 2 + w 0 * w 2 * w 3`. -/
theorem multiplicativeWeight_fan_four (w : Fin 4 → ℝ) :
    triangulationWeight multiplicativeWeight w (Triangulation.fan 4 (by omega)) =
      w 0 * w 1 * w 2 + w 0 * w 2 * w 3 := by
  have hsplit := Triangulation.triangulationWeight_splitAtZero multiplicativeWeight w
    (Triangulation.fan 4 (by omega)) 2 (by omega) (by omega)
    (by rw [Triangulation.diags_fan]; simp only [Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact ⟨2, by omega, rfl⟩)
  have htri : ∀ T : Triangulation 3, ∀ g : Fin 3 → ℝ,
      triangulationWeight multiplicativeWeight g T = g 0 * g 1 * g 2 := fun T g ↦ by
    rw [triangulationWeight_eq_sum]
    have ht : T.triangles = {(0, 1, 2)} := by
      ext ⟨a, b, c⟩
      rw [Triangulation.mem_triangles_iff, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hbc, _⟩; exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
      · rintro ⟨rfl, rfl, rfl⟩
        refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;>
          exact Triangulation.isEdge_iff.mpr (Or.inl (by
            rw [isBoundaryAdj_iff]; first
            | (left; rw [cwDist_of_le (by decide)]; decide)
            | (right; rw [cwDist_of_lt_symm (by decide)]; decide)))
    rw [ht, Finset.sum_singleton]; rfl
  rw [hsplit, htri, htri]; rfl

/-- Multiplicative weight of `(fan 4).rotate 1` is `w 1 * w 2 * w 3 + w 1 * w 3 * w 0`. -/
theorem multiplicativeWeight_fan_four_rot1 (w : Fin 4 → ℝ) :
    triangulationWeight multiplicativeWeight w ((Triangulation.fan 4 (by omega)).rotate 1) =
      w 1 * w 2 * w 3 + w 1 * w 3 * w 0 := by
  rw [Triangulation.triangulationWeight_rotate, multiplicativeWeight_fan_four]
  have h0 : cwShift 1 (0 : Fin 4) = 1 := by decide
  have h1 : cwShift 1 (1 : Fin 4) = 2 := by decide
  have h2 : cwShift 1 (2 : Fin 4) = 3 := by decide
  have h3 : cwShift 1 (3 : Fin 4) = 0 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3]

/-! ### Section 2: Theorem 5.1 (`main.tex:679-686`) -/

/-- Core replacement lemma for Theorem 5.1 in canonical orientation (`v₁ = 0`, `v₂ = 1`, `v₃ = m`,
`v₄ = k` with `2 ≤ k ≤ m - 1`): given an optimal additive triangulation `T` containing
`s(1, m)`, constructs `T_alt` containing `s(0, k)` (hence excluding `s(1, m)`) with
`W(T_alt) - W(T) ≤ (w 0 + w k) - (w 1 + w m)`. -/
private theorem theorem_5_1_core_canonical {m : ℕ} (hm : 3 ≤ m) {w : Fin (m + 1) → ℝ}
    (hw : Function.Injective w) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k + 1 ≤ m)
    (hv₁ : IsMinVert w ⟨0, by omega⟩)
    (hv₂ : IsSecondMinVert w ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hv₃ : IsThirdMinVert w ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩)
    (hv₄ : IsFourthMinVert w ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩ ⟨k, by omega⟩)
    {T : Triangulation (m + 1)} (hopt : IsOptimal additiveWeight w T)
    (h23 : s((⟨1, by omega⟩ : Fin (m + 1)), (⟨m, by omega⟩ : Fin (m + 1))) ∈ T.diags) :
    ∃ T_alt : Triangulation (m + 1),
      s((⟨0, by omega⟩ : Fin (m + 1)), (⟨k, by omega⟩ : Fin (m + 1))) ∈ T_alt.diags ∧
      s((⟨1, by omega⟩ : Fin (m + 1)), (⟨m, by omega⟩ : Fin (m + 1))) ∉ T_alt.diags ∧
      triangulationWeight additiveWeight w T_alt - triangulationWeight additiveWeight w T ≤
        (w ⟨0, by omega⟩ + w ⟨k, by omega⟩) - (w ⟨1, by omega⟩ + w ⟨m, by omega⟩) := by
  have hv₁' := isMinVert_iff.mp hv₁
  have hv₂' := isSecondMinVert_iff.mp hv₂
  have hv₃' := isThirdMinVert_iff.mp hv₃
  have hv₄' := isFourthMinVert_iff.mp hv₄
  have hprev0 : cwPrev (⟨0, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; simp [cwPrev_val]
  have hnext0 : cwNext (⟨0, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := by
    ext; simp [cwNext_val, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  have h0_ext : T.IsExternal ⟨0, by omega⟩ :=
    isExternal_of_neighbors_diag (by omega) T ⟨0, by omega⟩ (by
      rw [hprev0, hnext0, Sym2.eq_swap]; exact h23)
  let p0 : Fin (m + 1) := ⟨0, by omega⟩
  let T' : Triangulation m := T.removeEar p0 h0_ext (by omega)
  let w' : Fin m → ℝ := w ∘ p0.succAbove
  have hT_wt : triangulationWeight additiveWeight w T =
      triangulationWeight additiveWeight w' T' +
        (w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨m, by omega⟩) := by
    have h := Triangulation.triangulationWeight_eq_removeEar_add additiveWeight w T p0 h0_ext
      (by omega)
    rw [hprev0, hnext0] at h
    simp only [additiveWeight_val, p0] at h
    linarith
  have hopt' : IsOptimal additiveWeight w' T' := Triangulation.IsOptimal.removeEar hopt h0_ext
    (by omega)
  have hw'_inj : Function.Injective w' := hw.comp Fin.succAbove_right_injective
  have hsucc : ∀ i : Fin m, (p0.succAbove i).val = i.val + 1 := fun i ↦ by
    simp [p0, Fin.succAbove]
  have h0eq : p0.succAbove ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by rw [hsucc])
  have hmeq : p0.succAbove ⟨m - 1, by omega⟩ = ⟨m, by omega⟩ :=
    Fin.ext (by rw [hsucc]; dsimp; omega)
  have hkeq : p0.succAbove ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ :=
    Fin.ext (by rw [hsucc]; dsimp; omega)
  have hv₁_sub : IsMinVert w' ⟨0, by omega⟩ := isMinVert_iff.mpr fun x hx ↦ by
    change w (p0.succAbove ⟨0, by omega⟩) < w (p0.succAbove x); rw [h0eq]
    exact hv₂'.2 _ (fun h ↦ by have := congrArg Fin.val h; rw [hsucc] at this; dsimp at this; omega)
      (fun h ↦ hx (Fin.succAbove_right_injective (h.trans h0eq.symm)))
  have hv₂_sub : IsSecondMinVert w' ⟨0, by omega⟩ ⟨m - 1, by omega⟩ :=
    isSecondMinVert_iff.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
      fun x hx0 hxm ↦ by
        change w (p0.succAbove ⟨m - 1, by omega⟩) < w (p0.succAbove x); rw [hmeq]
        exact hv₃'.2.2 _
          (fun h ↦ by have := congrArg Fin.val h; rw [hsucc] at this; dsimp at this; omega)
          (fun h ↦ hx0 (Fin.succAbove_right_injective (h.trans h0eq.symm)))
          (fun h ↦ hxm (Fin.succAbove_right_injective (h.trans hmeq.symm)))⟩
  have hv₃_sub : IsThirdMinVert w' ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨k - 1, by omega⟩ :=
    isThirdMinVert_iff.mpr
      ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
       by intro h; have := congrArg Fin.val h; dsimp at this; omega,
       fun x hx0 hxm hxk ↦ by
        change w (p0.succAbove ⟨k - 1, by omega⟩) < w (p0.succAbove x); rw [hkeq]
        exact hv₄'.2.2.2 _
          (fun h ↦ by have := congrArg Fin.val h; rw [hsucc] at this; dsimp at this; omega)
          (fun h ↦ hx0 (Fin.succAbove_right_injective (h.trans h0eq.symm)))
          (fun h ↦ hxm (Fin.succAbove_right_injective (h.trans hmeq.symm)))
          (fun h ↦ hxk (Fin.succAbove_right_injective (h.trans hkeq.symm)))⟩
  have hedge : T'.isEdge ⟨0, by omega⟩ ⟨k - 1, by omega⟩ :=
    (theorem_1_1_additive hm hw'_inj hv₁_sub hv₂_sub hv₃_sub hopt').2
  have hw01 : w ⟨0, by omega⟩ < w ⟨1, by omega⟩ :=
    hv₁' ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hnot23 : ∀ T_alt : Triangulation (m + 1),
      s((⟨0, by omega⟩ : Fin (m + 1)), (⟨k, by omega⟩ : Fin (m + 1))) ∈ T_alt.diags →
      s((⟨1, by omega⟩ : Fin (m + 1)), (⟨m, by omega⟩ : Fin (m + 1))) ∉ T_alt.diags := by
    intro T_alt h0k h1m
    apply T_alt.nonCrossing _ h0k _ h1m
    rw [crosses_mk, crossesPair_iff, crossesOrdered_iff,
      min_eq_left (Fin.le_def.mpr (by dsimp; omega)),
      max_eq_right (Fin.le_def.mpr (by dsimp; omega)),
      min_eq_left (Fin.le_def.mpr (by dsimp; omega)),
      max_eq_right (Fin.le_def.mpr (by dsimp; omega))]
    left
    exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega),
      Fin.lt_def.mpr (by dsimp; omega)⟩
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    let e_m : m + 1 - 2 + 1 = m := by omega
    let T_R : Triangulation (m + 1 - 2 + 1) := e_m.symm ▸ T'
    let T_alt : Triangulation (m + 1) :=
      Triangulation.glueAtZero 2 (by omega) (by omega) (Triangulation.fan 3 (by omega)) T_R
    have h02 : s((⟨0, by omega⟩ : Fin (m + 1)), (⟨2, by omega⟩ : Fin (m + 1))) ∈ T_alt.diags :=
      Triangulation.mem_diags_glueAtZero_base 2 (by omega) (by omega) _ _
    refine ⟨T_alt, h02, hnot23 T_alt h02, ?_⟩
    have hwt_alt := Triangulation.triangulationWeight_glueAtZero additiveWeight w 2
      (by omega) (by omega) (Triangulation.fan 3 (by omega)) T_R
    have hwt_L : triangulationWeight additiveWeight (w ∘ leftEmb (n := m + 1) 2 (by omega))
        (Triangulation.fan 3 (by omega)) =
        w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨2, by omega⟩ := by
      rw [triangulationWeight_fan_three]; rfl
    have hwt_R : triangulationWeight additiveWeight (w ∘ rightEmb (n := m + 1) 2 (by omega)
        (by omega)) T_R =
        triangulationWeight additiveWeight (fun i : Fin m ↦
          w (rightEmb (n := m + 1) 2 (by omega) (by omega) (Fin.cast e_m.symm i))) T' :=
      triangulationWeight_cast e_m.symm additiveWeight _ T'
    have hdiff_R := additiveWeight_replace_zero
      (fun i : Fin m ↦ w (rightEmb (n := m + 1) 2 (by omega) (by omega) (Fin.cast e_m.symm i)))
      w' hm T' (fun i hi ↦ by
        congr 1; ext
        rw [hsucc, rightEmb_val]; simp [Fin.cast, hi]; omega)
    have h0_left : rightEmb (n := m + 1) 2 (by omega) (by omega) (Fin.cast e_m.symm ⟨0, by omega⟩) =
        ⟨0, by omega⟩ := by ext; rw [rightEmb_val]; simp
    have hc1 : (1 : ℝ) ≤ (T'.triangleCount ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast one_le_triangleCount hm T' ⟨0, by omega⟩
    dsimp only [w', Function.comp_apply] at hdiff_R
    rw [h0_left, h0eq] at hdiff_R
    nlinarith [hwt_alt, hwt_L, hwt_R, hT_wt, hdiff_R, hc1, hw01]
  · have hk3 : 3 ≤ k := by omega
    have hdiag' : s((⟨0, by omega⟩ : Fin m), (⟨k - 1, by omega⟩ : Fin m)) ∈ T'.diags := by
      rcases Triangulation.isEdge_iff.mp hedge with hb | hd
      · exfalso
        rw [isBoundaryAdj_iff, cwDist_of_le (Fin.le_def.mpr (by dsimp; omega)),
          cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))] at hb
        dsimp at hb; omega
      · exact hd
    let T'_L : Triangulation (k - 1 + 1) :=
      T'.splitLeft (k - 1) (by omega) (by omega) (Triangulation.isEdge_iff.mpr (Or.inr hdiag'))
    let T'_R : Triangulation (m - (k - 1) + 1) := T'.splitRight (k - 1) (by omega) (by omega) hdiag'
    have hsplit_wt := Triangulation.triangulationWeight_splitAtZero additiveWeight w' T' (k - 1)
      (by omega) (by omega) hdiag'
    have ek : k - 1 + 1 = k := by omega
    have er : m + 1 - k + 1 = m - (k - 1) + 1 := by omega
    let T'_L' : Triangulation k := ek ▸ T'_L
    let T₁ : Triangulation (k + 1) := Triangulation.glueEar T'_L' ⟨0, by omega⟩ (by omega)
    let T₂ : Triangulation (m + 1 - k + 1) := er.symm ▸ T'_R
    let T_alt : Triangulation (m + 1) :=
      Triangulation.glueAtZero k (by omega) (by omega) T₁ T₂
    have h0k : s((⟨0, by omega⟩ : Fin (m + 1)), (⟨k, by omega⟩ : Fin (m + 1))) ∈ T_alt.diags :=
      Triangulation.mem_diags_glueAtZero_base k (by omega) (by omega) T₁ T₂
    refine ⟨T_alt, h0k, hnot23 T_alt h0k, ?_⟩
    have hwt_alt := Triangulation.triangulationWeight_glueAtZero additiveWeight w k
      (by omega) (by omega) T₁ T₂
    have hwt_T1 : triangulationWeight additiveWeight (w ∘ leftEmb (n := m + 1) k (by omega)) T₁ =
        triangulationWeight additiveWeight (w' ∘ leftEmb (n := m) (k - 1) (by omega)) T'_L +
          (w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨k, by omega⟩) := by
      have hg := Triangulation.triangulationWeight_glueEar additiveWeight
        (w ∘ leftEmb (n := m + 1) k (by omega)) T'_L' ⟨0, by omega⟩ (by omega)
      have hprev_k : cwPrev (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by
        ext; simp [cwPrev_val]
      have hnext_k : cwNext (⟨0, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := by
        ext; simp [cwNext_val, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
      rw [hprev_k, hnext_k] at hg
      have hL_eq : triangulationWeight additiveWeight
          ((w ∘ leftEmb (n := m + 1) k (by omega)) ∘
            (⟨0, by omega⟩ : Fin (k + 1)).succAbove) T'_L' =
          triangulationWeight additiveWeight (w' ∘ leftEmb (n := m) (k - 1) (by omega)) T'_L := by
        rw [triangulationWeight_cast ek]
        refine congrArg (fun f ↦ triangulationWeight additiveWeight f T'_L) (funext fun i ↦ ?_)
        dsimp only [Function.comp_apply, w']
        rfl
      rw [hL_eq] at hg
      have he0 : leftEmb (n := m + 1) k (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (leftEmb_val (by omega) _)
      have he1 : leftEmb (n := m + 1) k (by omega) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (leftEmb_val (by omega) _)
      have hek : leftEmb (n := m + 1) k (by omega) ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
        Fin.ext (leftEmb_val (by omega) _)
      simp only [Function.comp_apply, additiveWeight_val, he0, he1, hek] at hg
      linarith
    have hwt_T2 : triangulationWeight additiveWeight
        (w ∘ rightEmb (n := m + 1) k (by omega) (by omega)) T₂ =
        triangulationWeight additiveWeight
          (fun i : Fin (m - (k - 1) + 1) ↦
            w (rightEmb (n := m + 1) k (by omega) (by omega) (Fin.cast er.symm i))) T'_R :=
      triangulationWeight_cast er.symm additiveWeight _ T'_R
    have hdiff_R := additiveWeight_replace_zero
      (fun i : Fin (m - (k - 1) + 1) ↦
        w (rightEmb (n := m + 1) k (by omega) (by omega) (Fin.cast er.symm i)))
      (w' ∘ rightEmb (n := m) (k - 1) (by omega) (by omega)) (by omega) T'_R (fun i hi ↦ by
        dsimp only [Function.comp_apply, w']
        congr 1; ext
        rw [hsucc, rightEmb_val, rightEmb_val]; simp [Fin.cast, hi]; omega)
    have h0_left : rightEmb (n := m + 1) k (by omega) (by omega)
        (Fin.cast er.symm ⟨0, by omega⟩) = ⟨0, by omega⟩ := by ext; rw [rightEmb_val]; simp
    have h0_right : p0.succAbove (rightEmb (n := m) (k - 1) (by omega) (by omega)
        ⟨0, by omega⟩) = ⟨1, by omega⟩ := by ext; rw [hsucc, rightEmb_val]; simp
    have hc1 : (1 : ℝ) ≤ (T'_R.triangleCount ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast one_le_triangleCount (by omega) T'_R ⟨0, by omega⟩
    dsimp only [Function.comp_apply, w'] at hdiff_R
    rw [h0_left, h0_right] at hdiff_R
    nlinarith [hwt_alt, hwt_T1, hwt_T2, hsplit_wt, hT_wt, hdiff_R, hc1, hw01]

/-- Helper: rotating by `invR = n - r % n` then by `r` recovers the original triangulation. -/
theorem rotate_rotate_inv {n : ℕ} (hn : 1 ≤ n) (T : Triangulation n) (r : ℕ) :
    (T.rotate (n - r % n)).rotate r = T := by
  ext d
  simp only [Triangulation.diags_rotate, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, rfl⟩
    rw [Sym2.map_map]
    have hcomp : cwShift r ∘ cwShift (n - r % n) = id := funext (cwShift_inv hn r)
    rw [hcomp, Sym2.map_id]; exact he'
  · intro hd
    refine ⟨Sym2.map (cwShift (n - r % n)) d, ⟨d, hd, rfl⟩, ?_⟩
    rw [Sym2.map_map]
    have hcomp : cwShift r ∘ cwShift (n - r % n) = id := funext (cwShift_inv hn r)
    rw [hcomp, Sym2.map_id]; rfl

/-- Helper: `reflect` is an involution on triangulations. -/
private theorem reflect_reflect {n : ℕ} (T : Triangulation n) : T.reflect.reflect = T := by
  ext d
  simp only [Triangulation.diags_reflect, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, rfl⟩
    rw [Sym2.map_map]
    have hcomp : polyReflect (n := n) ∘ polyReflect = id := funext polyReflect_polyReflect
    rw [hcomp, Sym2.map_id]; exact he'
  · intro hd
    refine ⟨Sym2.map polyReflect d, ⟨d, hd, rfl⟩, ?_⟩
    rw [Sym2.map_map]
    have hcomp : polyReflect (n := n) ∘ polyReflect = id := funext polyReflect_polyReflect
    rw [hcomp, Sym2.map_id]; rfl

/-- General replacement lemma for Theorem 5.1 (arbitrary positions of `v₁, v₂, v₃, v₄`). -/
private theorem exists_alt_triangulation_theorem_5_1 {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ v₄ : Fin n}
    (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) (h23 : s(v₂, v₃) ∈ T.diags) :
    ∃ T_alt : Triangulation n,
      s(v₁, v₄) ∈ T_alt.diags ∧ s(v₂, v₃) ∉ T_alt.diags ∧
      triangulationWeight additiveWeight w T_alt - triangulationWeight additiveWeight w T ≤
        (w v₁ + w v₄) - (w v₂ + w v₃) := by
  -- Reduce to `v₁ = 0` via rotation; if `v₂ = m, v₃ = 1`, reflect via `cwShift 1 ∘ polyReflect`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  have hv₁_p := isMinVert_iff.mp hv₁
  have hv₂_p := isSecondMinVert_iff.mp hv₂
  have hv₃_p := isThirdMinVert_iff.mp hv₃
  have hv₄_p := isFourthMinVert_iff.mp hv₄
  let r := v₁.val
  let invR := (m + 1) - r % (m + 1)
  let T_r := T.rotate invR
  let w_r : Fin (m + 1) → ℝ := w ∘ cwShift r
  have hopt_r : IsOptimal additiveWeight w_r T_r := Triangulation.IsOptimal.rotate hopt r
  have hw_r : Function.Injective w_r := hw.comp (cwShift_injective r)
  have h0s : cwShift r (⟨0, by omega⟩ : Fin (m + 1)) = v₁ := by
    ext; simp [cwShift_val, r, Nat.mod_eq_of_lt v₁.isLt]
  let u₂ := cwShift invR v₂
  let u₃ := cwShift invR v₃
  let u₄ := cwShift invR v₄
  have hu₂ : cwShift r u₂ = v₂ := cwShift_inv (by omega) r v₂
  have hu₃ : cwShift r u₃ = v₃ := cwShift_inv (by omega) r v₃
  have hu₄ : cwShift r u₄ = v₄ := cwShift_inv (by omega) r v₄
  have h12_r : IsBoundaryAdj (⟨0, by omega⟩ : Fin (m + 1)) u₂ := by
    rw [← isBoundaryAdj_cwShift r, h0s, hu₂]; exact h12
  have h13_r : IsBoundaryAdj (⟨0, by omega⟩ : Fin (m + 1)) u₃ := by
    rw [← isBoundaryAdj_cwShift r, h0s, hu₃]; exact h13
  have h23_r : s(u₂, u₃) ∈ T_r.diags := (Triangulation.mem_diags_rotate invR T v₂ v₃).mpr h23
  have hadj0 : ∀ u : Fin (m + 1), IsBoundaryAdj ⟨0, by omega⟩ u →
      u = ⟨1, by omega⟩ ∨ u = ⟨m, by omega⟩ := by
    intro u hu
    rw [isBoundaryAdj_iff] at hu
    rcases hu with h | h
    · left; rw [cwDist_of_le (Nat.zero_le _)] at h; exact Fin.ext (by dsimp at h ⊢; omega)
    · right
      have hu0 : u.val ≠ 0 := fun h0 ↦ by
        have : u = ⟨0, by omega⟩ := Fin.ext h0; rw [this, cwDist_self] at h; omega
      rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))] at h
      exact Fin.ext (by dsimp at h ⊢; omega)
  have hv₁_r : IsMinVert w_r ⟨0, by omega⟩ := isMinVert_iff.mpr fun x hx ↦ by
    change w (cwShift r ⟨0, by omega⟩) < w (cwShift r x)
    rw [h0s]; exact hv₁_p _ (fun h ↦ hx (cwShift_injective r (h.trans h0s.symm)))
  have hv₂_r : IsSecondMinVert w_r ⟨0, by omega⟩ u₂ := isSecondMinVert_iff.mpr
    ⟨fun h ↦ hv₂_p.1 (by rw [← hu₂, h, h0s]), fun x hx0 hx2 ↦ by
      change w (cwShift r u₂) < w (cwShift r x); rw [hu₂]
      exact hv₂_p.2 _ (fun h ↦ hx0 (cwShift_injective r (h.trans h0s.symm)))
        (fun h ↦ hx2 (cwShift_injective r (h.trans hu₂.symm)))⟩
  have hv₃_r : IsThirdMinVert w_r ⟨0, by omega⟩ u₂ u₃ := isThirdMinVert_iff.mpr
    ⟨fun h ↦ hv₃_p.1 (by rw [← hu₃, h, h0s]), fun h ↦ hv₃_p.2.1 (by rw [← hu₃, h, hu₂]),
     fun x hx0 hx2 hx3 ↦ by
      change w (cwShift r u₃) < w (cwShift r x); rw [hu₃]
      exact hv₃_p.2.2 _ (fun h ↦ hx0 (cwShift_injective r (h.trans h0s.symm)))
        (fun h ↦ hx2 (cwShift_injective r (h.trans hu₂.symm)))
        (fun h ↦ hx3 (cwShift_injective r (h.trans hu₃.symm)))⟩
  have hv₄_r : IsFourthMinVert w_r ⟨0, by omega⟩ u₂ u₃ u₄ := isFourthMinVert_iff.mpr
    ⟨fun h ↦ hv₄_p.1 (by rw [← hu₄, h, h0s]), fun h ↦ hv₄_p.2.1 (by rw [← hu₄, h, hu₂]),
     fun h ↦ hv₄_p.2.2.1 (by rw [← hu₄, h, hu₃]), fun x hx0 hx2 hx3 hx4 ↦ by
      change w (cwShift r u₄) < w (cwShift r x); rw [hu₄]
      exact hv₄_p.2.2.2 _ (fun h ↦ hx0 (cwShift_injective r (h.trans h0s.symm)))
        (fun h ↦ hx2 (cwShift_injective r (h.trans hu₂.symm)))
        (fun h ↦ hx3 (cwShift_injective r (h.trans hu₃.symm)))
        (fun h ↦ hx4 (cwShift_injective r (h.trans hu₄.symm)))⟩
  have hwt_r : triangulationWeight additiveWeight w_r T_r =
      triangulationWeight additiveWeight w T := by
    have h := Triangulation.triangulationWeight_rotate additiveWeight w r T_r
    rw [rotate_rotate_inv (by omega) T r] at h
    exact h.symm
  have hu23_ne : u₂ ≠ u₃ := (isThirdMinVert_iff.mp hv₃_r).2.1.symm
  have hcases : (u₂ = ⟨1, by omega⟩ ∧ u₃ = ⟨m, by omega⟩) ∨
      (u₂ = ⟨m, by omega⟩ ∧ u₃ = ⟨1, by omega⟩) := by
    rcases hadj0 u₂ h12_r with h2 | h2 <;> rcases hadj0 u₃ h13_r with h3 | h3
    · exact absurd (h2.trans h3.symm) hu23_ne
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
    · exact absurd (h2.trans h3.symm) hu23_ne
  rcases hcases with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have hv₄_rp := isFourthMinVert_iff.mp hv₄_r
    have hu4_ne0 : u₄.val ≠ 0 := fun h ↦ hv₄_rp.1 (Fin.ext h)
    have hu4_ne1 : u₄.val ≠ 1 := fun h ↦ hv₄_rp.2.1 (Fin.ext (by rw [h2]; exact h))
    have hu4_nem : u₄.val ≠ m := fun h ↦ hv₄_rp.2.2.1 (Fin.ext (by rw [h3]; exact h))
    rw [h2] at hv₂_r hv₃_r hv₄_r h23_r
    rw [h3] at hv₃_r hv₄_r h23_r
    have hu4_eq : (⟨u₄.val, by omega⟩ : Fin (m + 1)) = u₄ := Fin.ext rfl
    rw [← hu4_eq] at hv₄_r
    obtain ⟨T_alt_r, h0k, hnot, hwt⟩ := theorem_5_1_core_canonical hm hw_r (k := u₄.val)
      (by omega) (by omega) hv₁_r hv₂_r hv₃_r hv₄_r hopt_r h23_r
    refine ⟨T_alt_r.rotate r, ?_, ?_, ?_⟩
    · have h1 := (Triangulation.mem_diags_rotate r T_alt_r ⟨0, by omega⟩ ⟨u₄.val, by omega⟩).mpr h0k
      rwa [h0s, hu4_eq, hu₄] at h1
    · intro hmem
      have h1 := (Triangulation.mem_diags_rotate r T_alt_r ⟨1, by omega⟩ ⟨m, by omega⟩).mp
        (by rwa [← h2, ← h3, hu₂, hu₃])
      exact hnot h1
    · have hwt1 := Triangulation.triangulationWeight_rotate additiveWeight w r T_alt_r
      have hw0 : w_r ⟨0, by omega⟩ = w v₁ := by
        change w (cwShift r ⟨0, by omega⟩) = w v₁; rw [h0s]
      have hw1 : w_r ⟨1, by omega⟩ = w v₂ := by dsimp [w_r]; rw [← h2, hu₂]
      have hwm : w_r ⟨m, by omega⟩ = w v₃ := by dsimp [w_r]; rw [← h3, hu₃]
      have hwk : w_r ⟨u₄.val, by omega⟩ = w v₄ := by
        change w (cwShift r ⟨u₄.val, by omega⟩) = w v₄; rw [hu4_eq, hu₄]
      linarith
  · -- Flip via `ψ(x) = cwShift 1 (polyReflect x)` (`0 ↦ 0`, `1 ↦ m`, `m ↦ 1`, involution)!
    let ψ : Fin (m + 1) → Fin (m + 1) := fun x ↦ cwShift 1 (polyReflect x)
    have hψ_val : ∀ x : Fin (m + 1), (ψ x).val = if x.val = 0 then 0 else m + 1 - x.val := by
      intro x; dsimp only [ψ]; rw [cwShift_val, polyReflect_val]
      by_cases hx0 : x.val = 0
      · simp [hx0]
      · have h1 : m + 1 - 1 - x.val + 1 = m + 1 - x.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        simp [hx0]
    have hψ_inv : ∀ x : Fin (m + 1), ψ (ψ x) = x := by
      intro x; ext; rw [hψ_val, hψ_val]; split_ifs <;> omega
    have hψ_inj : Function.Injective ψ := Function.LeftInverse.injective hψ_inv
    have hψ0 : ψ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; rw [hψ_val]; simp
    have hψ1 : ψ ⟨1, by omega⟩ = ⟨m, by omega⟩ := by ext; rw [hψ_val]; simp
    have hψm : ψ ⟨m, by omega⟩ = ⟨1, by omega⟩ := by ext; rw [hψ_val]; simp; omega
    let T_f : Triangulation (m + 1) := T_r.reflect.rotate 1
    let w_f : Fin (m + 1) → ℝ := w_r ∘ ψ
    have hwt_f : ∀ S : Triangulation (m + 1),
        triangulationWeight additiveWeight w_f (S.reflect.rotate 1) =
          triangulationWeight additiveWeight w_r S := by
      intro S
      rw [Triangulation.triangulationWeight_rotate]
      have h_eq : w_f ∘ cwShift 1 = w_r ∘ polyReflect := funext fun x ↦ by
        dsimp only [Function.comp_apply, w_f, ψ]
        congr 1; ext; rw [cwShift_val, polyReflect_val, cwShift_val, polyReflect_val]
        by_cases hx : x.val = m
        · simp [hx]
        · have h1 : (x.val + 1) % (m + 1) = x.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : m + 1 - 1 - (x.val + 1) + 1 = m + 1 - 1 - x.val := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega)]
      rw [h_eq, triangulationWeight_reflect]
    have hwt_f_inv : ∀ S : Triangulation (m + 1),
        triangulationWeight additiveWeight w_r (S.reflect.rotate 1) =
          triangulationWeight additiveWeight w_f S := by
      intro S
      have hwf : w_r = w_f ∘ ψ := funext fun x ↦ by
        simp only [Function.comp_apply, w_f, hψ_inv]
      rw [Triangulation.triangulationWeight_rotate]
      have h_eq : w_r ∘ cwShift 1 = w_f ∘ polyReflect := funext fun x ↦ by
        rw [hwf]; dsimp only [Function.comp_apply, ψ]
        congr 1; ext; rw [cwShift_val, polyReflect_val, cwShift_val, polyReflect_val]
        by_cases hx : x.val = m
        · simp [hx]
        · have h1 : (x.val + 1) % (m + 1) = x.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : m + 1 - 1 - (x.val + 1) + 1 = m + 1 - 1 - x.val := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega)]
      rw [h_eq, triangulationWeight_reflect]
    have hopt_f : IsOptimal additiveWeight w_f T_f := isOptimal_iff.mpr fun S ↦ by
      rw [hwt_f T_r, ← hwt_f_inv S]; exact (isOptimal_iff.mp hopt_r) _
    have hw_f : Function.Injective w_f := hw_r.comp hψ_inj
    have hv₁_rp := isMinVert_iff.mp hv₁_r
    have hv₂_rp := isSecondMinVert_iff.mp hv₂_r
    have hv₃_rp := isThirdMinVert_iff.mp hv₃_r
    have hv₄_rp := isFourthMinVert_iff.mp hv₄_r
    let kVert := ψ u₄
    have hψk : ψ kVert = u₄ := hψ_inv u₄
    have hk_ne0 : kVert.val ≠ 0 := fun h ↦ hv₄_rp.1 (by
      have : kVert = ⟨0, by omega⟩ := Fin.ext h; rw [← hψk, this, hψ0])
    have hk_ne1 : kVert.val ≠ 1 := fun h ↦ hv₄_rp.2.1 (by
      have : kVert = ⟨1, by omega⟩ := Fin.ext h; rw [← hψk, this, hψ1, h2])
    have hk_nem : kVert.val ≠ m := fun h ↦ hv₄_rp.2.2.1 (by
      have : kVert = ⟨m, by omega⟩ := Fin.ext h; rw [← hψk, this, hψm, h3])
    have hk_eq : (⟨kVert.val, by omega⟩ : Fin (m + 1)) = kVert := Fin.ext rfl
    have hv₁_f : IsMinVert w_f ⟨0, by omega⟩ := isMinVert_iff.mpr fun x hx ↦ by
      change w_r (ψ ⟨0, by omega⟩) < w_r (ψ x); rw [hψ0]
      exact hv₁_rp _ (fun h ↦ hx (hψ_inj (h.trans hψ0.symm)))
    have hv₂_f : IsSecondMinVert w_f ⟨0, by omega⟩ ⟨1, by omega⟩ := isSecondMinVert_iff.mpr
      ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, fun x hx0 hx1 ↦ by
        change w_r (ψ ⟨1, by omega⟩) < w_r (ψ x); rw [hψ1, ← h2]
        exact hv₂_rp.2 _ (fun h ↦ hx0 (hψ_inj (h.trans hψ0.symm)))
          (fun h ↦ hx1 (hψ_inj (by rw [h, h2, ← hψ1])))⟩
    have hv₃_f : IsThirdMinVert w_f ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩ :=
      isThirdMinVert_iff.mpr
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
         by intro h; have := congrArg Fin.val h; dsimp at this; omega, fun x hx0 hx1 hxm ↦ by
          change w_r (ψ ⟨m, by omega⟩) < w_r (ψ x); rw [hψm, ← h3]
          exact hv₃_rp.2.2 _ (fun h ↦ hx0 (hψ_inj (h.trans hψ0.symm)))
            (fun h ↦ hx1 (hψ_inj (by rw [h, h2, ← hψ1])))
            (fun h ↦ hxm (hψ_inj (by rw [h, h3, ← hψm])))⟩
    have hv₄_f : IsFourthMinVert w_f ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩
        ⟨kVert.val, by omega⟩ :=
      isFourthMinVert_iff.mpr
        ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
         by intro h; have := congrArg Fin.val h; dsimp at this; omega,
         by intro h; have := congrArg Fin.val h; dsimp at this; omega, fun x hx0 hx1 hxm hxk ↦ by
          change w_r (ψ ⟨kVert.val, by omega⟩) < w_r (ψ x); rw [hk_eq, hψk]
          exact hv₄_rp.2.2.2 _ (fun h ↦ hx0 (hψ_inj (h.trans hψ0.symm)))
            (fun h ↦ hx1 (hψ_inj (by rw [h, h2, ← hψ1])))
            (fun h ↦ hxm (hψ_inj (by rw [h, h3, ← hψm])))
            (fun h ↦ hxk (hψ_inj (by rw [h, ← hψk, hk_eq])))⟩
    have hdiag_f_iff : ∀ (S : Triangulation (m + 1)) (a b : Fin (m + 1)),
        s(ψ a, ψ b) ∈ (S.reflect.rotate 1).diags ↔ s(a, b) ∈ S.diags := fun S a b ↦ by
      rw [Triangulation.mem_diags_rotate, Triangulation.mem_diags_reflect]
    have h23_f : s((⟨1, by omega⟩ : Fin (m + 1)), (⟨m, by omega⟩ : Fin (m + 1))) ∈ T_f.diags := by
      have h := (hdiag_f_iff T_r u₂ u₃).mpr h23_r
      rwa [h2, h3, hψm, hψ1] at h
    obtain ⟨T_alt_f, h0k, hnot, hwt⟩ := theorem_5_1_core_canonical hm hw_f (k := kVert.val)
      (by omega) (by omega) hv₁_f hv₂_f hv₃_f hv₄_f hopt_f h23_f
    refine ⟨(T_alt_f.reflect.rotate 1).rotate r, ?_, ?_, ?_⟩
    · have h1 := (hdiag_f_iff T_alt_f ⟨0, by omega⟩ ⟨kVert.val, by omega⟩).mpr h0k
      rw [hψ0, hk_eq, hψk] at h1
      have h2' := (Triangulation.mem_diags_rotate r (T_alt_f.reflect.rotate 1)
        ⟨0, by omega⟩ u₄).mpr h1
      rwa [h0s, hu₄] at h2'
    · intro hmem
      have h1 := (Triangulation.mem_diags_rotate r (T_alt_f.reflect.rotate 1) u₂ u₃).mp
        (by rwa [hu₂, hu₃])
      have h2' : s(ψ ⟨1, by omega⟩, ψ ⟨m, by omega⟩) ∈ (T_alt_f.reflect.rotate 1).diags := by
        rwa [hψ1, hψm, ← h2, ← h3]
      exact hnot ((hdiag_f_iff T_alt_f ⟨1, by omega⟩ ⟨m, by omega⟩).mp h2')
    · have hwt1 := Triangulation.triangulationWeight_rotate additiveWeight w r
        (T_alt_f.reflect.rotate 1)
      have hwt2 := hwt_f_inv T_alt_f
      have hwt3 := hwt_f T_r
      have hw0 : w_f ⟨0, by omega⟩ = w v₁ := by
        change w (cwShift r (ψ ⟨0, by omega⟩)) = w v₁; rw [hψ0, h0s]
      have hw1 : w_f ⟨1, by omega⟩ = w v₂ := by dsimp [w_f, w_r]; rw [hψ1, ← h2, hu₂]
      have hwm : w_f ⟨m, by omega⟩ = w v₃ := by dsimp [w_f, w_r]; rw [hψm, ← h3, hu₃]
      have hwk : w_f ⟨kVert.val, by omega⟩ = w v₄ := by
        change w (cwShift r (ψ ⟨kVert.val, by omega⟩)) = w v₄; rw [hk_eq, hψk, hu₄]
      linarith

/-- **Theorem 5.1 (necessary condition for *some* optimal triangulation, `main.tex:679-686`)**:
If `v₁` is adjacent to both `v₂` and `v₃` and `s(v₂, v₃)` appears in some optimal additive
triangulation `T`, then `w v₂ + w v₃ ≤ w v₁ + w v₄`. -/
theorem theorem_5_1_le_of_optimal {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ v₄ : Fin n}
    (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) (h23 : s(v₂, v₃) ∈ T.diags) :
    w v₂ + w v₃ ≤ w v₁ + w v₄ := by
  obtain ⟨T_alt, _, _, hwt⟩ :=
    exists_alt_triangulation_theorem_5_1 hn hw hv₁ hv₂ hv₃ hv₄ h12 h13 hopt h23
  have hle := (isOptimal_iff.mp hopt) T_alt
  linarith

/-- **Theorem 5.1 (strict necessary condition for *every* optimal triangulation,
`main.tex:679-686`)**: If `v₁` is adjacent to both `v₂` and `v₃` and `s(v₂, v₃)` appears in EVERY
optimal additive triangulation, then strictly `w v₁ + w v₄ > w v₂ + w v₃`. -/
theorem theorem_5_1_strict_of_forall_optimal {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ v₄ : Fin n}
    (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    (hall : ∀ T : Triangulation n, IsOptimal additiveWeight w T → s(v₂, v₃) ∈ T.diags) :
    w v₂ + w v₃ < w v₁ + w v₄ := by
  obtain ⟨T, hopt⟩ := exists_isOptimal additiveWeight w (by omega)
  obtain ⟨T_alt, _, hnot, hwt⟩ :=
    exists_alt_triangulation_theorem_5_1 hn hw hv₁ hv₂ hv₃ hv₄ h12 h13 hopt (hall T hopt)
  have hstrict : triangulationWeight additiveWeight w T <
      triangulationWeight additiveWeight w T_alt := by
    refine lt_of_le_of_ne ((isOptimal_iff.mp hopt) T_alt) fun heq ↦
      hnot (hall T_alt (isOptimal_iff.mpr fun T' ↦ ?_))
    rw [← heq]; exact (isOptimal_iff.mp hopt) T'
  linarith

/-- **Theorem 5.1 ("moreover" clause, `main.tex:685`)**: If `s(v₂, v₃)` is NOT in an optimal
additive triangulation `T`, then `s(v₁, v₄)` MUST be in `T`. -/
theorem theorem_5_1_else_v1v4 {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) {v₁ v₂ v₃ v₄ : Fin n}
    (hv₁ : IsMinVert w v₁) (hv₂ : IsSecondMinVert w v₁ v₂)
    (hv₃ : IsThirdMinVert w v₁ v₂ v₃) (hv₄ : IsFourthMinVert w v₁ v₂ v₃ v₄)
    (h12 : IsBoundaryAdj v₁ v₂) (h13 : IsBoundaryAdj v₁ v₃)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) (hnot : s(v₂, v₃) ∉ T.diags) :
    s(v₁, v₄) ∈ T.diags :=
  (corollary_1_1_additive hn hw hv₁ hv₂ hv₃ hv₄ h12 h13 hopt).resolve_left hnot

/-- **Theorem 5.1 tie witness (`main.tex:683`)**: On `w = ![1, 2, 4, 3]`, both triangulations
are optimal (additive weight 15), so `s(v₂, v₃) = s(1, 3)` lies in *an* optimal triangulation even
though `w v₁ + w v₄ = 1 + 4 = 2 + 3 = w v₂ + w v₃`. -/
theorem theorem_5_1_tie_counterexample :
    ∃ (w : Fin 4 → ℝ) (v₁ v₂ v₃ v₄ : Fin 4) (T : Triangulation 4),
      (∀ i, 0 < w i) ∧ Function.Injective w ∧
      IsMinVert w v₁ ∧ IsSecondMinVert w v₁ v₂ ∧
      IsThirdMinVert w v₁ v₂ v₃ ∧ IsFourthMinVert w v₁ v₂ v₃ v₄ ∧
      IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ ∧
      IsOptimal additiveWeight w T ∧ s(v₂, v₃) ∈ T.diags ∧
      w v₁ + w v₄ = w v₂ + w v₃ := by
  let w : Fin 4 → ℝ := ![1, 2, 4, 3]
  let T : Triangulation 4 := (Triangulation.fan 4 (by omega)).rotate 1
  refine ⟨w, 0, 1, 3, 2, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  · exact isMinVert_iff.mpr fun x hx ↦ by fin_cases x <;> simp_all [w]
  · exact isSecondMinVert_iff.mpr ⟨by decide, fun x hx1 hx2 ↦ by
      fin_cases x <;> simp_all [w] <;> norm_num⟩
  · exact isThirdMinVert_iff.mpr ⟨by decide, by decide, fun x hx1 hx2 hx3 ↦ by
      fin_cases x <;> simp_all [w]; norm_num⟩
  · exact isFourthMinVert_iff.mpr ⟨by decide, by decide, by decide, fun x hx1 hx2 hx3 hx4 ↦ by
      fin_cases x; all_goals simp_all⟩
  · rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le (by decide)]; decide
  · rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm (by decide)]; decide
  · rw [isOptimal_iff]; intro T'
    rcases triangulation_four_cases T' with rfl | rfl
    · rw [additiveWeight_fan_four_rot1, additiveWeight_fan_four]; norm_num [w]
    · exact le_rfl
  · rw [Triangulation.diags_rotate]
    refine Finset.mem_image.mpr ⟨s(0, 2), ?_, by rw [Sym2.map_mk]; rfl⟩
    rw [Triangulation.diags_fan]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨2, by omega, rfl⟩
  · norm_num [w]

/-- **Theorem 5.1 non-sufficiency witness (`main.tex:681`)**: On `w = ![1, 10, 30, 31, 20]`,
`w v₁ + w v₄ = 1 + 30 > 10 + 20 = w v₂ + w v₃` holds, yet NO optimal additive triangulation
contains `s(v₂, v₃) = s(1, 4)` (fan from `0` has weight `155`, whereas any triangulation
containing `s(1, 4)` has weight `≥ 163`). -/
theorem theorem_5_1_not_sufficient :
    ∃ (w : Fin 5 → ℝ) (v₁ v₂ v₃ v₄ : Fin 5),
      (∀ i, 0 < w i) ∧ Function.Injective w ∧
      IsMinVert w v₁ ∧ IsSecondMinVert w v₁ v₂ ∧
      IsThirdMinVert w v₁ v₂ v₃ ∧ IsFourthMinVert w v₁ v₂ v₃ v₄ ∧
      IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ ∧
      w v₂ + w v₃ < w v₁ + w v₄ ∧
      ∀ T : Triangulation 5, IsOptimal additiveWeight w T → s(v₂, v₃) ∉ T.diags := by
  let w : Fin 5 → ℝ := ![1, 10, 30, 31, 20]
  refine ⟨w, 0, 1, 4, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  · exact isMinVert_iff.mpr fun x hx ↦ by fin_cases x <;> simp_all [w]
  · exact isSecondMinVert_iff.mpr ⟨by decide, fun x hx1 hx2 ↦ by
      fin_cases x <;> simp_all [w] <;> norm_num⟩
  · exact isThirdMinVert_iff.mpr ⟨by decide, by decide, fun x hx1 hx2 hx3 ↦ by
      fin_cases x <;> simp_all [w] <;> norm_num⟩
  · exact isFourthMinVert_iff.mpr ⟨by decide, by decide, by decide, fun x hx1 hx2 hx3 hx4 ↦ by
      fin_cases x <;> simp_all [w]; norm_num⟩
  · rw [isBoundaryAdj_iff]; left; rw [cwDist_of_le (by decide)]; decide
  · rw [isBoundaryAdj_iff]; right; rw [cwDist_of_lt_symm (by decide)]; decide
  · norm_num [w]
  · intro T hopt h14
    have hprev0 : cwPrev (0 : Fin 5) = 4 := by decide
    have hnext0 : cwNext (0 : Fin 5) = 1 := by decide
    have h0_ext : T.IsExternal 0 :=
      isExternal_of_neighbors_diag (by omega) T 0 (by rw [hprev0, hnext0, Sym2.eq_swap]; exact h14)
    let T' : Triangulation 4 := T.removeEar 0 h0_ext (by omega)
    have hT_wt := Triangulation.triangulationWeight_eq_removeEar_add additiveWeight w T 0 h0_ext
      (by omega)
    rw [hprev0, hnext0] at hT_wt
    have hT'_ge : 132 ≤ triangulationWeight additiveWeight (w ∘ (0 : Fin 5).succAbove) T' := by
      rcases triangulation_four_cases T' with h | h
      · rw [h, additiveWeight_fan_four]; norm_num [w, Fin.succAbove]
      · rw [h, additiveWeight_fan_four_rot1]; norm_num [w, Fin.succAbove]
    have hfan_wt : triangulationWeight additiveWeight w (Triangulation.fan 5 (by omega)) = 155 := by
      rw [Triangulation.additiveWeight_eq_sum_triangleCount, Fin.sum_univ_five]
      have hdiags : (Triangulation.fan 5 (by omega)).diags = {s(0, 2), s(0, 3)} := by
        ext d; rw [Triangulation.diags_fan]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, hk, rfl⟩; fin_cases k <;> simp_all
        · rintro (rfl | rfl)
          · exact ⟨2, by omega, rfl⟩
          · exact ⟨3, by omega, rfl⟩
      have hd : ∀ v : Fin 5, (Triangulation.fan 5 (by omega)).triangleCount v =
          (Triangulation.fan 5 (by omega)).internalDegree v + 1 :=
        fun v ↦ Triangulation.triangleCount_eq_internalDegree_add_one (by omega) _ v
      have hdeg : ∀ v : Fin 5, (Triangulation.fan 5 (by omega)).internalDegree v =
          ((Finset.univ : Finset (Fin 5)).filter (fun u ↦ s(v, u) ∈ ({s((0 : Fin 5), 2), s(0, 3)} :
            Finset (Sym2 (Fin 5))))).card :=
        fun v ↦ by rw [Triangulation.internalDegree_eq_card, hdiags]
      have h0 : (Triangulation.fan 5 (by omega)).triangleCount 0 = 3 := by rw [hd, hdeg]; decide
      have h1 : (Triangulation.fan 5 (by omega)).triangleCount 1 = 1 := by rw [hd, hdeg]; decide
      have h2 : (Triangulation.fan 5 (by omega)).triangleCount 2 = 2 := by rw [hd, hdeg]; decide
      have h3 : (Triangulation.fan 5 (by omega)).triangleCount 3 = 2 := by rw [hd, hdeg]; decide
      have h4 : (Triangulation.fan 5 (by omega)).triangleCount 4 = 1 := by rw [hd, hdeg]; decide
      rw [h0, h1, h2, h3, h4]; norm_num [w]
    have hle := (isOptimal_iff.mp hopt) (Triangulation.fan 5 (by omega))
    simp only [additiveWeight_val] at hT_wt
    have hw_ear : w 4 + w 0 + w 1 = 31 := by norm_num [w]
    linarith

/-! ### Section 3: Theorem 5.2 (`main.tex:688-691`) — Counterexample & Sharp Repair -/

/-- **Counterexample to literal Theorem 5.2 (`main.tex:688-691`)**:
On the 4-gon with positive distinct weights `w = ![1, 10, 12, 11]`, vertex `v_m = 2` (weight 12)
strictly exceeds both of its boundary neighbors `v_p = 1` (weight 10) and `v_q = 3` (weight 11),
yet `s(1, 3)` does NOT belong to ANY optimal triangulation for EITHER `additiveWeight` (`47 < 55`)
or `multiplicativeWeight` (`252 < 1430`). -/
theorem theorem_5_2_literal_counterexample :
    ∃ (w : Fin 4 → ℝ) (v_m : Fin 4),
      (∀ i, 0 < w i) ∧ Function.Injective w ∧
      w (cwPrev v_m) < w v_m ∧ w (cwNext v_m) < w v_m ∧
      (∀ T : Triangulation 4, IsOptimal additiveWeight w T →
        s(cwPrev v_m, cwNext v_m) ∉ T.diags) ∧
      (∀ T : Triangulation 4, IsOptimal multiplicativeWeight w T →
        s(cwPrev v_m, cwNext v_m) ∉ T.diags) := by
  let w : Fin 4 → ℝ := ![1, 10, 12, 11]
  refine ⟨w, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [w]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [w]
  · have hp : cwPrev (2 : Fin 4) = 1 := by decide
    rw [hp]; norm_num [w]
  · have hn : cwNext (2 : Fin 4) = 3 := by decide
    rw [hn]; norm_num [w]
  · intro T hopt hmem
    have hp : cwPrev (2 : Fin 4) = 1 := by decide
    have hn : cwNext (2 : Fin 4) = 3 := by decide
    rw [hp, hn] at hmem
    rcases triangulation_four_cases T with rfl | rfl
    · rw [Triangulation.diags_fan] at hmem
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨k, hk, heq⟩
      have hk2 : k = 2 := Fin.ext (by omega); subst hk2
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · have hle := (isOptimal_iff.mp hopt) (Triangulation.fan 4 (by omega))
      rw [additiveWeight_fan_four_rot1, additiveWeight_fan_four] at hle
      norm_num [w] at hle
  · intro T hopt hmem
    have hp : cwPrev (2 : Fin 4) = 1 := by decide
    have hn : cwNext (2 : Fin 4) = 3 := by decide
    rw [hp, hn] at hmem
    rcases triangulation_four_cases T with rfl | rfl
    · rw [Triangulation.diags_fan] at hmem
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨k, hk, heq⟩
      have hk2 : k = 2 := Fin.ext (by omega); subst hk2
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · have hle := (isOptimal_iff.mp hopt) (Triangulation.fan 4 (by omega))
      rw [multiplicativeWeight_fan_four_rot1, multiplicativeWeight_fan_four] at hle
      norm_num [w] at hle

/-- Canonical-orientation core of repaired Theorem 5.2 (`v_m = 0`, neighbors `1` and `m`). -/
private theorem theorem_5_2_repaired_zero {m : ℕ} (hm : 3 ≤ m) {w : Fin (m + 1) → ℝ}
    {v₁ : Fin (m + 1)} (hv₁ : ∀ x : Fin (m + 1), w v₁ ≤ w x)
    (hlt : w ⟨1, by omega⟩ + w ⟨m, by omega⟩ < w v₁ + w ⟨0, by omega⟩)
    {T : Triangulation (m + 1)} (hopt : IsOptimal additiveWeight w T) :
    s((⟨m, by omega⟩ : Fin (m + 1)), (⟨1, by omega⟩ : Fin (m + 1))) ∈ T.diags := by
  have hprev0 : cwPrev (⟨0, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; simp [cwPrev_val]
  have hnext0 : cwNext (⟨0, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := by
    ext; simp [cwNext_val, Nat.mod_eq_of_lt (by omega : 1 < m + 1)]
  by_contra hnot
  have hnot_ext : ¬ T.IsExternal ⟨0, by omega⟩ := fun hext ↦ by
    have hd := Triangulation.isExternal_neighbors_diag (by omega) hext
    rw [hprev0, hnext0] at hd; exact hnot hd
  have hex : ∃ k : ℕ, 2 ≤ k ∧ ∃ hk : k + 1 ≤ m,
      s((⟨0, by omega⟩ : Fin (m + 1)), (⟨k, by omega⟩ : Fin (m + 1))) ∈ T.diags := by
    rw [Triangulation.isExternal_iff] at hnot_ext
    push Not at hnot_ext
    obtain ⟨b, hd⟩ := hnot_ext
    have hi := T.isInternal _ hd
    rw [isInternalEdge_mk_iff] at hi
    rw [cwDist_of_le (Nat.zero_le _), cwDist_of_lt_symm (Fin.lt_def.mpr (by
      have : b.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h.symm); dsimp; omega))] at hi
    dsimp at hi; exact ⟨b.val, by omega, by omega, hd⟩
  classical
  let k := Nat.find hex
  obtain ⟨hk1, hk2, hdiag⟩ := Nat.find_spec hex
  have hk_min : ∀ j : ℕ, 2 ≤ j → (hj : j < k) →
      s((⟨0, by omega⟩ : Fin (m + 1)), (⟨j, by omega⟩ : Fin (m + 1))) ∉ T.diags :=
    fun j hj1 hj2 hd ↦ Nat.find_min hex hj2 ⟨hj1, by omega, hd⟩
  let T_L : Triangulation (k + 1) :=
    T.splitLeft k hk1 (by omega) (Triangulation.isEdge_iff.mpr (Or.inr hdiag))
  let T_R : Triangulation (m + 1 - k + 1) := T.splitRight k hk1 (by omega) hdiag
  have hsplit_wt := Triangulation.triangulationWeight_splitAtZero additiveWeight w T k hk1
    (by omega) hdiag
  have hw10 : w ⟨1, by omega⟩ < w ⟨0, by omega⟩ := by linarith [hv₁ ⟨m, by omega⟩]
  have hwv1_k : w v₁ ≤ w ⟨k, by omega⟩ := hv₁ ⟨k, by omega⟩
  let p0 : Fin (m + 1) := ⟨0, by omega⟩
  have hsucc : ∀ i : Fin m, (p0.succAbove i).val = i.val + 1 := fun i ↦ by
    simp [p0, Fin.succAbove]
  by_cases hk2_eq : k = 2
  · have e_m : m + 1 - k + 1 = m := by omega
    let T_sub : Triangulation m := e_m ▸ T_R
    let T_alt : Triangulation (m + 1) := Triangulation.glueEar T_sub p0 hm
    have hwt_alt := Triangulation.triangulationWeight_glueEar additiveWeight w T_sub p0 hm
    rw [hprev0, hnext0] at hwt_alt
    have hwt_L : triangulationWeight additiveWeight (w ∘ leftEmb (n := m + 1) k (by omega)) T_L =
        w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨k, by omega⟩ := by
      have hk3_eq : k + 1 = 3 := by omega
      have huniq : (hk3_eq ▸ T_L : Triangulation 3) = Triangulation.fan 3 (by omega) := by
        ext d
        rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      have hcast := triangulationWeight_cast hk3_eq additiveWeight
        (fun i : Fin 3 ↦ w (leftEmb (n := m + 1) k (by omega) (Fin.cast hk3_eq.symm i))) T_L
      rw [huniq, triangulationWeight_fan_three] at hcast
      have hfn : (fun i : Fin 3 ↦ w (leftEmb (n := m + 1) k (by omega) (Fin.cast hk3_eq.symm i))) ∘
          Fin.cast hk3_eq = w ∘ leftEmb (n := m + 1) k (by omega) := funext fun i ↦ by
        simp [Function.comp_apply]
      rw [hfn] at hcast
      rw [← hcast]
      have h0l : leftEmb (n := m + 1) k (by omega) (Fin.cast hk3_eq.symm 0) = ⟨0, by omega⟩ := by
        ext; rw [leftEmb_val]; simp
      have h1l : leftEmb (n := m + 1) k (by omega) (Fin.cast hk3_eq.symm 1) = ⟨1, by omega⟩ := by
        ext; rw [leftEmb_val]; simp
      have h2l : leftEmb (n := m + 1) k (by omega) (Fin.cast hk3_eq.symm 2) = ⟨k, by omega⟩ := by
        ext; rw [leftEmb_val]; simp; omega
      rw [h0l, h1l, h2l]
    have hwt_sub : triangulationWeight additiveWeight (w ∘ p0.succAbove) T_sub =
        triangulationWeight additiveWeight
          (fun i : Fin (m + 1 - k + 1) ↦ w (p0.succAbove (Fin.cast e_m i))) T_R :=
      triangulationWeight_cast e_m additiveWeight _ T_R
    have hdiff_R := additiveWeight_replace_zero
      (fun i : Fin (m + 1 - k + 1) ↦ w (p0.succAbove (Fin.cast e_m i)))
      (w ∘ rightEmb (n := m + 1) k (by omega) (by omega)) (by omega) T_R (fun i hi ↦ by
        dsimp only [Function.comp_apply]
        congr 1; ext; rw [hsucc, rightEmb_val]; simp [Fin.cast, hi]; omega)
    have h0_l : p0.succAbove (Fin.cast e_m ⟨0, by omega⟩) = ⟨1, by omega⟩ :=
      Fin.ext (by rw [hsucc]; rfl)
    have h0_r : rightEmb (n := m + 1) k (by omega) (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; rw [rightEmb_val]; simp
    have hc1 : (1 : ℝ) ≤ (T_R.triangleCount ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast one_le_triangleCount (by omega) T_R ⟨0, by omega⟩
    dsimp only [Function.comp_apply] at hdiff_R
    rw [h0_l, h0_r] at hdiff_R
    have hle := (isOptimal_iff.mp hopt) T_alt
    simp only [additiveWeight_val, p0] at hwt_alt
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    have h0_ext_L : T_L.IsExternal ⟨0, by omega⟩ := by
      rw [Triangulation.isExternal_iff]
      intro b hd
      have hi := T_L.isInternal _ hd
      have he := (Triangulation.isEdge_splitLeft_iff T k hk1 (by omega)
        (Triangulation.isEdge_iff.mpr (Or.inr hdiag)) ⟨0, by omega⟩ b).mp
        (Triangulation.isEdge_iff.mpr (Or.inr hd))
      have hd_T :
          s((⟨0, by omega⟩ : Fin (m + 1)), (⟨b.val, by omega⟩ : Fin (m + 1))) ∈ T.diags := by
        have hL0 : leftEmb (n := m + 1) k (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (leftEmb_val (by omega) _)
        have hLb : leftEmb (n := m + 1) k (by omega) b = ⟨b.val, by omega⟩ :=
          Fin.ext (leftEmb_val (by omega) b)
        rw [hL0, hLb] at he
        rcases Triangulation.isEdge_iff.mp he with hb | hdt
        · exfalso
          rw [isInternalEdge_mk_iff] at hi
          rw [isBoundaryAdj_iff] at hb
          have hb0 : b.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h.symm)
          rw [cwDist_of_le (Nat.zero_le _),
            cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))] at hi
          rcases hb with h | h
          · rw [cwDist_of_le (Nat.zero_le _)] at h; dsimp at h hi; omega
          · rw [cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))] at h; dsimp at h hi; omega
        · exact hdt
      rw [isInternalEdge_mk_iff] at hi
      have hb0 : b.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h.symm)
      rw [cwDist_of_le (Nat.zero_le _),
        cwDist_of_lt_symm (Fin.lt_def.mpr (by dsimp; omega))] at hi
      dsimp at hi
      exact hk_min b.val (by omega) (by omega) hd_T
    let T_L' : Triangulation k := T_L.removeEar ⟨0, by omega⟩ h0_ext_L hk3
    have hL_wt := Triangulation.triangulationWeight_eq_removeEar_add additiveWeight
      (w ∘ leftEmb (n := m + 1) k (by omega)) T_L ⟨0, by omega⟩ h0_ext_L hk3
    have hprev_k : cwPrev (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by ext; simp [cwPrev_val]
    have hnext_k : cwNext (⟨0, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := by
      ext; simp [cwNext_val, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
    rw [hprev_k, hnext_k] at hL_wt
    have ek : k - 1 + 1 = k := by omega
    have er : m - (k - 1) + 1 = m + 1 - k + 1 := by omega
    let T_sub : Triangulation m :=
      Triangulation.glueAtZero (k - 1) (by omega) (by omega) (ek.symm ▸ T_L') (er.symm ▸ T_R)
    let T_alt : Triangulation (m + 1) := Triangulation.glueEar T_sub p0 hm
    have hwt_alt := Triangulation.triangulationWeight_glueEar additiveWeight w T_sub p0 hm
    rw [hprev0, hnext0] at hwt_alt
    have hwt_sub := Triangulation.triangulationWeight_glueAtZero additiveWeight (w ∘ p0.succAbove)
      (k - 1) (by omega) (by omega) (ek.symm ▸ T_L') (er.symm ▸ T_R)
    have hsub_L : triangulationWeight additiveWeight
        ((w ∘ p0.succAbove) ∘ leftEmb (n := m) (k - 1) (by omega)) (ek.symm ▸ T_L') =
        triangulationWeight additiveWeight
          ((w ∘ leftEmb (n := m + 1) k (by omega)) ∘ (⟨0, by omega⟩ : Fin (k + 1)).succAbove)
          T_L' := by
      rw [triangulationWeight_cast ek.symm]
      refine congrArg (fun f ↦ triangulationWeight additiveWeight f T_L') (funext fun i ↦ ?_)
      dsimp only [Function.comp_apply]
      rfl
    have hsub_R : triangulationWeight additiveWeight
        ((w ∘ p0.succAbove) ∘ rightEmb (n := m) (k - 1) (by omega) (by omega)) (er.symm ▸ T_R) =
        triangulationWeight additiveWeight
          (fun i : Fin (m + 1 - k + 1) ↦
            w (p0.succAbove (rightEmb (n := m) (k - 1) (by omega) (by omega)
              (Fin.cast er.symm i)))) T_R :=
      triangulationWeight_cast er.symm additiveWeight _ T_R
    have hdiff_R := additiveWeight_replace_zero
      (fun i : Fin (m + 1 - k + 1) ↦
        w (p0.succAbove (rightEmb (n := m) (k - 1) (by omega) (by omega) (Fin.cast er.symm i))))
      (w ∘ rightEmb (n := m + 1) k (by omega) (by omega)) (by omega) T_R (fun i hi ↦ by
        dsimp only [Function.comp_apply]
        congr 1; ext; rw [hsucc, rightEmb_val, rightEmb_val]; simp [Fin.cast, hi]; omega)
    have h0_l : p0.succAbove (rightEmb (n := m) (k - 1) (by omega) (by omega)
        (Fin.cast er.symm ⟨0, by omega⟩)) = ⟨1, by omega⟩ := by
      ext; rw [hsucc, rightEmb_val]; simp
    have h0_r : rightEmb (n := m + 1) k (by omega) (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      ext; rw [rightEmb_val]; simp
    have hc1 : (1 : ℝ) ≤ (T_R.triangleCount ⟨0, by omega⟩ : ℝ) := by
      exact_mod_cast one_le_triangleCount (by omega) T_R ⟨0, by omega⟩
    dsimp only [Function.comp_apply] at hdiff_R
    rw [h0_l, h0_r] at hdiff_R
    have he0 : leftEmb (n := m + 1) k (by omega) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (leftEmb_val (by omega) _)
    have he1 : leftEmb (n := m + 1) k (by omega) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (leftEmb_val (by omega) _)
    have hek : leftEmb (n := m + 1) k (by omega) ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
      Fin.ext (leftEmb_val (by omega) _)
    simp only [Function.comp_apply, additiveWeight_val, he0, he1, hek, p0] at hL_wt hwt_alt
    have hle := (isOptimal_iff.mp hopt) T_alt
    nlinarith

/-- **Sharp Repair of Theorem 5.2 (`main.tex:688-691`, matching Algorithm 1 line 704)**:
Let `n ≥ 4`, `w : Fin n → ℝ`, `v₁` a minimum-weight vertex (`∀ x, w v₁ ≤ w x`), and `v_m` any
vertex whose boundary neighbors `v_p = cwPrev v_m` and `v_q = cwNext v_m` satisfy
`w v_p + w v_q < w v₁ + w v_m`. Then `s(v_p, v_q)` MUST belong to EVERY optimal additive
triangulation `T` (equivalently `T.IsExternal v_m`). -/
theorem theorem_5_2_repaired {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    {v₁ v_m : Fin n} (hv₁ : ∀ x : Fin n, w v₁ ≤ w x)
    (hlt : w (cwPrev v_m) + w (cwNext v_m) < w v₁ + w v_m)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) :
    s(cwPrev v_m, cwNext v_m) ∈ T.diags := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  let r := v_m.val
  let invR := (m + 1) - r % (m + 1)
  let T_r := T.rotate invR
  let w_r : Fin (m + 1) → ℝ := w ∘ cwShift r
  have hopt_r : IsOptimal additiveWeight w_r T_r := Triangulation.IsOptimal.rotate hopt r
  have h0s : cwShift r (⟨0, by omega⟩ : Fin (m + 1)) = v_m := by
    ext; simp [cwShift_val, r, Nat.mod_eq_of_lt v_m.isLt]
  have h1s : cwShift r (⟨1, by omega⟩ : Fin (m + 1)) = cwNext v_m := by
    ext; rw [cwShift_val, cwNext_val]; dsimp only [r]; rw [Nat.add_comm]
  have hms : cwShift r (⟨m, by omega⟩ : Fin (m + 1)) = cwPrev v_m := by
    ext; rw [cwShift_val, cwPrev_val]; dsimp only [r]
    by_cases hv0 : v_m.val = 0
    · simp [hv0, Nat.mod_eq_of_lt (by omega : m < m + 1)]
    · have h1 : (m + v_m.val) % (m + 1) = v_m.val - 1 := by
        have h2 : m + v_m.val = (v_m.val - 1) + (m + 1) := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (v_m.val + (m + 1) - 1) % (m + 1) = v_m.val - 1 := by
        have h3 : v_m.val + (m + 1) - 1 = (v_m.val - 1) + (m + 1) := by omega
        rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
  let u₁ := cwShift invR v₁
  have hu₁ : cwShift r u₁ = v₁ := cwShift_inv (by omega) r v₁
  have hmin_r : ∀ x : Fin (m + 1), w_r u₁ ≤ w_r x := fun x ↦ by
    dsimp [w_r]; rw [hu₁]; exact hv₁ (cwShift r x)
  have hlt_r : w_r ⟨1, by omega⟩ + w_r ⟨m, by omega⟩ < w_r u₁ + w_r ⟨0, by omega⟩ := by
    change w (cwShift r ⟨1, by omega⟩) + w (cwShift r ⟨m, by omega⟩) <
      w (cwShift r u₁) + w (cwShift r ⟨0, by omega⟩)
    rw [h1s, hms, hu₁, h0s]; linarith
  have hdiag_r := theorem_5_2_repaired_zero hm hmin_r hlt_r hopt_r
  have hback := (Triangulation.mem_diags_rotate r T_r ⟨m, by omega⟩ ⟨1, by omega⟩).mpr hdiag_r
  rw [hms, h1s, rotate_rotate_inv (by omega) T r] at hback
  exact hback

/-- Corollary of repaired Theorem 5.2: `v_m` is external in every optimal additive triangulation. -/
theorem isExternal_of_theorem_5_2_repaired {n : ℕ} (hn : 4 ≤ n) {w : Fin n → ℝ}
    {v₁ v_m : Fin n} (hv₁ : ∀ x : Fin n, w v₁ ≤ w x)
    (hlt : w (cwPrev v_m) + w (cwNext v_m) < w v₁ + w v_m)
    {T : Triangulation n} (hopt : IsOptimal additiveWeight w T) :
    T.IsExternal v_m :=
  isExternal_of_neighbors_diag hn T v_m (theorem_5_2_repaired hn hv₁ hlt hopt)

end Papers.arxiv_2104_01777
