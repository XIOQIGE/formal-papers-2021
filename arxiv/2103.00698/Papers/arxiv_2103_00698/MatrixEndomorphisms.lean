module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00698.Defs

import PaperLib.Algebra.WeightedGraphAlgebra.NoExitCycle.ArbitraryReduction
import PaperLib.Combinatorics.Quiver.Subpath

/-!
# Matrix Endomorphisms and Automorphisms of Leavitt Path Algebras (Theorem 2.2)

Formalization of Theorem 2.2 (`\label{Anicktype}`) of Kuroda and Nam (`arXiv:2103.00698`,
Section 2, lines 137–257) on `Quiver.RowFiniteLeavittPathAlgebra K V`:

* **Theorem 2.2(i)**: `matrixEndomorphism` ($\phi_{P, Q}$) and `existsUnique_matrixEndomorphism`
  (covering both $n > 0$ and the degenerate $n = 0$ case).
* **Theorem 2.2(ii)**: `vertex_mul_matrixEndomorphism_entries_eq`,
  `matrixEndomorphism_comp_swap_eq_id`, `matrixEndomorphism_surjective`,
  `matrixEndomorphism_injective`, `matrixAutomorphism`, and `matrixAutomorphism_symm`.
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Generator targets and verification of Leavitt path algebra relations -/

section Construction

variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] {n : ℕ} {v w : V}

private lemma eq_of_total_eq {a b v w : V} {f : a ⟶ b} {g : v ⟶ w}
    (h : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, g⟩) : a = v ∧ b = w ∧ HEq f g :=
  Quiver.Total.ext_iff.mp h

private lemma hom_cases (e : Fin n → (v ⟶ w)) {a b : V} (f : a ⟶ b)
    (motive : ∀ ⦃x y : V⦄, (x ⟶ y) → Prop) (h_mem : ∀ i : Fin n, motive (e i))
    (h_not : (∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) → motive f) :
    motive f := by
  classical
  by_cases h : ∃ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e i⟩
  · obtain ⟨i, hi⟩ := h; rcases eq_of_total_eq hi with ⟨rfl, rfl, hf⟩
    obtain rfl := eq_of_heq hf; exact h_mem i
  · push Not at h; exact h_not h

private noncomputable def matrixEndoArrow (e : Fin n → (v ⟶ w))
    (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    {a b : V} (f : a ⟶ b) : RowFiniteLeavittPathAlgebra K V :=
  @dite _ (∃ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e i⟩) (Classical.propDecidable _)
    (fun h ↦ ∑ k : Fin n, arrow (k := K) (e k) * P k h.choose) (fun _ ↦ arrow (k := K) f)

private noncomputable def matrixEndoGhost (e : Fin n → (v ⟶ w))
    (Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    {a b : V} (f : a ⟶ b) : RowFiniteLeavittPathAlgebra K V :=
  @dite _ (∃ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e i⟩) (Classical.propDecidable _)
    (fun h ↦ ∑ k : Fin n, Q h.choose k * ghost (k := K) (e k)) (fun _ ↦ ghost (k := K) f)

private theorem matrixEndoArrow_apply {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) (i : Fin n) :
    matrixEndoArrow e P (e i) = ∑ k : Fin n, arrow (k := K) (e k) * P k i := by
  have hex : ∃ j : Fin n, (⟨v, w, e i⟩ : Quiver.Total V) = ⟨v, w, e j⟩ := ⟨i, rfl⟩
  rw [matrixEndoArrow, dite_eq_left hex, he (Quiver.Total.ext_iff.mp hex.choose_spec).2.2.eq.symm]

private theorem matrixEndoGhost_apply {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    (Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) (i : Fin n) :
    matrixEndoGhost e Q (e i) = ∑ k : Fin n, Q i k * ghost (k := K) (e k) := by
  have hex : ∃ j : Fin n, (⟨v, w, e i⟩ : Quiver.Total V) = ⟨v, w, e j⟩ := ⟨i, rfl⟩
  rw [matrixEndoGhost, dite_eq_left hex, he (Quiver.Total.ext_iff.mp hex.choose_spec).2.2.eq.symm]

private theorem matrixEndoArrow_of_ne (e : Fin n → (v ⟶ w))
    (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    matrixEndoArrow e P f = arrow (k := K) f := dite_eq_right fun ⟨i, hi⟩ ↦ hf i hi

private theorem matrixEndoGhost_of_ne (e : Fin n → (v ⟶ w))
    (Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    matrixEndoGhost e Q f = ghost (k := K) f := dite_eq_right fun ⟨i, hi⟩ ↦ hf i hi

private theorem matrixEndo_ve {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) {a b : V} (f : a ⟶ b) :
    vertex (k := K) a * matrixEndoArrow e P f = matrixEndoArrow e P f := by
  refine hom_cases e f (fun x _ g ↦ vertex (k := K) x * matrixEndoArrow e P g =
    matrixEndoArrow e P g) (fun i ↦ ?_) fun h ↦ by
      rw [matrixEndoArrow_of_ne e P f h, vertex_mul_arrow]
  rw [matrixEndoArrow_apply he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, vertex_mul_arrow]

private theorem matrixEndo_ev {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    {P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hwP : vertexDiag K n w * P = P * vertexDiag K n w) {a b : V} (f : a ⟶ b) :
    matrixEndoArrow e P f * vertex (k := K) b = matrixEndoArrow e P f := by
  refine hom_cases e f (fun _ y g ↦ matrixEndoArrow e P g * vertex (k := K) y =
    matrixEndoArrow e P g) (fun i ↦ ?_) fun h ↦ by
      rw [matrixEndoArrow_of_ne e P f h, arrow_mul_vertex]
  have hc := (vertexDiag_mul_eq_mul_vertexDiag_iff w P).mp hwP
  rw [matrixEndoArrow_apply he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← hc k i, ← mul_assoc, arrow_mul_vertex]

private theorem matrixEndo_vg {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    {Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w) {a b : V} (f : a ⟶ b) :
    vertex (k := K) b * matrixEndoGhost e Q f = matrixEndoGhost e Q f := by
  refine hom_cases e f (fun _ y g ↦ vertex (k := K) y * matrixEndoGhost e Q g =
    matrixEndoGhost e Q g) (fun i ↦ ?_) fun h ↦ by
      rw [matrixEndoGhost_of_ne e Q f h, vertex_mul_ghost]
  have hc := (vertexDiag_mul_eq_mul_vertexDiag_iff w Q).mp hwQ
  rw [matrixEndoGhost_apply he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, hc i k, mul_assoc, vertex_mul_ghost]

private theorem matrixEndo_gv {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    (Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) {a b : V} (f : a ⟶ b) :
    matrixEndoGhost e Q f * vertex (k := K) a = matrixEndoGhost e Q f := by
  refine hom_cases e f (fun x _ g ↦ matrixEndoGhost e Q g * vertex (k := K) x =
    matrixEndoGhost e Q g) (fun i ↦ ?_) fun h ↦ by
      rw [matrixEndoGhost_of_ne e Q f h, ghost_mul_vertex]
  rw [matrixEndoGhost_apply he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ghost_mul_vertex]

private theorem matrixEndo_ck1 {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    {P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
    (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w)
    {u : V} [DecidableEq (Star u)] (x y : Star u) :
    matrixEndoGhost e Q x.2 * matrixEndoArrow e P y.2 =
      if x = y then vertex (k := K) x.1 else 0 := by
  classical
  have hQc := (vertexDiag_mul_eq_mul_vertexDiag_iff w Q).mp hwQ
  have hQP := (vertexDiag_mul_eq_self_iff w (Q * P)).mp hwQP
  rcases x with ⟨bx, fx⟩; rcases y with ⟨by_, fy⟩
  by_cases hx : ∃ i : Fin n, (⟨u, bx, fx⟩ : Quiver.Total V) = ⟨v, w, e i⟩
  · obtain ⟨i, hi⟩ := hx; rcases eq_of_total_eq hi with ⟨rfl, rfl, hfx⟩; obtain rfl := eq_of_heq hfx
    by_cases hy : ∃ j : Fin n, (⟨u, by_, fy⟩ : Quiver.Total V) = ⟨u, bx, e j⟩
    · obtain ⟨j, hj⟩ := hy; rcases eq_of_total_eq hj with ⟨_, rfl, hfy⟩; obtain rfl := eq_of_heq hfy
      rw [matrixEndoGhost_apply he, matrixEndoArrow_apply he, Finset.sum_mul]
      have hinner : ∀ k : Fin n, (Q i k * ghost (k := K) (e k)) *
          (∑ l : Fin n, arrow (e l) * P l j) = vertex by_ * (Q i k * P k j) := fun k ↦ by
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [mul_assoc, ← mul_assoc (ghost (e k)), ghost_mul_arrow_self, ← mul_assoc, ← hQc i k,
            mul_assoc]
        · intro l _ hlk; have hst : (⟨by_, e k⟩ : Star u) ≠ ⟨by_, e l⟩ :=
            fun h ↦ hlk.symm (he (Sigma.mk.inj h).2.eq)
          rw [mul_assoc, ← mul_assoc (ghost (e k)), ghost_mul_arrow_of_ne hst, zero_mul, mul_zero]
        · exact absurd (Finset.mem_univ k)
      simp_rw [hinner, ← Finset.mul_sum, ← Matrix.mul_apply, hQP i j]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right (fun h ↦ hij (he (Sigma.mk.inj h).2.eq)), ite_eq_right hij]
    · push Not at hy
      have hne : ∀ k : Fin n, (⟨bx, e k⟩ : Star u) ≠ ⟨by_, fy⟩ := fun k h ↦ by
        obtain ⟨rfl, hfy⟩ := Sigma.mk.inj h; exact hy k (hfy.eq ▸ rfl)
      rw [ite_eq_right (hne i), matrixEndoGhost_apply he, matrixEndoArrow_of_ne e P fy hy,
        Finset.sum_mul]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [mul_assoc, ghost_mul_arrow_of_ne (hne k), mul_zero]
  · push Not at hx; rw [matrixEndoGhost_of_ne e Q fx hx]
    by_cases hy : ∃ j : Fin n, (⟨u, by_, fy⟩ : Quiver.Total V) = ⟨v, w, e j⟩
    · obtain ⟨j, hj⟩ := hy
      rcases eq_of_total_eq hj with ⟨rfl, rfl, hfy⟩; obtain rfl := eq_of_heq hfy
      have hne : ∀ k : Fin n, (⟨bx, fx⟩ : Star u) ≠ ⟨by_, e k⟩ := fun k h ↦ by
        obtain ⟨rfl, hfx⟩ := Sigma.mk.inj h; exact hx k (hfx.eq ▸ rfl)
      rw [ite_eq_right (hne j), matrixEndoArrow_apply he, Finset.mul_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [← mul_assoc, ghost_mul_arrow_of_ne (hne k), zero_mul]
    · push Not at hy; rw [matrixEndoArrow_of_ne e P fy hy]
      by_cases hxy : (⟨bx, fx⟩ : Star u) = ⟨by_, fy⟩
      · obtain ⟨rfl, hfx⟩ := Sigma.mk.inj hxy; obtain rfl := hfx.eq
        rw [ite_eq_left rfl, ghost_mul_arrow_self]
      · rw [ite_eq_right hxy, ghost_mul_arrow_of_ne hxy]

private theorem matrixEndo_ck2 {e : Fin n → (v ⟶ w)} (he : Function.Injective e)
    {P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w) {u : V} (hu : IsRegularVertex u) :
    (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
      matrixEndoArrow e P x.2 * matrixEndoGhost e Q x.2) = vertex (k := K) u := by
  classical
  let F := (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset
  suffices hsum : (∑ x ∈ F, matrixEndoArrow e P x.2 * matrixEndoGhost e Q x.2) =
      ∑ x ∈ F, arrow (k := K) x.2 * ghost x.2 from hsum.trans (sum_arrow_mul_ghost hu)
  by_cases huv : u = v
  · subst huv; let g : Fin n → Star u := fun i ↦ ⟨w, e i⟩
    let img : Finset (Star u) := Finset.univ.image g
    have himg : img ⊆ F := fun _ _ ↦ by simp [F]
    have hg : Function.Injective g := fun i j h ↦ he (Sigma.mk.inj h).2.eq
    rw [← Finset.sum_sdiff himg, ← Finset.sum_sdiff (s₁ := img) (s₂ := F)
      (f := fun x ↦ arrow (k := K) x.2 * ghost x.2) himg]
    have hrest : (∑ x ∈ F \ img, matrixEndoArrow e P x.2 * matrixEndoGhost e Q x.2) =
        ∑ x ∈ F \ img, arrow (k := K) x.2 * ghost x.2 := Finset.sum_congr rfl fun x hx ↦ by
      rcases x with ⟨bx, fx⟩
      have hx_not : ∀ i : Fin n, (⟨u, bx, fx⟩ : Quiver.Total V) ≠ ⟨u, w, e i⟩ := fun i hi ↦ by
        rcases eq_of_total_eq hi with ⟨_, rfl, hfx⟩; obtain rfl := eq_of_heq hfx
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem g (Finset.mem_univ i))
      rw [matrixEndoArrow_of_ne e P fx hx_not, matrixEndoGhost_of_ne e Q fx hx_not]
    have himg_eq : (∑ x ∈ img, matrixEndoArrow e P x.2 * matrixEndoGhost e Q x.2) =
        ∑ x ∈ img, arrow (k := K) x.2 * ghost x.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hg h), Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
      simp only [g, matrixEndoArrow_apply he, matrixEndoGhost_apply he]
      have hPQ := (vertexDiag_mul_eq_self_iff w (P * Q)).mp hwPQ
      have htriple : (∑ i : Fin n, (∑ k : Fin n, arrow (k := K) (e k) * P k i) *
            (∑ l : Fin n, Q i l * ghost (e l))) = ∑ k : Fin n, ∑ l : Fin n,
            arrow (k := K) (e k) * (vertex w * (P * Q) k l) * ghost (e l) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [← arrow_mul_vertex (k := K) (e k)]
        simp only [mul_assoc]
      rw [htriple]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_eq_single k]
      · rw [hPQ k k, ite_eq_left rfl, arrow_mul_vertex]
      · intro l _ hlk; rw [hPQ k l, ite_eq_right hlk.symm, mul_zero, zero_mul]
      · exact absurd (Finset.mem_univ k)
    rw [hrest, himg_eq]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx_not : ∀ i : Fin n, (⟨u, x.1, x.2⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩ :=
      fun i hi ↦ huv (Quiver.Total.ext_iff.mp hi).1
    rw [matrixEndoArrow_of_ne e P x.2 hx_not, matrixEndoGhost_of_ne e Q x.2 hx_not]

section EndomorphismAPI

variable (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
variable (P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
variable (hwP : vertexDiag K n w * P = P * vertexDiag K n w)
variable (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
variable (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w)
variable (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w)

/-- The matrix $K$-algebra endomorphism $\phi_{P, Q} : L_K(V) \to L_K(V)$ of Theorem 2.2(i)
(`main.tex` `\label{Anicktype}`), covering both $n > 0$ and the degenerate $n = 0$ case. -/
noncomputable def matrixEndomorphism :
    RowFiniteLeavittPathAlgebra K V →ₙₐ[K] RowFiniteLeavittPathAlgebra K V :=
  RowFiniteLeavittPathAlgebra.lift (fun u ↦ vertex (k := K) u)
    (fun {_ _} f ↦ matrixEndoArrow e P f) (fun {_ _} f ↦ matrixEndoGhost e Q f)
    vertex_mul_self (fun {_ _} h ↦ vertex_mul_vertex_of_ne h)
    (fun {_ _} f ↦ matrixEndo_ve he P f) (fun {_ _} f ↦ matrixEndo_ev he hwP f)
    (fun {_ _} f ↦ matrixEndo_vg he hwQ f) (fun {_ _} f ↦ matrixEndo_gv he Q f)
    (fun {a b} f ↦ by
      let _ : DecidableEq (Star a) := Classical.decEq _
      simpa using matrixEndo_ck1 he hwQ hwQP (⟨b, f⟩ : Star a) ⟨b, f⟩)
    (fun {u} x y hxy ↦ by
      let _ : DecidableEq (Star u) := Classical.decEq _
      simpa [ite_eq_right hxy] using matrixEndo_ck1 he hwQ hwQP x y)
    (fun {_} hu ↦ matrixEndo_ck2 he hwPQ hu)

@[simp, grind =]
theorem matrixEndomorphism_vertex (u : V) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (vertex u) = vertex u := by
  simp [matrixEndomorphism]

theorem matrixEndomorphism_arrow_apply (i : Fin n) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (arrow (e i)) =
      ∑ k : Fin n, arrow (e k) * P k i := by
  rw [matrixEndomorphism, lift_arrow, matrixEndoArrow_apply he]

theorem matrixEndomorphism_ghost_apply (i : Fin n) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (ghost (e i)) =
      ∑ k : Fin n, Q i k * ghost (e k) := by
  rw [matrixEndomorphism, lift_ghost, matrixEndoGhost_apply he]

@[simp]
theorem matrixEndomorphism_arrow_of_ne {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (arrow f) = arrow f := by
  rw [matrixEndomorphism, lift_arrow, matrixEndoArrow_of_ne e P f hf]

@[simp]
theorem matrixEndomorphism_ghost_of_ne {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (ghost f) = ghost f := by
  rw [matrixEndomorphism, lift_ghost, matrixEndoGhost_of_ne e Q f hf]

/-- **Theorem 2.2(i)** (`main.tex` `\label{Anicktype}`): existence and uniqueness of
$\phi_{P, Q} : L_K(V) \to L_K(V)$. -/
theorem existsUnique_matrixEndomorphism (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
    (P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    (hwP : vertexDiag K n w * P = P * vertexDiag K n w)
    (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
    (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w)
    (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w) :
    ∃! φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] RowFiniteLeavittPathAlgebra K V,
      (∀ u : V, φ (vertex u) = vertex u) ∧ (∀ ⦃a b : V⦄ (f : a ⟶ b),
        (∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) →
        φ (arrow f) = arrow f ∧ φ (ghost f) = ghost f) ∧
      (∀ i : Fin n, φ (arrow (e i)) = ∑ k : Fin n, arrow (e k) * P k i) ∧
      (∀ i : Fin n, φ (ghost (e i)) = ∑ k : Fin n, Q i k * ghost (e k)) := by
  let φ := matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP
  refine ⟨φ, ⟨fun _ ↦ matrixEndomorphism_vertex .., fun _ _ _ hf ↦
      ⟨matrixEndomorphism_arrow_of_ne (hf := hf) ..,
       matrixEndomorphism_ghost_of_ne (hf := hf) ..⟩,
    fun _ ↦ matrixEndomorphism_arrow_apply .., fun _ ↦ matrixEndomorphism_ghost_apply ..⟩, ?_⟩
  rintro ψ ⟨hψv, hψne, hψa, hψg⟩; apply RowFiniteLeavittPathAlgebra.hom_ext
  · exact fun u ↦ (hψv u).trans (matrixEndomorphism_vertex ..).symm
  · intro _ _ f; exact hom_cases e f (fun _ _ g ↦ ψ (arrow g) = φ (arrow g))
      (fun i ↦ (hψa i).trans (matrixEndomorphism_arrow_apply ..).symm)
      fun h ↦ (hψne f h).1.trans (matrixEndomorphism_arrow_of_ne (hf := h) ..).symm
  · intro _ _ f; exact hom_cases e f (fun _ _ g ↦ ψ (ghost g) = φ (ghost g))
      (fun i ↦ (hψg i).trans (matrixEndomorphism_ghost_apply ..).symm)
      fun h ↦ (hψne f h).2.trans (matrixEndomorphism_ghost_of_ne (hf := h) ..).symm

end EndomorphismAPI

end Construction

/-- Entrywise vertex-stabilized invariance disjunction of Theorem 2.2(ii) (`main.tex` line 148). -/
abbrev MatrixEntriesFix {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] {n : ℕ}
    {v w : V} (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
    (P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    (hwP : vertexDiag K n w * P = P * vertexDiag K n w)
    (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
    (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w)
    (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w) : Prop :=
  (∀ i j : Fin n,
    vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (P i j) = vertex w * P i j) ∨
  (∀ i j : Fin n,
    vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (Q i j) = vertex w * Q i j)

/-! ### 2. Entrywise fixing symmetry and right-inverse composition -/

section CompositionAndSurjectivity

variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] {n : ℕ} {v w : V}

private theorem vertexDiag_mul_map_assoc
    (φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] RowFiniteLeavittPathAlgebra K V)
    (hφw : φ (vertex w) = vertex w)
    {A B : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hwB : vertexDiag K n w * B = B * vertexDiag K n w)
    (hAB : vertexDiag K n w * (A * B) = vertexDiag K n w)
    (hBA : vertexDiag K n w * (B * A) = vertexDiag K n w)
    (hfixA : ∀ i j : Fin n, vertex (k := K) w * φ (A i j) = vertex w * A i j) :
    ∀ i j : Fin n, vertex (k := K) w * φ (B i j) = vertex w * B i j := by
  let W := vertexDiag K n w
  have hWAB' : W * (A * B.map φ) = W := by
    have hWA : W * A.map φ = W * A := Matrix.ext fun i j ↦ by simpa [W] using hfixA i j
    rw [← Matrix.mul_assoc, ← hWA, Matrix.mul_assoc]; ext i j
    rw [vertexDiag_mul_apply, Matrix.mul_apply, ← hφw]
    have hij := congrArg (fun M ↦ φ (M i j)) hAB
    rw [vertexDiag_mul_apply, Matrix.mul_apply, map_mul, map_sum] at hij
    have hsum : ∑ x : Fin n, A.map (⇑φ) i x * B.map (⇑φ) x j = ∑ x : Fin n, φ (A i x * B x j) :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [Matrix.map_apply, map_mul]
    rw [hsum, hij]; dsimp only [W]; rw [vertexDiag_apply]; split_ifs with h <;> simp [hφw]
  have hWB' : W * B.map φ = W * B := calc
    W * B.map φ = (W * (B * A)) * B.map φ := by rw [hBA]
    _ = ((B * W) * A) * B.map φ := by rw [← Matrix.mul_assoc W B A, hwB]
    _ = B * (W * (A * B.map φ)) := by simp only [Matrix.mul_assoc]
    _ = W * B := by rw [hWAB', hwB]
  intro i j; simpa [W] using congrFun (congrFun hWB' i) j

variable (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
variable (P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
variable (hwP : vertexDiag K n w * P = P * vertexDiag K n w)
variable (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
variable (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w)
variable (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w)

/-- In Theorem 2.2(ii) (`main.tex` line 214), $w \phi_{P, Q}(P) = w P$ implies
$w \phi_{P, Q}(Q) = w Q$. -/
theorem vertex_mul_map_Q_eq_of_vertex_mul_map_P_eq (hP : ∀ i j : Fin n,
    vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (P i j) = vertex w * P i j) :
    ∀ i j : Fin n, vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (Q i j) =
      vertex w * Q i j :=
  vertexDiag_mul_map_assoc _ (matrixEndomorphism_vertex ..) hwQ hwPQ hwQP hP

/-- Symmetric half of `main.tex` line 214: $w \phi_{P, Q}(Q) = w Q$ implies
$w \phi_{P, Q}(P) = w P$. -/
theorem vertex_mul_map_P_eq_of_vertex_mul_map_Q_eq (hQ : ∀ i j : Fin n,
    vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (Q i j) = vertex w * Q i j) :
    ∀ i j : Fin n, vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (P i j) =
      vertex w * P i j :=
  vertexDiag_mul_map_assoc _ (matrixEndomorphism_vertex ..) hwP hwQP hwPQ hQ

/-- Combined entrywise invariance of $w P$ and $w Q$ under either disjunct of Theorem 2.2(ii). -/
theorem vertex_mul_matrixEndomorphism_entries_eq
    (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    (∀ i j : Fin n, vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (P i j) =
      vertex w * P i j) ∧
    (∀ i j : Fin n, vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (Q i j) =
      vertex w * Q i j) :=
  hfix.elim
    (fun hP ↦ ⟨hP, vertex_mul_map_Q_eq_of_vertex_mul_map_P_eq e he P Q hwP hwQ hwPQ hwQP hP⟩)
    (fun hQ ↦ ⟨vertex_mul_map_P_eq_of_vertex_mul_map_Q_eq e he P Q hwP hwQ hwPQ hwQP hQ, hQ⟩)

/-- Right-inverse identity $\phi_{P, Q} \circ \phi_{Q, P} = \mathrm{id}_{L_K(V)}$ under
Theorem 2.2(ii) (`main.tex` lines 217–231). -/
theorem matrixEndomorphism_comp_swap_eq_id (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    (matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP).comp
      (matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ) =
        NonUnitalAlgHom.id K (RowFiniteLeavittPathAlgebra K V) := by
  obtain ⟨hP, hQ⟩ := vertex_mul_matrixEndomorphism_entries_eq e he P Q hwP hwQ hwPQ hwQP hfix
  have hPcomm := (vertexDiag_mul_eq_mul_vertexDiag_iff w P).mp hwP
  have hPQ := (vertexDiag_mul_eq_self_iff w (P * Q)).mp hwPQ
  let φ := matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP
  let ψ := matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ
  apply RowFiniteLeavittPathAlgebra.hom_ext
  · intro u; change φ (ψ (vertex u)) = vertex u; simp [φ, ψ]
  · intro _ _ f; refine hom_cases e f (fun _ _ g ↦ φ (ψ (arrow g)) = arrow g) (fun i ↦ ?_)
      fun h ↦ by simp [φ, ψ, h]
    have hψe : ψ (arrow (e i)) = ∑ k : Fin n, arrow (e k) * (vertex w * Q k i) := by
      rw [matrixEndomorphism_arrow_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, arrow_mul_vertex]
    have hterm : ∀ k : Fin n, φ (arrow (e k) * (vertex w * Q k i)) =
        ∑ l : Fin n, arrow (e l) * (vertex w * (P l k * Q k i)) := fun k ↦ by
      rw [map_mul, map_mul, matrixEndomorphism_vertex, hQ k i, matrixEndomorphism_arrow_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [mul_assoc (arrow (e l)), ← mul_assoc (P l k), ← hPcomm l k, mul_assoc (vertex w),
          ← mul_assoc (arrow (e l))]
    change φ (ψ (arrow (e i))) = arrow (e i); rw [hψe, map_sum]; simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum : (∑ l : Fin n, ∑ k : Fin n, arrow (e l) * (vertex w * (P l k * Q k i))) =
        ∑ l : Fin n, arrow (e l) * (vertex w * (P * Q) l i) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    rw [hsum, Finset.sum_eq_single i]
    · rw [hPQ i i, ite_eq_left rfl, arrow_mul_vertex]
    · intro l _ hli; rw [hPQ l i, ite_eq_right hli, mul_zero]
    · exact absurd (Finset.mem_univ i)
  · intro _ _ f; refine hom_cases e f (fun _ _ g ↦ φ (ψ (ghost g)) = ghost g) (fun i ↦ ?_)
      fun h ↦ by simp [φ, ψ, h]
    have hψg : ψ (ghost (e i)) = ∑ k : Fin n, (vertex w * P i k) * ghost (e k) := by
      rw [matrixEndomorphism_ghost_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hPcomm i k, mul_assoc, vertex_mul_ghost]
    have hterm : ∀ k : Fin n, φ ((vertex w * P i k) * ghost (e k)) =
        ∑ l : Fin n, (vertex w * (P i k * Q k l)) * ghost (e l) := fun k ↦ by
      rw [map_mul, map_mul, matrixEndomorphism_vertex, hP i k, matrixEndomorphism_ghost_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [mul_assoc]
    change φ (ψ (ghost (e i))) = ghost (e i); rw [hψg, map_sum]; simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsum : (∑ l : Fin n, ∑ k : Fin n, (vertex w * (P i k * Q k l)) * ghost (e l)) =
        ∑ l : Fin n, (vertex w * (P * Q) i l) * ghost (e l) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hsum, Finset.sum_eq_single i]
    · rw [hPQ i i, ite_eq_left rfl, vertex_mul_ghost]
    · intro l _ hli; rw [hPQ i l, ite_eq_right hli.symm, zero_mul]
    · exact absurd (Finset.mem_univ i)

/-- Surjectivity of $\phi_{P, Q}$ under Theorem 2.2(ii) (`main.tex` line 231). -/
theorem matrixEndomorphism_surjective (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    Function.Surjective (matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP) := fun x ↦
  ⟨matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ x,
    DFunLike.congr_fun (matrixEndomorphism_comp_swap_eq_id e he P Q hwP hwQ hwPQ hwQP hfix) x⟩

end CompositionAndSurjectivity

/-! ### 3. No-exit cycle analysis, injectivity, and bundled automorphism (Theorem 2.2(ii)) -/

section InjectivityAndAutomorphism

variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] {n : ℕ} {v w : V}

private theorem map_left_toTotalList_eq_dropLast_vertices {a b : V} (p : Path a b) :
    p.toTotalList.map Quiver.Total.left = p.vertices.dropLast := by
  induction p with
  | nil => simp
  | @cons _ _ p' _ ih =>
    rw [Path.toTotalList_cons, List.map_append, List.map_singleton, ih, Path.vertices_cons,
      List.concat_eq_append, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
      List.append_nil]
    cases p' <;> simp [Path.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil]

private theorem exists_cons_comp_of_mem_toTotalList {a b : V} {q : Path a b} {f : v ⟶ w}
    (hmem : (⟨v, w, f⟩ : Quiver.Total V) ∈ q.toTotalList) :
    ∃ (p₀ : Path a v) (q₀ : Path w b), q = (p₀.cons f).comp q₀ := by
  induction q with
  | nil => simp at hmem
  | @cons x y q' g ih =>
    rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hlast
    · obtain ⟨p₀, q₀, rfl⟩ := ih hmem; exact ⟨p₀, q₀.cons g, rfl⟩
    · rcases eq_of_total_eq hlast.symm with ⟨rfl, rfl, hg⟩
      obtain rfl := eq_of_heq hg; exact ⟨q', Path.nil, rfl⟩

private noncomputable def cornerEndoOfVertexFix
    (φ : RowFiniteLeavittPathAlgebra K V →ₙₐ[K] RowFiniteLeavittPathAlgebra K V)
    (hφw : φ (vertex w) = vertex w) : Corner K w →ₐ[K] Corner K w where
  toFun x := ⟨φ x.val, by rw [← hφw, ← map_mul, x.vertex_mul],
    by rw [← hφw, ← map_mul, x.mul_vertex]⟩
  map_one' := Corner.ext hφw; map_mul' x y := Corner.ext (map_mul φ x.val y.val)
  map_zero' := Corner.ext (map_zero φ); map_add' x y := Corner.ext (map_add φ x.val y.val)
  commutes' r := Corner.ext <| by
    change φ (algebraMap K (Corner K w) r : RowFiniteLeavittPathAlgebra K V) =
      (algebraMap K (Corner K w) r : RowFiniteLeavittPathAlgebra K V)
    rw [Corner.coe_algebraMap, map_smul, hφw]

private theorem closedPathZPow_mul_pow {α : Path w w} (hα : α.IsNoExitCycle) (b : K) (d : ℤ)
    (m : ℕ) : (algebraMap K (Corner K w) b * closedPathZPow K α d) ^ m =
      algebraMap K (Corner K w) (b ^ m) * closedPathZPow K α ((m : ℤ) * d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, mul_assoc, ← mul_assoc (closedPathZPow K α ((m : ℤ) * d)),
      ← Algebra.commutes b (closedPathZPow K α ((m : ℤ) * d)), mul_assoc, ← mul_assoc,
      ← map_mul, ← closedPathZPow_add hα]; congr 2; push_cast; ring

private theorem diag_entry_mul_eq_vertex
    {A B : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)}
    (hAB : vertexDiag K n w * (A * B) = vertexDiag K n w) {i₀ : Fin n}
    (hfin : ∀ i : Fin n, i = i₀) : vertex (k := K) w * (A i₀ i₀ * B i₀ i₀) = vertex w := by
  have h1 := (vertexDiag_mul_eq_self_iff w (A * B)).mp hAB i₀ i₀
  rw [ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single i₀] at h1
  exacts [h1, fun k _ hk ↦ False.elim (hk (hfin k)), absurd (Finset.mem_univ _)]

private theorem toCorner_mul_eq_one {A B : RowFiniteLeavittPathAlgebra K V}
    (hA : vertex (k := K) w * A = A * vertex w) (hAB : vertex (k := K) w * (A * B) = vertex w) :
    toCorner w A * toCorner w B = 1 := Corner.ext <| by
  rw [Corner.coe_mul, Corner.coe_one, coe_toCorner, coe_toCorner]
  have h1 : (vertex (k := K) w * A * vertex w) * (vertex w * B * vertex w) =
      (A * (vertex w * vertex w * vertex w)) * B * vertex w := by rw [hA]; simp only [mul_assoc]
  rw [h1, vertex_mul_self, vertex_mul_self, ← hA, mul_assoc (vertex w) A B, hAB, vertex_mul_self]

private theorem sum_smul_realPath_loopPow_ne_zero {u : V} {c : Path u u} (hc : 0 < c.length)
    {s : Finset ℕ} {coeff : ℕ → K} (h0s : 0 ∈ s) (hc0 : coeff 0 ≠ 0) :
    ∑ m ∈ s, coeff m • realPath (k := K) (c.loopPow m) ≠ 0 := by
  let g : Polynomial K := ∑ m ∈ s, Polynomial.C (coeff m) * Polynomial.X ^ m
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 : g.coeff 0 = 0 := by rw [hg0, Polynomial.coeff_zero]
    rw [show g.coeff 0 = ∑ m ∈ s, (Polynomial.C (coeff m) * Polynomial.X ^ m).coeff 0 by simp [g],
      Finset.sum_eq_single 0] at h0
    · simp only [pow_zero, mul_one, Polynomial.coeff_C_zero] at h0; exact hc0 h0
    · intro m _ hm0; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hm0.symm,
        mul_zero]
    · exact absurd h0s
  have heval_eq : (evalClosedPath K c g : RowFiniteLeavittPathAlgebra K V) =
      ∑ m ∈ s, coeff m • realPath (k := K) (c.loopPow m) := by
    simp only [g, map_sum, Corner.coe_sum, map_mul, evalClosedPath_C, evalClosedPath_X_pow,
      ← Algebra.smul_def, Corner.coe_smul, coe_closedPathCorner_pow]
  exact fun hz ↦ hg_ne (evalClosedPath_injective (k := K) hc
    (by rw [map_zero]; exact Corner.ext (heval_eq.trans hz)))

private theorem corner_unit_exponent_zero_of_fix {α : Path w w} (hα : α.IsNoExitCycle)
    (Ψ : Corner K w →ₐ[K] Corner K w) {a : K} (ha_ne : a ≠ 0) {s : ℤ} {uP : Corner K w}
    (huP : uP = algebraMap K (Corner K w) a * closedPathZPow K α s) (hΨuP : Ψ uP = uP)
    (hΨ_one : Ψ (closedPathZPow K α 1) = algebraMap K (Corner K w) a * closedPathZPow K α (1 + s))
    (hΨ_neg_one : Ψ (closedPathZPow K α (-1)) =
      algebraMap K (Corner K w) a⁻¹ * closedPathZPow K α (-(1 + s))) : s = 0 := by
  have hΨ_zpow : ∀ z : ℤ, ∃ b : K, Ψ (closedPathZPow K α z) =
      algebraMap K (Corner K w) b * closedPathZPow K α (z * (1 + s)) := fun z ↦ by
    cases z with
    | ofNat m => exact ⟨a ^ m, by rw [Int.ofNat_eq_natCast, closedPathZPow_natCast,
        ← closedPathZPow_one, map_pow, hΨ_one, closedPathZPow_mul_pow hα]⟩
    | negSucc m =>
      have hm := closedPathZPow_mul_pow (K := K) hα (1 : K) (-1) (m + 1)
      rw [one_pow, map_one, one_mul, one_mul, show ((m + 1 : ℕ) : ℤ) * (-1) = Int.negSucc m by
        rw [Int.negSucc_eq]; omega] at hm
      exact ⟨(a⁻¹) ^ (m + 1), by rw [← hm, map_pow, hΨ_neg_one, closedPathZPow_mul_pow hα,
        show ((m + 1 : ℕ) : ℤ) * -(1 + s) = Int.negSucc m * (1 + s) by
          rw [Int.negSucc_eq]; push_cast; ring]⟩
  obtain ⟨b, hb⟩ := hΨ_zpow s
  have heq_corner : algebraMap K (Corner K w) a * closedPathZPow K α s =
      algebraMap K (Corner K w) (a * b) * closedPathZPow K α (s * (1 + s)) := calc
    algebraMap K (Corner K w) a * closedPathZPow K α s = Ψ uP := by rw [← huP, hΨuP]
    _ = algebraMap K (Corner K w) a * Ψ (closedPathZPow K α s) := by
          rw [huP, map_mul, AlgHom.commutes]
    _ = algebraMap K (Corner K w) (a * b) * closedPathZPow K α (s * (1 + s)) := by
          rw [hb, ← mul_assoc, ← map_mul]
  let E := noExitCornerAlgEquiv K hα
  have hL : E (LaurentPolynomial.C a * LaurentPolynomial.T s) =
      E (LaurentPolynomial.C (a * b) * LaurentPolynomial.T (s * (1 + s))) := by
    simpa only [E, map_mul, noExitCornerAlgEquiv_C, noExitCornerAlgEquiv_T] using heq_corner
  have hcoeff := congrArg (fun f : LaurentPolynomial K ↦ f.coeff s) (E.injective hL)
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_apply] at hcoeff
  by_cases hss : s * (1 + s) = s
  · exact mul_self_eq_zero.mp (by linarith)
  · rw [ite_eq_right hss] at hcoeff; exact False.elim (ha_ne hcoeff)

section WithParams

variable (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
variable (P Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
variable (hwP : vertexDiag K n w * P = P * vertexDiag K n w)
variable (hwQ : vertexDiag K n w * Q = Q * vertexDiag K n w)
variable (hwPQ : vertexDiag K n w * (P * Q) = vertexDiag K n w)
variable (hwQP : vertexDiag K n w * (Q * P) = vertexDiag K n w)

private theorem matrixEndomorphism_realPath_of_avoids {a b : V} (r : Path a b)
    (hr : ∀ t ∈ r.toTotalList, ∀ i : Fin n, t ≠ ⟨v, w, e i⟩) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (realPath r) = realPath r := by
  induction r with
  | nil => rw [realPath_nil, matrixEndomorphism_vertex]
  | @cons x y r' f ih => rw [realPath_cons, map_mul,
      ih fun t ht ↦ hr t (by simp [Path.toTotalList_cons, ht]),
      matrixEndomorphism_arrow_of_ne e he P Q hwP hwQ hwPQ hwQP f
        (hr ⟨x, y, f⟩ (by simp [Path.toTotalList_cons]))]

private theorem matrixEndomorphism_ghostPath_of_avoids {a b : V} (r : Path a b)
    (hr : ∀ t ∈ r.toTotalList, ∀ i : Fin n, t ≠ ⟨v, w, e i⟩) :
    matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (ghostPath r) = ghostPath r := by
  induction r with
  | nil => rw [ghostPath_nil, matrixEndomorphism_vertex]
  | @cons x y r' f ih => rw [ghostPath_cons, map_mul,
      ih fun t ht ↦ hr t (by simp [Path.toTotalList_cons, ht]),
      matrixEndomorphism_ghost_of_ne e he P Q hwP hwQ hwPQ hwQP f
        (hr ⟨x, y, f⟩ (by simp [Path.toTotalList_cons]))]

private theorem exists_scalar_realPath_noExitCycle (hP : ∀ i j : Fin n,
    vertex (k := K) w * matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (P i j) = vertex w * P i j)
    {u : V} {c : Path u u} (hc : c.IsNoExitCycle) : ∃ a : K, a ≠ 0 ∧
      matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (realPath c) = a • realPath c := by
  classical
  let φ := matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP
  by_cases hhit : ∃ i₀ : Fin n, (⟨v, w, e i₀⟩ : Quiver.Total V) ∈ c.toTotalList
  · obtain ⟨i₀, hi₀⟩ := hhit; obtain ⟨p₀, q, hc_eq⟩ := exists_cons_comp_of_mem_toTotalList hi₀
    have hnodup : c.vertices.dropLast.Nodup := (Path.isCycle_iff.mp hc.isCycle).2
    rw [← map_left_toTotalList_eq_dropLast_vertices, hc_eq, Path.toTotalList_comp,
      Path.toTotalList_cons, List.map_append, List.map_append, List.map_singleton] at hnodup
    have hv_mem : v ∈ c.vertices := List.mem_of_mem_dropLast (by
      rw [← map_left_toTotalList_eq_dropLast_vertices, hc_eq, Path.toTotalList_comp,
        Path.toTotalList_cons, List.map_append, List.map_append]; simp)
    have hfin : ∀ i : Fin n, i = i₀ := fun i ↦ he (Sigma.mk.inj
      ((hc.subsingleton_star_of_mem_vertices hv_mem).elim (⟨w, e i⟩ : Star v) ⟨w, e i₀⟩)).2.eq
    have hp₀_av : ∀ t ∈ p₀.toTotalList, ∀ i : Fin n, t ≠ ⟨v, w, e i⟩ := fun t ht _ h ↦
      (List.nodup_append.mp (List.nodup_append.mp hnodup).1).2.2 _
        (by simpa [h] using List.mem_map_of_mem (f := Quiver.Total.left) ht) _ (by simp) rfl
    have hq_av : ∀ t ∈ q.toTotalList, ∀ i : Fin n, t ≠ ⟨v, w, e i⟩ := fun t ht _ h ↦
      (List.nodup_append.mp hnodup).2.2 v (by simp) v
        (by simpa [h] using List.mem_map_of_mem (f := Quiver.Total.left) ht) rfl
    have hqp₀_av : ∀ t ∈ (q.comp p₀).toTotalList, ∀ i : Fin n, t ≠ ⟨v, w, e i⟩ := fun t ht ↦
      (List.mem_append.mp (by rwa [Path.toTotalList_comp] at ht)).elim (hq_av t) (hp₀_av t)
    let α : Path w w := q.comp (p₀.cons (e i₀))
    have hα : α.IsNoExitCycle := (Path.isNoExitCycle_comp_comm (p₀.cons (e i₀)) q).mp (hc_eq ▸ hc)
    have hφ_ei₀ : φ (arrow (e i₀)) = arrow (e i₀) * P i₀ i₀ := by
      rw [matrixEndomorphism_arrow_apply .., Finset.sum_eq_single i₀]
      exacts [fun k _ hk ↦ False.elim (hk (hfin k)), absurd (Finset.mem_univ _)]
    have hφ_gei₀ : φ (ghost (e i₀)) = Q i₀ i₀ * ghost (e i₀) := by
      rw [matrixEndomorphism_ghost_apply .., Finset.sum_eq_single i₀]
      exacts [fun k _ hk ↦ False.elim (hk (hfin k)), absurd (Finset.mem_univ _)]
    have hPcomm := (vertexDiag_mul_eq_mul_vertexDiag_iff w P).mp hwP i₀ i₀
    have hQcomm := (vertexDiag_mul_eq_mul_vertexDiag_iff w Q).mp hwQ i₀ i₀
    let uP : Corner K w := toCorner w (P i₀ i₀); let uQ : Corner K w := toCorner w (Q i₀ i₀)
    obtain ⟨a, s, ha_unit, huP_raw⟩ := (isUnit_corner_of_isNoExitCycle_iff hα).mp
      ⟨⟨uP, uQ, toCorner_mul_eq_one hPcomm (diag_entry_mul_eq_vertex hwPQ hfin),
        toCorner_mul_eq_one hQcomm (diag_entry_mul_eq_vertex hwQP hfin)⟩, rfl⟩
    have huP_eq : uP = algebraMap K (Corner K w) a * closedPathZPow K α s := huP_raw
    have ha_ne : a ≠ 0 := ha_unit.ne_zero
    have huQ_eq : uQ = algebraMap K (Corner K w) a⁻¹ * closedPathZPow K α (-s) := by
      have hprod : uP * (algebraMap K (Corner K w) a⁻¹ * closedPathZPow K α (-s)) = 1 := by
        rw [huP_eq, mul_assoc, ← mul_assoc (closedPathZPow K α s),
          ← Algebra.commutes a⁻¹ (closedPathZPow K α s), mul_assoc, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ ha_ne, map_one, ← closedPathZPow_add hα, add_neg_cancel,
          closedPathZPow_zero, mul_one]
      rw [← mul_one uQ, ← hprod, ← mul_assoc,
        toCorner_mul_eq_one hQcomm (diag_entry_mul_eq_vertex hwQP hfin), one_mul]
    let Ψ := cornerEndoOfVertexFix φ (matrixEndomorphism_vertex e he P Q hwP hwQ hwPQ hwQP w)
    have hΨ_uP : Ψ uP = uP := Corner.ext <| by
      change φ (toCorner w (P i₀ i₀) : RowFiniteLeavittPathAlgebra K V) =
        (toCorner w (P i₀ i₀) : RowFiniteLeavittPathAlgebra K V)
      rw [coe_toCorner, map_mul, map_mul, matrixEndomorphism_vertex, hP i₀ i₀]
    have hΨ_one : Ψ (closedPathZPow K α 1) =
        algebraMap K (Corner K w) a * closedPathZPow K α (1 + s) := by
      have hval : Ψ (closedPathZPow K α 1) = closedPathZPow K α 1 * uP := Corner.ext <| by
        change φ (closedPathZPow K α 1 : RowFiniteLeavittPathAlgebra K V) =
          (closedPathZPow K α 1 : RowFiniteLeavittPathAlgebra K V) *
            (toCorner w (P i₀ i₀) : RowFiniteLeavittPathAlgebra K V)
        rw [closedPathZPow_one, coe_closedPathCorner, coe_toCorner,
          show α = (q.comp p₀).cons (e i₀) from rfl, realPath_cons, map_mul,
          matrixEndomorphism_realPath_of_avoids e he P Q hwP hwQ hwPQ hwQP _ hqp₀_av, hφ_ei₀]
        calc realPath (q.comp p₀) * (arrow (e i₀) * P i₀ i₀)
            = realPath (q.comp p₀) * ((arrow (e i₀) * vertex w) * (P i₀ i₀ * vertex w)) := by
                rw [arrow_mul_vertex, ← hPcomm, ← mul_assoc (arrow (e i₀)), arrow_mul_vertex]
          _ = (realPath (q.comp p₀) * arrow (e i₀)) * (vertex w * P i₀ i₀ * vertex w) := by
                simp only [mul_assoc]
      rw [hval, huP_eq, ← mul_assoc, ← Algebra.commutes a (closedPathZPow K α 1), mul_assoc,
        ← closedPathZPow_add hα]
    have hΨ_neg_one : Ψ (closedPathZPow K α (-1)) =
        algebraMap K (Corner K w) a⁻¹ * closedPathZPow K α (-(1 + s)) := by
      have hval : Ψ (closedPathZPow K α (-1)) = uQ * closedPathZPow K α (-1) := Corner.ext <| by
        change φ (closedPathZPow K α (-1) : RowFiniteLeavittPathAlgebra K V) =
          (toCorner w (Q i₀ i₀) : RowFiniteLeavittPathAlgebra K V) *
            (closedPathZPow K α (-1) : RowFiniteLeavittPathAlgebra K V)
        rw [closedPathZPow_neg_one, Corner.coe_mk, coe_toCorner,
          show α = (q.comp p₀).cons (e i₀) from rfl, ghostPath_cons, map_mul,
          matrixEndomorphism_ghostPath_of_avoids e he P Q hwP hwQ hwPQ hwQP _ hqp₀_av, hφ_gei₀]
        conv_lhs => rw [← vertex_mul_ghost (k := K) (e i₀), ← mul_assoc (Q i₀ i₀), ← hQcomm,
          ← vertex_mul_ghost (k := K) (e i₀)]
        simp only [mul_assoc]
      rw [hval, huQ_eq, mul_assoc, ← closedPathZPow_add hα, show (-s + -1 : ℤ) = -(1 + s) by omega]
    obtain rfl : s = 0 := corner_unit_exponent_zero_of_fix hα Ψ ha_ne huP_eq hΨ_uP hΨ_one hΨ_neg_one
    have hwPw : vertex (k := K) w * P i₀ i₀ * vertex w = a • vertex w := by
      have hval := congrArg Corner.val huP_eq
      rwa [coe_toCorner, closedPathZPow_zero, mul_one, Corner.coe_algebraMap] at hval
    refine ⟨a, ha_ne, ?_⟩
    rw [hc_eq, realPath_comp, realPath_cons, map_mul, map_mul,
      matrixEndomorphism_realPath_of_avoids e he P Q hwP hwQ hwPQ hwQP p₀ hp₀_av,
      matrixEndomorphism_realPath_of_avoids e he P Q hwP hwQ hwPQ hwQP q hq_av, hφ_ei₀]
    calc (realPath p₀ * (arrow (e i₀) * P i₀ i₀)) * realPath q
        = realPath p₀ * ((arrow (e i₀) * (vertex w * P i₀ i₀ * vertex w)) * realPath q) := by
            conv_lhs => rw [← vertex_mul_realPath (k := K) q, ← arrow_mul_vertex (e i₀)]
            simp only [mul_assoc]
      _ = a • ((realPath p₀ * arrow (e i₀)) * realPath q) := by
            rw [hwPw, mul_smul_comm, smul_mul_assoc, mul_smul_comm, arrow_mul_vertex]
            simp only [mul_assoc]
  · push Not at hhit; refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]; exact matrixEndomorphism_realPath_of_avoids e he P Q hwP hwQ hwPQ hwQP c
      fun t ht i hteq ↦ hhit i (hteq ▸ ht)

/-- **Theorem 2.2(ii) injectivity** (`main.tex` lines 233–256): over a field $K$, $\phi_{P, Q}$ is
injective whenever $w \phi_{P, Q}(P) = w P$ or $w \phi_{P, Q}(Q) = w Q$. -/
theorem matrixEndomorphism_injective (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    Function.Injective (matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP) := by
  obtain ⟨hP, _⟩ := vertex_mul_matrixEndomorphism_entries_eq e he P Q hwP hwQ hwPQ hwQP hfix
  refine injective_of_vertex_and_noExitCycle_ne_zero
    (fun u ↦ by rw [matrixEndomorphism_vertex]; exact vertex_ne_zero u) ?_
  intro u c s coeff hc h0s hc0
  obtain ⟨a, _, hφc⟩ := exists_scalar_realPath_noExitCycle e he P Q hwP hwQ hwPQ hwQP hP hc
  have hφpow : ∀ m : ℕ, matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP (realPath (c.loopPow m)) =
      (a ^ m) • realPath (c.loopPow m) := fun m ↦ by
    induction m with
    | zero => simp [Path.loopPow_zero, realPath_nil]
    | succ m ih => rw [Path.loopPow_succ, realPath_comp, map_mul, ih, hφc, smul_mul_assoc,
        mul_smul_comm, smul_smul, pow_succ]
  simp_rw [Path.cyclePowNat_eq_loopPow, map_sum, map_smul]
  rw [Finset.sum_congr rfl fun m _ ↦ by rw [hφpow m, smul_smul, mul_comm]]
  exact sum_smul_realPath_loopPow_ne_zero hc.length_pos h0s (by simpa using hc0)

/-- Left-inverse $\phi_{Q, P} \circ \phi_{P, Q} = \mathrm{id}_{L_K(V)}$ over a field $K$. -/
theorem matrixEndomorphism_swap_comp_eq_id (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    (matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ).comp
      (matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP) =
        NonUnitalAlgHom.id K (RowFiniteLeavittPathAlgebra K V) :=
  DFunLike.ext _ _ fun _ ↦ matrixEndomorphism_injective e he P Q hwP hwQ hwPQ hwQP hfix
    (DFunLike.congr_fun (matrixEndomorphism_comp_swap_eq_id e he P Q hwP hwQ hwPQ hwQP hfix) _)

/-- Under Theorem 2.2(ii), $\phi_{Q, P}$ also satisfies entrywise vertex-stabilized invariance. -/
theorem vertex_mul_matrixEndomorphism_swap_entries_eq
    (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    MatrixEntriesFix e he Q P hwQ hwP hwQP hwPQ := Or.inl fun i j ↦ by
  obtain ⟨_, hQ⟩ := vertex_mul_matrixEndomorphism_entries_eq e he P Q hwP hwQ hwPQ hwQP hfix
  let φ := matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP
  let ψ := matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ
  have happ := congrArg ψ (hQ i j)
  rw [map_mul, map_mul, matrixEndomorphism_vertex] at happ
  have hid := DFunLike.congr_fun
    (matrixEndomorphism_swap_comp_eq_id e he P Q hwP hwQ hwPQ hwQP hfix) (Q i j)
  change ψ (φ (Q i j)) = Q i j at hid; rw [hid] at happ; exact happ.symm

/-- **Theorem 2.2(ii)** (`main.tex` `\label{Anicktype}`): bundled non-unital $K$-algebra
automorphism $\phi_{P, Q} : L_K(V) \simeq_{K} L_K(V)$ with inverse $\phi_{Q, P}$. -/
noncomputable def matrixAutomorphism (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    RowFiniteLeavittPathAlgebra K V ≃ₙₐ[K] RowFiniteLeavittPathAlgebra K V where
  toFun := matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP
  invFun := matrixEndomorphism e he Q P hwQ hwP hwQP hwPQ
  left_inv x := DFunLike.congr_fun
    (matrixEndomorphism_swap_comp_eq_id e he P Q hwP hwQ hwPQ hwQP hfix) x
  right_inv x := DFunLike.congr_fun
    (matrixEndomorphism_comp_swap_eq_id e he P Q hwP hwQ hwPQ hwQP hfix) x
  map_mul' := map_mul _; map_add' := map_add _; map_smul' := map_smul _

@[simp, grind =]
theorem matrixAutomorphism_apply (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP)
    (x : RowFiniteLeavittPathAlgebra K V) :
    matrixAutomorphism e he P Q hwP hwQ hwPQ hwQP hfix x =
      matrixEndomorphism e he P Q hwP hwQ hwPQ hwQP x := by rfl

/-- **Theorem 2.2(ii) inverse formula** (`main.tex` line 148): $\phi_{P, Q}^{-1} = \phi_{Q, P}$. -/
@[simp]
theorem matrixAutomorphism_symm (hfix : MatrixEntriesFix e he P Q hwP hwQ hwPQ hwQP) :
    (matrixAutomorphism e he P Q hwP hwQ hwPQ hwQP hfix).symm =
      matrixAutomorphism e he Q P hwQ hwP hwQP hwPQ
        (vertex_mul_matrixEndomorphism_swap_entries_eq e he P Q hwP hwQ hwPQ hwQP hfix) := by
  ext x; rfl

end WithParams

end InjectivityAndAutomorphism

end Papers.arxiv_2103_00698
