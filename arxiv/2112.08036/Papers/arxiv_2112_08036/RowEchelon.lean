module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2112_08036.ChartMatrices
public import Papers.arxiv_2112_08036.Combinatorics
public import TauCeti.RingTheory.RegularLocalRing.Locus

import PaperLib.AlgebraicGeometry.RegularLocus.Basic
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.Smooth.Regular

/-!
# Reversed Row-Echelon Decomposition and Perfect-Field Regularity Base Change

This module provides two foundational tools for proving the Lakshmibai--Weyman singular-locus
theorem on Grassmannian Schubert varieties:
1. `exists_reversed_rref`: over any field `κ`, any full-row-rank `k × n` matrix `M` can be put in
   reversed reduced row-echelon form `g * M = selectorMat σ κ * bᵀ` with `g ∈ GL_k(κ)`,
   upper-triangular unitriangular `b ∈ B(κ)`, `colBlock σ (g * M) = 1`, and `(g * M) s q = 0` for
   `q > idxFin σ s`.
2. `mem_regularLocus_tensorProduct_field_iff`: over a perfect field `K`, for any field extension
   `L / K` and finite-type `K`-algebra `A`, a prime `q` of `A ⊗[K] L` lies in the regular locus
   iff its contraction to `A` lies in the regular locus.

## Main declarations

- `exists_reversed_rref`: reversed RREF factorization `g * M = selectorMat σ κ * bᵀ`.
- `mem_regularLocus_tensorProduct_field_iff`: regularity invariance under field base change over
  a perfect field.
- `mem_regularLocus_ker_tensorLift_iff`: specialization to `L`-rational points induced by a
  `K`-algebra homomorphism `A →ₐ[K] L`.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3: `B`-orbit decomposition of points in `X(w)` and
  reduction of regularity at arbitrary scheme points to `T`-fixed points `e_σ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open scoped Matrix TensorProduct

universe u

/-! ### 1. Reversed Row-Echelon Decomposition over a Field -/

section ReversedRREF

private def tailSub (κ : Type*) [Field κ] (n m : ℕ) : Submodule κ (Fin n → κ) where
  carrier := {v | ∀ q : Fin n, m ≤ q.val → v q = 0}
  add_mem' ha hb q hq := by simp [ha q hq, hb q hq]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv q hq := by simp [hv q hq]

private lemma mem_tailSub_iff {κ : Type*} [Field κ] {n m : ℕ} {v : Fin n → κ} :
    v ∈ tailSub κ n m ↔ ∀ q : Fin n, m ≤ q.val → v q = 0 := Iff.rfl

private lemma tailSub_zero (κ : Type*) [Field κ] (n : ℕ) : tailSub κ n 0 = ⊥ := by
  ext v
  rw [mem_tailSub_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ funext fun q ↦ h q (Nat.zero_le _), fun h q _ ↦ by simp [h]⟩

private lemma tailSub_self (κ : Type*) [Field κ] (n : ℕ) : tailSub κ n n = ⊤ := by
  ext v
  rw [mem_tailSub_iff]
  simp only [Submodule.mem_top, iff_true]
  intro q hq
  exact absurd hq (not_le_of_gt q.isLt)

private lemma tailSub_mono (κ : Type*) [Field κ] (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    tailSub κ n a ≤ tailSub κ n b :=
  fun _ hv q hq ↦ hv q (le_trans hab hq)

private lemma finrank_inf_tailSub_succ {κ : Type*} [Field κ] {n : ℕ}
    (W : Submodule κ (Fin n → κ)) (q : Fin n)
    [Decidable (∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0)] :
    Module.finrank κ ↥(W ⊓ tailSub κ n (q.val + 1)) =
      Module.finrank κ ↥(W ⊓ tailSub κ n q.val) +
        if ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0 then 1 else 0 := by
  let S₁ := W ⊓ tailSub κ n (q.val + 1)
  let S₀ := W ⊓ tailSub κ n q.val
  let ev : S₁ →ₗ[κ] κ := (LinearMap.proj q).comp S₁.subtype
  have hker : LinearMap.ker ev = S₀.comap S₁.subtype := by
    ext ⟨v, hvW, hv1⟩
    simp only [LinearMap.mem_ker, ev, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, Submodule.mem_comap, S₀, Submodule.mem_inf, mem_tailSub_iff]
    refine ⟨fun hq ↦ ⟨hvW, fun r hr ↦ ?_⟩, fun ⟨_, hall⟩ ↦ hall q le_rfl⟩
    rcases eq_or_lt_of_le hr with heq | hlt
    · exact Fin.ext heq ▸ hq
    · exact hv1 r (Nat.succ_le_of_lt hlt)
  have hS₀_le : S₀ ≤ S₁ := inf_le_inf_left W (tailSub_mono κ n (Nat.le_succ q.val))
  have hker_dim : Module.finrank κ (LinearMap.ker ev) = Module.finrank κ S₀ := by
    rw [hker]
    exact LinearEquiv.finrank_eq
      ((Submodule.comapSubtypeEquivOfLe hS₀_le).trans (LinearEquiv.refl κ S₀))
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hker_dim] at hrn
  dsimp only [S₁, S₀] at hrn
  split_ifs with hpiv
  · obtain ⟨v, hvW, hvq, hvgt⟩ := hpiv
    have hv1 : v ∈ S₁ := ⟨hvW, fun r hr ↦ hvgt r (Fin.lt_def.mpr (Nat.lt_of_succ_le hr))⟩
    have hrange : LinearMap.range ev = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      refine ⟨(c * (v q)⁻¹) • ⟨v, hv1⟩, ?_⟩
      change (c * (v q)⁻¹) * v q = c
      rw [mul_assoc, inv_mul_cancel₀ hvq, mul_one]
    have hrdim : Module.finrank κ (LinearMap.range ev) = 1 := by
      rw [hrange, finrank_top, Module.finrank_self]
    omega
  · have hrange : LinearMap.range ev = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨⟨v, hvW, hv1⟩, rfl⟩
      by_contra hvq
      exact hpiv ⟨v, hvW, hvq, fun r hr ↦ hv1 r (Nat.succ_le_of_lt hr)⟩
    have hrdim : Module.finrank κ (LinearMap.range ev) = 0 := by
      rw [hrange, finrank_bot]
    omega

private lemma card_pivots_eq_finrank {κ : Type*} [Field κ] {n : ℕ}
    (W : Submodule κ (Fin n → κ))
    [DecidablePred fun q : Fin n ↦ ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0] :
    (Finset.univ.filter fun q : Fin n ↦ ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0).card =
      Module.finrank κ W := by
  classical
  have hstep : ∀ m (hm : m ≤ n),
      ((Finset.univ.filter fun q : Fin n ↦ q.val < m ∧
          ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0).card) =
        Module.finrank κ ↥(W ⊓ tailSub κ n m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [tailSub_zero, inf_bot_eq, finrank_bot]
      simp
    | succ m ih =>
      intro hm
      let q₀ : Fin n := ⟨m, hm⟩
      have hsplit :
          (Finset.univ.filter fun q : Fin n ↦ q.val < m + 1 ∧
              ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0) =
            (Finset.univ.filter fun q : Fin n ↦ q.val < m ∧
              ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0) ∪
            (if ∃ v ∈ W, v q₀ ≠ 0 ∧ ∀ r, q₀ < r → v r = 0 then {q₀} else ∅) := by
        ext q
        split_ifs with hq₀
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr (Fin.ext (show q.val = q₀.val from h))
          · rintro (⟨h, hp⟩ | rfl)
            · exact ⟨Nat.lt_succ_of_lt h, hp⟩
            · exact ⟨Nat.lt_succ_self m, hq₀⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
          refine ⟨fun ⟨hlt, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨h, hp⟩ ↦ ⟨Nat.lt_succ_of_lt h, hp⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exact absurd (Fin.ext (show q.val = q₀.val from h) ▸ hp) hq₀
      rw [hsplit]
      have hdisj : Disjoint
          (Finset.univ.filter fun q : Fin n ↦ q.val < m ∧
            ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0)
          (if ∃ v ∈ W, v q₀ ≠ 0 ∧ ∀ r, q₀ < r → v r = 0 then {q₀} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]
          simp [q₀]
        · exact Finset.disjoint_empty_right _
      have hsucc := finrank_inf_tailSub_succ W q₀
      change Module.finrank κ ↥(W ⊓ tailSub κ n (m + 1)) =
        Module.finrank κ ↥(W ⊓ tailSub κ n m) + _ at hsucc
      rw [Finset.card_union_of_disjoint hdisj, ih (Nat.le_of_succ_le hm), hsucc]
      split_ifs <;> simp
  have hn := hstep n le_rfl
  rw [tailSub_self, inf_top_eq] at hn
  convert hn using 2
  ext q
  simp

private lemma linearIndependent_row_of_isUnit_det_colBlock {κ : Type*} [Field κ] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k} {M : Matrix (Fin k) (Fin n) κ}
    (hM : IsUnit (colBlock I₀ M).det) : LinearIndependent κ M.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcol : (colBlock I₀ M)ᵀ *ᵥ c = 0 := by
    ext j
    have hj := congrFun hc (idxFin I₀ j)
    rw [idxFin_def] at hj
    simpa [Matrix.mulVec, dotProduct, colBlock_apply, Matrix.transpose_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hdetT : IsUnit (colBlock I₀ M)ᵀ.det := by rwa [Matrix.det_transpose]
  have hinv := congrArg ((colBlock I₀ M)ᵀ⁻¹ *ᵥ ·) hcol
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  exact fun i ↦ congrFun hinv i

private lemma exists_rref_rows {κ : Type*} [Field κ] {k n : ℕ}
    (W : Submodule κ (Fin n → κ)) (σ : Set.powersetCard (Fin n) k)
    (hpiv : ∀ s : Fin k, ∃ u ∈ W, u (idxFin σ s) = 1 ∧ ∀ q, idxFin σ s < q → u q = 0) :
    ∀ m (hm : m ≤ k),
      ∃ v : Fin m → (Fin n → κ),
        (∀ s : Fin m, v s ∈ W) ∧
        (∀ s : Fin m, ∀ t : Fin m,
          v s (idxFin σ ⟨t.val, lt_of_lt_of_le t.isLt hm⟩) = if s = t then 1 else 0) ∧
        (∀ s : Fin m, ∀ q : Fin n,
          idxFin σ ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ < q → v s q = 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨vPrev, hvW, hvδ, hvgt⟩ := ih (Nat.le_of_succ_le hm)
    let sm : Fin k := ⟨m, hm⟩
    obtain ⟨u, huW, hu1, hugt⟩ := hpiv sm
    let w : Fin n → κ := u - ∑ t : Fin m,
      u (idxFin σ ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hm)⟩) • vPrev t
    have hwW : w ∈ W := W.sub_mem huW (W.sum_mem fun t _ ↦ W.smul_mem _ (hvW t))
    have hwgt : ∀ q : Fin n, idxFin σ sm < q → w q = 0 := by
      intro q hq
      have h1 : u q = 0 := hugt q hq
      have h2 : ∀ t : Fin m, vPrev t q = 0 := fun t ↦
        hvgt t q (lt_trans (idxFin_strictMono σ (Fin.lt_def.mpr t.isLt)) hq)
      simp [w, h1, h2]
    have hw_self : w (idxFin σ sm) = 1 := by
      have h2 : ∀ t : Fin m, vPrev t (idxFin σ sm) = 0 := fun t ↦
        hvgt t (idxFin σ sm) (idxFin_strictMono σ (Fin.lt_def.mpr t.isLt))
      simp [w, hu1, h2]
    have hw_prev : ∀ t : Fin m,
        w (idxFin σ ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_succ_le hm)⟩) = 0 := by
      intro t
      simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · simp [hvδ t t]
      · intro r _ hrt
        simp [hvδ r t, hrt]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    refine ⟨Fin.snoc vPrev w, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ ?_ s
      · simpa using hwW
      · intro t; simpa using hvW t
    · intro s t
      refine Fin.lastCases ?_ ?_ s
      · refine Fin.lastCases ?_ ?_ t
        · simpa [sm] using hw_self
        · intro r
          rw [Fin.snoc_last, ite_eq_right (fun h ↦ absurd h.symm (Fin.castSucc_ne_last r))]
          exact hw_prev r
      · intro s'
        refine Fin.lastCases ?_ ?_ t
        · rw [Fin.snoc_castSucc, ite_eq_right (fun h ↦ absurd h (Fin.castSucc_ne_last s'))]
          exact hvgt s' (idxFin σ sm) (idxFin_strictMono σ (Fin.lt_def.mpr s'.isLt))
        · intro r
          rw [Fin.snoc_castSucc]
          have hne : (s'.castSucc = r.castSucc) ↔ (s' = r) := Fin.castSucc_inj
          simpa [hne] using hvδ s' r
    · intro s q
      refine Fin.lastCases ?_ ?_ s
      · intro hq; simpa [sm] using hwgt q hq
      · intro s' hq; simpa using hvgt s' q hq

/-- **Reversed row-echelon decomposition over a field.**
For any `k × n` matrix `M` over a field `κ` with an invertible `I₀`-column block, there exist a
rightmost pivot set `σ : Set.powersetCard (Fin n) k`, an invertible `g : Matrix (Fin k) (Fin k) κ`,
and an invertible upper-triangular matrix `b : Matrix (Fin n) (Fin n) κ` (`b.BlockTriangular id`)
such that `g * M = selectorMat σ κ * bᵀ`, `colBlock σ (g * M) = 1`, and `(g * M) s q = 0` for all
`q > idxFin σ s`. -/
theorem exists_reversed_rref {κ : Type*} [Field κ] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k} {M : Matrix (Fin k) (Fin n) κ}
    (hM : IsUnit (colBlock I₀ M).det) :
    ∃ (σ : Set.powersetCard (Fin n) k)
      (g : Matrix (Fin k) (Fin k) κ)
      (b : Matrix (Fin n) (Fin n) κ),
      IsUnit g.det ∧
      b.BlockTriangular (id : Fin n → Fin n) ∧
      IsUnit b.det ∧
      g * M = selectorMat σ κ * bᵀ ∧
      colBlock σ (g * M) = 1 ∧
      ∀ (s : Fin k) (q : Fin n), idxFin σ s < q → (g * M) s q = 0 := by
  classical
  let W : Submodule κ (Fin n → κ) := Submodule.span κ (Set.range M.row)
  have hlin : LinearIndependent κ M.row := linearIndependent_row_of_isUnit_det_colBlock hM
  have hfinW : Module.finrank κ W = k := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  let pivFinset : Finset (Fin n) :=
    Finset.univ.filter fun q : Fin n ↦ ∃ v ∈ W, v q ≠ 0 ∧ ∀ r, q < r → v r = 0
  have hpiv_card : pivFinset.card = k := (card_pivots_eq_finrank W).trans hfinW
  let σ : Set.powersetCard (Fin n) k := ⟨pivFinset, Set.powersetCard.mem_iff.mpr hpiv_card⟩
  have hpiv_spec : ∀ s : Fin k,
      ∃ u ∈ W, u (idxFin σ s) = 1 ∧ ∀ q, idxFin σ s < q → u q = 0 := by
    intro s
    have hmem : idxFin σ s ∈ pivFinset := idxFin_mem σ s
    obtain ⟨v, hvW, hvne, hvgt⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨(v (idxFin σ s))⁻¹ • v, W.smul_mem _ hvW, ?_, fun q hq ↦ ?_⟩
    · simp [inv_mul_cancel₀ hvne]
    · simp [hvgt q hq]
  obtain ⟨v, hvW, hvδ, hvgt⟩ := exists_rref_rows W σ hpiv_spec k le_rfl
  have hex_row : ∀ s : Fin k, ∃ c : Fin k → κ, ∑ i : Fin k, c i • M.row i = v s := by
    intro s
    have hmem : v s ∈ Submodule.span κ (Set.range M.row) := hvW s
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  choose g hg using hex_row
  let G : Matrix (Fin k) (Fin k) κ := Matrix.of g
  have hGM : G * M = Matrix.of v := by
    ext s q
    have hsq := congrFun (hg s) q
    simpa [G, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsq
  have hcol : colBlock σ (G * M) = 1 := by
    ext s t
    rw [hGM, colBlock_apply, Matrix.of_apply, Matrix.one_apply, ← idxFin_def]
    simpa using hvδ s t
  have hGdet : IsUnit G.det := by
    have h1 : G.det * (colBlock σ M).det = 1 := by
      rw [← Matrix.det_mul, ← colBlock_mul, hcol, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨(colBlock σ M).det, h1⟩
  let B : Matrix (Fin n) (Fin n) κ := Matrix.of fun q p ↦
    if p = q then 1
    else if h : ∃ s : Fin k, p = idxFin σ s ∧ q ∉ (σ : Finset (Fin n)) then
      (G * M) h.choose q
    else 0
  have hBtri : B.BlockTriangular (id : Fin n → Fin n) := by
    intro q p hqp
    change p < q at hqp
    have hne : p ≠ q := ne_of_lt hqp
    dsimp [B]
    simp only [hne, ↓reduceIte]
    split_ifs with h
    · rw [hGM, Matrix.of_apply]
      exact hvgt h.choose q (by rw [← h.choose_spec.1]; exact hqp)
    · rfl
  have hBdet : IsUnit B.det := by
    rw [Matrix.det_of_isUpperTriangular hBtri]
    have hprod : (∏ i : Fin n, B i i) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [B]
    rw [hprod]
    exact isUnit_one
  have hmul : G * M = selectorMat σ κ * Bᵀ := by
    ext s q
    symm
    rw [selectorMat_mul_apply, Matrix.transpose_apply, ← idxFin_def]
    dsimp [B]
    by_cases hsq : idxFin σ s = q
    · simp only [hsq, ↓reduceIte]
      have := congrFun (congrFun hcol s) s
      simpa [colBlock_apply, ← idxFin_def, hsq] using this.symm
    · simp only [hsq, ↓reduceIte]
      by_cases hqσ : q ∈ (σ : Finset (Fin n))
      · rw [dite_eq_right (by rintro ⟨_, _, hnot⟩; exact hnot hqσ)]
        obtain ⟨t, rfl⟩ := (mem_iff_exists_idxFin σ q).mp hqσ
        have hst : s ≠ t := fun h ↦ hsq (congrArg (idxFin σ) h)
        have := congrFun (congrFun hcol s) t
        simpa [colBlock_apply, ← idxFin_def, hst] using this.symm
      · have hex : ∃ s' : Fin k, idxFin σ s = idxFin σ s' ∧ q ∉ (σ : Finset (Fin n)) :=
          ⟨s, rfl, hqσ⟩
        rw [dite_eq_left hex]
        have hs_eq : hex.choose = s :=
          (idxFin_eq_idxFin_iff σ hex.choose s).mp hex.choose_spec.1.symm
        rw [hs_eq]
  refine ⟨σ, G, B, hGdet, hBtri, hBdet, hmul, hcol, fun s q hq ↦ ?_⟩
  rw [hGM, Matrix.of_apply]
  exact hvgt s q hq

end ReversedRREF

/-! ### 2. Regularity Transfer under Field Base Change over a Perfect Field -/

section BaseChangeRegularity

/-- **Regularity invariance under field base change over a perfect field.**
Let `K` be a perfect field, `L / K` any field extension, and `A` a finite-type `K`-algebra. A prime
`q` of `A ⊗[K] L` lies in `TauCeti.Excellence.regularLocus (A ⊗[K] L)` if and only if its
contraction to `A` lies in `TauCeti.Excellence.regularLocus A`. -/
theorem mem_regularLocus_tensorProduct_field_iff
    {K : Type u} [Field K] [PerfectField K]
    {L : Type u} [Field L] [Algebra K L]
    {A : Type u} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (q : PrimeSpectrum (A ⊗[K] L)) :
    q ∈ TauCeti.Excellence.regularLocus (A ⊗[K] L) ↔
      PrimeSpectrum.comap
        (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L).toRingHom q ∈
        TauCeti.Excellence.regularLocus A := by
  let pA := PrimeSpectrum.comap
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L).toRingHom q
  constructor
  · intro hq
    have hflatL : Module.Flat A (A ⊗[K] L) := Module.Flat.baseChange K A L
    have : q.asIdeal.LiesOver pA.asIdeal := ⟨rfl⟩
    let := Localization.AtPrime.algebraOfLiesOver (A := A) (B := A ⊗[K] L) pA.asIdeal q.asIdeal
    have : IsLocalHom (algebraMap (Localization.AtPrime pA.asIdeal)
        (Localization.AtPrime q.asIdeal)) :=
      Localization.isLocalHom_localRingHom _ _ _ rfl
    have : Module.Flat (Localization.AtPrime pA.asIdeal) (Localization.AtPrime q.asIdeal) :=
      RingHom.flat_algebraMap_iff.mp
        (RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr hflatL) q.asIdeal pA.asIdeal
          rfl)
    have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      TauCeti.Excellence.mem_regularLocus.mp hq
    exact TauCeti.Excellence.mem_regularLocus.mpr
      (TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime q.asIdeal))
  · intro hA
    have : Algebra.FinitePresentation K A :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have hAs : pA ∈ Algebra.smoothLocus K A := by
      rwa [TauCeti.Excellence.smoothLocus_eq_regularLocus_of_perfectField K A]
    have : Algebra.IsSmoothAt K pA.asIdeal := hAs
    obtain ⟨f, hf, hSf⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K pA.asIdeal
    have : Algebra.Smooth L (L ⊗[K] Localization.Away f) :=
      Algebra.Smooth.baseChange K (Localization.Away f) L
    have hregLA : IsRegularRing (L ⊗[K] Localization.Away f) :=
      TauCeti.IsRegularRing.of_smooth (R := L)
    have hregProd : IsRegularRing (Localization.Away f ⊗[K] L) :=
      IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm K L (Localization.Away f)).toRingEquiv
    have hf_notMem : f ⊗ₜ[K] (1 : L) ∉ q.asIdeal := hf
    let mapAL : A ⊗[K] L →ₐ[K] Localization.Away f ⊗[K] L :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (Localization.Away f)) (AlgHom.id K L)
    have hf_unit : IsUnit (mapAL (f ⊗ₜ[K] (1 : L))) := by
      change IsUnit (algebraMap A (Localization.Away f) f ⊗ₜ[K] (1 : L))
      exact (IsLocalization.Away.algebraMap_isUnit f).map
        (Algebra.TensorProduct.includeLeft :
          Localization.Away f →ₐ[K] Localization.Away f ⊗[K] L).toRingHom
    let toProd : Localization.Away (f ⊗ₜ[K] (1 : L)) →ₐ[K] Localization.Away f ⊗[K] L :=
      IsLocalization.Away.liftAlgHom (f ⊗ₜ[K] (1 : L)) (f := mapAL) hf_unit
    let fromA : Localization.Away f →ₐ[K] Localization.Away (f ⊗ₜ[K] (1 : L)) :=
      IsLocalization.Away.liftAlgHom f
        (f := (IsScalarTower.toAlgHom K (A ⊗[K] L) (Localization.Away (f ⊗ₜ[K] (1 : L)))).comp
          Algebra.TensorProduct.includeLeft)
        (IsLocalization.Away.algebraMap_isUnit (f ⊗ₜ[K] (1 : L)))
    let fromL : L →ₐ[K] Localization.Away (f ⊗ₜ[K] (1 : L)) :=
      (IsScalarTower.toAlgHom K (A ⊗[K] L) (Localization.Away (f ⊗ₜ[K] (1 : L)))).comp
        Algebra.TensorProduct.includeRight
    let fromProd : Localization.Away f ⊗[K] L →ₐ[K] Localization.Away (f ⊗ₜ[K] (1 : L)) :=
      Algebra.TensorProduct.lift fromA fromL (fun _ _ ↦ Commute.all _ _)
    have hfromA : ∀ a : A, fromA (algebraMap A (Localization.Away f) a) =
        algebraMap (A ⊗[K] L) (Localization.Away (f ⊗ₜ[K] (1 : L))) (a ⊗ₜ[K] 1) := fun a ↦
      IsLocalization.Away.lift_eq f
        (IsLocalization.Away.algebraMap_isUnit (f ⊗ₜ[K] (1 : L))) a
    have htoProd : ∀ x : A ⊗[K] L, toProd (algebraMap (A ⊗[K] L)
        (Localization.Away (f ⊗ₜ[K] (1 : L))) x) = mapAL x := fun x ↦
      IsLocalization.Away.lift_eq (f ⊗ₜ[K] (1 : L)) hf_unit x
    let equiv : Localization.Away (f ⊗ₜ[K] (1 : L)) ≃ₐ[K] Localization.Away f ⊗[K] L :=
      AlgEquiv.ofAlgHom toProd fromProd
        (by
          apply Algebra.TensorProduct.ext
          · apply AlgHom.toRingHom_injective
            apply IsLocalization.ringHom_ext (Submonoid.powers f)
            have hc : (toProd.comp fromProd).comp (Algebra.TensorProduct.includeLeft.comp
                (IsScalarTower.toAlgHom K A (Localization.Away f))) =
                Algebra.TensorProduct.includeLeft.comp
                  (IsScalarTower.toAlgHom K A (Localization.Away f)) := by
              ext a
              simp [fromProd, hfromA, htoProd, mapAL]
            exact congrArg AlgHom.toRingHom hc
          · ext c
            simp [fromProd, fromL, htoProd, mapAL])
        (by
          apply AlgHom.toRingHom_injective
          apply IsLocalization.ringHom_ext (Submonoid.powers (f ⊗ₜ[K] (1 : L)))
          have hc : (fromProd.comp toProd).comp
              (IsScalarTower.toAlgHom K (A ⊗[K] L) (Localization.Away (f ⊗ₜ[K] (1 : L)))) =
              IsScalarTower.toAlgHom K (A ⊗[K] L) (Localization.Away (f ⊗ₜ[K] (1 : L))) := by
            apply Algebra.TensorProduct.ext
            · ext a
              simp [fromProd, hfromA, htoProd, mapAL]
            · ext c
              simp [fromProd, fromL, htoProd, mapAL]
          exact congrArg AlgHom.toRingHom hc)
    have : IsRegularRing (Localization.Away (f ⊗ₜ[K] (1 : L))) :=
      IsRegularRing.of_ringEquiv equiv.symm.toRingEquiv
    exact TauCeti.Excellence.basicOpen_subset_regularLocus_of_isRegularRing
      (f := f ⊗ₜ[K] (1 : L)) hf_notMem

/-- Regularity at the `L`-rational point of `A ⊗[K] L` induced by `φ : A →ₐ[K] L` equals
regularity at `ker φ` in `A`. -/
theorem mem_regularLocus_ker_tensorLift_iff
    {K : Type u} [Field K] [PerfectField K]
    {L : Type u} [Field L] [Algebra K L]
    {A : Type u} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (φ : A →ₐ[K] L) :
    let ψ : A ⊗[K] L →ₐ[K] L := Algebra.TensorProduct.lift φ (AlgHom.id K L)
      (fun _ _ ↦ Commute.all _ _)
    let q : PrimeSpectrum (A ⊗[K] L) :=
      PrimeSpectrum.comap ψ.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
    let p : PrimeSpectrum A :=
      PrimeSpectrum.comap φ.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
    q ∈ TauCeti.Excellence.regularLocus (A ⊗[K] L) ↔ p ∈ TauCeti.Excellence.regularLocus A := by
  intro ψ q p
  have hcomap : PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] L).toRingHom q = p := by
    apply PrimeSpectrum.ext
    ext a
    change ψ (a ⊗ₜ[K] 1) = 0 ↔ φ a = 0
    simp [ψ]
  rw [mem_regularLocus_tensorProduct_field_iff q, hcomap]

end BaseChangeRegularity

end Papers.arxiv_2112_08036
