module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.AugShapes
public import Papers.arxiv_2111_09250.MatrixBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered Graph Matrices and Product Expectation Factorization

Formalization of:

- `AugRibbon.weight` and `AugShape.orderedGraphMatrix`: unsymmetrized ordered-tuple graph matrix
  (`appendix-norm-bounds.tex:35-57`).
- `matOpNorm_subGraphMatrix_le_ordered`: deterministic operator-norm bridge
  `‖M_α‖ ≤ √(|U_α|! |V_α|!) ‖M_α^(ordered)‖` (`cor:epsilon-norm-bound` item 4,
  `psdness.tex:1502`).
- `bernoulliAverage_prod_factor`, `bernoulliAverage_pair_proper_bound`, and
  `quasiIndicator_multiset_convex_comb`: product expectation factorization and convex-combination
  expansion for quasi-missing-edge indicators.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Augmented ribbon weight and ordered graph matrices -/

/-- Scalar weight `χ_{E(R)}(ω) · 1_{\overline{F_miss}}(ω) · ∏_{S ∈ Q_quasi} q_S(ω)` of an
augmented ribbon `R` (`psdness.tex:542-548`). -/
@[expose]
noncomputable def AugRibbon.weight {n : ℕ} (p : ℝ) (R : AugRibbon n)
    (ω : NonDiagEdge n → Bool) : ℝ :=
  pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
    (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod

/-- Product formula for `AugRibbon.weight`. -/
theorem AugRibbon.weight_eq {n : ℕ} (p : ℝ) (R : AugRibbon n) (ω : NonDiagEdge n → Bool) :
    R.weight p ω = pBiasedCharMultiset p R.E ω * indSetIndicator R.F_miss ω *
      (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod := rfl

/-- Entry formula for `AugRibbon.subMatrix` in terms of `AugRibbon.weight`. -/
theorem AugRibbon.subMatrix_apply_eq {n d : ℕ} (p : ℝ) (R : AugRibbon n)
    (ω : NonDiagEdge n → Bool) (I J : SubsetsLe n d) :
    R.subMatrix d p ω I J = if I.1 = R.A ∧ J.1 = R.B then R.weight p ω else 0 := rfl

/-- Ordered-tuple graph matrix `M_α^(ordered)` indexed by injective boundary embeddings
`α.U ↪ Fin n` and `α.V ↪ Fin n` (`appendix-norm-bounds.tex:45-49`). -/
@[expose]
noncomputable def AugShape.orderedGraphMatrix (α : AugShape) (n : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (α.U ↪ Fin n) (α.V ↪ Fin n) ℝ := by
  classical
  exact Matrix.of fun fU fV ↦
    ∑ φ : Fin α.v ↪ Fin n,
      if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
        (α.embed φ).weight p ω
      else 0

/-- Entry evaluation formula for `AugShape.orderedGraphMatrix`. -/
theorem AugShape.orderedGraphMatrix_apply (α : AugShape) (n : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) (fU : α.U ↪ Fin n) (fV : α.V ↪ Fin n) :
    α.orderedGraphMatrix n p ω fU fV =
      ∑ φ : Fin α.v ↪ Fin n,
        @ite ℝ ((∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v))
          (Classical.propDecidable _) ((α.embed φ).weight p ω) 0 := by
  classical
  unfold AugShape.orderedGraphMatrix; rw [Matrix.of_apply]
  exact Finset.sum_congr rfl fun φ _ ↦ by
    by_cases h : (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) <;> simp [h]

/-- Boundary-forgetful matrix `P_B : SubsetsLe n d × (B ↪ Fin n)` sending an ordered tuple `f`
to its underlying unordered set `Finset.univ.map f`. -/
private noncomputable def forgetOrderMat {n d m : ℕ} (B : Finset (Fin m)) :
    Matrix (SubsetsLe n d) (B ↪ Fin n) ℝ := by
  classical
  exact Matrix.of fun I f ↦ if I.1 = Finset.univ.map f then 1 else 0

/-- Number of injective embeddings `f : B ↪ Fin n` whose image equals a given set `S`
is at most `B.card !`. -/
private lemma card_emb_with_image_le {n m : ℕ} (B : Finset (Fin m)) (S : Finset (Fin n)) :
    (Finset.univ.filter fun f : B ↪ Fin n ↦ Finset.univ.map f = S).card ≤ B.card.factorial := by
  classical
  by_cases hcard : B.card = S.card
  · have hEq : Fintype.card (B ≃ S) = B.card.factorial := by
      have e : B ≃ S := Fintype.equivOfCardEq (by simp [hcard])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl B) e.symm), Fintype.card_perm,
        Fintype.card_coe]
    rw [← hEq]
    let toEmb : (B ≃ S) → (B ↪ Fin n) := fun e ↦
      ⟨fun b ↦ (e b).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have hsurj : ∀ f ∈ Finset.univ.filter (fun f : B ↪ Fin n ↦ Finset.univ.map f = S),
        ∃ e : B ≃ S, toEmb e = f := by
      intro f hf
      have himg : Finset.univ.map f = S := (Finset.mem_filter.mp hf).2
      have hmem : ∀ b : B, f b ∈ S := fun b ↦ himg ▸ Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩
      let g : B → S := fun b ↦ ⟨f b, hmem b⟩
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr
          ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), by simp [hcard]⟩
      refine ⟨Equiv.ofBijective g hbij, ?_⟩
      ext b; rfl
    let back : {f : B ↪ Fin n // f ∈ Finset.univ.filter fun f ↦ Finset.univ.map f = S} →
        (B ≃ S) := fun ⟨f, hf⟩ ↦ Classical.choose (hsurj f hf)
    have hback_inj : Function.Injective back := fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ hEq ↦ by
      apply Subtype.ext; change f₁ = f₂
      rw [← Classical.choose_spec (hsurj f₁ h₁), ← Classical.choose_spec (hsurj f₂ h₂)]
      exact congrArg toEmb hEq
    have := Fintype.card_le_of_injective back hback_inj
    simpa only [Fintype.card_coe] using this
  · have hempty : Finset.univ.filter (fun f : B ↪ Fin n ↦ Finset.univ.map f = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ hEq
      have := congrArg Finset.card hEq
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_coe] at this
      exact hcard this
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Spectral norm bound `‖forgetOrderMat B‖ ≤ √(|B|!)`. -/
private lemma matOpNorm_forgetOrderMat_le {n d m : ℕ} (B : Finset (Fin m)) :
    matOpNorm (forgetOrderMat (n := n) (d := d) B) ≤ Real.sqrt (B.card.factorial : ℝ) := by
  classical
  rw [← matOpNorm_transpose]
  rw [matOpNorm_le_iff _ (Real.sqrt_nonneg _)]
  intro x
  have hsq : ‖Matrix.toEuclideanLin (forgetOrderMat (n := n) (d := d) B)ᵀ x‖ ^ 2 ≤
      (Real.sqrt (B.card.factorial : ℝ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
    have hentry : ∀ f : B ↪ Fin n,
        ‖(Matrix.toEuclideanLin (forgetOrderMat (n := n) (d := d) B)ᵀ x).ofLp f‖ ^ 2 =
        ∑ I : SubsetsLe n d, if I.1 = Finset.univ.map f then ‖x.ofLp I‖ ^ 2 else 0 := by
      intro f
      have hval : (Matrix.toEuclideanLin (forgetOrderMat (n := n) (d := d) B)ᵀ x).ofLp f =
          ∑ I : SubsetsLe n d, if I.1 = Finset.univ.map f then x.ofLp I else 0 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, forgetOrderMat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        split_ifs <;> ring
      rw [hval]
      by_cases hle : (Finset.univ.map f).card ≤ d
      · let I₀ : SubsetsLe n d := ⟨Finset.univ.map f, hle⟩
        have h1 : ∑ I : SubsetsLe n d, (if I.1 = Finset.univ.map f then x.ofLp I else 0) =
            x.ofLp I₀ := by
          rw [Finset.sum_eq_single I₀]
          · simp [I₀]
          · intro I _ hne
            have hne' : I.1 ≠ Finset.univ.map f := fun h ↦ hne (Subtype.ext h)
            exact ite_eq_right hne'
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ I : SubsetsLe n d,
            (if I.1 = Finset.univ.map f then ‖x.ofLp I‖ ^ 2 else 0) = ‖x.ofLp I₀‖ ^ 2 := by
          rw [Finset.sum_eq_single I₀]
          · simp [I₀]
          · intro I _ hne
            have hne' : I.1 ≠ Finset.univ.map f := fun h ↦ hne (Subtype.ext h)
            exact ite_eq_right hne'
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]
      · have hne_all : ∀ I : SubsetsLe n d, I.1 ≠ Finset.univ.map f := fun I h ↦ hle (h ▸ I.2)
        have h1 : ∑ I : SubsetsLe n d, (if I.1 = Finset.univ.map f then x.ofLp I else 0) = 0 :=
          Finset.sum_eq_zero fun I _ ↦ ite_eq_right (hne_all I)
        have h2 : ∑ I : SubsetsLe n d,
            (if I.1 = Finset.univ.map f then ‖x.ofLp I‖ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun I _ ↦ ite_eq_right (hne_all I)
        rw [h1, h2]; simp
    simp_rw [hentry]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    have hsum : ∑ f : B ↪ Fin n, (if I.1 = Finset.univ.map f then ‖x.ofLp I‖ ^ 2 else 0) =
        ((Finset.univ.filter fun f : B ↪ Fin n ↦ Finset.univ.map f = I.1).card : ℝ) *
          ‖x.ofLp I‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.filter fun f : B ↪ Fin n ↦ I.1 = Finset.univ.map f) =
          Finset.univ.filter fun f : B ↪ Fin n ↦ Finset.univ.map f = I.1 := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
      rw [hfeq]
    rw [hsum]
    have hcard : ((Finset.univ.filter fun f : B ↪ Fin n ↦ Finset.univ.map f = I.1).card : ℝ) ≤
        (B.card.factorial : ℝ) := by exact_mod_cast card_emb_with_image_le B I.1
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (forgetOrderMat (n := n) (d := d) B)ᵀ x),
    mul_nonneg (Real.sqrt_nonneg (B.card.factorial : ℝ)) (norm_nonneg x)]

/-- Exact factorization `M_α = P_U * M_α^(ordered) * P_Vᵀ`. -/
private lemma subGraphMatrix_eq_forgetOrder_mul_ordered (α : AugShape) (n d : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    α.subGraphMatrix n d p ω =
      forgetOrderMat (n := n) (d := d) α.U * α.orderedGraphMatrix n p ω *
        (forgetOrderMat (n := n) (d := d) α.V)ᵀ := by
  classical
  ext I J
  simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply, AugRibbon.subMatrix_apply_eq,
    Matrix.mul_apply, forgetOrderMat, AugShape.orderedGraphMatrix,
    Matrix.transpose_apply, Matrix.of_apply]
  have hRHS :
      ∑ fV : α.V ↪ Fin n,
        (∑ fU : α.U ↪ Fin n,
          (if I.1 = Finset.univ.map fU then (1 : ℝ) else 0) *
          (∑ φ : Fin α.v ↪ Fin n,
            if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
              (α.embed φ).weight p ω else 0)) *
        (if J.1 = Finset.univ.map fV then (1 : ℝ) else 0) =
      ∑ φ : Fin α.v ↪ Fin n,
        ∑ fU : α.U ↪ Fin n, ∑ fV : α.V ↪ Fin n,
          (if I.1 = Finset.univ.map fU then (1 : ℝ) else 0) *
          (if J.1 = Finset.univ.map fV then (1 : ℝ) else 0) *
          (if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
            (α.embed φ).weight p ω else 0) := by
    calc _
        = ∑ fV : α.V ↪ Fin n, ∑ fU : α.U ↪ Fin n, ∑ φ : Fin α.v ↪ Fin n,
            (if I.1 = Finset.univ.map fU then (1 : ℝ) else 0) *
            (if J.1 = Finset.univ.map fV then (1 : ℝ) else 0) *
            (if (∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v) then
              (α.embed φ).weight p ω else 0) := by
          refine Finset.sum_congr rfl fun fV _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun fU _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun φ _ ↦ by ring
      _ = ∑ fU : α.U ↪ Fin n, ∑ fV : α.V ↪ Fin n, ∑ φ : Fin α.v ↪ Fin n, _ := Finset.sum_comm
      _ = ∑ fU : α.U ↪ Fin n, ∑ φ : Fin α.v ↪ Fin n, ∑ fV : α.V ↪ Fin n, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hRHS]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  let fU₀ : α.U ↪ Fin n := ⟨fun u ↦ φ u.1, fun _ _ h ↦ Subtype.ext (φ.injective h)⟩
  let fV₀ : α.V ↪ Fin n := ⟨fun v ↦ φ v.1, fun _ _ h ↦ Subtype.ext (φ.injective h)⟩
  have hmapU : Finset.univ.map fU₀ = α.U.map φ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, h, hx⟩ ↦ ⟨a, h, hx⟩, fun ⟨a, h, hx⟩ ↦ ⟨a, h, hx⟩⟩
  have hmapV : Finset.univ.map fV₀ = α.V.map φ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨a, h, hx⟩ ↦ ⟨a, h, hx⟩, fun ⟨a, h, hx⟩ ↦ ⟨a, h, hx⟩⟩
  rw [Finset.sum_eq_single fU₀]
  · rw [Finset.sum_eq_single fV₀]
    · have hcond : (∀ u : α.U, φ u.1 = fU₀ u) ∧ (∀ v : α.V, φ v.1 = fV₀ v) :=
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hmapU, hmapV, ite_eq_left hcond]
      by_cases hI : I.1 = α.U.map φ <;> by_cases hJ : J.1 = α.V.map φ <;>
        simp [hI, hJ]
    · intro fV _ hne
      have hnot : ¬ ((∀ u : α.U, φ u.1 = fU₀ u) ∧ (∀ v : α.V, φ v.1 = fV v)) := fun h ↦
        hne (Function.Embedding.ext fun v ↦ (h.2 v).symm)
      rw [ite_eq_right hnot, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro fU _ hne
    refine Finset.sum_eq_zero fun fV _ ↦ ?_
    have hnot : ¬ ((∀ u : α.U, φ u.1 = fU u) ∧ (∀ v : α.V, φ v.1 = fV v)) := fun h ↦
      hne (Function.Embedding.ext fun u ↦ (h.1 u).symm)
    rw [ite_eq_right hnot, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Deterministic ordered-to-set operator-norm bridge** (`cor:epsilon-norm-bound` item 4,
`psdness.tex:1502`): for EVERY augmented shape `α`, graph `ω`, and parameters `n, d, p`,
`‖M_α‖ ≤ √(|U_α|! |V_α|!) ‖M_α^(ordered)‖`. -/
theorem matOpNorm_subGraphMatrix_le_ordered (α : AugShape) (n d : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    matOpNorm (α.subGraphMatrix n d p ω) ≤
      Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
        matOpNorm (α.orderedGraphMatrix n p ω) := by
  classical
  rw [subGraphMatrix_eq_forgetOrder_mul_ordered α n d p ω]
  have hL := matOpNorm_forgetOrderMat_le (n := n) (d := d) α.U
  have hR : matOpNorm (forgetOrderMat (n := n) (d := d) α.V)ᵀ ≤
      Real.sqrt (α.V.card.factorial : ℝ) := by
    rw [matOpNorm_transpose]; exact matOpNorm_forgetOrderMat_le α.V
  calc matOpNorm (forgetOrderMat α.U * α.orderedGraphMatrix n p ω * (forgetOrderMat α.V)ᵀ)
      ≤ matOpNorm (forgetOrderMat α.U * α.orderedGraphMatrix n p ω) *
          matOpNorm (forgetOrderMat α.V)ᵀ := matOpNorm_mul_le _ _
    _ ≤ (matOpNorm (forgetOrderMat α.U) * matOpNorm (α.orderedGraphMatrix n p ω)) *
          matOpNorm (forgetOrderMat α.V)ᵀ :=
        mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
    _ ≤ (Real.sqrt (α.U.card.factorial : ℝ) * matOpNorm (α.orderedGraphMatrix n p ω)) *
          Real.sqrt (α.V.card.factorial : ℝ) := by
        have h1 : matOpNorm (forgetOrderMat α.U) * matOpNorm (α.orderedGraphMatrix n p ω) ≤
            Real.sqrt (α.U.card.factorial : ℝ) * matOpNorm (α.orderedGraphMatrix n p ω) :=
          mul_le_mul_of_nonneg_right hL (matOpNorm_nonneg _)
        exact mul_le_mul h1 hR (matOpNorm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (matOpNorm_nonneg _))
    _ = (Real.sqrt (α.U.card.factorial : ℝ) * Real.sqrt (α.V.card.factorial : ℝ)) *
          matOpNorm (α.orderedGraphMatrix n p ω) := by ring
    _ = Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
          matOpNorm (α.orderedGraphMatrix n p ω) := by
        rw [← Real.sqrt_mul (by positivity), Nat.cast_mul]

/-! ### Coordinatewise expectation factorization under `bernoulliAverage` -/

/-- Under `Cslib.BitString.bernoulliAverage`, the expectation of any product function
`∏ e, f e (ω e)` factorizes as `∏ e, ((1 - p) * f e false + p * f e true)`. -/
theorem bernoulliAverage_prod_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : ι → Bool → ℝ) :
    Cslib.BitString.bernoulliAverage p (fun ω : ι → Bool ↦ ∏ e : ι, f e (ω e)) =
      ∏ e : ι, ((1 - p) * f e false + p * f e true) := by
  unfold Cslib.BitString.bernoulliAverage Cslib.BitString.bernoulliWeight
  have h1 : ∀ ω : ι → Bool,
      (∏ i : ι, if ω i = true then p else 1 - p) * (∏ e : ι, f e (ω e)) =
      ∏ e : ι, (if ω e = true then p else 1 - p) * f e (ω e) := fun ω ↦ by
    rw [← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Fintype.prod_sum (fun (e : ι) (b : Bool) ↦ (if b = true then p else 1 - p) * f e b)
  rw [← h2]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- Single-coordinate expectation bound for products of two characters and two missing-edge
indicators: for all `0 < p < 1`,
`|(1 - p) * g false + p * g true| ≤ 1`, and it vanishes when `c₁ + c₂ = 1` and `m₁ = m₂ = false`. -/
private lemma single_edge_frob_expect {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (e1 e2 f1 f2 : Bool) :
    let g : Bool → ℝ := fun b ↦
      (if e1 then pBiasedChar p b else 1) * (if f1 then (if b then 0 else 1) else 1) *
      (if e2 then pBiasedChar p b else 1) * (if f2 then (if b then 0 else 1) else 1)
    |(1 - p) * g false + p * g true| ≤ 1 ∧
    (e1 ≠ e2 → f1 = false → f2 = false → (1 - p) * g false + p * g true = 0) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  intro g
  have hchi0 : (1 - p) * pBiasedChar p false + p * pBiasedChar p true = 0 :=
    pBiasedChar_expect_zero hp0 hp1
  have hchi2 : (1 - p) * (pBiasedChar p false) ^ 2 + p * (pBiasedChar p true) ^ 2 = 1 :=
    pBiasedChar_sq_expect_one hp0 hp1
  have hcf : (1 - p) * pBiasedChar p false = Real.sqrt (p * (1 - p)) := by
    rw [pBiasedChar_false]
    calc (1 - p) * Real.sqrt (p / (1 - p))
        = Real.sqrt ((1 - p) ^ 2) * Real.sqrt (p / (1 - p)) := by rw [Real.sqrt_sq h1p.le]
      _ = Real.sqrt ((1 - p) ^ 2 * (p / (1 - p))) := by rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (p * (1 - p)) := by congr 1; field_simp [h1p.ne']
  have hcf_le : Real.sqrt (p * (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hcf2 : (1 - p) * (pBiasedChar p false) ^ 2 = p := by
    rw [pBiasedChar_false, Real.sq_sqrt (div_nonneg hp0.le h1p.le)]
    field_simp [h1p.ne']
  constructor
  · cases e1 <;> cases e2 <;> cases f1 <;> cases f2
    all_goals dsimp only [g]
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, mul_zero, zero_mul,
      add_zero]
    · rw [show (1 - p) + p = 1 by ring]; norm_num
    · rw [abs_of_nonneg h1p.le]; linarith
    · rw [abs_of_nonneg h1p.le]; linarith
    · rw [abs_of_nonneg h1p.le]; linarith
    · rw [hchi0, abs_zero]; norm_num
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · rw [hchi0, abs_zero]; norm_num
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · rw [hcf, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hcf_le
    · have : (1 - p) * (pBiasedChar p false * pBiasedChar p false) +
          p * (pBiasedChar p true * pBiasedChar p true) = 1 := by
        simpa only [sq] using hchi2
      rw [this, abs_one]
    · have : (1 - p) * (pBiasedChar p false * pBiasedChar p false) = p := by
        simpa only [sq] using hcf2
      rw [this, abs_of_nonneg hp0.le]; linarith
    · have : (1 - p) * (pBiasedChar p false * pBiasedChar p false) = p := by
        simpa only [sq] using hcf2
      rw [this, abs_of_nonneg hp0.le]; linarith
    · have : (1 - p) * (pBiasedChar p false * pBiasedChar p false) = p := by
        simpa only [sq] using hcf2
      rw [this, abs_of_nonneg hp0.le]; linarith
  · intro hne hf1 hf2
    subst hf1; subst hf2
    cases e1 <;> cases e2
    · exact (hne rfl).elim
    · dsimp only [g]; simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] using hchi0
    · dsimp only [g]; simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] using hchi0
    · exact (hne rfl).elim

/-- Pairwise expectation bound for proper augmented ribbons with `Q_quasi = 0`:
for all `0 < p < 1`,
1. `|E[χ_{E₁} 1_{\overline{F₁}} χ_{E₂} 1_{\overline{F₂}}]| ≤ 1`;
2. if there exists `e ∈ (E₁ \ E₂) \ (F₁ ∪ F₂)` or `e ∈ (E₂ \ E₁) \ (F₁ ∪ F₂)`, the expectation
   equals `0`. -/
theorem bernoulliAverage_pair_proper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E₁ F₁ E₂ F₂ : Finset ι) :
    |Cslib.BitString.bernoulliAverage p (fun ω ↦
        pBiasedCharSet p E₁ ω * indSetIndicator F₁ ω *
        (pBiasedCharSet p E₂ ω * indSetIndicator F₂ ω))| ≤ 1 ∧
    ((∃ e, ((e ∈ E₁ ∧ e ∉ E₂) ∨ (e ∈ E₂ ∧ e ∉ E₁)) ∧ e ∉ F₁ ∧ e ∉ F₂) →
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        pBiasedCharSet p E₁ ω * indSetIndicator F₁ ω *
        (pBiasedCharSet p E₂ ω * indSetIndicator F₂ ω)) = 0) := by
  let g : ι → Bool → ℝ := fun e b ↦
    (if decide (e ∈ E₁) then pBiasedChar p b else 1) *
    (if decide (e ∈ F₁) then (if b then 0 else 1) else 1) *
    (if decide (e ∈ E₂) then pBiasedChar p b else 1) *
    (if decide (e ∈ F₂) then (if b then 0 else 1) else 1)
  have hfn : ∀ ω : ι → Bool,
      pBiasedCharSet p E₁ ω * indSetIndicator F₁ ω *
        (pBiasedCharSet p E₂ ω * indSetIndicator F₂ ω) = ∏ e : ι, g e (ω e) := fun ω ↦ by
    have hE : ∀ H : Finset ι, pBiasedCharSet p H ω =
        ∏ e : ι, if decide (e ∈ H) then pBiasedChar p (ω e) else 1 := fun H ↦ by
      rw [pBiasedCharSet_eq_prod, ← Finset.prod_filter]
      congr 1; ext e; simp
    have hF : ∀ H : Finset ι, indSetIndicator H ω =
        ∏ e : ι, if decide (e ∈ H) then (if ω e then 0 else 1) else 1 := fun H ↦ by
      rw [indSetIndicator_eq_prod]
      symm
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl
    rw [hE E₁, hF F₁, hE E₂, hF F₂]
    simp only [g, Finset.prod_mul_distrib]
    ring
  simp_rw [hfn, bernoulliAverage_prod_factor]
  constructor
  · rw [Finset.abs_prod]
    calc ∏ e : ι, |(1 - p) * g e false + p * g e true|
        ≤ ∏ _e : ι, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun e _ ↦ (single_edge_frob_expect hp0 hp1 _ _ _ _).1)
      _ = 1 := by simp
  · rintro ⟨e, hsym, hf1, hf2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    have hne : decide (e ∈ E₁) ≠ decide (e ∈ E₂) := by
      rcases hsym with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]
    exact (single_edge_frob_expect hp0 hp1 _ _ _ _).2 hne (by simp [hf1]) (by simp [hf2])


/-- Convex-combination expansion of a multiset product of quasi-missing-edge indicators
`∏_{S ∈ Q} quasiIndicator p S ω = ∑_H w_H * indSetIndicator H ω` with `w_H ≥ 0` and `∑ w_H ≤ 1`. -/
theorem quasiIndicator_multiset_convex_comb {ι : Type*}
    {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (Q : Multiset (Finset ι)) :
    ∃ (κ : Finset (Finset ι)) (w : Finset ι → ℝ),
      (∀ H ∈ κ, 0 ≤ w H) ∧
      (∑ H ∈ κ, w H ≤ 1) ∧
      (∀ H ∈ κ, ∀ e ∈ H, ∃ S ∈ Q, e ∈ S) ∧
      (∀ ω : ι → Bool,
        (Q.map fun S ↦ quasiIndicator p S ω).prod =
          ∑ H ∈ κ, w H * indSetIndicator H ω) := by
  classical
  have hp1 : p < 1 := by linarith
  induction Q using Multiset.induction_on with
  | empty =>
    refine ⟨{∅}, fun _ ↦ 1, fun _ _ ↦ by norm_num, by simp,
      fun H hH e he ↦ by simp only [Finset.mem_singleton] at hH; subst hH; simp at he,
      fun ω ↦ by
        simp only [Multiset.map_zero, Multiset.prod_zero, Finset.sum_singleton, one_mul,
          indSetIndicator_eq_ite, Finset.notMem_empty, false_implies, implies_true, ↓reduceIte]⟩
  | cons S Q' ih =>
    obtain ⟨κ', w', hw'_nn, hw'_sum, hw'_sub, hw'_eq⟩ := ih
    let wS : Finset ι → ℝ := fun E' ↦
      (1 - p) ^ (S.card + 1) *
        (((S.card + 1 : ℕ) * Nat.choose S.card E'.card : ℕ) : ℝ)⁻¹ * (1 / (1 - p)) ^ E'.card
    have hwS := quasiIndicator_weights_nonneg_and_sum_le_one hp0.le hp1 S
    have hwS_nn : ∀ T ∈ S.powerset, 0 ≤ wS T := hwS.1
    have hwS_sum : ∑ T ∈ S.powerset, wS T ≤ 1 := hwS.2
    have hwS_eq : ∀ ω, quasiIndicator p S ω = ∑ T ∈ S.powerset, wS T * indSetIndicator T ω :=
      fun ω ↦ quasiIndicator_eq_sum p S ω
    let κ : Finset (Finset ι) := (S.powerset ×ˢ κ').image fun p ↦ p.1 ∪ p.2
    let w : Finset ι → ℝ := fun H ↦
      ∑ p ∈ (S.powerset ×ˢ κ').filter (fun p ↦ p.1 ∪ p.2 = H), wS p.1 * w' p.2
    refine ⟨κ, w, ?_, ?_, ?_, ?_⟩
    · intro H _
      exact Finset.sum_nonneg fun p hp ↦
        mul_nonneg (hwS_nn p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (hw'_nn p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
    · have hsum : ∑ H ∈ κ, w H = ∑ p ∈ S.powerset ×ˢ κ', wS p.1 * w' p.2 :=
        Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ Finset.mem_image_of_mem _ hp) _
      rw [hsum, Finset.sum_product, ← Finset.sum_mul_sum]
      calc (∑ T ∈ S.powerset, wS T) * (∑ H' ∈ κ', w' H')
          ≤ 1 * 1 := mul_le_mul hwS_sum hw'_sum (Finset.sum_nonneg hw'_nn) (by norm_num)
        _ = 1 := mul_one 1
    · intro H hH e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      rcases Finset.mem_union.mp he with he1 | he2
      · exact ⟨S, Multiset.mem_cons_self S Q', (Finset.mem_powerset.mp hp1) he1⟩
      · obtain ⟨T, hTQ, heT⟩ := hw'_sub p.2 hp2 e he2
        exact ⟨T, Multiset.mem_cons_of_mem hTQ, heT⟩
    · intro ω
      rw [Multiset.map_cons, Multiset.prod_cons, hwS_eq ω, hw'_eq ω, Finset.sum_mul_sum,
        ← Finset.sum_product']
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S.powerset ×ˢ κ') (t := κ)
        (g := fun p ↦ p.1 ∪ p.2) (fun _ hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ (wS p.1 * indSetIndicator p.1 ω) * (w' p.2 * indSetIndicator p.2 ω))
      rw [← hfib]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hU : p.1 ∪ p.2 = H := (Finset.mem_filter.mp hp).2
      have hind : indSetIndicator p.1 ω * indSetIndicator p.2 ω = indSetIndicator H ω := by
        rw [← hU, indSetIndicator_eq_ite, indSetIndicator_eq_ite, indSetIndicator_eq_ite]
        by_cases h1 : ∀ e ∈ p.1, ω e = false <;> by_cases h2 : ∀ e ∈ p.2, ω e = false
        · have h12 : ∀ e ∈ p.1 ∪ p.2, ω e = false := fun e he ↦
            (Finset.mem_union.mp he).elim (h1 e) (h2 e)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, mul_one]
        · have h12 : ¬ ∀ e ∈ p.1 ∪ p.2, ω e = false := fun h ↦
            h2 fun e he ↦ h e (Finset.mem_union_right _ he)
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12, mul_zero]
        · have h12 : ¬ ∀ e ∈ p.1 ∪ p.2, ω e = false := fun h ↦
            h1 fun e he ↦ h e (Finset.mem_union_left _ he)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12, zero_mul]
        · have h12 : ¬ ∀ e ∈ p.1 ∪ p.2, ω e = false := fun h ↦
            h1 fun e he ↦ h e (Finset.mem_union_left _ he)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, zero_mul]
      calc (wS p.1 * indSetIndicator p.1 ω) * (w' p.2 * indSetIndicator p.2 ω)
          = (wS p.1 * w' p.2) * (indSetIndicator p.1 ω * indSetIndicator p.2 ω) := by ring
        _ = (wS p.1 * w' p.2) * indSetIndicator H ω := by rw [hind]

end Papers.arxiv_2111_09250
