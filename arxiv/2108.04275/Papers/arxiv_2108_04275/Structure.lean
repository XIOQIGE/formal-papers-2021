module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Solé, "The covering radius of
   permutation designs", arXiv:2108.04275, https://arxiv.org/abs/2108.04275. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Papers.arxiv_2108_04275.Defs

/-!
# Structure Theorems for Permutation Designs

This module establishes the foundational moment identities, point-to-design distance transfer, and
structure theorems for permutation $t$-designs in `Equiv.Perm α`:

1. **Ambient falling-factorial and low-degree moment computations**: via Burnside's lemma on
   embeddings `Fin k ↪ α`, the symmetric-group expectation of the $k$-th falling factorial of fixed
   points equals $1$ for $k \le |\alpha|$ (`Equiv.Perm.avg_descFactorial_fixedPointCount`), yielding
   the ambient expectations `Equiv.Perm.permSpaceInner_one_X_of_pos` and
   `Equiv.Perm.permSpaceInner_one_X_sub_one_sq_of_two_le`.
2. **Point-to-design distance transfer (`T = P` via Frobenius trace)**: for any permutation
   $t$-design $D$, averaging the $t$-tuple permutation matrices over $D$ equals the uniform average
   over `Perm α` (proved via $\mathrm{tr}((T - P)^T (T - P)) = 0$), yielding
   `Equiv.Perm.sum_fixedPointCount_pow_eq_of_isPermDesign` and
   `Equiv.Perm.sum_eval_permDist_eq_permSpaceInner`.
3. **Subgroup characterization**: a subgroup `G : Subgroup (Perm α)` is a permutation $t$-design
   (for `t ≤ Fintype.card α`) if and only if `G` acts $t$-transitively on `α`
   (`Equiv.Perm.isPermDesign_of_isMultiplyPretransitive`,
   `Equiv.Perm.isMultiplyPretransitive_of_isPermDesign`,
   `Equiv.Perm.isPermDesign_subgroup_iff_isMultiplyPretransitive`).
4. **$1$-design characterization and maximal-distance codes**: characterization of permutation
   $1$-designs via the mean distance (`Equiv.Perm.isPermDesign_one_iff`), distance frequencies of
   $|\alpha|$ pairwise maximally distant permutations
   (`Equiv.Perm.permFreq_of_card_eq_of_pairwise_permDist_eq`), and the resulting $1$-design
   criterion (`Equiv.Perm.isPermDesign_one_of_card_eq_of_pairwise_permDist_eq`).
5. **Non-vacuity check**: `Equiv.Perm.structure_witness_alternating_fin_four` verifies that
   `alternatingGroup (Fin 4)` is a permutation $2$-design.

## Main declarations

- `Equiv.Perm.avg_descFactorial_fixedPointCount`
- `Equiv.Perm.permSpaceInner_one_X_of_pos`
- `Equiv.Perm.permSpaceInner_one_X_sub_one_sq_of_two_le`
- `Equiv.Perm.sum_fixedPointCount_pow_eq_of_isPermDesign`
- `Equiv.Perm.sum_eval_permDist_eq_permSpaceInner`
- `Equiv.Perm.isPermDesign_of_isMultiplyPretransitive`
- `Equiv.Perm.isMultiplyPretransitive_of_isPermDesign`
- `Equiv.Perm.isPermDesign_subgroup_iff_isMultiplyPretransitive`
- `Equiv.Perm.isPermDesign_one_iff`
- `Equiv.Perm.permFreq_of_card_eq_of_pairwise_permDist_eq`
- `Equiv.Perm.isPermDesign_one_of_card_eq_of_pairwise_permDist_eq`
- `Equiv.Perm.structure_witness_alternating_fin_four`

## Source correspondence

- `main.tex` (Section 3, lines 241–250: Theorem 1 and Lemma 2
  `\label{oned}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_04275

open Equiv (Perm)
open Equiv.Perm
open scoped Matrix Polynomial

section AmbientMoments

section OrbitCount

variable {α : Type*} [Fintype α]

private lemma card_orbits_embedding_eq_one {G : Type*} [Group G] [MulAction G α]
    {k : ℕ} (hmt : MulAction.IsMultiplyPretransitive G α k) (hk : k ≤ Fintype.card α)
    [Fintype (Quotient (MulAction.orbitRel G (Fin k ↪ α)))] :
    Fintype.card (Quotient (MulAction.orbitRel G (Fin k ↪ α))) = 1 := by
  have hne : Nonempty (Fin k ↪ α) :=
    ⟨(Fin.castLEEmb hk).trans (Fintype.equivFin α).symm.toEmbedding⟩
  have hpre : MulAction.IsPretransitive G (Fin k ↪ α) := hmt
  obtain ⟨huniq⟩ := (MulAction.pretransitive_iff_unique_quotient_of_nonempty G (Fin k ↪ α)).mp hpre
  exact @Fintype.card_unique _ huniq _

end OrbitCount

section Decidable

variable {α : Type*} [Fintype α] [DecidableEq α]

private def fixedByEmbeddingEquiv (k : ℕ) (σ : Perm α) :
    MulAction.fixedBy (Fin k ↪ α) σ ≃ (Fin k ↪ σ.fixedPointFinset) where
  toFun x :=
    ⟨fun i ↦ ⟨x.1 i, by
      rw [mem_fixedPointFinset_iff]
      have h := DFunLike.congr_fun x.2 i
      simpa [smul_apply, Equiv.Perm.smul_def] using h⟩,
      fun _ _ h ↦ x.1.injective (congrArg Subtype.val h)⟩
  invFun y :=
    ⟨⟨fun i ↦ (y i).1, fun _ _ h ↦ y.injective (Subtype.ext h)⟩, by
      rw [MulAction.mem_fixedBy]
      ext i
      exact mem_fixedPointFinset_iff.mp (y i).2⟩
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl

private lemma card_fixedBy_embedding_eq (k : ℕ) (σ : Perm α) :
    Fintype.card (MulAction.fixedBy (Fin k ↪ α) σ) = σ.fixedPointCount.descFactorial k := by
  classical
  rw [Fintype.card_congr (fixedByEmbeddingEquiv k σ), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_coe, fixedPointCount_def]

/-- For any `k ≤ Fintype.card α`, the uniform average of the `k`-th falling factorial of
`σ.fixedPointCount` over `Perm α` equals `1`. -/
theorem avg_descFactorial_fixedPointCount {k : ℕ} (hk : k ≤ Fintype.card α) :
    ((Fintype.card α).factorial : ℝ)⁻¹ *
        ∑ σ : Perm α, (σ.fixedPointCount.descFactorial k : ℝ) = 1 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perm α) (Fin k ↪ α)
  rw [card_orbits_embedding_eq_one (isMultiplyPretransitive α k) hk, one_mul,
    Fintype.card_perm] at hburn
  have hsum : ∑ σ : Perm α, σ.fixedPointCount.descFactorial k = (Fintype.card α).factorial := by
    simpa only [card_fixedBy_embedding_eq] using hburn
  have hfac : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  rw [← Nat.cast_sum, hsum, inv_mul_cancel₀ hfac]

end Decidable

section CardOnly

variable {α : Type*} [Fintype α]

/-- When `1 ≤ Fintype.card α`, the ambient expectation `permSpaceInner (Fintype.card α) 1 X`
equals `Fintype.card α - 1`. -/
theorem permSpaceInner_one_X_of_pos (hn : 1 ≤ Fintype.card α) :
    permSpaceInner (Fintype.card α) 1 Polynomial.X = (Fintype.card α : ℝ) - 1 := by
  classical
  rw [permSpaceInner_eq_perm_avg]
  have hterm : ∀ σ : Perm α,
      Polynomial.X.eval ((Fintype.card α - σ.fixedPointCount : ℕ) : ℝ) =
        (Fintype.card α : ℝ) - (σ.fixedPointCount : ℝ) := by
    intro σ
    rw [Polynomial.eval_X, Nat.cast_sub σ.fixedPointCount_le_card]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    nsmul_eq_mul, mul_sub]
  have hfac : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  have h1 := avg_descFactorial_fixedPointCount (α := α) (k := 1) hn
  simp only [Nat.descFactorial_one] at h1
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul, h1]

/-- When `2 ≤ Fintype.card α`, the ambient expectation
`permSpaceInner (Fintype.card α) 1 ((X - C (|α| - 1)) ^ 2)` equals `1`. -/
theorem permSpaceInner_one_X_sub_one_sq_of_two_le (hn : 2 ≤ Fintype.card α) :
    permSpaceInner (Fintype.card α) 1
        ((Polynomial.X - Polynomial.C ((Fintype.card α : ℝ) - 1)) ^ 2) = 1 := by
  classical
  rw [permSpaceInner_eq_perm_avg]
  have hterm : ∀ σ : Perm α,
      ((Polynomial.X - Polynomial.C ((Fintype.card α : ℝ) - 1)) ^ 2).eval
          ((Fintype.card α - σ.fixedPointCount : ℕ) : ℝ) =
        (σ.fixedPointCount.descFactorial 2 : ℝ) - (σ.fixedPointCount.descFactorial 1 : ℝ) + 1 := by
    intro σ
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_sub σ.fixedPointCount_le_card]
    have hdesc2 : (σ.fixedPointCount.descFactorial 2 : ℝ) =
        (σ.fixedPointCount : ℝ) * ((σ.fixedPointCount : ℝ) - 1) := by
      rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_succ_right,
        descPochhammer_one, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_one]
    rw [hdesc2, Nat.descFactorial_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one, mul_add, mul_sub]
  have hfac : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  have h1 := avg_descFactorial_fixedPointCount (α := α) (k := 1) (le_trans (by decide : 1 ≤ 2) hn)
  have h2 := avg_descFactorial_fixedPointCount (α := α) (k := 2) hn
  rw [h2, h1, inv_mul_cancel₀ hfac]
  norm_num

end CardOnly

end AmbientMoments

section MomentTransfer

section TupleMat

variable {α : Type*} [DecidableEq α]

private noncomputable def permTupleMat (t : ℕ) (g : Perm α) :
    Matrix (Fin t → α) (Fin t → α) ℝ :=
  Matrix.of fun u v ↦ if (fun k ↦ g (v k)) = u then 1 else 0

private lemma permTupleMat_transpose (t : ℕ) (g : Perm α) :
    (permTupleMat t g)ᵀ = permTupleMat t g⁻¹ := by
  ext u v
  simp only [permTupleMat, Matrix.transpose_apply, Matrix.of_apply]
  have heq : ((fun k ↦ g (u k)) = v) ↔ ((fun k ↦ g⁻¹ (v k)) = u) := by
    constructor
    · intro h
      ext k
      have hk := congrFun h k
      simp [← hk]
    · intro h
      ext k
      have hk := congrFun h k
      simp [← hk]
  simp only [heq]

end TupleMat

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma permTupleMat_mul (t : ℕ) (g h : Perm α) :
    permTupleMat t g * permTupleMat t h = permTupleMat t (g * h) := by
  ext u v
  simp only [permTupleMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Perm.mul_apply]
  by_cases hgh : (fun k ↦ g (h (v k))) = u <;> simp [hgh]

private lemma trace_permTupleMat (t : ℕ) (g : Perm α) :
    Matrix.trace (permTupleMat t g) = (g.fixedPointCount : ℝ) ^ t := by
  rw [Matrix.trace]
  have hdiag : ∀ u : Fin t → α,
      Matrix.diag (permTupleMat t g) u =
        if (∀ k, u k ∈ g.fixedPointFinset) then 1 else 0 := by
    intro u
    simp only [Matrix.diag_apply, permTupleMat, Matrix.of_apply, mem_fixedPointFinset_iff,
      funext_iff]
  simp_rw [hdiag, Finset.sum_boole]
  let e : {u : Fin t → α // ∀ k, u k ∈ g.fixedPointFinset} ≃ (Fin t → g.fixedPointFinset) :=
    { toFun := fun ⟨u, hu⟩ k ↦ ⟨u k, hu k⟩
      invFun := fun f ↦ ⟨fun k ↦ (f k).1, fun k ↦ (f k).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun u : Fin t → α ↦ ∀ k, u k ∈ g.fixedPointFinset).card =
      g.fixedPointCount ^ t := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, fixedPointCount_def]
  rw [hcard, Nat.cast_pow]

private lemma matrix_eq_zero_of_trace_transpose_mul_self {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : Matrix.trace (Aᵀ * A) = 0) : A = 0 := by
  rw [Matrix.trace] at hA
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hA
  have hcol : ∀ j : ι, ∑ i : ι, A i j ^ 2 = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _).mp hA j (Finset.mem_univ j)
  ext i j
  have hent := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg (A k j)).mp (hcol j) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hent

private lemma design_avg_eq_permInner (D : Set (Perm α)) (f : ℝ[X]) :
    ((Set.ncard D : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ (Set.toFinite D).toFinset, ∑ y ∈ (Set.toFinite D).toFinset,
          f.eval (permDist x y : ℝ) =
      permInner D 1 f := by
  let S : Finset (Perm α × Perm α) := (Set.toFinite D).toFinset ×ˢ (Set.toFinite D).toFinset
  have hS_prod : ∑ x ∈ (Set.toFinite D).toFinset, ∑ y ∈ (Set.toFinite D).toFinset,
        f.eval (permDist x y : ℝ) =
      ∑ p ∈ S, f.eval (permDist p.1 p.2 : ℝ) := by
    rw [← Finset.sum_product']
  have hmap : Set.MapsTo (fun p : Perm α × Perm α ↦ permDist p.1 p.2)
      S (Finset.range (Fintype.card α + 1)) := by
    intro p _
    exact Finset.mem_range_succ_iff.mpr (permDist_le_card p.1 p.2)
  rw [hS_prod, ← Finset.sum_fiberwise_of_maps_to hmap, permInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : (S.filter fun p ↦ permDist p.1 p.2 = j).card =
      Set.ncard {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = j} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [S, and_assoc]
  have heq : ∑ p ∈ S.filter (fun p ↦ permDist p.1 p.2 = j), f.eval (permDist p.1 p.2 : ℝ) =
      ((S.filter (fun p ↦ permDist p.1 p.2 = j)).card : ℝ) * f.eval (j : ℝ) := by
    have hcongr : ∑ p ∈ S.filter (fun p ↦ permDist p.1 p.2 = j), f.eval (permDist p.1 p.2 : ℝ) =
        ∑ _p ∈ S.filter (fun p ↦ permDist p.1 p.2 = j), f.eval (j : ℝ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [heq, hfib, permFreq_def, Polynomial.eval_one, mul_one]
  ring

private lemma design_avg_tupleMat_eq {D : Set (Perm α)} {t : ℕ} (hD : IsPermDesign D t) :
    (Set.ncard D : ℝ)⁻¹ • ∑ x ∈ (Set.toFinite D).toFinset, permTupleMat t x =
      ((Fintype.card α).factorial : ℝ)⁻¹ • ∑ σ : Perm α, permTupleMat t σ := by
  let Dfin : Finset (Perm α) := (Set.toFinite D).toFinset
  let T : Matrix (Fin t → α) (Fin t → α) ℝ :=
    (Set.ncard D : ℝ)⁻¹ • ∑ x ∈ Dfin, permTupleMat t x
  let P : Matrix (Fin t → α) (Fin t → α) ℝ :=
    ((Fintype.card α).factorial : ℝ)⁻¹ • ∑ σ : Perm α, permTupleMat t σ
  have hD_card : Dfin.card = Set.ncard D := (Set.ncard_eq_toFinset_card D (Set.toFinite D)).symm
  have hD_pos : 0 < Set.ncard D := (Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty
  have hD_ne : (Set.ncard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hfac_ne : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
  have hsum_inv : ∑ σ : Perm α, permTupleMat t σ⁻¹ = ∑ σ : Perm α, permTupleMat t σ :=
    Fintype.sum_equiv (Equiv.inv (Perm α)) _ _ fun _ ↦ rfl
  have hPt : Pᵀ = P := by
    simp only [P, Matrix.transpose_smul, Matrix.transpose_sum, permTupleMat_transpose, hsum_inv]
  have hsum_left : ∀ g : Perm α,
      ∑ σ : Perm α, permTupleMat t (g * σ) = ∑ σ : Perm α, permTupleMat t σ :=
    fun g ↦ Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  have hsum_right : ∀ g : Perm α,
      ∑ σ : Perm α, permTupleMat t (σ * g) = ∑ σ : Perm α, permTupleMat t σ :=
    fun g ↦ Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl
  have hPP : P * P = P := by
    calc P * P
        = ((Fintype.card α).factorial : ℝ)⁻¹ •
            (((Fintype.card α).factorial : ℝ)⁻¹ •
              ∑ σ : Perm α, ∑ τ : Perm α, permTupleMat t (σ * τ)) := by
          simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
            permTupleMat_mul, Finset.smul_sum]
          rw [Finset.sum_comm]
      _ = ((Fintype.card α).factorial : ℝ)⁻¹ •
            (((Fintype.card α).factorial : ℝ)⁻¹ •
              (((Fintype.card α).factorial : ℝ) • ∑ ρ : Perm α, permTupleMat t ρ)) := by
          simp_rw [hsum_left, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            ← Nat.cast_smul_eq_nsmul ℝ]
      _ = P := by
          rw [smul_smul (((Fintype.card α).factorial : ℝ)⁻¹) ((Fintype.card α).factorial : ℝ),
            inv_mul_cancel₀ hfac_ne, one_smul]
  have hTP : Tᵀ * P = P := by
    calc Tᵀ * P
        = (Set.ncard D : ℝ)⁻¹ •
            (((Fintype.card α).factorial : ℝ)⁻¹ •
              ∑ x ∈ Dfin, ∑ σ : Perm α, permTupleMat t (x⁻¹ * σ)) := by
          simp only [T, P, Matrix.transpose_smul, Matrix.transpose_sum, permTupleMat_transpose,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, permTupleMat_mul,
            Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          exact smul_comm _ _ _
      _ = (Set.ncard D : ℝ)⁻¹ •
            (((Fintype.card α).factorial : ℝ)⁻¹ •
              ((Set.ncard D : ℝ) • ∑ ρ : Perm α, permTupleMat t ρ)) := by
          simp_rw [hsum_left, Finset.sum_const, hD_card, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = P := by
          rw [smul_comm (((Fintype.card α).factorial : ℝ)⁻¹) (Set.ncard D : ℝ),
            smul_smul (Set.ncard D : ℝ)⁻¹ (Set.ncard D : ℝ), inv_mul_cancel₀ hD_ne, one_smul]
  have hPT : P * T = P := by
    calc P * T
        = ((Fintype.card α).factorial : ℝ)⁻¹ •
            ((Set.ncard D : ℝ)⁻¹ •
              ∑ σ : Perm α, ∑ x ∈ Dfin, permTupleMat t (σ * x)) := by
          simp only [T, P, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
            permTupleMat_mul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          exact smul_comm _ _ _
      _ = ((Fintype.card α).factorial : ℝ)⁻¹ •
            ((Set.ncard D : ℝ)⁻¹ •
              ((Set.ncard D : ℝ) • ∑ ρ : Perm α, permTupleMat t ρ)) := by
          rw [Finset.sum_comm]
          simp_rw [hsum_right, Finset.sum_const, hD_card, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = P := by
          rw [smul_smul (Set.ncard D : ℝ)⁻¹ (Set.ncard D : ℝ), inv_mul_cancel₀ hD_ne, one_smul]
  have hTtT : Matrix.trace (Tᵀ * T) =
      ((Set.ncard D : ℝ)⁻¹) ^ 2 * ∑ x ∈ Dfin, ∑ y ∈ Dfin,
        ((Polynomial.C (Fintype.card α : ℝ) - Polynomial.X) ^ t).eval (permDist x y : ℝ) := by
    simp only [T, Matrix.transpose_smul, Matrix.transpose_sum, permTupleMat_transpose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, permTupleMat_mul,
      Matrix.trace_smul, Matrix.trace_sum, trace_permTupleMat, smul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hfp : (y⁻¹ * x).fixedPointCount = Fintype.card α - permDist x y := by
      rw [permDist_def]
      have hconj : y⁻¹ * x = x⁻¹ * (x * y⁻¹) * (x⁻¹)⁻¹ := by
        rw [inv_inv, ← mul_assoc x⁻¹, inv_mul_cancel, one_mul]
      rw [hconj, fixedPointCount_conj, Nat.sub_sub_self (x * y⁻¹).fixedPointCount_le_card]
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hfp,
      Nat.cast_sub (permDist_le_card x y)]
  have hdeg : ((1 : ℝ[X]) * (Polynomial.C (Fintype.card α : ℝ) - Polynomial.X) ^ t).natDegree ≤
      t := by
    rw [one_mul]
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1 : (Polynomial.C (Fintype.card α : ℝ) - Polynomial.X).natDegree = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
        Polynomial.natDegree_X]
    rw [h1, mul_one]
  have htr_T : Matrix.trace (Tᵀ * T) = Matrix.trace P := by
    rw [hTtT, design_avg_eq_permInner D, permInner_one_mul_eq_permSpaceInner hD hdeg,
      permSpaceInner_eq_perm_avg]
    simp only [P, Matrix.trace_smul, Matrix.trace_sum, trace_permTupleMat, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_sub σ.fixedPointCount_le_card]
    ring
  have hdiff : Matrix.trace ((T - P)ᵀ * (T - P)) = 0 := by
    have hmul : (T - P)ᵀ * (T - P) = Tᵀ * T - Tᵀ * P - Pᵀ * T + Pᵀ * P := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hPt, hPP, hTP, hPT, htr_T]
    ring
  exact sub_eq_zero.mp (matrix_eq_zero_of_trace_transpose_mul_self hdiff)

private lemma sum_diag_pad_permTupleMat {t k : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (g : Perm α) :
    ∑ w : Fin k → α,
        permTupleMat t g
          (fun i : Fin t ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩)
          (fun i : Fin t ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩) =
      (g.fixedPointCount : ℝ) ^ k := by
  have hent : ∀ w : Fin k → α,
      permTupleMat t g
        (fun i : Fin t ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩)
        (fun i : Fin t ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩) =
      if (∀ j : Fin k, w j ∈ g.fixedPointFinset) then 1 else 0 := by
    intro w
    simp only [permTupleMat, Matrix.of_apply, mem_fixedPointFinset_iff]
    have heqv :
        ((fun i : Fin t ↦ g (if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩)) =
            fun i : Fin t ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk⟩) ↔
          ∀ j : Fin k, g (w j) = w j := by
      constructor
      · intro h j
        have hj := congrFun h ⟨j.1, lt_of_lt_of_le j.2 hkt⟩
        simpa [j.2] using hj
      · intro h
        ext i
        by_cases hi : i.1 < k
        · simp [hi, h ⟨i.1, hi⟩]
        · simp [hi, h ⟨0, hk⟩]
    simp only [heqv]
  simp_rw [hent, Finset.sum_boole]
  let e : {w : Fin k → α // ∀ j, w j ∈ g.fixedPointFinset} ≃ (Fin k → g.fixedPointFinset) :=
    { toFun := fun ⟨w, hw⟩ j ↦ ⟨w j, hw j⟩
      invFun := fun f ↦ ⟨fun j ↦ (f j).1, fun j ↦ (f j).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun w : Fin k → α ↦ ∀ j, w j ∈ g.fixedPointFinset).card =
      g.fixedPointCount ^ k := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, fixedPointCount_def]
  rw [hcard, Nat.cast_pow]

/-- For any permutation $t$-design `D` and `σ : Perm α`, the `k`-th power moment (`k ≤ t`) of the
fixed-point count of `σ * y⁻¹` averaged over `y ∈ D` equals the ambient average over `Perm α`. -/
theorem sum_fixedPointCount_pow_eq_of_isPermDesign {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (σ : Perm α) {k : ℕ} (hk : k ≤ t) :
    (Set.ncard D : ℝ)⁻¹ *
        ∑ y ∈ (Set.toFinite D).toFinset, ((σ * y⁻¹).fixedPointCount : ℝ) ^ k =
      ((Fintype.card α).factorial : ℝ)⁻¹ * ∑ τ : Perm α, (τ.fixedPointCount : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hD_pos : 0 < Set.ncard D := (Set.ncard_pos (Set.toFinite D)).mpr hD.nonempty
    have hD_ne : (Set.ncard D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hfac_ne : ((Fintype.card α).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card α).factorial_ne_zero
    have hD_card : ((Set.toFinite D).toFinset).card = Set.ncard D :=
      (Set.ncard_eq_toFinset_card D (Set.toFinite D)).symm
    simp only [pow_zero, Finset.sum_const, hD_card, Finset.card_univ, Fintype.card_perm,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hD_ne, inv_mul_cancel₀ hfac_ne]
  · let Dfin : Finset (Perm α) := (Set.toFinite D).toFinset
    have hTP := design_avg_tupleMat_eq hD
    have hsum_inv : ∑ τ : Perm α, permTupleMat t τ⁻¹ = ∑ τ : Perm α, permTupleMat t τ :=
      Fintype.sum_equiv (Equiv.inv (Perm α)) _ _ fun _ ↦ rfl
    have hsum_left : ∑ τ : Perm α, permTupleMat t (σ * τ) = ∑ τ : Perm α, permTupleMat t τ :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
    have hTt :
        (Set.ncard D : ℝ)⁻¹ • ∑ y ∈ Dfin, permTupleMat t y⁻¹ =
          ((Fintype.card α).factorial : ℝ)⁻¹ • ∑ τ : Perm α, permTupleMat t τ := by
      have h := congrArg Matrix.transpose hTP
      simp only [Matrix.transpose_smul, Matrix.transpose_sum, permTupleMat_transpose,
        hsum_inv] at h
      exact h
    have hmul := congrArg (fun M ↦ permTupleMat t σ * M) hTt
    simp only [Matrix.mul_smul, Matrix.mul_sum, permTupleMat_mul, hsum_left] at hmul
    let pad : (Fin k → α) → (Fin t → α) :=
      fun w i ↦ if h : i.1 < k then w ⟨i.1, h⟩ else w ⟨0, hk_pos⟩
    have hL :
        ∑ w : Fin k → α,
            ((Set.ncard D : ℝ)⁻¹ • ∑ y ∈ Dfin, permTupleMat t (σ * y⁻¹)) (pad w) (pad w) =
          (Set.ncard D : ℝ)⁻¹ * ∑ y ∈ Dfin, ((σ * y⁻¹).fixedPointCount : ℝ) ^ k := by
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact sum_diag_pad_permTupleMat hk_pos hk (σ * y⁻¹)
    have hR :
        ∑ w : Fin k → α,
            (((Fintype.card α).factorial : ℝ)⁻¹ • ∑ τ : Perm α, permTupleMat t τ)
              (pad w) (pad w) =
          ((Fintype.card α).factorial : ℝ)⁻¹ * ∑ τ : Perm α, (τ.fixedPointCount : ℝ) ^ k := by
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      exact sum_diag_pad_permTupleMat hk_pos hk τ
    rw [← hL, ← hR]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmul]

/-- Point-to-design polynomial transfer: for any permutation $t$-design `D`, any `σ : Perm α`,
and any polynomial `f : ℝ[X]` of degree at most `t`, the average of `f (permDist σ y)` over
`y ∈ D` equals `permSpaceInner (Fintype.card α) 1 f`. -/
theorem sum_eval_permDist_eq_permSpaceInner {D : Set (Perm α)} {t : ℕ}
    (hD : IsPermDesign D t) (σ : Perm α) {f : ℝ[X]} (hf : f.natDegree ≤ t) :
    (Set.ncard D : ℝ)⁻¹ * ∑ y ∈ (Set.toFinite D).toFinset, f.eval (permDist σ y : ℝ) =
      permSpaceInner (Fintype.card α) 1 f := by
  let g : ℝ[X] := f.comp (Polynomial.C (Fintype.card α : ℝ) - Polynomial.X)
  have hg_deg : g.natDegree ≤ t := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (Fintype.card α : ℝ) - Polynomial.X).natDegree = 1 := by
      rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
        Polynomial.natDegree_X]
    rwa [hlin, mul_one]
  have hLHS : ∀ y : Perm α,
      f.eval (permDist σ y : ℝ) =
        ∑ k ∈ Finset.range (g.natDegree + 1),
          g.coeff k * ((σ * y⁻¹).fixedPointCount : ℝ) ^ k := by
    intro y
    rw [permDist_def, Nat.cast_sub (σ * y⁻¹).fixedPointCount_le_card]
    have hev : f.eval ((Fintype.card α : ℝ) - ((σ * y⁻¹).fixedPointCount : ℝ)) =
        g.eval ((σ * y⁻¹).fixedPointCount : ℝ) := by
      simp [g]
    rw [hev]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  have hRHS : ∀ τ : Perm α,
      f.eval ((Fintype.card α - τ.fixedPointCount : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * (τ.fixedPointCount : ℝ) ^ k := by
    intro τ
    rw [Nat.cast_sub τ.fixedPointCount_le_card]
    have hev : f.eval ((Fintype.card α : ℝ) - (τ.fixedPointCount : ℝ)) =
        g.eval (τ.fixedPointCount : ℝ) := by
      simp [g]
    rw [hev]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow g]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  simp_rw [hLHS]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsum :
      ∑ k ∈ Finset.range (g.natDegree + 1), (Set.ncard D : ℝ)⁻¹ *
          ∑ y ∈ (Set.toFinite D).toFinset, g.coeff k * ((σ * y⁻¹).fixedPointCount : ℝ) ^ k =
        ∑ k ∈ Finset.range (g.natDegree + 1), ((Fintype.card α).factorial : ℝ)⁻¹ *
          ∑ τ : Perm α, g.coeff k * (τ.fixedPointCount : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k ≤ t := (Finset.mem_range_succ_iff.mp hk).trans hg_deg
    simp_rw [← Finset.mul_sum]
    have hm := sum_fixedPointCount_pow_eq_of_isPermDesign hD σ hkt
    calc (Set.ncard D : ℝ)⁻¹ *
          (g.coeff k * ∑ y ∈ (Set.toFinite D).toFinset, ((σ * y⁻¹).fixedPointCount : ℝ) ^ k)
        = g.coeff k * ((Set.ncard D : ℝ)⁻¹ *
            ∑ y ∈ (Set.toFinite D).toFinset, ((σ * y⁻¹).fixedPointCount : ℝ) ^ k) := by ring
      _ = g.coeff k * (((Fintype.card α).factorial : ℝ)⁻¹ *
            ∑ τ : Perm α, (τ.fixedPointCount : ℝ) ^ k) := by rw [hm]
      _ = ((Fintype.card α).factorial : ℝ)⁻¹ *
            (g.coeff k * ∑ τ : Perm α, (τ.fixedPointCount : ℝ) ^ k) := by ring
  rw [hsum, ← Finset.mul_sum, Finset.sum_comm, permSpaceInner_eq_perm_avg]
  congr 1
  exact Finset.sum_congr rfl fun τ _ ↦ (hRHS τ).symm

end MomentTransfer

section SubgroupTheorem

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma permInner_subgroup_one_eq_avg (G : Subgroup (Perm α)) [Fintype G] (q : ℝ[X]) :
    permInner (G : Set (Perm α)) 1 q =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, q.eval ((Fintype.card α - (g : Perm α).fixedPointCount : ℕ) : ℝ) := by
  have hmap : Set.MapsTo (fun g : G ↦ Fintype.card α - (g : Perm α).fixedPointCount)
      (Finset.univ : Finset G) (Finset.range (Fintype.card α + 1)) := by
    intro g _
    exact Finset.mem_range_succ_iff.mpr (Nat.sub_le _ _)
  rw [permInner_def, ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : (Finset.univ.filter fun g : G ↦
        Fintype.card α - (g : Perm α).fixedPointCount = j).card =
      Set.ncard {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = j} := by
    rw [← Set.ncard_coe_finset]
    let S : Finset G :=
      Finset.univ.filter fun g : G ↦ Fintype.card α - (g : Perm α).fixedPointCount = j
    have himg : (Subtype.val : G → Perm α) '' (S : Set G) =
        {g : Perm α | g ∈ G ∧ Fintype.card α - g.fixedPointCount = j} := by
      ext g
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨⟨g, hg⟩, hdist, rfl⟩
        exact ⟨hg, hdist⟩
      · rintro ⟨hg, hdist⟩
        exact ⟨⟨g, hg⟩, hdist, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective]
  have heq :
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ Fintype.card α - (g : Perm α).fixedPointCount = j),
          q.eval ((Fintype.card α - (g : Perm α).fixedPointCount : ℕ) : ℝ) =
        ((Finset.univ.filter (fun g : G ↦
            Fintype.card α - (g : Perm α).fixedPointCount = j)).card : ℝ) * q.eval (j : ℝ) := by
    have hcongr :
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ Fintype.card α - (g : Perm α).fixedPointCount = j),
            q.eval ((Fintype.card α - (g : Perm α).fixedPointCount : ℕ) : ℝ) =
          ∑ _g ∈ Finset.univ.filter (fun g : G ↦
              Fintype.card α - (g : Perm α).fixedPointCount = j), q.eval (j : ℝ) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hGcard : Set.ncard (G : Set (Perm α)) = Fintype.card G := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl ↥G)
  rw [heq, hfib, permFreq_subgroup, hGcard, Polynomial.eval_one, mul_one, div_eq_inv_mul]
  ring

private noncomputable def revDescPochhammer (n k : ℕ) : ℝ[X] :=
  (descPochhammer ℝ k).comp (Polynomial.C (n : ℝ) - Polynomial.X)

private lemma natDegree_revDescPochhammer (n k : ℕ) :
    (revDescPochhammer n k).natDegree = k := by
  have hlin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
      Polynomial.natDegree_X]
  rw [revDescPochhammer, Polynomial.natDegree_comp, descPochhammer_natDegree, hlin, mul_one]

private lemma leadingCoeff_revDescPochhammer (n k : ℕ) :
    (revDescPochhammer n k).leadingCoeff = (-1 : ℝ) ^ k := by
  have hlin_deg : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≠ 0 := by
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_neg,
      Polynomial.natDegree_X]
    exact Nat.one_ne_zero
  have hlin_lc : (Polynomial.C (n : ℝ) - Polynomial.X).leadingCoeff = -1 := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt]
    · simp
    · exact Polynomial.degree_C_le.trans_lt (by simp)
  rw [revDescPochhammer, Polynomial.leadingCoeff_comp hlin_deg,
    (monic_descPochhammer ℝ k).leadingCoeff, one_mul, hlin_lc, descPochhammer_natDegree]

private lemma eval_revDescPochhammer_sub {n m : ℕ} (hm : m ≤ n) (k : ℕ) :
    (revDescPochhammer n k).eval ((n - m : ℕ) : ℝ) = (m.descFactorial k : ℝ) := by
  rw [revDescPochhammer, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Nat.cast_sub hm, sub_sub_cancel, descPochhammer_eval_eq_descFactorial]

private lemma permInner_one_eq_permSpaceInner_of_revDescPochhammer {D : Set (Perm α)} {t : ℕ}
    (hbasis : ∀ k ≤ t,
      permInner D 1 (revDescPochhammer (Fintype.card α) k) =
        permSpaceInner (Fintype.card α) 1 (revDescPochhammer (Fintype.card α) k)) :
    ∀ f : ℝ[X], f.natDegree ≤ t → permInner D 1 f = permSpaceInner (Fintype.card α) 1 f := by
  have hlin_D : ∀ a b : ℝ, ∀ p q : ℝ[X],
      permInner D 1 (Polynomial.C a * p + Polynomial.C b * q) =
        a * permInner D 1 p + b * permInner D 1 q := by
    intro a b p q
    simp only [permInner_def, Polynomial.eval_one, mul_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlin_S : ∀ a b : ℝ, ∀ p q : ℝ[X],
      permSpaceInner (Fintype.card α) 1 (Polynomial.C a * p + Polynomial.C b * q) =
        a * permSpaceInner (Fintype.card α) 1 p + b * permSpaceInner (Fintype.card α) 1 q := by
    intro a b p q
    simp only [permSpaceInner_def, Polynomial.eval_one, mul_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  suffices hstrong : ∀ d : ℕ, d ≤ t → ∀ f : ℝ[X], f.natDegree ≤ d →
      permInner D 1 f = permSpaceInner (Fintype.card α) 1 f by
    intro f hf
    exact hstrong f.natDegree hf f le_rfl
  intro d
  induction d with
  | zero =>
    intro h0 f hf
    have hC := Polynomial.eq_C_of_natDegree_le_zero hf
    have hc : f = Polynomial.C (f.coeff 0) * revDescPochhammer (Fintype.card α) 0 +
        Polynomial.C 0 * 0 := by
      conv_lhs => rw [hC]
      simp [revDescPochhammer]
    rw [hc, hlin_D, hlin_S, hbasis 0 h0]
    simp
  | succ d ih =>
    intro hdt f hf
    by_cases hfd : f.natDegree ≤ d
    · exact ih (Nat.le_of_succ_le hdt) f hfd
    · have hdeg_eq : f.natDegree = d + 1 := Nat.le_antisymm hf (Nat.lt_of_not_ge hfd)
      let pk := revDescPochhammer (Fintype.card α) (d + 1)
      let c : ℝ := (-1 : ℝ) ^ (d + 1) * f.coeff (d + 1)
      let f' : ℝ[X] := f - Polynomial.C c * pk
      have hpk_deg : pk.natDegree = d + 1 := natDegree_revDescPochhammer (Fintype.card α) (d + 1)
      have hpk_coeff : pk.coeff (d + 1) = (-1 : ℝ) ^ (d + 1) := by
        have hlc := leadingCoeff_revDescPochhammer (Fintype.card α) (d + 1)
        rwa [Polynomial.leadingCoeff, hpk_deg] at hlc
      have hsub_deg : f'.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        have hdm : d + 1 ≤ m := hm
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hdm with rfl | hgt
        · rw [hpk_coeff]
          have hpow : (-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc f.coeff (d + 1) - c * (-1 : ℝ) ^ (d + 1)
              = f.coeff (d + 1) - f.coeff (d + 1) * ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1)) := by
                  dsimp [c]; ring
            _ = 0 := by rw [hpow, mul_one, sub_self]
        · have hf0 : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_eq ▸ hgt)
          have hpk0 : pk.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hpk_deg ▸ hgt)
          rw [hf0, hpk0, mul_zero, sub_zero]
      have hf_eq : f = Polynomial.C 1 * f' + Polynomial.C c * pk := by
        dsimp [f']
        simp
      rw [hf_eq, hlin_D, hlin_S, ih (Nat.le_of_succ_le hdt) f' hsub_deg, hbasis (d + 1) hdt]

private lemma card_fixedBy_embedding_of_act {G : Type*} [Group G] [MulAction G α]
    (toPerm : G → Perm α) (hsmul : ∀ (g : G) (a : α), g • a = toPerm g a)
    (k : ℕ) (g : G) :
    Fintype.card (MulAction.fixedBy (Fin k ↪ α) g) =
      (toPerm g).fixedPointCount.descFactorial k := by
  classical
  have h : ∀ x : Fin k ↪ α,
      x ∈ MulAction.fixedBy (Fin k ↪ α) g ↔
        x ∈ MulAction.fixedBy (Fin k ↪ α) (toPerm g) := by
    intro x
    simp only [MulAction.mem_fixedBy]
    constructor <;> intro hx <;> ext i
    · simpa [smul_apply, Equiv.Perm.smul_def, hsmul] using
        DFunLike.congr_fun hx i
    · simpa [smul_apply, Equiv.Perm.smul_def, hsmul] using
        DFunLike.congr_fun hx i
  rw [← card_fixedBy_embedding_eq k (toPerm g)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight h)

private lemma avg_descFactorial_eq_one_of_isMultiplyPretransitive {G : Type*} [Group G] [Fintype G]
    [MulAction G α] (toPerm : G → Perm α) (hsmul : ∀ (g : G) (a : α), g • a = toPerm g a)
    {k : ℕ} (hmt : MulAction.IsMultiplyPretransitive G α k) (hk : k ≤ Fintype.card α) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ((toPerm g).fixedPointCount.descFactorial k : ℝ) = 1 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin k ↪ α)
  rw [card_orbits_embedding_eq_one hmt hk, one_mul] at hburn
  have hsum : ∑ g : G, (toPerm g).fixedPointCount.descFactorial k = Fintype.card G := by
    simpa only [card_fixedBy_embedding_of_act toPerm hsmul] using hburn
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_sum, hsum, inv_mul_cancel₀ hG_ne]

private lemma isMultiplyPretransitive_of_avg_descFactorial_eq_one {G : Type*} [Group G]
    [Fintype G] [MulAction G α] (toPerm : G → Perm α)
    (hsmul : ∀ (g : G) (a : α), g • a = toPerm g a) {k : ℕ}
    (havg : (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, ((toPerm g).fixedPointCount.descFactorial k : ℝ) = 1) :
    MulAction.IsMultiplyPretransitive G α k := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin k ↪ α)
  have hsum : ∑ g : G, (toPerm g).fixedPointCount.descFactorial k =
      Fintype.card (Quotient (MulAction.orbitRel G (Fin k ↪ α))) * Fintype.card G := by
    simpa only [card_fixedBy_embedding_of_act toPerm hsmul] using hburn
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_sum, hsum, Nat.cast_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hG_ne,
    mul_one] at havg
  have horb : Fintype.card (Quotient (MulAction.orbitRel G (Fin k ↪ α))) = 1 := by
    exact_mod_cast havg
  have hsub : Subsingleton (MulAction.orbitRel.Quotient G (Fin k ↪ α)) :=
    Fintype.card_le_one_iff_subsingleton.mp horb.le
  exact (MulAction.pretransitive_iff_subsingleton_quotient G (Fin k ↪ α)).mpr hsub

/-- Every $t$-transitive subgroup `G : Subgroup (Perm α)` with `t ≤ Fintype.card α` forms a
permutation $t$-design. -/
theorem isPermDesign_of_isMultiplyPretransitive {G : Subgroup (Perm α)} {t : ℕ}
    (hmt : MulAction.IsMultiplyPretransitive G α t) (ht : t ≤ Fintype.card α) :
    IsPermDesign (G : Set (Perm α)) t := by
  classical
  have hbasis : ∀ k ≤ t,
      permInner (G : Set (Perm α)) 1 (revDescPochhammer (Fintype.card α) k) =
        permSpaceInner (Fintype.card α) 1 (revDescPochhammer (Fintype.card α) k) := by
    intro k hk
    have hkn : k ≤ Fintype.card α := hk.trans ht
    have hmt_k : MulAction.IsMultiplyPretransitive G α k :=
      MulAction.isMultiplyPretransitive_of_le hk (by simpa [Nat.card_eq_fintype_card] using ht)
    have havg := avg_descFactorial_eq_one_of_isMultiplyPretransitive
      (Subtype.val : G → Perm α) (fun _ _ ↦ rfl) hmt_k hkn
    rw [permInner_subgroup_one_eq_avg, permSpaceInner_eq_perm_avg]
    simp_rw [fun g : G ↦ eval_revDescPochhammer_sub (g : Perm α).fixedPointCount_le_card k,
      fun σ : Perm α ↦ eval_revDescPochhammer_sub σ.fixedPointCount_le_card k]
    rw [havg, avg_descFactorial_fixedPointCount (α := α) hkn]
  have hinner := permInner_one_eq_permSpaceInner_of_revDescPochhammer hbasis
  rw [isPermDesign_def]
  refine ⟨⟨1, G.one_mem⟩, fun i hi ↦ ?_⟩
  have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
  have him := hinner (Polynomial.X ^ i) (by simpa using hit)
  rw [permInner_def, permSpaceInner_def, Finset.mul_sum] at him
  simpa only [Polynomial.eval_one, mul_one, Polynomial.eval_pow, Polynomial.eval_X,
    div_eq_inv_mul, mul_assoc] using him

/-- Every subgroup `G : Subgroup (Perm α)` that forms a permutation $t$-design acts
$t$-transitively on `α`. -/
theorem isMultiplyPretransitive_of_isPermDesign {G : Subgroup (Perm α)} {t : ℕ}
    (hD : IsPermDesign (G : Set (Perm α)) t) :
    MulAction.IsMultiplyPretransitive G α t := by
  classical
  have hpre_of_le : ∀ k ≤ t, k ≤ Fintype.card α →
      MulAction.IsMultiplyPretransitive G α k := by
    intro k hkt hkn
    have hdeg : ((1 : ℝ[X]) * revDescPochhammer (Fintype.card α) k).natDegree ≤ t := by
      rw [one_mul, natDegree_revDescPochhammer]
      exact hkt
    have heq := permInner_one_mul_eq_permSpaceInner hD hdeg
    rw [permInner_subgroup_one_eq_avg, permSpaceInner_eq_perm_avg] at heq
    simp_rw [fun g : G ↦ eval_revDescPochhammer_sub (g : Perm α).fixedPointCount_le_card k,
      fun σ : Perm α ↦ eval_revDescPochhammer_sub σ.fixedPointCount_le_card k] at heq
    rw [avg_descFactorial_fixedPointCount (α := α) hkn] at heq
    exact isMultiplyPretransitive_of_avg_descFactorial_eq_one
      (Subtype.val : G → Perm α) (fun _ _ ↦ rfl) heq
  rcases le_or_gt t (Fintype.card α) with hle | hgt
  · exact hpre_of_le t le_rfl hle
  · have hn_pre : MulAction.IsMultiplyPretransitive G α (Fintype.card α) :=
      hpre_of_le (Fintype.card α) hgt.le le_rfl
    have hsub_pre : MulAction.IsMultiplyPretransitive G α (Nat.card α - 1) := by
      rw [Nat.card_eq_fintype_card]
      exact MulAction.isMultiplyPretransitive_of_le (Nat.sub_le _ 1)
        (by rw [Nat.card_eq_fintype_card])
    have htop : G = ⊤ := Equiv.Perm.eq_top_of_isMultiplyPretransitive hsub_pre
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := exists_smul_eq_embedding x y
    have hmem : σ ∈ G := htop ▸ Subgroup.mem_top σ
    refine ⟨⟨σ, hmem⟩, ?_⟩
    ext i
    simpa [smul_apply, Subgroup.smul_def] using
      DFunLike.congr_fun hσ i

/-- For `t ≤ Fintype.card α`, a subgroup `G : Subgroup (Perm α)` is a permutation $t$-design if
and only if `G` acts $t$-transitively on `α`. -/
theorem isPermDesign_subgroup_iff_isMultiplyPretransitive {G : Subgroup (Perm α)} {t : ℕ}
    (ht : t ≤ Fintype.card α) :
    IsPermDesign (G : Set (Perm α)) t ↔ MulAction.IsMultiplyPretransitive G α t :=
  ⟨isMultiplyPretransitive_of_isPermDesign,
    fun hmt ↦ isPermDesign_of_isMultiplyPretransitive hmt ht⟩

end SubgroupTheorem

section OneDesigns

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A nonempty subset `D ⊆ Perm α` on a nonempty type `α` is a permutation $1$-design if and only
if its mean distance $\sum_{j=0}^{|\alpha|} j f_j$ equals $|\alpha| - 1$. -/
theorem isPermDesign_one_iff {D : Set (Perm α)} (hD : D.Nonempty) (hn : 1 ≤ Fintype.card α) :
    IsPermDesign D 1 ↔
      ∑ j ∈ Finset.range (Fintype.card α + 1), (j : ℝ) * permFreq D j =
        (Fintype.card α : ℝ) - 1 := by
  rw [isPermDesign_def, Finset.Icc_self]
  simp only [Finset.mem_singleton, forall_eq, pow_one, mul_comm (permFreq D _)]
  have hRHS :
      ∑ j ∈ Finset.range (Fintype.card α + 1),
          (permSphereValency (Fintype.card α) j : ℝ) / ((Fintype.card α).factorial : ℝ) *
            (j : ℝ) =
        (Fintype.card α : ℝ) - 1 := by
    have hsp := permSpaceInner_one_X_of_pos hn
    rw [permSpaceInner_def, Finset.mul_sum] at hsp
    simpa only [Polynomial.eval_one, Polynomial.eval_X, mul_one, div_eq_inv_mul, mul_assoc,
      mul_comm ((Fintype.card α).factorial : ℝ)⁻¹] using hsp
  rw [hRHS]
  exact and_iff_right hD

/-- For `1 ≤ Fintype.card α`, any subset `D ⊆ Perm α` of cardinality `Fintype.card α` whose
distinct elements are pairwise at distance `Fintype.card α` satisfies $f_0 = |\alpha|^{-1}$,
$f_i = 0$ for $1 \le i \le |\alpha| - 1$, and $f_{|\alpha|} = (|\alpha| - 1) / |\alpha|$. -/
theorem permFreq_of_card_eq_of_pairwise_permDist_eq {D : Set (Perm α)}
    (hn : 1 ≤ Fintype.card α) (hcard : Set.ncard D = Fintype.card α)
    (hpair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → permDist x y = Fintype.card α) :
    permFreq D 0 = (Fintype.card α : ℝ)⁻¹ ∧
      (∀ i ∈ Finset.Icc 1 (Fintype.card α - 1), permFreq D i = 0) ∧
      permFreq D (Fintype.card α) = ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
  have hpos : 0 < Set.ncard D := hcard ▸ hn
  have hD : D.Nonempty := (Set.ncard_pos (Set.toFinite D)).mp hpos
  have hf0 : permFreq D 0 = (Fintype.card α : ℝ)⁻¹ := by
    rw [permFreq_zero hD, hcard]
  have hfi : ∀ i ∈ Finset.Icc 1 (Fintype.card α - 1), permFreq D i = 0 := by
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    have hemp : {p : Perm α × Perm α | p.1 ∈ D ∧ p.2 ∈ D ∧ permDist p.1 p.2 = i} = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, hy, hdist⟩
      by_cases hxy : x = y
      · subst hxy
        rw [permDist_self] at hdist
        omega
      · rw [hpair x hx y hy hxy] at hdist
        omega
    rw [permFreq_def, hemp, Set.ncard_empty, Nat.cast_zero, zero_div]
  have hsum := sum_permFreq hD
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ, hm, Finset.sum_range_succ'] at hsum
  have hmid : ∑ k ∈ Finset.range m, permFreq D (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ hfi (k + 1) (Finset.mem_Icc.mpr ?_)
    have hkm : k < m := Finset.mem_range.mp hk
    omega
  rw [← hm, hmid, zero_add, hf0] at hsum
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : permFreq D (Fintype.card α) = ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
    have h1 : permFreq D (Fintype.card α) = 1 - (Fintype.card α : ℝ)⁻¹ := by linarith
    rw [h1, sub_div, div_self hn_ne, one_div]
  exact ⟨hf0, hfi, hfn⟩

/-- For `1 ≤ Fintype.card α`, any subset `D ⊆ Perm α` of cardinality `Fintype.card α` whose
distinct elements are pairwise at distance `Fintype.card α` is a permutation $1$-design. -/
theorem isPermDesign_one_of_card_eq_of_pairwise_permDist_eq {D : Set (Perm α)}
    (hn : 1 ≤ Fintype.card α) (hcard : Set.ncard D = Fintype.card α)
    (hpair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → permDist x y = Fintype.card α) :
    IsPermDesign D 1 := by
  have hpos : 0 < Set.ncard D := hcard ▸ hn
  have hD : D.Nonempty := (Set.ncard_pos (Set.toFinite D)).mp hpos
  rw [isPermDesign_one_iff hD hn]
  obtain ⟨_, hfi, hfn⟩ := permFreq_of_card_eq_of_pairwise_permDist_eq hn hcard hpair
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ, hm, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * permFreq D (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    rw [hfi (k + 1) (Finset.mem_Icc.mpr (by omega)), mul_zero]
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hm, hmid, Nat.cast_zero, zero_mul, zero_add, zero_add, hfn]
  exact mul_div_cancel₀ ((Fintype.card α : ℝ) - 1) hn_ne

end OneDesigns

section Witness

/-- Non-vacuity witness: `alternatingGroup (Fin 4)` is a permutation $2$-design
in `Perm (Fin 4)`. -/
theorem structure_witness_alternating_fin_four :
    IsPermDesign (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) 2 :=
  isPermDesign_of_isMultiplyPretransitive
    (by simpa [Nat.card_fin] using alternatingGroup.isMultiplyPretransitive (Fin 4))
    (by simp)

end Witness

end Papers.arxiv_2108_04275
