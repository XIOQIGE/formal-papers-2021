module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Invertibility properties
   of operator matrices on Hilbert spaces", arXiv:2112.02350, https://arxiv.org/abs/2112.02350,
   DOI: https://doi.org/10.1007/s43036-023-00268-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2112_02350.Defs

/-!
# Hilbert-Space $2 \times 2$ Transfer, Adjoint Duality, and Section 1 Preliminaries

This module establishes the Hilbert-space infrastructure and Section 1 preliminary lemmas for
Nikola Sarajlija, *Invertibility properties of operator matrices on Hilbert spaces*
(`arXiv:2112.02350`):

1. **Binary Hilbert-space transfer**: `twoSpaceFamily`, `withLpProdEquivPiLpTwo`,
   `twoDiagFamily`, `entriesOfTwo`, and equivalences reducing $2 \times 2$ operator matrix
   completions `upperTriangularOp2` to $n = 2$ `upperTriangularOp`.
2. **Unitary coordinate-reversal adjoint duality**: `revPiLpEquiv`, `revUpperTriangularEntries`,
   `unrevUpperTriangularEntries`, `upperTriangularOp_adjoint_conj`,
   `Papers.arxiv_2112_02350.adjoint_upperTriangularOp_apply`, and reusable existential duality
   transfer `exists_upperTriangularOp_adjoint_iff`.
3. **Sign-reversed spectral memberships**: bridging $\mu - T$ with $T - \mu I$ for semi-Fredholm
   and semi-Weyl spectra, nullity, deficiency, and closed range.
4. **Section 1 preliminaries**:
   - Lemma 1.1: `upperSemiFredholm_topLeft_of_upperTriangularOp`,
     `upperSemiFredholmSpectrum_topLeft_subset`,
     `lowerSemiFredholm_last_of_upperTriangularOp`, `lowerSemiFredholmSpectrum_last_subset`,
     `lowerSemiFredholm_bottomRight_of_upperTriangularOp`,
     `lowerSemiFredholmSpectrum_bottomRight_subset`.
   - Theorem 1.2 (`\label{KATOZATVOREN}`, Kato's lemma): `isClosed_range_of_deficiency_lt_top`.
   - Lemma 1.3: `nullity_eq_deficiency_adjoint_of_isClosed_range`,
     `deficiency_eq_nullity_adjoint_of_isClosed_range`,
     `isUpperSemiFredholm_iff_isLowerSemiFredholm_adjoint`,
     `isLowerSemiFredholm_iff_isUpperSemiFredholm_adjoint`,
     `extendedIndex_adjoint_of_isClosed_range`, `index_adjoint_of_isClosed_range`.
   - Lemma 1.4: `isClosed_range_iff_isClosed_range_adjoint`.
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule Topology
open scoped ENNReal InnerProductSpace

universe u

/-! ### 1. Binary $2 \times 2$ Hilbert-Space Transfer -/

section OperatorMatrixTwoHilbertSetup

/-- Two-element family `Fin 2 → Type u` for `H₁, H₂`. -/
@[expose] def twoSpaceFamily (H₁ H₂ : Type u) : Fin 2 → Type u :=
  Fin.cases H₁ (fun _ ↦ H₂)

instance instNormedAddCommGroupTwoSpaceFamily {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] (i : Fin 2) :
    NormedAddCommGroup (twoSpaceFamily H₁ H₂ i) :=
  Fin.cases (motive := fun j ↦ NormedAddCommGroup (twoSpaceFamily H₁ H₂ j))
    (inferInstanceAs (NormedAddCommGroup H₁))
    (fun _ ↦ inferInstanceAs (NormedAddCommGroup H₂)) i

instance instInnerProductSpaceTwoSpaceFamily {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (i : Fin 2) :
    InnerProductSpace ℂ (twoSpaceFamily H₁ H₂ i) :=
  Fin.cases (motive := fun j ↦ InnerProductSpace ℂ (twoSpaceFamily H₁ H₂ j))
    (inferInstanceAs (InnerProductSpace ℂ H₁))
    (fun _ ↦ inferInstanceAs (InnerProductSpace ℂ H₂)) i

instance instCompleteSpaceTwoSpaceFamily {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [CompleteSpace H₂] (i : Fin 2) :
    CompleteSpace (twoSpaceFamily H₁ H₂ i) :=
  Fin.cases (motive := fun j ↦ CompleteSpace (twoSpaceFamily H₁ H₂ j))
    (inferInstanceAs (CompleteSpace H₁))
    (fun _ ↦ inferInstanceAs (CompleteSpace H₂)) i

instance instSeparableSpaceTwoSpaceFamily {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [TopologicalSpace.SeparableSpace H₁]
    [NormedAddCommGroup H₂] [TopologicalSpace.SeparableSpace H₂] (i : Fin 2) :
    TopologicalSpace.SeparableSpace (twoSpaceFamily H₁ H₂ i) :=
  Fin.cases (motive := fun j ↦ TopologicalSpace.SeparableSpace (twoSpaceFamily H₁ H₂ j))
    (inferInstanceAs (TopologicalSpace.SeparableSpace H₁))
    (fun _ ↦ inferInstanceAs (TopologicalSpace.SeparableSpace H₂)) i

/-- Canonical linear isometric equivalence between `WithLp 2 (H₁ × H₂)` and
`PiLp 2 (twoSpaceFamily H₁ H₂)`. -/
noncomputable def withLpProdEquivPiLpTwo (H₁ H₂ : Type u)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] PiLp 2 (twoSpaceFamily H₁ H₂) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cases x.fst (fun _ ↦ x.snd))
      map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl
      invFun := fun z ↦ WithLp.toLp 2 (z 0, z 1)
      left_inv := fun x ↦ by rw [← WithLp.toLp_ofLp 2 x]; rfl
      right_inv := fun z ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

end OperatorMatrixTwoHilbertSetup

section OperatorMatrixTwoHilbertTransfer

variable {H₁ H₂ : Type u}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Two-element diagonal operator family for `D₁` and `D₂`. -/
@[expose] def twoDiagFamily (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) (i : Fin 2) :
    twoSpaceFamily H₁ H₂ i →L[ℂ] twoSpaceFamily H₁ H₂ i :=
  Fin.cases (motive := fun j ↦ twoSpaceFamily H₁ H₂ j →L[ℂ] twoSpaceFamily H₁ H₂ j)
    D₁ (fun _ ↦ D₂) i

@[simp, grind =]
theorem twoDiagFamily_zero (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    twoDiagFamily D₁ D₂ 0 = D₁ := by
  unfold twoDiagFamily
  rfl

@[simp, grind =]
theorem twoDiagFamily_one (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    twoDiagFamily D₁ D₂ 1 = D₂ := by
  unfold twoDiagFamily
  rfl

@[simp, grind =]
theorem withLpProdEquivPiLpTwo_apply_zero (x : WithLp 2 (H₁ × H₂)) :
    withLpProdEquivPiLpTwo H₁ H₂ x 0 = x.fst := by
  unfold withLpProdEquivPiLpTwo
  rfl

@[simp, grind =]
theorem withLpProdEquivPiLpTwo_apply_one (x : WithLp 2 (H₁ × H₂)) :
    withLpProdEquivPiLpTwo H₁ H₂ x 1 = x.snd := by
  unfold withLpProdEquivPiLpTwo
  rfl

@[simp, grind =]
theorem withLpProdEquivPiLpTwo_symm_fst (z : PiLp 2 (twoSpaceFamily H₁ H₂)) :
    ((withLpProdEquivPiLpTwo H₁ H₂).symm z).fst = z 0 := by
  unfold withLpProdEquivPiLpTwo
  rfl

@[simp, grind =]
theorem withLpProdEquivPiLpTwo_symm_snd (z : PiLp 2 (twoSpaceFamily H₁ H₂)) :
    ((withLpProdEquivPiLpTwo H₁ H₂).symm z).snd = z 1 := by
  unfold withLpProdEquivPiLpTwo
  rfl

/-- Embed `A₁₂ : H₂ →L[ℂ] H₁` into `UpperTriangularEntries (twoSpaceFamily H₁ H₂)`. -/
noncomputable def entriesOfTwo (A₁₂ : H₂ →L[ℂ] H₁) :
    UpperTriangularEntries (twoSpaceFamily H₁ H₂)
  | 0, 1, _ => A₁₂
  | 0, 0, hij => False.elim (lt_irrefl _ hij)
  | 1, 0, hij => False.elim (by omega)
  | 1, 1, hij => False.elim (lt_irrefl _ hij)

@[simp, grind =]
theorem entriesOfTwo_apply (A₁₂ : H₂ →L[ℂ] H₁) (h : (0 : Fin 2) < 1) :
    entriesOfTwo A₁₂ 0 1 h = A₁₂ := by
  unfold entriesOfTwo
  rfl

/-- Intertwining between `upperTriangularOp2 D₁ D₂ A₁₂` and `upperTriangularOp` under
`withLpProdEquivPiLpTwo`. -/
theorem upperTriangularOp2_conj_withLpProdEquivPiLpTwo
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) (A₁₂ : H₂ →L[ℂ] H₁) :
    ((withLpProdEquivPiLpTwo H₁ H₂).toContinuousLinearEquiv :
        WithLp 2 (H₁ × H₂) →L[ℂ] PiLp 2 (twoSpaceFamily H₁ H₂)).comp
        (upperTriangularOp2 D₁ D₂ A₁₂) =
      (upperTriangularOp (twoDiagFamily D₁ D₂) (entriesOfTwo A₁₂)).comp
        ((withLpProdEquivPiLpTwo H₁ H₂).toContinuousLinearEquiv :
          WithLp 2 (H₁ × H₂) →L[ℂ] PiLp 2 (twoSpaceFamily H₁ H₂)) := by
  refine DFunLike.ext _ _ fun x ↦ PiLp.ext fun i ↦ ?_
  fin_cases i <;>
    (simp [upperTriangularOp_apply, Fin.sum_univ_two, entriesOfTwo_apply, twoDiagFamily]; rfl)

private lemma conj_eq_of_intertwine {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    (h : (e : X →L[ℂ] Y).comp T = S.comp (e : X →L[ℂ] Y)) :
    S = ((e : X →L[ℂ] Y).comp T).comp (e.symm : Y →L[ℂ] X) := by
  rw [h]
  ext y
  simp

private lemma inv_conj_eq_of_intertwine {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    (h : (e : X →L[ℂ] Y).comp T = S.comp (e : X →L[ℂ] Y)) :
    T = ((e.symm : Y →L[ℂ] X).comp S).comp (e : X →L[ℂ] Y) := by
  have h' : ((e.symm : Y →L[ℂ] X).comp (e : X →L[ℂ] Y)).comp T =
      (e.symm : Y →L[ℂ] X).comp (S.comp (e : X →L[ℂ] Y)) := by
    rw [ContinuousLinearMap.comp_assoc, h]
  ext x
  simpa using DFunLike.congr_fun h' x

private lemma exists_upperTriangularOp2_iff_exists_upperTriangularOp
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂)
    (P : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X], (X →L[ℂ] X) → Prop)
    (hP : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y},
      (e : X →L[ℂ] Y).comp T = S.comp (e : X →L[ℂ] Y) → (P T ↔ P S)) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, P (upperTriangularOp2 D₁ D₂ A₁₂)) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        P (upperTriangularOp (twoDiagFamily D₁ D₂) A)) := by
  let e := (withLpProdEquivPiLpTwo H₁ H₂).toContinuousLinearEquiv
  let h01 : (0 : Fin 2) < 1 := by decide
  refine ⟨fun ⟨A₁₂, hA₁₂⟩ ↦ ⟨entriesOfTwo A₁₂, ?_⟩, fun ⟨A, hA⟩ ↦ ⟨A 0 1 h01, ?_⟩⟩
  · exact (hP e (upperTriangularOp2_conj_withLpProdEquivPiLpTwo D₁ D₂ A₁₂)).mp hA₁₂
  · have heq : entriesOfTwo (A 0 1 h01) = A := by
      funext i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      exact entriesOfTwo_apply (A 0 1 h01) h01
    have hconj' :
        (e : WithLp 2 (H₁ × H₂) →L[ℂ] PiLp 2 (twoSpaceFamily H₁ H₂)).comp
            (upperTriangularOp2 D₁ D₂ (A 0 1 h01)) =
          (upperTriangularOp (twoDiagFamily D₁ D₂) A).comp
            (e : WithLp 2 (H₁ × H₂) →L[ℂ] PiLp 2 (twoSpaceFamily H₁ H₂)) := by
      rw [← heq]
      exact upperTriangularOp2_conj_withLpProdEquivPiLpTwo D₁ D₂ (A 0 1 h01)
    exact (hP e hconj').mpr hA

/-- Existence of an upper semi-Weyl $2 \times 2$ completion `upperTriangularOp2 D₁ D₂ A₁₂` is
equivalent to an $n = 2$ `upperTriangularOp (twoDiagFamily D₁ D₂) A` completion. -/
theorem exists_upperTriangularOp2_isUpperSemiWeyl_iff
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        (upperTriangularOp (twoDiagFamily D₁ D₂) A).IsUpperSemiWeyl) :=
  exists_upperTriangularOp2_iff_exists_upperTriangularOp D₁ D₂
    (fun T ↦ T.IsUpperSemiWeyl) fun e _ _ h ↦
      ⟨fun hT ↦ conj_eq_of_intertwine e h ▸ (hT.equiv_comp e).comp_equiv e.symm,
       fun hS ↦ inv_conj_eq_of_intertwine e h ▸ (hS.equiv_comp e.symm).comp_equiv e⟩

/-- Existence of a lower semi-Weyl $2 \times 2$ completion `upperTriangularOp2 D₁ D₂ A₁₂` is
equivalent to an $n = 2$ `upperTriangularOp (twoDiagFamily D₁ D₂) A` completion. -/
theorem exists_upperTriangularOp2_isLowerSemiWeyl_iff
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiWeyl) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        (upperTriangularOp (twoDiagFamily D₁ D₂) A).IsLowerSemiWeyl) :=
  exists_upperTriangularOp2_iff_exists_upperTriangularOp D₁ D₂
    (fun T ↦ T.IsLowerSemiWeyl) fun e _ _ h ↦
      ⟨fun hT ↦ conj_eq_of_intertwine e h ▸ (hT.equiv_comp e).comp_equiv e.symm,
       fun hS ↦ inv_conj_eq_of_intertwine e h ▸ (hS.equiv_comp e.symm).comp_equiv e⟩

/-- Existence of an upper semi-Fredholm $2 \times 2$ completion `upperTriangularOp2 D₁ D₂ A₁₂` is
equivalent to an $n = 2$ `upperTriangularOp (twoDiagFamily D₁ D₂) A` completion. -/
theorem exists_upperTriangularOp2_isUpperSemiFredholm_iff
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        (upperTriangularOp (twoDiagFamily D₁ D₂) A).IsUpperSemiFredholm) :=
  exists_upperTriangularOp2_iff_exists_upperTriangularOp D₁ D₂
    (fun T ↦ T.IsUpperSemiFredholm) fun e _ _ h ↦
      ⟨fun hT ↦ conj_eq_of_intertwine e h ▸ (hT.equiv_comp e).comp_equiv e.symm,
       fun hS ↦ inv_conj_eq_of_intertwine e h ▸ (hS.equiv_comp e.symm).comp_equiv e⟩

/-- Existence of a lower semi-Fredholm $2 \times 2$ completion `upperTriangularOp2 D₁ D₂ A₁₂` is
equivalent to an $n = 2$ `upperTriangularOp (twoDiagFamily D₁ D₂) A` completion. -/
theorem exists_upperTriangularOp2_isLowerSemiFredholm_iff
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiFredholm) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        (upperTriangularOp (twoDiagFamily D₁ D₂) A).IsLowerSemiFredholm) :=
  exists_upperTriangularOp2_iff_exists_upperTriangularOp D₁ D₂
    (fun T ↦ T.IsLowerSemiFredholm) fun e _ _ h ↦
      ⟨fun hT ↦ conj_eq_of_intertwine e h ▸ (hT.equiv_comp e).comp_equiv e.symm,
       fun hS ↦ inv_conj_eq_of_intertwine e h ▸ (hS.equiv_comp e.symm).comp_equiv e⟩

/-- Existence of a Fredholm $2 \times 2$ completion `upperTriangularOp2 D₁ D₂ A₁₂` is equivalent
to an $n = 2$ `upperTriangularOp (twoDiagFamily D₁ D₂) A` completion. -/
theorem exists_upperTriangularOp2_isFredholm_iff
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsFredholm) ↔
      (∃ A : UpperTriangularEntries (twoSpaceFamily H₁ H₂),
        (upperTriangularOp (twoDiagFamily D₁ D₂) A).IsFredholm) :=
  exists_upperTriangularOp2_iff_exists_upperTriangularOp D₁ D₂
    (fun T ↦ T.IsFredholm) fun e _ _ h ↦ by
      simp_rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨conj_eq_of_intertwine e h ▸ (h1.equiv_comp e).comp_equiv e.symm,
          conj_eq_of_intertwine e h ▸ (h2.equiv_comp e).comp_equiv e.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨inv_conj_eq_of_intertwine e h ▸ (h1.equiv_comp e.symm).comp_equiv e,
          inv_conj_eq_of_intertwine e h ▸ (h2.equiv_comp e.symm).comp_equiv e⟩⟩

end OperatorMatrixTwoHilbertTransfer

/-! ### 2. Unitary Coordinate-Reversal Adjoint Duality -/

section AdjointDuality

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

private def revEquiv (n : ℕ) : Fin n ≃ Fin n :=
  { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }

private def finCast {H : Fin n → Type u} {i j : Fin n} (h : i = j) (x : H i) : H j := h ▸ x

private lemma finCast_add {H : Fin n → Type u} [∀ i, Add (H i)] {i j : Fin n} (h : i = j)
    (x y : H i) : finCast h (x + y) = finCast h x + finCast h y := by subst h; rfl

private lemma finCast_smul {H : Fin n → Type u} [∀ i, SMul ℂ (H i)] {i j : Fin n} (h : i = j)
    (c : ℂ) (x : H i) : finCast h (c • x) = c • finCast h x := by subst h; rfl

private lemma finCast_apply_eq {H : Fin n → Type u} (x : ∀ i, H i) {i j : Fin n} (h : i = j) :
    finCast h (x i) = x j := by subst h; rfl

private lemma finCast_rev_apply {H : Fin n → Type u} (x : ∀ j : Fin n, H j.rev)
    {a b : Fin n} (h1 : a.rev = b.rev) (h2 : a = b) :
    finCast (H := H) h1 (x a) = x b := by subst h2; rfl

private lemma norm_finCast {H : Fin n → Type u} [∀ i, Norm (H i)] {i j : Fin n} (h : i = j)
    (x : H i) : ‖finCast h x‖ = ‖x‖ := by subst h; rfl

/-- Linear isometric equivalence reversing coordinate indices `i ↦ i.rev` on `PiLp 2 H`. -/
noncomputable def revPiLpEquiv (H : Fin n → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] :
    PiLp 2 (fun i : Fin n ↦ H i.rev) ≃ₗᵢ[ℂ] PiLp 2 H where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ finCast (Fin.rev_rev i) (x i.rev))
      map_add' := fun x y ↦ PiLp.ext fun i ↦ finCast_add (Fin.rev_rev i) (x i.rev) (y i.rev)
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ finCast_smul (Fin.rev_rev i) c (x i.rev)
      invFun := fun y ↦ WithLp.toLp 2 (fun i : Fin n ↦ y i.rev)
      left_inv := fun x ↦ PiLp.ext fun i ↦
        finCast_rev_apply x.ofLp (Fin.rev_rev i.rev) (Fin.rev_rev i)
      right_inv := fun y ↦ PiLp.ext fun i ↦ finCast_apply_eq y.ofLp (Fin.rev_rev i) }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_equiv (revEquiv n) (fun _ ↦ by simp) fun i _ ↦ ?_
    change ‖finCast (Fin.rev_rev i) (x i.rev)‖ ^ 2 = ‖x i.rev‖ ^ 2
    rw [norm_finCast]

omit [∀ i, CompleteSpace (H i)] in
@[simp, grind =]
theorem revPiLpEquiv_symm_apply (y : PiLp 2 H) (i : Fin n) :
    (revPiLpEquiv H).symm y i = y i.rev := by
  unfold revPiLpEquiv
  rfl

/-- The reversed-order adjoint entries associated to `A : UpperTriangularEntries H`. -/
noncomputable def revUpperTriangularEntries (A : UpperTriangularEntries H) :
    UpperTriangularEntries (fun i : Fin n ↦ H i.rev) :=
  fun i j hij ↦ adjoint (A j.rev i.rev (Fin.rev_lt_rev.mpr hij))

@[simp, grind =]
theorem revUpperTriangularEntries_apply (A : UpperTriangularEntries H)
    (i j : Fin n) (hij : i < j) :
    revUpperTriangularEntries A i j hij =
      adjoint (A j.rev i.rev (Fin.rev_lt_rev.mpr hij)) := by
  unfold revUpperTriangularEntries
  rfl

private def castCLM {G : Fin n → Type u} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℂ (G i)] {a a' b b' : Fin n} (ha : a = a') (hb : b = b')
    (T : G a →L[ℂ] G b) : G a' →L[ℂ] G b' := by
  subst ha; subst hb; exact T

private lemma adjoint_castCLM {G : Fin n → Type u} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℂ (G i)] [∀ i, CompleteSpace (G i)]
    {a a' b b' : Fin n} (ha : a = a') (hb : b = b') (T : G a →L[ℂ] G b) :
    adjoint (castCLM ha hb T) = castCLM hb ha (adjoint T) := by
  subst ha; subst hb; rfl

omit [∀ i, CompleteSpace (H i)] in
private lemma castCLM_rev_eq
    (B : UpperTriangularEntries (fun i : Fin n ↦ H i.rev))
    {r r' q q' : Fin n} (hr : r' = r) (hq : q' = q)
    (hrr : r'.rev = r.rev) (hqq : q'.rev = q.rev)
    (hrq' : r' < q') (hrq : r < q) :
    castCLM (G := H) hqq hrr (B r' q' hrq') = B r q hrq := by
  subst hr; subst hq; rfl

/-- Right inverse to `revUpperTriangularEntries`, transporting entries on `fun i ↦ H i.rev`
back to `UpperTriangularEntries H` via coordinate reversal and Hilbert-space adjoints. -/
noncomputable def unrevUpperTriangularEntries
    (B : UpperTriangularEntries (fun i : Fin n ↦ H i.rev)) :
    UpperTriangularEntries H :=
  fun i j hij ↦
    castCLM (G := H) (Fin.rev_rev j) (Fin.rev_rev i)
      (adjoint (B j.rev i.rev (Fin.rev_lt_rev.mpr hij)))

@[simp, grind =]
theorem revUpperTriangularEntries_unrev
    (B : UpperTriangularEntries (fun i : Fin n ↦ H i.rev)) :
    revUpperTriangularEntries (unrevUpperTriangularEntries B) = B := by
  funext r q hrq
  dsimp [revUpperTriangularEntries, unrevUpperTriangularEntries]
  rw [adjoint_castCLM, ContinuousLinearMap.adjoint_adjoint]
  exact castCLM_rev_eq B (Fin.rev_rev r) (Fin.rev_rev q)
    (Fin.rev_rev r.rev) (Fin.rev_rev q.rev)
    (Fin.rev_lt_rev.mpr (Fin.rev_lt_rev.mpr hrq)) hrq

private lemma adjoint_entry_eq_of_eq {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (A : UpperTriangularEntries H) {i k s : Fin n} (hk : k = i) (his : i < s.rev)
    (hks : k < s.rev) (y : PiLp 2 H) :
    adjoint (A i s.rev his) (y i) = adjoint (A k s.rev hks) (y k) := by
  subst hk
  rfl

private lemma adjoint_entry_rev_eq {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (A : UpperTriangularEntries H) {i s : Fin n} (his : i < s.rev)
    (hsr : s < (revEquiv n) i) (y : PiLp 2 H) :
    adjoint (A i s.rev his) (y i) =
      adjoint (A ((revEquiv n) i).rev s.rev (Fin.rev_lt_rev.mpr hsr))
        (y ((revEquiv n) i).rev) :=
  adjoint_entry_eq_of_eq A (Fin.rev_rev i) his (Fin.rev_lt_rev.mpr hsr) y

/-- Hilbert-space adjoint duality for $T_n^d(A)$: conjugating `adjoint (upperTriangularOp D A)`
by the coordinate-reversal unitary equivalence `revPiLpEquiv H` yields the upper triangular
operator matrix `upperTriangularOp (fun i ↦ adjoint (D i.rev)) (revUpperTriangularEntries A)`. -/
theorem upperTriangularOp_adjoint_conj (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) :
    ((revPiLpEquiv H).symm.toContinuousLinearEquiv :
        PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)).comp
        (adjoint (upperTriangularOp D A)) =
      (upperTriangularOp (fun i ↦ adjoint (D i.rev)) (revUpperTriangularEntries A)).comp
        ((revPiLpEquiv H).symm.toContinuousLinearEquiv :
          PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)) := by
  refine DFunLike.ext _ _ fun y ↦ PiLp.ext fun s ↦ ?_
  refine ext_inner_left ℂ fun u ↦ ?_
  let x : PiLp 2 H := WithLp.toLp 2 (fun i : Fin n ↦ if hi : i = s.rev then hi ▸ u else 0)
  have hx_rev : x s.rev = u := by simp [x]
  have hx_ne {i : Fin n} (hi : i ≠ s.rev) : x i = 0 := by simp [x, hi]
  have hinner_lhs :
      ⟪x, adjoint (upperTriangularOp D A) y⟫_ℂ =
        ⟪u, ((revPiLpEquiv H).symm (adjoint (upperTriangularOp D A) y)) s⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_eq_single s.rev]
    · simp [hx_rev]
    · intro i hi
      simp [hx_ne hi]
  have hinner_rhs :
      ⟪x, adjoint (upperTriangularOp D A) y⟫_ℂ =
        ⟪u, (upperTriangularOp (fun i ↦ adjoint (D i.rev)) (revUpperTriangularEntries A)
          ((revPiLpEquiv H).symm y)) s⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    simp only [upperTriangularOp_apply, inner_add_left, sum_inner,
      revPiLpEquiv_symm_apply, revUpperTriangularEntries_apply]
    have hdiag :
        (∑ i : Fin n, ⟪D i (x i), y i⟫_ℂ) = ⟪u, adjoint (D s.rev) (y s.rev)⟫_ℂ := by
      rw [Fintype.sum_eq_single s.rev]
      · simp [hx_rev, ContinuousLinearMap.adjoint_inner_right]
      · intro i hi
        simp [hx_ne hi]
    have hoff :
        (∑ i : Fin n, ∑ j : Fin n,
          ⟪if hij : i < j then A i j hij (x j) else 0, y i⟫_ℂ) =
          ⟪u, ∑ r : Fin n, if hsr : s < r then
            adjoint (A r.rev s.rev (Fin.rev_lt_rev.mpr hsr)) (y r.rev) else 0⟫_ℂ := by
      have hterm (i j : Fin n) :
          ⟪if hij : i < j then A i j hij (x j) else 0, y i⟫_ℂ =
            if h : i < s.rev ∧ j = s.rev then ⟪u, adjoint (A i s.rev h.1) (y i)⟫_ℂ else 0 := by
        by_cases hj : j = s.rev
        · subst hj
          by_cases his : i < s.rev
          · simp [his, hx_rev, ContinuousLinearMap.adjoint_inner_right]
          · simp [his]
        · by_cases hij : i < j <;> simp [hij, hj, hx_ne hj]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner_sum :
          (∑ j : Fin n, ∑ i : Fin n,
            if h : i < s.rev ∧ j = s.rev then ⟪u, adjoint (A i s.rev h.1) (y i)⟫_ℂ else 0) =
            ∑ i : Fin n, if his : i < s.rev then ⟪u, adjoint (A i s.rev his) (y i)⟫_ℂ else 0 := by
        rw [Fintype.sum_eq_single s.rev]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases his : i < s.rev <;> simp [his]
        · intro j hj
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [hj]
      rw [hinner_sum, inner_sum]
      refine Finset.sum_equiv (revEquiv n) (fun _ ↦ by simp) fun i _ ↦ ?_
      by_cases his : i < s.rev
      · have hsr : s < (revEquiv n i) := by simpa [revEquiv] using Fin.rev_lt_rev.mpr his
        rw [dite_eq_left his, dite_eq_left hsr, adjoint_entry_rev_eq A his hsr y]
      · have hsr : ¬ s < (revEquiv n i) := fun h ↦
          his (by simpa [revEquiv] using Fin.rev_lt_rev.mpr h)
        rw [dite_eq_right his, dite_eq_right hsr, inner_zero_right]
    rw [Finset.sum_add_distrib, hdiag, hoff, ← inner_add_right]
  exact hinner_lhs.symm.trans hinner_rhs

/-- Direct coordinatewise lower-triangular formula for the Hilbert-space adjoint
`(upperTriangularOp D A)†` (`main.tex:93–94`). -/
theorem adjoint_upperTriangularOp_apply (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (A : UpperTriangularEntries H) (y : PiLp 2 H) (i : Fin n) :
    adjoint (upperTriangularOp D A) y i =
      adjoint (D i) (y i) +
        ∑ k : Fin n, if hki : k < i then adjoint (A k i hki) (y k) else 0 := by
  refine ext_inner_left ℂ fun u ↦ ?_
  let x : PiLp 2 H := WithLp.toLp 2 (fun j : Fin n ↦ if hj : j = i then hj ▸ u else 0)
  have hx_i : x i = u := by simp [x]
  have hx_ne {j : Fin n} (hj : j ≠ i) : x j = 0 := by simp [x, hj]
  have hinner_lhs :
      ⟪x, adjoint (upperTriangularOp D A) y⟫_ℂ = ⟪u, adjoint (upperTriangularOp D A) y i⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_eq_single i]
    · simp [hx_i]
    · intro j hj
      simp [hx_ne hj]
  have hinner_rhs :
      ⟪x, adjoint (upperTriangularOp D A) y⟫_ℂ =
        ⟪u, adjoint (D i) (y i) +
          ∑ k : Fin n, if hki : k < i then adjoint (A k i hki) (y k) else 0⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    simp only [upperTriangularOp_apply, inner_add_left, sum_inner]
    have hdiag : (∑ k : Fin n, ⟪D k (x k), y k⟫_ℂ) = ⟪u, adjoint (D i) (y i)⟫_ℂ := by
      rw [Fintype.sum_eq_single i]
      · simp [hx_i, ContinuousLinearMap.adjoint_inner_right]
      · intro k hk
        simp [hx_ne hk]
    have hoff :
        (∑ k : Fin n, ∑ j : Fin n,
          ⟪if hkj : k < j then A k j hkj (x j) else 0, y k⟫_ℂ) =
          ⟪u, ∑ k : Fin n, if hki : k < i then adjoint (A k i hki) (y k) else 0⟫_ℂ := by
      have hterm (k j : Fin n) :
          ⟪if hkj : k < j then A k j hkj (x j) else 0, y k⟫_ℂ =
            if h : k < i ∧ j = i then ⟪u, adjoint (A k i h.1) (y k)⟫_ℂ else 0 := by
        by_cases hj : j = i
        · subst j
          by_cases hki : k < i
          · simp [hki, hx_i, ContinuousLinearMap.adjoint_inner_right]
          · simp [hki]
        · by_cases hkj : k < j <;> simp [hkj, hj, hx_ne hj]
      simp_rw [hterm]
      rw [Finset.sum_comm, Fintype.sum_eq_single i]
      · rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k < i <;> simp [hki]
      · intro j hj
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hj]
    rw [Finset.sum_add_distrib, hdiag, hoff, ← inner_add_right]
  exact hinner_lhs.symm.trans hinner_rhs

/-- Inverse-direction adjoint duality for `unrevUpperTriangularEntries B`: conjugating
`adjoint (upperTriangularOp D (unrevUpperTriangularEntries B))` by `revPiLpEquiv H` yields
`upperTriangularOp (fun i ↦ adjoint (D i.rev)) B`. -/
theorem upperTriangularOp_unrev_adjoint_conj (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (B : UpperTriangularEntries (fun i : Fin n ↦ H i.rev)) :
    ((revPiLpEquiv H).symm.toContinuousLinearEquiv :
        PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)).comp
        (adjoint (upperTriangularOp D (unrevUpperTriangularEntries B))) =
      (upperTriangularOp (fun i ↦ adjoint (D i.rev)) B).comp
        ((revPiLpEquiv H).symm.toContinuousLinearEquiv :
          PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)) := by
  have h := upperTriangularOp_adjoint_conj D (unrevUpperTriangularEntries B)
  rwa [revUpperTriangularEntries_unrev B] at h

/-- Existential adjoint duality transfer: for any conjugation-invariant operator predicate `P`,
existence of `A` such that `P (adjoint (upperTriangularOp D A))` is equivalent to existence of
`B` such that `P (upperTriangularOp (fun i ↦ adjoint (D i.rev)) B)`. -/
theorem exists_upperTriangularOp_adjoint_iff
    (D : ∀ i : Fin n, H i →L[ℂ] H i)
    (P : ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X], (X →L[ℂ] X) → Prop)
    (hP : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y},
      (e : X →L[ℂ] Y).comp T = S.comp (e : X →L[ℂ] Y) → (P T ↔ P S)) :
    (∃ A : UpperTriangularEntries H, P (adjoint (upperTriangularOp D A))) ↔
      (∃ B : UpperTriangularEntries (fun i : Fin n ↦ H i.rev),
        P (upperTriangularOp (fun i ↦ adjoint (D i.rev)) B)) := by
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨revUpperTriangularEntries A, ?_⟩,
    fun ⟨B, hB⟩ ↦ ⟨unrevUpperTriangularEntries B, ?_⟩⟩
  · exact (hP e (upperTriangularOp_adjoint_conj D A)).mp hA
  · exact (hP e (upperTriangularOp_unrev_adjoint_conj D B)).mpr hB

end AdjointDuality

/-! ### 3. Sign-Reversed Spectral Memberships -/

section SpectralSignBridges

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma neg_eq_negEquiv_comp (T : E →L[ℂ] E) :
    -T = ((ContinuousLinearEquiv.neg ℂ : E ≃L[ℂ] E) : E →L[ℂ] E).comp T := by
  ext x; simp

private lemma not_pred_sub_iff {P : (E →L[ℂ] E) → Prop}
    (hneg : ∀ {S : E →L[ℂ] E}, P S →
      P (((ContinuousLinearEquiv.neg ℂ : E ≃L[ℂ] E) : E →L[ℂ] E).comp S))
    {T : E →L[ℂ] E} {μ : ℂ} :
    ¬ P (T - μ • (1 : E →L[ℂ] E)) ↔ ¬ P (μ • (1 : E →L[ℂ] E) - T) := by
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrw : μ • (1 : E →L[ℂ] E) - T = -(T - μ • (1 : E →L[ℂ] E)) := by abel
    rw [hrw, neg_eq_negEquiv_comp]
    exact hneg h
  · have hrw : T - μ • (1 : E →L[ℂ] E) = -(μ • (1 : E →L[ℂ] E) - T) := by abel
    rw [hrw, neg_eq_negEquiv_comp]
    exact hneg h

/-- `μ ∈ upperSemiFredholmSpectrum ℂ T` iff `μ • 1 - T` is not upper semi-Fredholm. -/
theorem mem_upperSemiFredholmSpectrum_iff_sub {T : E →L[ℂ] E} {μ : ℂ} :
    μ ∈ upperSemiFredholmSpectrum ℂ T ↔ ¬ (μ • (1 : E →L[ℂ] E) - T).IsUpperSemiFredholm := by
  rw [mem_upperSemiFredholmSpectrum_iff]
  exact not_pred_sub_iff fun h ↦ h.equiv_comp (ContinuousLinearEquiv.neg ℂ)

/-- `μ ∈ lowerSemiFredholmSpectrum ℂ T` iff `μ • 1 - T` is not lower semi-Fredholm. -/
theorem mem_lowerSemiFredholmSpectrum_iff_sub {T : E →L[ℂ] E} {μ : ℂ} :
    μ ∈ lowerSemiFredholmSpectrum ℂ T ↔ ¬ (μ • (1 : E →L[ℂ] E) - T).IsLowerSemiFredholm := by
  rw [mem_lowerSemiFredholmSpectrum_iff]
  exact not_pred_sub_iff fun h ↦ h.equiv_comp (ContinuousLinearEquiv.neg ℂ)

/-- `μ ∈ upperSemiWeylSpectrum ℂ T` iff `μ • 1 - T` is not upper semi-Weyl. -/
theorem mem_upperSemiWeylSpectrum_iff_sub {T : E →L[ℂ] E} {μ : ℂ} :
    μ ∈ upperSemiWeylSpectrum ℂ T ↔ ¬ (μ • (1 : E →L[ℂ] E) - T).IsUpperSemiWeyl := by
  rw [mem_upperSemiWeylSpectrum_iff]
  exact not_pred_sub_iff fun h ↦ h.equiv_comp (ContinuousLinearEquiv.neg ℂ)

/-- `μ ∈ lowerSemiWeylSpectrum ℂ T` iff `μ • 1 - T` is not lower semi-Weyl. -/
theorem mem_lowerSemiWeylSpectrum_iff_sub {T : E →L[ℂ] E} {μ : ℂ} :
    μ ∈ lowerSemiWeylSpectrum ℂ T ↔ ¬ (μ • (1 : E →L[ℂ] E) - T).IsLowerSemiWeyl := by
  rw [mem_lowerSemiWeylSpectrum_iff]
  exact not_pred_sub_iff fun h ↦ h.equiv_comp (ContinuousLinearEquiv.neg ℂ)

/-- `μ ∈ essentialSpectrum ℂ T` iff `μ • 1 - T` is not Fredholm. -/
theorem mem_essentialSpectrum_iff_sub {T : E →L[ℂ] E} {μ : ℂ} :
    μ ∈ essentialSpectrum ℂ T ↔ ¬ (μ • (1 : E →L[ℂ] E) - T).IsFredholm := by
  rw [essentialSpectrum_eq_upperSemiFredholmSpectrum_union_lowerSemiFredholmSpectrum,
    Set.mem_union, mem_upperSemiFredholmSpectrum_iff_sub, mem_lowerSemiFredholmSpectrum_iff_sub,
    isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm, not_and_or]

/-- `nullity (μ • 1 - T) = nullity (T - μ • 1)`. -/
theorem nullity_smul_one_sub (T : E →L[ℂ] E) (μ : ℂ) :
    (μ • (1 : E →L[ℂ] E) - T).nullity = (T - μ • (1 : E →L[ℂ] E)).nullity := by
  have hrw : μ • (1 : E →L[ℂ] E) - T = -(T - μ • (1 : E →L[ℂ] E)) := by abel
  rw [hrw, neg_eq_negEquiv_comp, nullity_equiv_comp]

/-- `deficiency (μ • 1 - T) = deficiency (T - μ • 1)`. -/
theorem deficiency_smul_one_sub (T : E →L[ℂ] E) (μ : ℂ) :
    (μ • (1 : E →L[ℂ] E) - T).deficiency = (T - μ • (1 : E →L[ℂ] E)).deficiency := by
  have hrw : μ • (1 : E →L[ℂ] E) - T = -(T - μ • (1 : E →L[ℂ] E)) := by abel
  rw [hrw, neg_eq_negEquiv_comp, deficiency_equiv_comp]

/-- `IsClosed (range (μ • 1 - T)) ↔ IsClosed (range (T - μ • 1))`. -/
theorem isClosed_range_smul_one_sub (T : E →L[ℂ] E) (μ : ℂ) :
    IsClosed ((μ • (1 : E →L[ℂ] E) - T).range : Set E) ↔
      IsClosed ((T - μ • (1 : E →L[ℂ] E)).range : Set E) := by
  have hrange : ((μ • (1 : E →L[ℂ] E) - T).range : Set E) =
      ((T - μ • (1 : E →L[ℂ] E)).range : Set E) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩
    · rw [map_neg, ← hx]; simp [sub_eq_add_neg]
    · rw [map_neg, ← hx]; simp [sub_eq_add_neg]
  rw [hrange]

end SpectralSignBridges

/-! ### 4. Section 1 Preliminaries (`POMOCNALEMA`, `KATOZATVOREN`, `VEZA`, `DODATNALEMA`) -/

section Preliminaries

/-- **Theorem 1.2 (`\label{KATOZATVOREN}`, Kato's lemma)**: if $T \in \mathcal{B}(\mathcal{H})$
has finite deficiency $\beta(T) < \infty$, then $\mathcal{R}(T)$ is closed. -/
theorem isClosed_range_of_deficiency_lt_top {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hβ : T.deficiency < ⊤) :
    IsClosed (T.range : Set H) := by
  have : FiniteDimensional ℂ (H ⧸ T.range) := (T.deficiency_lt_top_iff).mp hβ
  exact T.isClosed_range_of_finite_coker

/-- **Lemma 1.3(a)**: for $T \in \mathcal{B}(\mathcal{H})$ with closed range,
$\alpha(T) = \beta(T^*)$. -/
theorem nullity_eq_deficiency_adjoint_of_isClosed_range {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hclosed : IsClosed (T.range : Set H)) :
    T.nullity = (adjoint T).deficiency :=
  (deficiency_adjoint_eq_nullity T hclosed).symm

/-- **Lemma 1.3(a)**: for $T \in \mathcal{B}(\mathcal{H})$ with closed range,
$\beta(T) = \alpha(T^*)$. -/
theorem deficiency_eq_nullity_adjoint_of_isClosed_range {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hclosed : IsClosed (T.range : Set H)) :
    T.deficiency = (adjoint T).nullity :=
  (nullity_adjoint_eq_deficiency T hclosed).symm

/-- **Lemma 1.3(b)**: $T \in \Phi_+(\mathcal{H})$ iff
$T^* \in \Phi_-(\mathcal{H})$. -/
theorem isUpperSemiFredholm_iff_isLowerSemiFredholm_adjoint {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    T.IsUpperSemiFredholm ↔ (adjoint T).IsLowerSemiFredholm :=
  (isLowerSemiFredholm_adjoint_iff T).symm

/-- **Lemma 1.3(c)**: $T \in \Phi_-(\mathcal{H})$ iff
$T^* \in \Phi_+(\mathcal{H})$. -/
theorem isLowerSemiFredholm_iff_isUpperSemiFredholm_adjoint {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    T.IsLowerSemiFredholm ↔ (adjoint T).IsUpperSemiFredholm :=
  (isUpperSemiFredholm_adjoint_iff T).symm

/-- **Lemma 1.3(d)**: for $T \in \mathcal{B}(\mathcal{H})$ with closed range,
$\mathrm{ind}_{\mathrm{ext}}(T^*) = -\mathrm{ind}_{\mathrm{ext}}(T)$. -/
theorem extendedIndex_adjoint_of_isClosed_range {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hclosed : IsClosed (T.range : Set H)) :
    (adjoint T).extendedIndex = -T.extendedIndex :=
  extendedIndex_adjoint T hclosed

private lemma finrank_ker_eq_finrank_coker_of_nullity_eq_deficiency {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S T : H →L[ℂ] H} (h : S.nullity = T.deficiency) :
    Module.finrank ℂ S.ker = Module.finrank ℂ (H ⧸ T.range) := by
  by_cases hS : FiniteDimensional ℂ S.ker
  · have hβ : T.range.CoFG :=
      (T.deficiency_lt_top_iff).mp (h ▸ (S.nullity_lt_top_iff).mpr hS)
    have h1 : (Module.finrank ℂ S.ker : ℕ∞) = S.nullity := by
      rw [S.nullity_def, LinearMap.nullity_def, ← finrank_eq_rank, Cardinal.toENat_nat]
    have h2 : (Module.finrank ℂ (H ⧸ T.range) : ℕ∞) = T.deficiency := by
      rw [T.deficiency_def, LinearMap.deficiency_def, ← finrank_eq_rank, Cardinal.toENat_nat]
    exact Nat.cast_injective (h1.trans (h.trans h2.symm))
  · have hβ : ¬ T.range.CoFG :=
      (T.deficiency_eq_top_iff).mp (h ▸ (S.nullity_eq_top_iff).mpr hS)
    rw [Module.finrank_of_infinite_dimensional hS, Module.finrank_of_infinite_dimensional hβ]

/-- **Lemma 1.3(d) (`\label{VEZA}`, integer index form)**: for $T \in \mathcal{B}(\mathcal{H})$
with closed range, $\mathrm{ind}(T^*) = -\mathrm{ind}(T)$. -/
theorem index_adjoint_of_isClosed_range {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hclosed : IsClosed (T.range : Set H)) :
    (adjoint T).index = -T.index := by
  have h1 := finrank_ker_eq_finrank_coker_of_nullity_eq_deficiency
    (deficiency_eq_nullity_adjoint_of_isClosed_range hclosed).symm
  have h2 := finrank_ker_eq_finrank_coker_of_nullity_eq_deficiency
    (nullity_eq_deficiency_adjoint_of_isClosed_range hclosed)
  simp only [ContinuousLinearMap.index_eq_finrank_sub, h1, h2]
  omega

/-- **Lemma 1.4**: for $T \in \mathcal{B}(\mathcal{H})$, $\mathcal{R}(T)$
is closed if and only if $\mathcal{R}(T^*)$ is closed. -/
theorem isClosed_range_iff_isClosed_range_adjoint {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    IsClosed (T.range : Set H) ↔ IsClosed ((adjoint T).range : Set H) :=
  T.isClosed_range_adjoint_iff.symm

/-- **Lemma 1.1(i) (`\label{POMOCNALEMA}`, operator form)**: if $T_n^d(A)$ is upper semi-Fredholm
on $X_1 \oplus \cdots \oplus X_n$ ($n \ge 1$), then its top-left diagonal entry $D_1$ is upper
semi-Fredholm. -/
theorem upperSemiFredholm_topLeft_of_upperTriangularOp {n : ℕ} [NeZero n]
    {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hup : (upperTriangularOp D A).IsUpperSemiFredholm) :
    (D 0).IsUpperSemiFredholm := by
  let ι₀ : H 0 →L[ℂ] PiLp 2 H :=
    (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single (R := ℂ) (φ := H) 0)
  have hι₀_apply (x : H 0) (i : Fin n) : ι₀ x i = Pi.single (M := H) 0 x i := rfl
  have hι₀_norm (x : H 0) : ‖ι₀ x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fintype.sum_eq_single (0 : Fin n)]
    · simp [hι₀_apply]
    · intro i hi
      simp [hι₀_apply, Pi.single_eq_of_ne hi]
  have hι₀_inj : Function.Injective ι₀ := fun x y hxy ↦ by
    have hsub : ι₀ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp ((hι₀_norm _).symm.trans (by simp [hsub])))
  have hintertwine : (upperTriangularOp D A).comp ι₀ = ι₀.comp (D 0) := by
    ext x i
    by_cases hi : i = 0
    · subst hi
      simp only [ContinuousLinearMap.comp_apply, upperTriangularOp_apply, hι₀_apply,
        Pi.single_eq_same]
      rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        split_ifs with h0j
        · simp [Pi.single_eq_of_ne h0j.ne']
        · rfl
    · simp only [ContinuousLinearMap.comp_apply, upperTriangularOp_apply, hι₀_apply,
        Pi.single_eq_of_ne hi, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · have hj0 : j ≠ 0 := fun hj ↦ by subst hj; exact Fin.not_lt_zero i hij
        simp [Pi.single_eq_of_ne hj0]
      · rfl
  have hker_sub :
      (D 0).ker ≤ (upperTriangularOp D A).ker.comap (ι₀ : H 0 →ₗ[ℂ] PiLp 2 H) := by
    intro x hx
    change upperTriangularOp D A (ι₀ x) = 0
    have hcomp := DFunLike.congr_fun hintertwine x
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [hcomp, show D 0 x = 0 from hx, map_zero]
  let restrictKer : (D 0).ker →ₗ[ℂ] (upperTriangularOp D A).ker.comap (ι₀ : H 0 →ₗ[ℂ] PiLp 2 H) :=
    { toFun := fun x ↦ ⟨x.1, hker_sub x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let liftKer :
      (upperTriangularOp D A).ker.comap (ι₀ : H 0 →ₗ[ℂ] PiLp 2 H) →ₗ[ℂ]
        (upperTriangularOp D A).ker :=
    { toFun := fun a ↦ ⟨ι₀ a.1, a.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have : FiniteDimensional ℂ (upperTriangularOp D A).ker := hup.finite_ker
  have : FiniteDimensional ℂ ((upperTriangularOp D A).ker.comap (ι₀ : H 0 →ₗ[ℂ] PiLp 2 H)) :=
    FiniteDimensional.of_injective liftKer fun a b hab ↦
      Subtype.ext (hι₀_inj (congrArg Subtype.val hab))
  have hker_fin : FiniteDimensional ℂ (D 0).ker :=
    FiniteDimensional.of_injective restrictKer fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val :
        (upperTriangularOp D A).ker.comap (ι₀ : H 0 →ₗ[ℂ] PiLp 2 H) → H 0) hxy)
  have hclosed_comp : IsClosed (((upperTriangularOp D A).comp ι₀).range : Set (PiLp 2 H)) := by
    have hι₀_closed : IsClosed (ι₀.range : Set (PiLp 2 H)) := by
      have hanti : AntilipschitzWith 1 ι₀ := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub, hι₀_norm, le_rfl]
      exact hanti.isClosed_range ι₀.uniformContinuous
    have hι₀_up : ι₀.IsUpperSemiFredholm :=
      .of_isClosed_range_of_finite_ker ι₀ hι₀_closed
        (by rw [LinearMap.ker_eq_bot.mpr hι₀_inj]; infer_instance)
    exact (hup.comp hι₀_up).isClosed_range
  have hrange_eq : ((D 0).range : Set (H 0)) =
      ι₀ ⁻¹' (((upperTriangularOp D A).comp ι₀).range : Set (PiLp 2 H)) := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, hintertwine, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg ι₀ hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hι₀_inj hx⟩⟩
  have hclosed : IsClosed ((D 0).range : Set (H 0)) := by
    rw [hrange_eq]
    exact hclosed_comp.preimage ι₀.continuous
  exact .of_isClosed_range_of_finite_ker (D 0) hclosed hker_fin

/-- **Lemma 1.1(i)**: $\sigma_{\mathrm{SF}+}(D_1) \subseteq
\sigma_{\mathrm{SF}+}(T_n^d(A))$. -/
theorem upperSemiFredholmSpectrum_topLeft_subset {n : ℕ} [NeZero n]
    {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) (A : UpperTriangularEntries H) :
    upperSemiFredholmSpectrum ℂ (D 0) ⊆ upperSemiFredholmSpectrum ℂ (upperTriangularOp D A) := by
  intro μ hμ hup
  rw [upperTriangularOp_sub_smul_one] at hup
  exact hμ (upperSemiFredholm_topLeft_of_upperTriangularOp hup)

/-- **Lemma 1.1(ii) (`\label{POMOCNALEMA}`, general `NeZero n` form)**: if $T_n^d(A)$ is lower
semi-Fredholm on $\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n$ ($n \ge 1$), then its
bottom-right diagonal entry $D_n$ (`D (0 : Fin n).rev`) is lower semi-Fredholm. -/
theorem lowerSemiFredholm_last_of_upperTriangularOp {n : ℕ} [NeZero n]
    {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hlow : (upperTriangularOp D A).IsLowerSemiFredholm) :
    (D (0 : Fin n).rev).IsLowerSemiFredholm := by
  have hadj_up : (adjoint (upperTriangularOp D A)).IsUpperSemiFredholm :=
    (isUpperSemiFredholm_adjoint_iff _).mpr hlow
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  have hrev_up :
      (upperTriangularOp (fun i ↦ adjoint (D i.rev))
        (revUpperTriangularEntries A)).IsUpperSemiFredholm :=
    conj_eq_of_intertwine e (upperTriangularOp_adjoint_conj D A) ▸
      (hadj_up.equiv_comp e).comp_equiv e.symm
  have htop_up : (adjoint (D (0 : Fin n).rev)).IsUpperSemiFredholm :=
    upperSemiFredholm_topLeft_of_upperTriangularOp hrev_up
  exact (isUpperSemiFredholm_adjoint_iff (D (0 : Fin n).rev)).mp htop_up

/-- **Lemma 1.1(ii) (`\label{POMOCNALEMA}`, general `NeZero n` form)**:
$\sigma_{\mathrm{SF}-}(D_n) \subseteq \sigma_{\mathrm{SF}-}(T_n^d(A))$. -/
theorem lowerSemiFredholmSpectrum_last_subset {n : ℕ} [NeZero n]
    {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) (A : UpperTriangularEntries H) :
    lowerSemiFredholmSpectrum ℂ (D (0 : Fin n).rev) ⊆
      lowerSemiFredholmSpectrum ℂ (upperTriangularOp D A) := by
  intro μ hμ hlow
  rw [upperTriangularOp_sub_smul_one] at hlow
  exact hμ (lowerSemiFredholm_last_of_upperTriangularOp hlow)

/-- **Lemma 1.1(ii) (`\label{POMOCNALEMA}`, operator form)**: if $T_n^d(A)$ is lower
semi-Fredholm on $\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n$ ($n \ge 1$), then its
bottom-right diagonal entry $D_n$ (`D (Fin.last _)`) is lower semi-Fredholm. -/
theorem lowerSemiFredholm_bottomRight_of_upperTriangularOp {m : ℕ}
    {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin (m + 1), H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hlow : (upperTriangularOp D A).IsLowerSemiFredholm) :
    (D (Fin.last m)).IsLowerSemiFredholm := by
  rw [← Fin.rev_zero]
  exact lowerSemiFredholm_last_of_upperTriangularOp hlow

/-- **Lemma 1.1(ii)**: $\sigma_{\mathrm{SF}-}(D_n) \subseteq
\sigma_{\mathrm{SF}-}(T_n^d(A))$. -/
theorem lowerSemiFredholmSpectrum_bottomRight_subset {m : ℕ}
    {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (D : ∀ i : Fin (m + 1), H i →L[ℂ] H i) (A : UpperTriangularEntries H) :
    lowerSemiFredholmSpectrum ℂ (D (Fin.last m)) ⊆
      lowerSemiFredholmSpectrum ℂ (upperTriangularOp D A) := by
  rw [← Fin.rev_zero]
  exact lowerSemiFredholmSpectrum_last_subset D A

end Preliminaries

end Papers.arxiv_2112_02350
