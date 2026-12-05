module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04989.ClubConstruction
public import Papers.arxiv_2112_04989.DoublyExtendedLRS1w
public import Papers.arxiv_2112_04989.OrbitalConstruction

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Concatenation of Constant Rank-Profile Codes and Non-Orbitality Remarks

Formalization of Remarks 6.3, 6.4 (Section 6.1, `sec:orbital`), and 7.16 (Section 7.2,
`sec:non-hom2`) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of
one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean
axioms.

## Main declarations

* `concatBlockLen`, `concatGenMatrix`, `isConstantRankProfile_concatGenMatrix`
  (Remark 6.3: horizontal concatenation of constant rank-profile codes preserves the constant
  rank-profile property).
* `scaledLinearSet`, `ncard_orbit_ge_of_finrank_one`, `IsOrbitalUnion`,
  `IsOrbitalFamily.isOrbitalUnion`, `isOrbitalUnion_of_orbitalPartition`,
  `isConstantRankProfile_of_orbitalPartition` (orbit-union and concatenation framework for
  Section 6.1 orbital constructions).
* `not_isOrbitalUnion_extLRSSystem` (Remark 6.4: for $[E : F] \ge 2$, the $2$-dimensional
  doubly-extended linearized Reed–Solomon system cannot be obtained as a union of orbits of
  projectively transitive subgroups of $\mathrm{GL}_2(E)$, even up to system equivalence).
* `not_isOrbitalUnion_liftingSystem`, `not_isOrbitalUnion_clubLifting` (Remark 7.16: when $s \ge 1$,
  $L_{\mathcal{U}} \ne \mathrm{PG}(1, E)$, and $|L_{\mathcal{U}_i}| \ge 2$ for every $i$, the
  lifting $\mathcal{M}(\mathcal{U})$ cannot be obtained as a concatenation/union of orbital
  constructions, instantiated explicitly on the trace $(m - 1)$-club lifting of Section 7.2).

## Source correspondence

* `main.tex` (Section 6.1, Remarks at lines 1074–1076 and
  1080–1083; Section 7.2 / `sec:non-hom2`, Remark at lines 1449–1454).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Function Matrix
open scoped LinearAlgebra.Projectivization

/-! ### 1. Concatenation of constant rank-profile codes (Remark 6.3) -/

section Concatenation

/-- Concatenated block-length tuple $\mathbf{n}_1 \mathbin{\Vert} \mathbf{n}_2 \in
\mathbb{N}^{t_1 + t_2}$. -/
def concatBlockLen {t₁ t₂ : ℕ} (n₁ : Fin t₁ → ℕ) (n₂ : Fin t₂ → ℕ) : Fin (t₁ + t₂) → ℕ :=
  Fin.append n₁ n₂

@[simp] theorem concatBlockLen_castAdd {t₁ t₂ : ℕ} (n₁ : Fin t₁ → ℕ) (n₂ : Fin t₂ → ℕ)
    (i : Fin t₁) : concatBlockLen n₁ n₂ (Fin.castAdd t₂ i) = n₁ i :=
  Fin.append_left n₁ n₂ i

@[simp] theorem concatBlockLen_natAdd {t₁ t₂ : ℕ} (n₁ : Fin t₁ → ℕ) (n₂ : Fin t₂ → ℕ)
    (j : Fin t₂) : concatBlockLen n₁ n₂ (Fin.natAdd t₁ j) = n₂ j :=
  Fin.append_right n₁ n₂ j

theorem concatBlockLen_lt {t₁ t₂ : ℕ} (n₁ : Fin t₁ → ℕ) (n₂ : Fin t₂ → ℕ)
    (idx : Fin (t₁ + t₂)) (h : idx.1 < t₁) : concatBlockLen n₁ n₂ idx = n₁ ⟨idx.1, h⟩ := by
  have hidx : idx = Fin.castAdd t₂ ⟨idx.1, h⟩ := Fin.ext rfl
  conv_lhs => rw [hidx]
  exact concatBlockLen_castAdd n₁ n₂ ⟨idx.1, h⟩

theorem concatBlockLen_not_lt {t₁ t₂ : ℕ} (n₁ : Fin t₁ → ℕ) (n₂ : Fin t₂ → ℕ)
    (idx : Fin (t₁ + t₂)) (h : ¬ idx.1 < t₁) :
    concatBlockLen n₁ n₂ idx = n₂ ⟨idx.1 - t₁, by omega⟩ := by
  have hidx : idx = Fin.natAdd t₁ ⟨idx.1 - t₁, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [hidx]
  exact concatBlockLen_natAdd n₁ n₂ ⟨idx.1 - t₁, by omega⟩

/-- Horizontal concatenation $(G_1 \mid G_2)$ of block generator matrices of $k$ rows. -/
def concatGenMatrix {E : Type*} {k t₁ t₂ : ℕ} {n₁ : Fin t₁ → ℕ} {n₂ : Fin t₂ → ℕ}
    (G₁ : (i : Fin t₁) → Matrix (Fin k) (Fin (n₁ i)) E)
    (G₂ : (j : Fin t₂) → Matrix (Fin k) (Fin (n₂ j)) E) :
    (idx : Fin (t₁ + t₂)) → Matrix (Fin k) (Fin (concatBlockLen n₁ n₂ idx)) E :=
  fun idx ↦
    if h : idx.1 < t₁ then
      (G₁ ⟨idx.1, h⟩).submatrix id (Fin.cast (concatBlockLen_lt n₁ n₂ idx h))
    else
      (G₂ ⟨idx.1 - t₁, by omega⟩).submatrix id (Fin.cast (concatBlockLen_not_lt n₁ n₂ idx h))

private lemma vecMul_concatGenMatrix_castAdd {E : Type*} [CommRing E]
    {k t₁ t₂ : ℕ} {n₁ : Fin t₁ → ℕ} {n₂ : Fin t₂ → ℕ}
    (G₁ : (i : Fin t₁) → Matrix (Fin k) (Fin (n₁ i)) E)
    (G₂ : (j : Fin t₂) → Matrix (Fin k) (Fin (n₂ j)) E)
    (v : Fin k → E) (i : Fin t₁) :
    (vecFlatEquiv.symm (v ᵥ* blockMatrix (concatGenMatrix G₁ G₂))) (Fin.castAdd t₂ i) =
      (vecFlatEquiv.symm (v ᵥ* blockMatrix G₁) i) ∘ Fin.cast (concatBlockLen_castAdd n₁ n₂ i) := by
  ext s
  simp only [vecFlatEquiv_symm_apply, vecMul, dotProduct, blockMatrix_apply, concatGenMatrix,
    Fin.val_castAdd, i.2, ↓reduceDIte, Matrix.submatrix_apply, id_eq, Function.comp_apply]

private lemma vecMul_concatGenMatrix_natAdd {E : Type*} [CommRing E]
    {k t₁ t₂ : ℕ} {n₁ : Fin t₁ → ℕ} {n₂ : Fin t₂ → ℕ}
    (G₁ : (i : Fin t₁) → Matrix (Fin k) (Fin (n₁ i)) E)
    (G₂ : (j : Fin t₂) → Matrix (Fin k) (Fin (n₂ j)) E)
    (v : Fin k → E) (j : Fin t₂) :
    (vecFlatEquiv.symm (v ᵥ* blockMatrix (concatGenMatrix G₁ G₂))) (Fin.natAdd t₁ j) =
      (vecFlatEquiv.symm (v ᵥ* blockMatrix G₂) j) ∘ Fin.cast (concatBlockLen_natAdd n₁ n₂ j) := by
  ext s
  have hnot : ¬ (Fin.natAdd t₁ j).1 < t₁ := by simp
  simp only [vecFlatEquiv_symm_apply, vecMul, dotProduct, blockMatrix_apply, concatGenMatrix,
    hnot, ↓reduceDIte, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hk : ∀ (k' : Fin t₂) (hkt : k' = j)
      (h₁ : concatBlockLen n₁ n₂ (Fin.natAdd t₁ j) = n₂ k')
      (h₂ : concatBlockLen n₁ n₂ (Fin.natAdd t₁ j) = n₂ j),
      G₂ k' r (Fin.cast h₁ s) = G₂ j r (Fin.cast h₂ s) := fun k' hkt _ _ ↦ by
    subst hkt; rfl
  rw [hk ⟨(Fin.natAdd t₁ j).1 - t₁, by omega⟩ (Fin.ext (by simp))]

private lemma vecRank_comp_fin_cast {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₂ → E) :
    vecRank F (u ∘ Fin.cast h) = vecRank F u := by
  subst h; rfl

private lemma antitone_eq_of_perm {t : ℕ} {f g : Fin t → ℕ}
    (hf : Antitone f) (hg : Antitone g) (hperm : (List.ofFn f).Perm (List.ofFn g)) : f = g :=
  List.ofFn_injective (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le) hperm)

private lemma list_ofFn_finAppend {t₁ t₂ : ℕ} (f : Fin t₁ → ℕ) (g : Fin t₂ → ℕ) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases h : i < t₁
  · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn]
    have hi_eq : (⟨i, by simpa using hi₁⟩ : Fin (t₁ + t₂)) = Fin.castAdd t₂ ⟨i, h⟩ :=
      Fin.ext rfl
    rw [hi_eq, Fin.append_left]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h), List.getElem_ofFn]
    have hi_len : i - t₁ < t₂ := by
      have hi1 : i < t₁ + t₂ := by simpa using hi₁
      omega
    have hi_eq : (⟨i, by simpa using hi₁⟩ : Fin (t₁ + t₂)) = Fin.natAdd t₁ ⟨i - t₁, hi_len⟩ :=
      Fin.ext (by simp; omega)
    rw [hi_eq, Fin.append_right]
    congr 1; exact Fin.ext (by simp)

/-- **Remark 6.3**: the horizontal concatenation of two constant rank-profile sum-rank codes
generated by block matrices $G_1$ and $G_2$ of $k$ rows is again a constant rank-profile code,
whose rank-profile is the sorted merge of the two component rank-profiles. -/
theorem isConstantRankProfile_concatGenMatrix {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k t₁ t₂ : ℕ} {n₁ : Fin t₁ → ℕ} {n₂ : Fin t₂ → ℕ}
    {C₁ : Submodule E (VecSumRank E n₁)} {C₂ : Submodule E (VecSumRank E n₂)}
    {G₁ : (i : Fin t₁) → Matrix (Fin k) (Fin (n₁ i)) E}
    {G₂ : (j : Fin t₂) → Matrix (Fin k) (Fin (n₂ j)) E}
    (hk₁ : Module.finrank E C₁ = k) (hk₂ : Module.finrank E C₂ = k)
    (hG₁ : (flatCode C₁).IsGeneratorMatrix (blockMatrix G₁))
    (hG₂ : (flatCode C₂).IsGeneratorMatrix (blockMatrix G₂))
    {μ₁ : Fin t₁ → ℕ} {μ₂ : Fin t₂ → ℕ}
    (hcr₁ : IsConstantRankProfile F C₁ μ₁) (hcr₂ : IsConstantRankProfile F C₂ μ₂)
    {C : Submodule E (VecSumRank E (concatBlockLen n₁ n₂))}
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix (concatGenMatrix G₁ G₂))) :
    ∃ μ : Fin (t₁ + t₂) → ℕ, IsConstantRankProfile F C μ ∧
      (List.ofFn μ).Perm (List.ofFn μ₁ ++ List.ofFn μ₂) := by
  have hinj₁ := vecMulLinear_injective_of_isGeneratorMatrix hk₁ hG₁
  have hinj₂ := vecMulLinear_injective_of_isGeneratorMatrix hk₂ hG₂
  have hcode_prof : ∀ {c : VecSumRank E (concatBlockLen n₁ n₂)}, c ∈ C → c ≠ 0 →
      (List.ofFn (vecRankProfile F c)).Perm (List.ofFn μ₁ ++ List.ofFn μ₂) := by
    intro c hc hc0
    have hc_gen : vecFlatEquiv c ∈ (blockMatrix (concatGenMatrix G₁ G₂)).generatedBy := by
      rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact mem_flatCode_iff.mpr (by simpa using hc)
    obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
    have hv0 : v ≠ 0 := fun h0 ↦ hc0 (vecFlatEquiv.injective
      (by rw [map_zero, ← hv, h0, Matrix.zero_vecMul]))
    have hc_eq : c = vecFlatEquiv.symm (v ᵥ* blockMatrix (concatGenMatrix G₁ G₂)) := by
      rw [hv, LinearEquiv.symm_apply_apply]
    let c₁ : VecSumRank E n₁ := vecFlatEquiv.symm (v ᵥ* blockMatrix G₁)
    let c₂ : VecSumRank E n₂ := vecFlatEquiv.symm (v ᵥ* blockMatrix G₂)
    have hc₁C : c₁ ∈ C₁ := by
      rw [← mem_flatCode_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG₁]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v, by simp⟩
    have hc₂C : c₂ ∈ C₂ := by
      rw [← mem_flatCode_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG₂]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v, by simp⟩
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hv0 <| hinj₁ <| by
      have h1 := congrArg vecFlatEquiv h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      simpa [Matrix.vecMulLinear_apply] using h1
    have hc₂0 : c₂ ≠ 0 := fun h0 ↦ hv0 <| hinj₂ <| by
      have h1 := congrArg vecFlatEquiv h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      simpa [Matrix.vecMulLinear_apply] using h1
    have hlist_split : vecRankList F c = Fin.append (vecRankList F c₁) (vecRankList F c₂) := by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.append_left]
        change vecRank F (c (Fin.castAdd t₂ i)) = vecRank F (c₁ i)
        rw [hc_eq, vecMul_concatGenMatrix_castAdd G₁ G₂ v i, vecRank_comp_fin_cast]
      · rw [Fin.append_right]
        change vecRank F (c (Fin.natAdd t₁ j)) = vecRank F (c₂ j)
        rw [hc_eq, vecMul_concatGenMatrix_natAdd G₁ G₂ v j, vecRank_comp_fin_cast]
    have hperm_c : (List.ofFn (vecRankProfile F c)).Perm
        (List.ofFn (vecRankList F c₁) ++ List.ofFn (vecRankList F c₂)) := by
      refine ((Tuple.sortDesc (vecRankList F c)).ofFn_comp_perm (vecRankList F c)).trans ?_
      rw [hlist_split, list_ofFn_finAppend]
    have hperm₁ : (List.ofFn (vecRankList F c₁)).Perm (List.ofFn μ₁) := by
      rw [← (isConstantRankProfile_def C₁ μ₁).mp hcr₁ c₁ hc₁C hc₁0]
      exact ((Tuple.sortDesc (vecRankList F c₁)).ofFn_comp_perm (vecRankList F c₁)).symm
    have hperm₂ : (List.ofFn (vecRankList F c₂)).Perm (List.ofFn μ₂) := by
      rw [← (isConstantRankProfile_def C₂ μ₂).mp hcr₂ c₂ hc₂C hc₂0]
      exact ((Tuple.sortDesc (vecRankList F c₂)).ofFn_comp_perm (vecRankList F c₂)).symm
    exact hperm_c.trans (hperm₁.append hperm₂)
  by_cases hCbot : C = ⊥
  · let μ : Fin (t₁ + t₂) → ℕ :=
      Fin.append μ₁ μ₂ ∘ Tuple.sortDesc (Fin.append μ₁ μ₂)
    refine ⟨μ, fun c hc hc0 ↦ False.elim (hc0 (by rwa [hCbot, Submodule.mem_bot] at hc)), ?_⟩
    rw [← list_ofFn_finAppend]
    exact (Tuple.sortDesc (Fin.append μ₁ μ₂)).ofFn_comp_perm (Fin.append μ₁ μ₂)
  · obtain ⟨c₀, hc₀C, hc₀0⟩ := C.ne_bot_iff.mp hCbot
    refine ⟨vecRankProfile F c₀, fun c hc hc0 ↦ ?_, hcode_prof hc₀C hc₀0⟩
    exact antitone_eq_of_perm (antitone_vecRankProfile c) (antitone_vecRankProfile c₀)
      ((hcode_prof hc hc0).trans (hcode_prof hc₀C hc₀0).symm)

end Concatenation

/-! ### 2. Projective linear-set size and orbital unions -/

section OrbitalUnions

private def unitScaleLinearEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] (k : ℕ)
    (c : Eˣ) : (Fin k → E) ≃ₗ[F] (Fin k → E) where
  toFun x := (c : E) • x
  invFun x := ((c⁻¹ : Eˣ) : E) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := smul_add (c : E) x y
  map_smul' r x := by ext p; simp [Algebra.smul_def, mul_left_comm]

private lemma finrank_map_unitScale {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (W : Submodule F (Fin k → E)) (c : Eˣ) :
    Module.finrank F
        (W.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) =
      Module.finrank F W :=
  (unitScaleLinearEquiv k c).finrank_map_eq W

private lemma finrank_inf_map_unitScale {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (W : Submodule F (Fin k → E)) (H : Submodule E (Fin k → E)) (c : Eˣ) :
    Module.finrank F ↥(W ⊓ H.restrictScalars F) =
      Module.finrank F
        ↥((W.map (((c : E) •
            (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) ⊓
          H.restrictScalars F) := by
  let sLin := unitScaleLinearEquiv (F := F) k c
  have hmap : (W ⊓ H.restrictScalars F).map sLin.toLinearMap =
      W.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) ⊓
        H.restrictScalars F := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxW, hxH⟩, rfl⟩
      exact ⟨⟨x, hxW, rfl⟩, H.smul_mem (c : E) hxH⟩
    · rintro ⟨⟨x, hxW, rfl⟩, hyH⟩
      refine ⟨x, ⟨hxW, ?_⟩, rfl⟩
      have hsm := H.smul_mem ((c⁻¹ : Eˣ) : E) hyH
      simpa [smul_smul] using hsm
  rw [← hmap, sLin.finrank_map_eq]

/-- Well-defined linear set $L_{[\mathcal{U}]} = L_{\mathcal{U}} \subseteq \mathbb{P}(E^k)$
associated with an $E^\times$-equivalence class
$[\mathcal{U}] \in \mathrm{ScaledSubspace}\,F\,E\,k$. -/
def scaledLinearSet {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (q : ScaledSubspace F E k) : Set (ℙ E (Fin k → E)) :=
  Quotient.liftOn q (Projectivization.linearSet E) fun U V ⟨c, hc⟩ ↦ by
    rw [← hc]
    let sLin : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
      { toFun := fun x ↦ (c : E) • x
        invFun := fun x ↦ ((c⁻¹ : Eˣ) : E) • x
        left_inv := fun x ↦ by simp [smul_smul]
        right_inv := fun x ↦ by simp [smul_smul]
        map_add' := fun x y ↦ smul_add (c : E) x y
        map_smul' := fun d x ↦ by simp [smul_comm d] }
    have hs_map : U.map
        (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) =
        U.map (sLin.restrictScalars F).toLinearMap := rfl
    rw [hs_map, ← Projectivization.linearSet_map_linearEquiv sLin U]
    ext P
    constructor
    · intro hP
      refine ⟨P, hP, ?_⟩
      induction P using Projectivization.ind with | h v hv =>
      rw [Projectivization.mapEquiv_mk]
      exact (Projectivization.mk_eq_mk_iff E (sLin v) v _ hv).mpr ⟨c, rfl⟩
    · rintro ⟨Q, hQ, rfl⟩
      induction Q using Projectivization.ind with | h v hv =>
      rw [Projectivization.mapEquiv_mk,
        (Projectivization.mk_eq_mk_iff E (sLin v) v _ hv).mpr ⟨c, rfl⟩]
      exact hQ

@[simp] theorem scaledLinearSet_mk {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (U : Submodule F (Fin k → E)) :
    scaledLinearSet (Quotient.mk (scaledSubspaceSetoid F E k) U : ScaledSubspace F E k) =
      Projectivization.linearSet E U := rfl

theorem scaledLinearSet_smul {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    (A : GL (Fin k) E) (q : ScaledSubspace F E k) :
    scaledLinearSet (A • q) = phiProj A⁻¹ '' scaledLinearSet q := by
  induction q using Quotient.inductionOn' with | _ U =>
  change scaledLinearSet (Quotient.mk _ (phiSubspace A⁻¹ U)) = _
  rw [scaledLinearSet_mk, scaledLinearSet_mk]
  have hphi : (phiSubspace A⁻¹ U) =
      U.map ((phiVecLinearEquiv E A⁻¹).restrictScalars F).toLinearMap := rfl
  rw [hphi, ← Projectivization.linearSet_map_linearEquiv (phiVecLinearEquiv E A⁻¹) U]
  rfl

theorem linearSet_singleton_of_finrank_one {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {W : Submodule F (Fin k → E)} (hW : Module.finrank F W = 1) :
    ∃ P : ℙ E (Fin k → E), Projectivization.linearSet E W = {P} := by
  have _ : Module.Finite F W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w, hwW, hw0⟩ := W.ne_bot_iff.mp (fun hbot ↦ by rw [hbot, finrank_bot] at hW; omega)
  have hsp : Submodule.span F {w} = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW))
    ((finrank_span_singleton hw0).trans hW.symm)
  refine ⟨Projectivization.mk E w hw0, ?_⟩
  ext Q
  simp only [Projectivization.mem_linearSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, huW, hu0, rfl⟩
    rw [← hsp, Submodule.mem_span_singleton] at huW
    obtain ⟨a, rfl⟩ := huW
    have ha0 : a ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    have haE0 : algebraMap F E a ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr ha0
    exact (Projectivization.mk_eq_mk_iff E (a • w) w hu0 hw0).mpr
      ⟨Units.mk0 (algebraMap F E a) haE0, by
        ext r; simp [Units.smul_def, Algebra.smul_def]⟩
  · intro hQP; subst hQP; exact ⟨w, hwW, hw0, rfl⟩

/-- The orbit under a projectively transitive subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$ of any
$1$-dimensional $F$-subspace has cardinality at least $|\mathbb{P}(E^k)|$. -/
theorem ncard_orbit_ge_of_finrank_one {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {W : Submodule F (Fin k → E)} (hW : Module.finrank F W = 1) :
    Nat.card (ℙ E (Fin k → E)) ≤
      (MulAction.orbit G (Quotient.mk (scaledSubspaceSetoid F E k) W :
        ScaledSubspace F E k)).ncard := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have _ : Fintype (ℙ E (Fin k → E)) := Fintype.ofFinite (ℙ E (Fin k → E))
  obtain ⟨P₀, hP₀⟩ := linearSet_singleton_of_finrank_one hW
  let q₀ : ScaledSubspace F E k := Quotient.mk (scaledSubspaceSetoid F E k) W
  let f : ℙ E (Fin k → E) → Set (ℙ E (Fin k → E)) := fun P ↦ {P}
  have hf_inj : Function.Injective f := fun P₁ P₂ h ↦ by
    have hmem : P₁ ∈ f P₁ := Set.mem_singleton P₁
    rw [h] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hsub : Set.range f ⊆ scaledLinearSet '' MulAction.orbit G q₀ := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨A, hA, hAP⟩ := hG P₀ P
    refine ⟨(⟨A⁻¹, G.inv_mem hA⟩ : G) • q₀, ⟨⟨A⁻¹, G.inv_mem hA⟩, rfl⟩, ?_⟩
    change scaledLinearSet (A⁻¹ • q₀) = {P}
    rw [scaledLinearSet_smul, inv_inv, scaledLinearSet_mk, hP₀, Set.image_singleton, hAP]
  have hfin_orb : (MulAction.orbit G q₀).Finite := by
    have hsurj : Set.SurjOn (fun g : G ↦ g • q₀) Set.univ (MulAction.orbit G q₀) := by
      rintro q ⟨g, rfl⟩; exact ⟨g, Set.mem_univ g, rfl⟩
    exact Set.Finite.of_surjOn _ hsurj Set.finite_univ
  calc Nat.card (ℙ E (Fin k → E))
      = (Set.univ : Set (ℙ E (Fin k → E))).ncard := (Set.ncard_univ _).symm
    _ = (f '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hf_inj).symm
    _ = (Set.range f).ncard := by rw [Set.image_univ]
    _ ≤ (scaledLinearSet '' MulAction.orbit G q₀).ncard :=
        Set.ncard_le_ncard hsub (hfin_orb.image scaledLinearSet)
    _ ≤ (MulAction.orbit G q₀).ncard := Set.ncard_image_le hfin_orb

/-- A tuple $\mathcal{V} = (\mathcal{V}_1, \dots, \mathcal{V}_t)$ of $F$-subspaces of $E^k$ is
*covered by orbits of projectively transitive subgroups* if every $[\mathcal{V}_i] \in
\mathrm{ScaledSubspace}\,F\,E\,k$ belongs to an orbit $\mathcal{G}_i \bullet [\mathcal{V}_i]$
contained in $\{[\mathcal{V}_1], \dots, [\mathcal{V}_t]\}$ for some projectively transitive
$\mathcal{G}_i \le \mathrm{GL}_k(E)$. -/
def IsOrbitalUnion (F E : Type*) [Field F] [Field E] [Algebra F E] {t k : ℕ}
    (V : (i : Fin t) → Submodule F (Fin k → E)) : Prop :=
  ∀ i : Fin t, ∃ G : Subgroup (GL (Fin k) E), IsProjectivelyTransitive G ∧
    MulAction.orbit G (Quotient.mk (scaledSubspaceSetoid F E k) (V i) : ScaledSubspace F E k) ⊆
      Set.range (fun j : Fin t ↦ (Quotient.mk (scaledSubspaceSetoid F E k) (V j) :
        ScaledSubspace F E k))

theorem IsOrbitalFamily.isOrbitalUnion {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {t k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : IsProjectivelyTransitive G)
    {O : Fin t → Submodule K (Fin k → E)} (hO : IsOrbitalFamily K E G O) :
    IsOrbitalUnion F E (fun i : Fin t ↦ (O i).restrictScalars F) := fun i ↦ by
  refine ⟨G, hG, ?_⟩
  rintro _ ⟨⟨A, hA⟩, rfl⟩
  obtain ⟨σ, a, hOA⟩ := hO.exists_perm_phiSubspace (G.inv_mem hA)
  refine ⟨σ i, Quotient.sound' ⟨a i, ?_⟩⟩
  change ((O (σ i)).restrictScalars F).map (((a i : E) •
    (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) =
    phiSubspace A⁻¹ ((O i).restrictScalars F)
  have h1 := hOA i
  ext x
  simpa [mem_phiSubspace_iff, Submodule.mem_map] using (SetLike.ext_iff.mp h1 x).symm

/-- Every partition / concatenation of orbital families $\mathcal{O}_r$ over arbitrary intermediate
fields $F \subseteq K_r \subseteq E$ satisfies `IsOrbitalUnion`. -/
theorem isOrbitalUnion_of_orbitalPartition {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {t k : ℕ} (V : (i : Fin t) → Submodule F (Fin k → E))
    (K : ι → Type*) [∀ r, Field (K r)] [∀ r, Algebra F (K r)] [∀ r, Algebra (K r) E]
    [∀ r, IsScalarTower F (K r) E]
    (s : ι → ℕ) (G : (r : ι) → Subgroup (GL (Fin k) E))
    (hG : ∀ r, IsProjectivelyTransitive (G r))
    (O : (r : ι) → Fin (s r) → Submodule (K r) (Fin k → E))
    (hO : ∀ r, IsOrbitalFamily (K r) E (G r) (O r))
    (e : Fin t ≃ (Σ r : ι, Fin (s r)))
    (hV : ∀ i : Fin t, V i = ((O (e i).1 (e i).2).restrictScalars F)) :
    IsOrbitalUnion F E V := fun i ↦ by
  refine ⟨G (e i).1, hG (e i).1, ?_⟩
  rintro _ ⟨⟨A, hA⟩, rfl⟩
  obtain ⟨σ, a, hOA⟩ := (hO (e i).1).exists_perm_phiSubspace ((G (e i).1).inv_mem hA)
  refine ⟨e.symm ⟨(e i).1, σ (e i).2⟩, Quotient.sound' ⟨a (e i).2, ?_⟩⟩
  have hVi : V i = (O (e i).1 (e i).2).restrictScalars F := hV i
  have hVσ : V (e.symm ⟨(e i).1, σ (e i).2⟩) = (O (e i).1 (σ (e i).2)).restrictScalars F := by
    rw [hV, Equiv.apply_symm_apply]
  change (V (e.symm ⟨(e i).1, σ (e i).2⟩)).map
      (((a (e i).2 : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) =
    phiSubspace A⁻¹ (V i)
  rw [hVi, hVσ]
  have h1 := hOA (e i).2
  ext x
  simpa [mem_phiSubspace_iff, Submodule.mem_map] using (SetLike.ext_iff.mp h1 x).symm

/-- Concatenating finitely many `IsOrbitalFamily` systems (over arbitrary intermediate fields
$F \subseteq K_r \subseteq E$) yields a constant rank-profile sum-rank code. -/
theorem isConstantRankProfile_of_orbitalPartition
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {m₀ t k : ℕ} {n : Fin t → ℕ}
    (K : Fin m₀ → Type*) [∀ r, Field (K r)] [∀ r, Algebra F (K r)] [∀ r, Algebra (K r) E]
    [∀ r, IsScalarTower F (K r) E]
    (s : Fin m₀ → ℕ) (G : (r : Fin m₀) → Subgroup (GL (Fin k) E))
    (hG : ∀ r, IsProjectivelyTransitive (G r))
    (O : (r : Fin m₀) → Fin (s r) → Submodule (K r) (Fin k → E))
    (hO : ∀ r, IsOrbitalFamily (K r) E (G r) (O r))
    (e : Fin t ≃ (Σ r : Fin m₀, Fin (s r)))
    (V : Fin t → Submodule F (Fin k → E))
    (hV : ∀ i : Fin t, V i = ((O (e i).1 (e i).2).restrictScalars F))
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    (hsys : AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hk)) V) :
    ∃ μ : Fin t → ℕ, IsConstantRankProfile F C μ := by
  have hperm_piece (r : Fin m₀) {H₁ H₂ : Submodule E (Fin k → E)}
      (hH₁ : Module.finrank E H₁ + 1 = k) (hH₂ : Module.finrank E H₂ + 1 = k) :
      ∃ σ : Equiv.Perm (Fin (s r)), ∀ j : Fin (s r),
        Module.finrank F ↥((O r j).restrictScalars F ⊓ H₂.restrictScalars F) =
          Module.finrank F ↥((O r (σ j)).restrictScalars F ⊓ H₁.restrictScalars F) ∧
        Module.finrank F ↥((O r j).restrictScalars F) =
          Module.finrank F ↥((O r (σ j)).restrictScalars F) := by
    obtain ⟨v₁, hv₁, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₁
    obtain ⟨v₂, hv₂, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₂
    obtain ⟨B, hB, hBP⟩ := (isProjectivelyTransitive_transposeSubgroup (hG r))
      (Projectivization.mk E v₁ hv₁) (Projectivization.mk E v₂ hv₂)
    obtain ⟨A, hA, rfl⟩ := mem_transposeSubgroup_iff.mp hB
    rw [phiProj_mk, Projectivization.mk_eq_mk_iff] at hBP
    obtain ⟨c, hc⟩ := hBP
    have horth_eq : TauCeti.orthHyperplane v₂ =
        TauCeti.orthHyperplane (phiVec (glTranspose A) v₁) := by
      ext u
      rw [TauCeti.mem_orthHyperplane, TauCeti.mem_orthHyperplane, ← hc,
        Units.smul_def, smul_dotProduct, smul_eq_zero]
      simp [c.ne_zero]
    obtain ⟨σ, a, hOA⟩ := (hO r).exists_perm_phiSubspace hA
    refine ⟨σ, fun j ↦ ?_⟩
    have hphi_eq : phiSubspace A ((O r j).restrictScalars F) =
        ((O r (σ j)).restrictScalars F).map
          (((a j : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := by
      have h1 := hOA j
      ext x
      simpa [mem_phiSubspace_iff, Submodule.mem_map] using SetLike.ext_iff.mp h1 x
    refine ⟨?_, ?_⟩
    · rw [horth_eq, inf_comm,
        finrank_orthHyperplane_glTranspose_inf_eq A v₁ ((O r j).restrictScalars F), hphi_eq,
        inf_comm, ← finrank_inf_map_unitScale ((O r (σ j)).restrictScalars F)
          (TauCeti.orthHyperplane v₁) (a j), inf_comm]
    · rw [← finrank_phiSubspace A ((O r j).restrictScalars F), hphi_eq,
        finrank_map_unitScale ((O r (σ j)).restrictScalars F) (a j)]
  let Gmat := chooseBlockGenMatrix hk
  have hGmat := chooseBlockGenMatrix_spec hk
  let U := systemOfGeneratorMatrix F Gmat
  obtain ⟨φ, b₀, σ₀, hφ⟩ := hsys
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd Gmat hGmat
  have hn_eq_U : ∀ i : Fin t, Module.finrank F (U i) = n i := fun i ↦ by
    change Module.finrank F (systemOfGeneratorMatrix F Gmat i) = n i
    rw [systemOfGeneratorMatrix_apply, finrank_genBlockSubspace_eq (hli i)]
  have hfin_V_eq : ∀ i : Fin t, Module.finrank F (V (σ₀ i)) = n i := fun i ↦ by
    have h1 : Module.finrank F ((U i).map ((φ.restrictScalars F).toLinearMap)) =
        Module.finrank F ((V (σ₀ i)).map (((b₀ i : E) •
          (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)) := by
      change Module.finrank F
          ((systemOfGeneratorMatrix F Gmat i).map ((φ.restrictScalars F).toLinearMap)) = _
      rw [hφ i]
    rw [(φ.restrictScalars F).finrank_map_eq, finrank_map_unitScale (V (σ₀ i)) (b₀ i),
      hn_eq_U] at h1
    exact h1.symm
  have hU_dim_perm : ∀ {H₁ H₂ : Submodule E (Fin k → E)},
      Module.finrank E H₁ + 1 = k → Module.finrank E H₂ + 1 = k →
      ∃ τ : Equiv.Perm (Fin t),
        (∀ i : Fin t, n i = n (τ i)) ∧
        (∀ i : Fin t, systemDimList F U H₂ i = systemDimList F U H₁ (τ i)) := by
    intro H₁ H₂ hH₁ hH₂
    let H₁' := H₁.map φ.toLinearMap
    let H₂' := H₂.map φ.toLinearMap
    have hH₁' : Module.finrank E H₁' + 1 = k := by rwa [φ.finrank_map_eq]
    have hH₂' : Module.finrank E H₂' + 1 = k := by rwa [φ.finrank_map_eq]
    choose σ hσ using fun r ↦ hperm_piece r hH₁' hH₂'
    let τV : Equiv.Perm (Fin t) := e.trans ((Equiv.sigmaCongrRight σ).trans e.symm)
    let τ : Equiv.Perm (Fin t) := σ₀.trans (τV.trans σ₀.symm)
    have hdim_U_V (H : Submodule E (Fin k → E)) (i : Fin t) :
        systemDimList F U H i = systemDimList F V (H.map φ.toLinearMap) (σ₀ i) := by
      rw [systemDimList_apply, systemDimList_apply, systemSection_apply, systemSection_apply]
      let ψF : (Fin k → E) ≃ₗ[F] (Fin k → E) := φ.restrictScalars F
      have hmap1 : (U i ⊓ H.restrictScalars F).map ψF.toLinearMap =
          (U i).map ψF.toLinearMap ⊓ (H.map φ.toLinearMap).restrictScalars F := by
        ext y; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.restrictScalars_mem,
          LinearEquiv.coe_coe]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, ⟨hxU, hxH⟩, rfl⟩; exact ⟨⟨x, hxU, rfl⟩, ⟨x, hxH, rfl⟩⟩
        · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩; cases ψF.injective hx₁₂.symm
          exact ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩
      rw [← ψF.finrank_map_eq (U i ⊓ H.restrictScalars F), hmap1]
      change Module.finrank F
          ↥((systemOfGeneratorMatrix F Gmat i).map (ψF.toLinearMap) ⊓
            (H.map φ.toLinearMap).restrictScalars F) = _
      rw [hφ i, ← finrank_inf_map_unitScale (V (σ₀ i)) (H.map φ.toLinearMap) (b₀ i)]
    refine ⟨τ, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← hfin_V_eq i, ← hfin_V_eq (τ i)]
      have hσ_τ : σ₀ (τ i) = τV (σ₀ i) := by simp [τ]
      have heτ : e (τV (σ₀ i)) = ⟨(e (σ₀ i)).1, σ (e (σ₀ i)).1 (e (σ₀ i)).2⟩ := by simp [τV]
      rw [hσ_τ, hV (σ₀ i), hV (τV (σ₀ i)), heτ]
      exact (hσ (e (σ₀ i)).1 (e (σ₀ i)).2).2
    · rw [hdim_U_V H₂ i, hdim_U_V H₁ (τ i)]
      have hσ_τ : σ₀ (τ i) = τV (σ₀ i) := by simp [τ]
      have heτ : e (τV (σ₀ i)) = ⟨(e (σ₀ i)).1, σ (e (σ₀ i)).1 (e (σ₀ i)).2⟩ := by simp [τV]
      rw [hσ_τ, systemDimList_apply, systemDimList_apply, systemSection_apply, systemSection_apply,
        hV (σ₀ i), hV (τV (σ₀ i)), heτ]
      exact (hσ (e (σ₀ i)).1 (e (σ₀ i)).2).1
  let v₀ : Fin k → E := Pi.single (⟨0, hk1⟩ : Fin k) (1 : E)
  have hv₀ : v₀ ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [v₀] using congrFun h (⟨0, hk1⟩ : Fin k))
  let c₀ : VecSumRank E n := vecFlatEquiv.symm (v₀ ᵥ* blockMatrix Gmat)
  have hrk_eq (w : Fin k → E) (i : Fin t) :
      vecRankList F (vecFlatEquiv.symm (w ᵥ* blockMatrix Gmat)) i =
        n i - systemDimList F U (TauCeti.orthHyperplane w) i := by
    have hblock : (vecFlatEquiv.symm (w ᵥ* blockMatrix Gmat)) i = w ᵥ* Gmat i :=
      funext fun j ↦ by simp [vecMul, dotProduct]
    change vecRank F ((vecFlatEquiv.symm (w ᵥ* blockMatrix Gmat)) i) = _
    rw [hblock, ← finrank_vecBlockSupport (F := F)]
    have hdual := Submodule.finrank_add_finrank_euclideanDual (vecBlockSupport F (w ᵥ* Gmat i))
    rw [Fintype.card_fin] at hdual
    have heq : Module.finrank F ↥(vecBlockSupport F (w ᵥ* Gmat i)).euclideanDual =
        systemDimList F U (TauCeti.orthHyperplane w) i := by
      rw [systemDimList_apply, systemSection_apply]
      change _ = Module.finrank F ↥(genBlockSubspace F (Gmat i) ⊓
        (TauCeti.orthHyperplane w).restrictScalars F)
      rw [← preimage_psiBlock_inter_orthHyperplane]
      have hsub : (genBlockSubspace F (Gmat i) ⊓
          (TauCeti.orthHyperplane w).restrictScalars F) ≤
          LinearMap.range (psiBlock F (Gmat i)) := by rw [range_psiBlock]; exact inf_le_left
      have hinj := psiBlock_injective_of_linearIndependent (hli i)
      let S_pre := (genBlockSubspace F (Gmat i) ⊓
        (TauCeti.orthHyperplane w).restrictScalars F).comap (psiBlock F (Gmat i))
      have hmap_eq : LinearMap.range ((psiBlock F (Gmat i)).comp S_pre.subtype) =
          genBlockSubspace F (Gmat i) ⊓ (TauCeti.orthHyperplane w).restrictScalars F := by
        rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_of_le hsub]
      conv_rhs => rw [← hmap_eq]
      exact (LinearMap.finrank_range_of_inj
        (f := (psiBlock F (Gmat i)).comp S_pre.subtype) fun x y h ↦ Subtype.ext (hinj h)).symm
    omega
  refine ⟨vecRankProfile F c₀, fun c hc hc0 ↦ ?_⟩
  have hc_gen : vecFlatEquiv c ∈ (blockMatrix Gmat).generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hGmat]
    exact mem_flatCode_iff.mpr (by simpa using hc)
  obtain ⟨v, hv_eq⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
  have hv0 : v ≠ 0 := fun h0 ↦ hc0 (vecFlatEquiv.injective
    (by rw [map_zero, ← hv_eq, h0, Matrix.zero_vecMul]))
  have hc_symm : c = vecFlatEquiv.symm (v ᵥ* blockMatrix Gmat) := by
    rw [hv_eq, LinearEquiv.symm_apply_apply]
  obtain ⟨τ, hτ_n, hτ_dim⟩ := hU_dim_perm
    (TauCeti.finrank_orthHyperplane_add_one hv₀) (TauCeti.finrank_orthHyperplane_add_one hv0)
  have hrk_perm : vecRankList F c = vecRankList F c₀ ∘ τ := by
    ext i
    rw [hc_symm, Function.comp_apply, hrk_eq v i, hrk_eq v₀ (τ i), hτ_n i, hτ_dim i]
  rw [vecRankProfile_def, vecRankProfile_def, hrk_perm]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

end OrbitalUnions

/-! ### 3. Remark 6.4: non-orbitality of 2-dimensional doubly-extended LRS systems -/

section Remark6_4

private lemma finrank_lrsBlockSubspace_top_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (a : E) :
    Module.finrank F (lrsBlockSubspace σ 2 (⊤ : Submodule F E) a) = Module.finrank F E := by
  rw [lrsBlockSubspace_def, ← LinearMap.range_eq_map]
  exact LinearMap.finrank_range_of_inj fun x y hxy ↦ by simpa using congrFun hxy 0

private lemma finrank_span_singleton_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} {w : Fin k → E} (hw : w ≠ 0) :
    Module.finrank F (Submodule.span F ({w} : Set (Fin k → E))) = 1 :=
  finrank_span_singleton hw

/-- **Remark 6.4**: for $[E : F] \ge 2$ ($m \ge 2$), the $2$-dimensional doubly-extended
linearized Reed–Solomon system $(\mathcal{U}_1, \dots, \mathcal{U}_{q-1}, \mathcal{U}_0,
\mathcal{U}_\infty)$ (with $\gamma, \delta \in E^\times$) cannot be obtained as a union of orbits
of projectively transitive subgroups of $\mathrm{GL}_2(E)$ — even up to system equivalence — because
$\mathcal{U}_0$ and $\mathcal{U}_\infty$ are the only $1$-dimensional $F$-subspaces in the system,
whereas any orbit of a projectively transitive subgroup on $1$-dimensional $F$-subspaces has size
at least $q^m + 1 \ge 5 > 2$. -/
theorem not_isOrbitalUnion_extLRSSystem {F E : Type*}
    [Field F] [Field E] [Finite E] [Algebra F E]
    (hm2 : 2 ≤ Module.finrank F E) (σ : E ≃ₐ[F] E)
    (a : Fin (Nat.card F - 1) → E) {γ δ : E} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    {V : Fin ((Nat.card F - 1) + 2) → Submodule F (Fin 2 → E)}
    (heq : AreEquivalentSystems F E (extLRSSystem σ 2 a ⊤ γ δ) V) :
    ¬ IsOrbitalUnion F E V := by
  classical
  intro hOrb
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  let t := Nat.card F - 1
  let U : Fin (t + 2) → Submodule F (Fin 2 → E) := extLRSSystem σ 2 a ⊤ γ δ
  let i0 : Fin (t + 2) := Fin.natAdd t 0
  let iInf : Fin (t + 2) := Fin.natAdd t 1
  have hU_dim_lt : ∀ i : Fin (t + 2), i.1 < t → 2 ≤ Module.finrank F (U i) := fun i hi ↦ by
    have hUi : U i = lrsBlockSubspace σ 2 ⊤ (a ⟨i.1, hi⟩) := by simp [U, extLRSSystem_def, hi]
    rw [hUi, finrank_lrsBlockSubspace_top_two]
    exact hm2
  have hU_dim_i0 : Module.finrank F (U i0) = 1 := by
    have hUi : U i0 = Submodule.span F {fun r : Fin 2 ↦ if r.1 = 0 then γ else 0} := by
      simp [U, i0, extLRSSystem_def]
    rw [hUi]
    exact finrank_span_singleton_ne_zero fun h0 ↦ hγ (by simpa using congrFun h0 0)
  have hU_dim_iInf : Module.finrank F (U iInf) = 1 := by
    have hUi : U iInf = Submodule.span F {fun r : Fin 2 ↦ if r.1 = 1 then δ else 0} := by
      simp [U, iInf, extLRSSystem_def]
    rw [hUi]
    exact finrank_span_singleton_ne_zero fun h0 ↦ hδ (by simpa using congrFun h0 1)
  obtain ⟨φ, b, τ, hφ⟩ := heq
  have hV_dim (i : Fin (t + 2)) : Module.finrank F (V (τ i)) = Module.finrank F (U i) := by
    have h1 : Module.finrank F ((U i).map ((φ.restrictScalars F).toLinearMap)) =
        Module.finrank F ((V (τ i)).map (((b i : E) •
          (LinearMap.id : (Fin 2 → E) →ₗ[E] (Fin 2 → E))).restrictScalars F)) := by
      change Module.finrank F ((extLRSSystem σ 2 a ⊤ γ δ i).map
          ((φ.restrictScalars F).toLinearMap)) = _
      rw [hφ i]
    rw [(φ.restrictScalars F).finrank_map_eq, finrank_map_unitScale (V (τ i)) (b i)] at h1
    exact h1.symm
  have hV_dim_one : Module.finrank F (V (τ i0)) = 1 := by rw [hV_dim i0, hU_dim_i0]
  obtain ⟨G, hG, hOrb_sub⟩ := hOrb (τ i0)
  let q₀ : ScaledSubspace F E 2 := Quotient.mk (scaledSubspaceSetoid F E 2) (V (τ i0))
  have hOrb_sub_two : MulAction.orbit G q₀ ⊆
      ({Quotient.mk (scaledSubspaceSetoid F E 2) (V (τ i0)),
        Quotient.mk (scaledSubspaceSetoid F E 2) (V (τ iInf))} :
          Set (ScaledSubspace F E 2)) := by
    rintro q ⟨⟨A, hA⟩, rfl⟩
    have hmem : (⟨A, hA⟩ : G) • q₀ ∈
        Set.range (fun j : Fin (t + 2) ↦
          (Quotient.mk (scaledSubspaceSetoid F E 2) (V j) : ScaledSubspace F E 2)) :=
      hOrb_sub ⟨⟨A, hA⟩, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    dsimp only at hj
    have hdim_q : Module.finrank F (V j) = 1 := by
      have hact : (Quotient.mk (scaledSubspaceSetoid F E 2) (V j) : ScaledSubspace F E 2) =
          Quotient.mk (scaledSubspaceSetoid F E 2) (phiSubspace A⁻¹ (V (τ i0))) := hj
      obtain ⟨c, hc⟩ := Quotient.exact hact
      have hfin := congrArg (fun S : Submodule F (Fin 2 → E) ↦ Module.finrank F S) hc
      rw [finrank_map_unitScale (V j) c, finrank_phiSubspace, hV_dim_one] at hfin
      exact hfin
    have hτj : Module.finrank F (U (τ.symm j)) = 1 := by
      rw [← hV_dim (τ.symm j), τ.apply_symm_apply]; exact hdim_q
    have hidx : τ.symm j = i0 ∨ τ.symm j = iInf := by
      by_contra hnot
      push Not at hnot
      have hlt : (τ.symm j).1 < t := by
        have h1 : (τ.symm j).1 ≠ t := fun heq ↦ hnot.1 (Fin.ext heq)
        have h2 : (τ.symm j).1 ≠ t + 1 := fun heq ↦ hnot.2 (Fin.ext heq)
        omega
      have := hU_dim_lt (τ.symm j) hlt
      omega
    change (⟨A, hA⟩ : G) • q₀ ∈ _
    rcases hidx with h1 | h2
    · left; rw [← hj, ← h1, τ.apply_symm_apply]
    · right; rw [← hj, ← h2, τ.apply_symm_apply]; rfl
  have hOrb_ncard_le : (MulAction.orbit G q₀).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard hOrb_sub_two (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hOrb_ncard_ge : Nat.card (ℙ E (Fin 2 → E)) ≤ (MulAction.orbit G q₀).ncard :=
    ncard_orbit_ge_of_finrank_one hG hV_dim_one
  have hPG_card : Nat.card (ℙ E (Fin 2 → E)) = Fintype.card F ^ Module.finrank F E + 1 := by
    rw [← Set.ncard_univ, Projectivization.ncard_univ_eq_qSum (K := E) (V := Fin 2 → E),
      Module.finrank_fin_fun, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := E),
      Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqm4 : 4 ≤ Fintype.card F ^ Module.finrank F E := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ Fintype.card F ^ 2 := Nat.pow_le_pow_left hq2 2
      _ ≤ Fintype.card F ^ Module.finrank F E := Nat.pow_le_pow_right (by omega) hm2
  omega

end Remark6_4

/-! ### 4. Remark 7.16: non-orbitality of the general lifting construction -/

section Remark7_16

private lemma linearSet_pointPartialSubspace_eq_singleton {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (P : ℙ E (Fin 2 → E)) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Module.finrank F E) :
    Projectivization.linearSet E (pointPartialSubspace F P hr) = {P} := by
  set b := Module.finBasis F (P.submodule.restrictScalars F)
  have hr' : r ≤ Module.finrank F (P.submodule.restrictScalars F) :=
    hr.trans_eq (finrank_restrictScalars_point_submodule P).symm
  have hle : pointPartialSubspace F P hr ≤ P.submodule.restrictScalars F := by
    change Submodule.span F (Set.range fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E)) ≤
      P.submodule.restrictScalars F
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact (b (Fin.castLE hr' j)).2
  have hli : LinearIndependent F (fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E)) :=
    (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)).comp
      (Fin.castLE hr') (Fin.castLE_injective hr')
  have hfin : Module.finrank F (pointPartialSubspace F P hr) = r := by
    change Module.finrank F (Submodule.span F
      (Set.range fun j : Fin r ↦ (b (Fin.castLE hr' j) : Fin 2 → E))) = r
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hne : pointPartialSubspace F P hr ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨v, hv, hv0⟩ := (pointPartialSubspace F P hr).ne_bot_iff.mp hne
  ext Q
  simp only [Projectivization.mem_linearSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, hu0, rfl⟩
    have huP : u ∈ P.submodule := hle hu
    rw [P.submodule_eq, Submodule.mem_span_singleton] at huP
    obtain ⟨c, hc⟩ := huP
    have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by rw [← hc, h0, zero_smul])
    exact (Projectivization.mk_eq_mk_iff E u P.rep hu0 P.rep_ne_zero).mpr
      ⟨Units.mk0 c hc0, hc⟩ |>.trans P.mk_rep
  · intro hQP
    rw [hQP]
    refine ⟨v, hv, hv0, ?_⟩
    have hvP : v ∈ P.submodule := hle hv
    rw [P.submodule_eq, Submodule.mem_span_singleton] at hvP
    obtain ⟨c, hc⟩ := hvP
    have hc0 : c ≠ 0 := fun h0 ↦ hv0 (by rw [← hc, h0, zero_smul])
    exact (Projectivization.mk_eq_mk_iff E v P.rep hv0 P.rep_ne_zero).mpr
      ⟨Units.mk0 c hc0, hc⟩ |>.trans P.mk_rep

/-- **Remark 7.16**: let $\mathcal{U} = (\mathcal{U}_1, \dots, \mathcal{U}_s)$ be a nonempty
tuple of $F$-subspaces of $E^2$ ($s \ge 1$) such that $L_{\mathcal{U}} \ne \mathrm{PG}(1, E)$ and
$|L_{\mathcal{U}_i}| \ge 2$ for every $i$. Then the lifting $\mathcal{M}(\mathcal{U})$ cannot
be obtained as a union/concatenation of orbital constructions (even up to system equivalence):
for any point $P \notin L_{\mathcal{U}}$, the adjoined subspace $\mathcal{U}_P$ satisfies
$|L_{\mathcal{U}_P}| = 1$, so any orbit of a projectively transitive group containing
$[\mathcal{U}_P]$ must also contain a subspace $[\mathcal{V}_j]$ with $L_{\mathcal{V}_j} = \{Q\}$
for a maximum-weight point $Q$ ($w_{L_{\mathcal{U}}}(Q) = M$), which can neither come from
$\mathcal{U}_i$ (since $|L_{\mathcal{U}_i}| \ge 2$) nor be adjoined at $Q$ (since
$M - w_{L_{\mathcal{U}}}(Q) = 0$). -/
theorem not_isOrbitalUnion_liftingSystem {F E : Type*}
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {s : ℕ} (hs : 1 ≤ s) (U : (i : Fin s) → Submodule F (Fin 2 → E))
    (hne_univ : multiLinearSet E U ≠ Set.univ)
    (hge2 : ∀ i : Fin s, 2 ≤ (Projectivization.linearSet E (U i)).ncard)
    {V : Fin (liftingBlockCount E U) → Submodule F (Fin 2 → E)}
    (heq : AreEquivalentSystems F E (liftingSystem E U) V) :
    ¬ IsOrbitalUnion F E V := by
  classical
  intro hOrb
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  set M := liftingMaxWeight E U
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hM1 : 1 ≤ M := by
    let i₀ : Fin s := ⟨0, hs⟩
    have hne : (Projectivization.linearSet E (U i₀)).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have := hge2 i₀
      rw [hem, Set.ncard_empty] at this
      omega
    obtain ⟨R₀, hR₀⟩ := hne
    have hmem : R₀ ∈ multiLinearSet E U := mem_multiLinearSet_iff.mpr ⟨i₀, hR₀⟩
    have hpos : 1 ≤ multiLinearSetWeight E U R₀ :=
      (multiLinearSetWeight_pos_iff_mem_multiLinearSet U R₀).mpr hmem
    exact hpos.trans (multiLinearSetWeight_le_liftingMaxWeight U R₀)
  have hex_P : ∃ P : ℙ E (Fin 2 → E), P ∉ multiLinearSet E U := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨P, hP_notMem⟩ := hex_P
  have hwtP : multiLinearSetWeight E U P = 0 :=
    (multiLinearSetWeight_eq_zero_iff_notMem U P).mpr hP_notMem
  obtain ⟨Q, hwtQ⟩ := exists_multiLinearSetWeight_eq_liftingMaxWeight U
  have hP_pos : 1 ≤ M - multiLinearSetWeight E U P := by rw [hwtP]; omega
  have hdivmod : (M - multiLinearSetWeight E U P) / m * m +
      (M - multiLinearSetWeight E U P) % m = M - multiLinearSetWeight E U P := by
    rw [mul_comm]; exact Nat.div_add_mod _ m
  have hex_idxP : ∃ idxP : LiftingRawIdx E U,
      Projectivization.linearSet E
        (@liftingRawSubspace E _ F _ _ Module.Finite.of_finite s U idxP) = {P} := by
    by_cases hdiv : 0 < (M - multiLinearSetWeight E U P) / m
    · refine ⟨Sum.inr (Sum.inl ⟨P, ⟨0, hdiv⟩⟩), ?_⟩
      change Projectivization.linearSet E (pointPartialSubspace F P le_rfl) = {P}
      exact linearSet_pointPartialSubspace_eq_singleton P hm_pos le_rfl
    · have hdiv0 : (M - multiLinearSetWeight E U P) / m = 0 := Nat.eq_zero_of_not_pos hdiv
      have hmod : 0 < (M - multiLinearSetWeight E U P) % m := by
        rw [hdiv0, zero_mul, zero_add] at hdivmod
        omega
      refine ⟨Sum.inr (Sum.inr ⟨P, hmod⟩), ?_⟩
      change Projectivization.linearSet E
        (pointPartialSubspace F P (Nat.mod_lt _ (Module.finrank_pos (R := F) (M := E))).le) =
          {P}
      exact linearSet_pointPartialSubspace_eq_singleton P hmod _
  obtain ⟨idxP, hidxP_ls⟩ := hex_idxP
  let kP : Fin (liftingBlockCount E U) := (liftingIndexEquiv E U).symm idxP
  have hkP_ls : Projectivization.linearSet E (liftingSystem E U kP) = {P} := by
    change Projectivization.linearSet E
      (@liftingRawSubspace E _ F _ _ Module.Finite.of_finite s U
        (liftingIndexEquiv E U kP)) = {P}
    simpa [kP] using hidxP_ls
  obtain ⟨φ, a, σ, hφ⟩ := heq
  have hV_ls (k : Fin (liftingBlockCount E U)) :
      Projectivization.linearSet E (V (σ k)) =
        Projectivization.mapEquiv φ '' Projectivization.linearSet E (liftingSystem E U k) := by
    rw [Projectivization.linearSet_map_linearEquiv φ (liftingSystem E U k), hφ k]
    have hs_eq : (Quotient.mk (scaledSubspaceSetoid F E 2) (V (σ k)) : ScaledSubspace F E 2) =
        Quotient.mk (scaledSubspaceSetoid F E 2)
          ((V (σ k)).map (((a k : E) •
            (LinearMap.id : (Fin 2 → E) →ₗ[E] (Fin 2 → E))).restrictScalars F)) :=
      Quotient.sound (⟨a k, rfl⟩ : (scaledSubspaceSetoid F E 2).r (V (σ k)) _)
    have h1 := congrArg scaledLinearSet hs_eq
    simpa [scaledLinearSet_mk] using h1
  have hVkP_ls : Projectivization.linearSet E (V (σ kP)) = {Projectivization.mapEquiv φ P} := by
    rw [hV_ls kP, hkP_ls, Set.image_singleton]
  obtain ⟨G, hG, hOrb_sub⟩ := hOrb (σ kP)
  obtain ⟨A, hA, hAPQ⟩ :=
    hG (Projectivization.mapEquiv φ P) (Projectivization.mapEquiv φ Q)
  have hmem : (⟨A⁻¹, G.inv_mem hA⟩ : G) •
      (Quotient.mk (scaledSubspaceSetoid F E 2) (V (σ kP)) : ScaledSubspace F E 2) ∈
      Set.range (fun j : Fin (liftingBlockCount E U) ↦
        (Quotient.mk (scaledSubspaceSetoid F E 2) (V j) : ScaledSubspace F E 2)) :=
    hOrb_sub ⟨⟨A⁻¹, G.inv_mem hA⟩, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  dsimp only at hj
  have hVj_ls : Projectivization.linearSet E (V j) = {Projectivization.mapEquiv φ Q} := by
    have hj_ls := congrArg scaledLinearSet hj
    change scaledLinearSet (Quotient.mk (scaledSubspaceSetoid F E 2) (V j)) =
      scaledLinearSet (A⁻¹ • Quotient.mk (scaledSubspaceSetoid F E 2) (V (σ kP))) at hj_ls
    rw [scaledLinearSet_smul, inv_inv, scaledLinearSet_mk, scaledLinearSet_mk, hVkP_ls,
      Set.image_singleton, hAPQ] at hj_ls
    exact hj_ls
  let kQ : Fin (liftingBlockCount E U) := σ.symm j
  have hkQ_ls : Projectivization.linearSet E (liftingSystem E U kQ) = {Q} := by
    have h1 := hV_ls kQ
    rw [show σ kQ = j from σ.apply_symm_apply j, hVj_ls] at h1
    ext R
    have hφ_mem : Projectivization.mapEquiv φ R ∈
        Projectivization.mapEquiv φ '' Projectivization.linearSet E (liftingSystem E U kQ) ↔
        R ∈ Projectivization.linearSet E (liftingSystem E U kQ) :=
      (Projectivization.mapEquiv φ).injective.mem_set_image
    rw [← hφ_mem, ← h1, Set.mem_singleton_iff, Set.mem_singleton_iff,
      (Projectivization.mapEquiv φ).injective.eq_iff]
  have hdefQ : M - multiLinearSetWeight E U Q = 0 := by rw [hwtQ, Nat.sub_self]
  change Projectivization.linearSet E
    (@liftingRawSubspace E _ F _ _ Module.Finite.of_finite s U
      (liftingIndexEquiv E U kQ)) = {Q} at hkQ_ls
  rcases hidxQ : liftingIndexEquiv E U kQ with i | (⟨R, x⟩ | ⟨R, hR⟩)
  · rw [hidxQ] at hkQ_ls
    change Projectivization.linearSet E (U i) = {Q} at hkQ_ls
    have hnc := congrArg Set.ncard hkQ_ls
    rw [Set.ncard_singleton] at hnc
    have := hge2 i
    omega
  · rw [hidxQ] at hkQ_ls
    change Projectivization.linearSet E (pointPartialSubspace F R le_rfl) = {Q} at hkQ_ls
    rw [linearSet_pointPartialSubspace_eq_singleton R hm_pos le_rfl,
      Set.singleton_eq_singleton_iff] at hkQ_ls
    subst hkQ_ls
    have hx0 : ((M - multiLinearSetWeight E U R) / m) = 0 := by rw [hdefQ, Nat.zero_div]
    exact Fin.elim0 (Fin.cast hx0 x)
  · rw [hidxQ] at hkQ_ls
    have hmod_pos : 0 < (M - multiLinearSetWeight E U R) % m := hR
    have hmod_le : (M - multiLinearSetWeight E U R) % m ≤ m := (Nat.mod_lt _ hm_pos).le
    change Projectivization.linearSet E (pointPartialSubspace F R hmod_le) = {Q} at hkQ_ls
    rw [linearSet_pointPartialSubspace_eq_singleton R hmod_pos hmod_le,
      Set.singleton_eq_singleton_iff] at hkQ_ls
    subst hkQ_ls
    have hmod0 : (M - multiLinearSetWeight E U R) % m = 0 := by rw [hdefQ, Nat.zero_mod]
    omega

/-- **Concrete Remark 7.16 witness**: for every finite extension $E / F$ with $[E : F] \ge 2$,
the trace $(m - 1)$-club lifting $\mathcal{M}(\mathrm{clubSubspace}\,F\,E)$ of Section 7.2
satisfies all hypotheses of Remark 7.16 and is therefore not an orbital union/concatenation. -/
theorem not_isOrbitalUnion_clubLifting {F E : Type*}
    [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hm2 : 2 ≤ Module.finrank F E) :
    let U : Fin 1 → Submodule F (Fin 2 → E) := fun _ ↦ clubSubspace F E
    ¬ IsOrbitalUnion F E (liftingSystem E U) := by
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  intro U
  have hcard_club : (Projectivization.linearSet E (clubSubspace F E)).ncard =
      Fintype.card F ^ (Module.finrank F E - 1) + 1 :=
    ncard_linearSet_clubSubspace hm2
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm1_pos : 1 ≤ Module.finrank F E - 1 := by omega
  have hge2_pow : 2 ≤ Fintype.card F ^ (Module.finrank F E - 1) :=
    le_trans hq2 (Nat.le_self_pow (by omega) _)
  have hge2 : ∀ i : Fin 1, 2 ≤ (Projectivization.linearSet E (U i)).ncard := fun _ ↦ by
    change 2 ≤ (Projectivization.linearSet E (clubSubspace F E)).ncard
    rw [hcard_club]; omega
  have huniv_card : (Set.univ : Set (ℙ E (Fin 2 → E))).ncard =
      Fintype.card F ^ Module.finrank F E + 1 := by
    rw [Projectivization.ncard_univ_eq_qSum (K := E) (V := Fin 2 → E),
      Module.finrank_fin_fun, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := E),
      Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
  have hne_univ : multiLinearSet E U ≠ Set.univ := fun heq ↦ by
    have hLU : multiLinearSet E U = Projectivization.linearSet E (clubSubspace F E) := by
      ext P; simp [mem_multiLinearSet_iff, U]
    have hnc := congrArg Set.ncard (hLU.symm.trans heq)
    rw [hcard_club, huniv_card] at hnc
    have hlt := Nat.pow_lt_pow_right (by omega : 1 < Fintype.card F)
      (by omega : Module.finrank F E - 1 < Module.finrank F E)
    omega
  exact not_isOrbitalUnion_liftingSystem (le_refl 1) U hne_univ hge2
    (AreEquivalentSystems.refl (liftingSystem E U))

end Remark7_16

end Papers.arxiv_2112_04989
