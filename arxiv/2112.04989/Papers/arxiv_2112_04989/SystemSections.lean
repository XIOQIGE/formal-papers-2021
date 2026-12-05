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

public import Papers.arxiv_2112_04989.Systems

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# One-to-One Correspondence Between Nondegenerate Sum-Rank Codes and Systems

Continuation of Section 3 (`sec:3`) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo,
"The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023),
under standard Lean axioms.

## Main declarations

* `codeOfSystemBasis_spec`, `areSumRankEquivalent_iff_areEquivalentSystems`,
  `chooseBlockGenMatrix`, `chooseSystemBases`, `systemOfNondegenerateCode`, `codeSystemEquiv`
  (Theorem 3.7 / `thm:1-1corr`).

## Source correspondence

* `main.tex` (Section 3, Theorem `thm:1-1corr`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix

section EquivalenceCorrespondence

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private def scalarLinearEquiv_local (k : ℕ) (c : Eˣ) : (Fin k → E) ≃ₗ[F] (Fin k → E) where
  toFun x := (c : E) • x
  invFun x := (c⁻¹ : Eˣ).1 • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := smul_add (c : E) x y
  map_smul' r x := by
    ext j
    simp [Algebra.smul_def, mul_left_comm]

omit [Field E] in
private theorem blockMatrix_apply_local {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (r : Fin k) (p : (i : Fin t) × Fin (n i)) :
    blockMatrix G r p = G p.1 r p.2 := rfl

private theorem mulVec_blockMatrix_eq_zero_iff_orthHyperplane_local {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (v : Fin k → E) :
    v ᵥ* blockMatrix G = 0 ↔
      (⨆ i : Fin t, Submodule.span E
        (genBlockSubspace F (G i) : Set (Fin k → E))) ≤ TauCeti.orthHyperplane v := by
  rw [iSup_le_iff]
  simp only [Submodule.span_le, genBlockSubspace_def, Set.subset_def, SetLike.mem_coe,
    TauCeti.mem_orthHyperplane]
  constructor
  · intro hv i u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have h0 := congrFun hv ⟨i, j⟩
      simpa [vecMul, dotProduct, blockMatrix_apply_local, Matrix.col_apply] using h0
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, Algebra.smul_def, hx, mul_zero]
  · intro h
    ext ⟨i, j⟩
    have hj := h i (G i |>.col j) (Submodule.subset_span (Set.mem_range_self j))
    simpa [vecMul, dotProduct, blockMatrix_apply_local, Matrix.col_apply] using hj

/-- Backward direction of **Theorem 3.7 (`thm:1-1corr`)**: choosing an $F$-basis $b_i$ of each
$\mathcal{U}_i$ in an $[\mathbf{n}, k, d]_{E/F}$ system yields a generator matrix of a
nondegenerate $[\mathbf{n}, k, d]_{E/F}$ code whose associated system recovers $\mathcal{U}$. -/
theorem codeOfSystemBasis_spec {k t d : ℕ} {n : Fin t → ℕ}
    {U : (i : Fin t) → Submodule F (Fin k → E)} (hU : IsSumRankSystem F E n k d U)
    (b : (i : Fin t) → Module.Basis (Fin (n i)) F (U i)) :
    let C := codeOfSystemBasis U b
    let G := genMatOfSystemBasis U b
    (flatCode C).IsGeneratorMatrix (blockMatrix G) ∧
    Module.finrank E C = k ∧
    IsVecSumRankNondegenerate F C ∧
    vecCodeMinDist F C = d ∧
    systemOfGeneratorMatrix F G = U := by
  obtain ⟨hk1, _, hspan_top, ⟨H₀, hH₀, hd₀⟩, hmax⟩ := (isSumRankSystem_def U).mp hU
  let C := codeOfSystemBasis U b
  let G := genMatOfSystemBasis U b
  have hcol_eq (i : Fin t) (j : Fin (n i)) : (G i).col j = (b i j).1 := rfl
  have hsys_eq : systemOfGeneratorMatrix F G = U := by
    ext i x
    rw [systemOfGeneratorMatrix_apply, genBlockSubspace_def]
    have hr : Set.range (G i).col = ((b i : Fin (n i) → U i) '' Set.univ).image Subtype.val := by
      ext y; simp [hcol_eq]
    rw [hr]
    constructor
    · intro hx
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨u, -, rfl⟩; exact u.2
    · intro hx
      have hmem := (b i).sum_repr ⟨x, hx⟩
      have hval := congrArg Subtype.val hmem
      push_cast at hval
      rw [← hval]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨b i j, ⟨j, trivial, rfl⟩, rfl⟩
  have hG : (flatCode C).IsGeneratorMatrix (blockMatrix G) := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]
    ext y
    rw [mem_flatCode_iff, Matrix.mem_generatedBy_iff]
    dsimp only [C]
    rw [codeOfSystemBasis_def]
    have hmem_span : (vecFlatEquiv.symm y ∈ Submodule.span E (Set.range fun r : Fin k ↦
        fun i : Fin t ↦ fun j : Fin (n i) ↦ (b i j).1 r)) ↔
        (∃ a : Fin k → E, a ᵥ* blockMatrix G = y) := by
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨fun r ↦ c r, funext fun ⟨i, j⟩ ↦ ?_⟩
        have hij := congrFun (congrFun hc i) j
        simpa [Finsupp.sum_fintype, vecMul, dotProduct,
          blockMatrix_apply_local, G, genMatOfSystemBasis_apply] using hij
      · rintro ⟨v, hv⟩
        refine ⟨Finsupp.equivFunOnFinite.symm v, funext fun i ↦ funext fun j ↦ ?_⟩
        have hij := congrFun hv ⟨i, j⟩
        simpa [Finsupp.sum_fintype, vecMul, dotProduct,
          blockMatrix_apply_local, G, genMatOfSystemBasis_apply] using hij
    exact hmem_span.symm
  have hli_col (i : Fin t) : LinearIndependent F (G i).col := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ j : Fin (n i), g j • b i j = 0 := Subtype.ext (by simpa [hcol_eq] using hg)
    exact (Fintype.linearIndependent_iff.mp (b i).linearIndependent) g hg'
  have hnd : IsVecSumRankNondegenerate F C :=
    isVecSumRankNondegenerate_of_generatorMatrix_col_linearIndependent G hG hli_col
  have hrow_inj : Function.Injective (blockMatrix G).vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hmul0 : v ᵥ* blockMatrix G = 0 := by simpa [Matrix.vecMulLinear_apply] using hv
    have hle := (mulVec_blockMatrix_eq_zero_iff_orthHyperplane_local (F := F) G v).mp hmul0
    have hsys_top : (⨆ i : Fin t, Submodule.span E
        (genBlockSubspace F (G i) : Set (Fin k → E))) = ⊤ := by
      have hcongr : ∀ i, genBlockSubspace F (G i) = U i := fun i ↦ congrFun hsys_eq i
      simp_rw [hcongr]; exact hspan_top
    rw [hsys_top, top_le_iff] at hle
    by_contra hv0
    have hfin : Module.finrank E ↥(TauCeti.orthHyperplane v) = Module.finrank E (Fin k → E) := by
      rw [← finrank_top E (Fin k → E), ← hle]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
    have horth := TauCeti.finrank_orthHyperplane_add_one hv0
    omega
  have hfin : Module.finrank E C = k := by
    have hrange : LinearMap.range (blockMatrix G).vecMulLinear = flatCode C := by
      rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      ext y
      simp [LinearMap.mem_range, Matrix.mem_generatedBy_iff]
    rw [← finrank_flatCode, ← hrange, LinearMap.finrank_range_of_inj hrow_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd_eq : vecCodeMinDist F C = d := by
    obtain ⟨v₀, hv₀0, rfl⟩ := TauCeti.exists_orthHyperplane_eq hH₀
    have hv₀_mul_ne : v₀ ᵥ* blockMatrix G ≠ 0 :=
      fun h0 ↦ hv₀0 (hrow_inj (by simpa [Matrix.vecMulLinear_apply] using h0))
    have hc₀ : vecFlatEquiv.symm (v₀ ᵥ* blockMatrix G) ∈ C := by
      rw [← mem_flatCode_iff,
        ← (TauCeti.LinearCode.isGeneratorMatrix_def (flatCode C) (blockMatrix G)).mp hG]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v₀, rfl⟩
    have hc₀0 : vecFlatEquiv.symm (v₀ ᵥ* blockMatrix G) ≠ 0 :=
      fun h0 ↦ hv₀_mul_ne (by simpa using congrArg vecFlatEquiv h0)
    have hle_d : vecCodeMinDist F C ≤ d := by
      have hmin := vecCodeMinDist_le (F := F) hc₀ hc₀0
      rw [vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v₀] at hmin
      have hsum_eq : (∑ i : Fin t, Module.finrank F
          ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v₀).restrictScalars F)) =
          ∑ i : Fin t, Module.finrank F
            ↥(U i ⊓ (TauCeti.orthHyperplane v₀).restrictScalars F) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : genBlockSubspace F (G i) = U i := congrFun hsys_eq i
        rw [hi]
      rw [hsum_eq] at hmin; omega
    have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
    obtain ⟨c₁, hc₁, hc₁0, hwt₁⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hCne
    have hc₁_gen : vecFlatEquiv c₁ ∈ (blockMatrix G).generatedBy := by
      rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact mem_flatCode_iff.mpr (by simpa using hc₁)
    obtain ⟨v₁, hv₁_eq⟩ := Matrix.mem_generatedBy_iff.mp hc₁_gen
    have hv₁0 : v₁ ≠ 0 := fun h0 ↦ hc₁0 (by
      apply vecFlatEquiv.injective; rw [map_zero, ← hv₁_eq, h0, Matrix.zero_vecMul])
    have hw₁ := vecSumRankWeight_mulVec_eq_sub_sum_finrank hnd G hG v₁
    have hc₁_eq : vecFlatEquiv.symm (v₁ ᵥ* blockMatrix G) = c₁ := by
      rw [hv₁_eq, LinearEquiv.symm_apply_apply]
    have hsum_eq₁ : (∑ i : Fin t, Module.finrank F
        ↥(genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v₁).restrictScalars F)) =
        ∑ i : Fin t, Module.finrank F
          ↥(U i ⊓ (TauCeti.orthHyperplane v₁).restrictScalars F) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : genBlockSubspace F (G i) = U i := congrFun hsys_eq i
      rw [hi]
    rw [hc₁_eq, hwt₁, hsum_eq₁] at hw₁
    have hmax₁ := hmax (TauCeti.orthHyperplane v₁) (TauCeti.finrank_orthHyperplane_add_one hv₁0)
    omega
  exact ⟨hG, hfin, hnd, hd_eq, hsys_eq⟩

private theorem vecMulLinear_injective_of_isGeneratorMatrix_local {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k)
    {G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E}
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    Function.Injective (blockMatrix G).vecMulLinear := by
  have hrange : LinearMap.range (blockMatrix G).vecMulLinear = flatCode C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    ext y
    simp [LinearMap.mem_range, Matrix.mem_generatedBy_iff]
  have hdim := (blockMatrix G).vecMulLinear.finrank_range_add_finrank_ker
  rw [hrange, finrank_flatCode, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private theorem areEquivalentSystems_of_same_code {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k)
    {G G' : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E}
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G))
    (hG' : (flatCode C).IsGeneratorMatrix (blockMatrix G')) :
    AreEquivalentSystems F E (systemOfGeneratorMatrix F G) (systemOfGeneratorMatrix F G') := by
  have hgen : (blockMatrix G).generatedBy = (blockMatrix G').generatedBy := by
    rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG,
      (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG']
  have hrow_in (r : Fin k) : ∃ p : Fin k → E, p ᵥ* blockMatrix G' = (blockMatrix G).row r :=
    Matrix.mem_generatedBy_iff.mp (hgen ▸ Matrix.row_mem_generatedBy (blockMatrix G) r)
  choose P hP using hrow_in
  let PM : Matrix (Fin k) (Fin k) E := Matrix.of P
  have hPG' : PM * blockMatrix G' = blockMatrix G := by
    ext r q
    have hcell := congrFun (hP r) q
    change ∑ j, P r j * G' q.1 j q.2 = G q.1 r q.2 at hcell
    simpa [PM, Matrix.mul_apply, blockMatrix_apply_local, Matrix.of_apply] using hcell
  have hPM_inj : Function.Injective PM.vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hv0 : v ᵥ* PM = 0 := by simpa [Matrix.vecMulLinear_apply] using hv
    have h0 : v ᵥ* blockMatrix G = 0 := by
      rw [← hPG', ← Matrix.vecMul_vecMul, hv0, Matrix.zero_vecMul]
    exact vecMulLinear_injective_of_isGeneratorMatrix_local hk hG
      (by simpa [Matrix.vecMulLinear_apply] using h0)
  have hPMT_inj : Function.Injective PM.transpose.mulVecLin := by
    simpa [Matrix.mulVecLin_transpose] using hPM_inj
  obtain ⟨PT, hPT⟩ := Matrix.mulVec_injective_iff_isUnit.mp hPMT_inj
  have hdet : PM.det ≠ 0 := by
    rw [← Matrix.det_transpose, ← hPT]; exact Matrix.GeneralLinearGroup.det_ne_zero PT
  let PGL : GL (Fin k) E := Matrix.GeneralLinearGroup.mkOfDetNeZero PM hdet
  let φ : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
    LinearEquiv.ofBijective PGL.1.mulVecLin
      ⟨Matrix.mulVec_injective_iff_isUnit.mpr PGL.isUnit,
       LinearMap.injective_iff_surjective.mp (Matrix.mulVec_injective_iff_isUnit.mpr PGL.isUnit)⟩
  refine ⟨φ.symm, 1, 1, fun i ↦ ?_⟩
  have hcol_map (j : Fin (n i)) : φ ((G' i).col j) = (G i).col j := by
    ext r
    have hcell := congrFun (congrFun hPG' r) ⟨i, j⟩
    simp only [PM, Matrix.mul_apply, blockMatrix_apply_local, Matrix.of_apply] at hcell
    simpa [φ, PGL, PM, Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using
      hcell
  have hset : Set.range (G i).col = (φ.restrictScalars F).toLinearMap '' Set.range (G' i).col := by
    ext y; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, LinearEquiv.coe_coe]
    exact exists_congr fun j ↦ ⟨fun h ↦ hcol_map j ▸ h, fun h ↦ hcol_map j ▸ h⟩
  have hspan_eq :
      Submodule.span F (Set.range (G i).col) =
        (Submodule.span F (Set.range (G' i).col)).map (φ.restrictScalars F).toLinearMap := by
    rw [hset, Submodule.map_span]
  ext x
  rw [Submodule.mem_map_equiv]
  simp only [Equiv.Perm.coe_one, id_eq, Pi.one_apply, Units.val_one, one_smul,
    LinearMap.restrictScalars_id, Submodule.map_id,
    systemOfGeneratorMatrix_apply, genBlockSubspace_def]
  change φ x ∈ Submodule.span F (Set.range (G i).col) ↔
    x ∈ Submodule.span F (Set.range (G' i).col)
  rw [hspan_eq, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← (φ.restrictScalars F).injective hyx],
    fun hx ↦ ⟨x, hx, rfl⟩⟩

omit [Field E] in
private theorem col_cast {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) {i₁ i₂ : Fin t} (hi : i₁ = i₂)
    (u : Fin (n i₁)) : (G i₁).col u = (G i₂).col (Fin.cast (congrArg n hi) u) := by
  subst hi; rfl

omit [Field E] in
private theorem matrix_entry_block_cast {k t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) {i₁ i₂ : Fin t} (hi : i₁ = i₂)
    (r : Fin k) (u : Fin (n i₁)) :
    G i₁ r u = G i₂ r (Fin.cast (congrArg n hi) u) := by
  subst hi; rfl

private theorem map_restrictScalars_refl {k : ℕ} (U : Submodule F (Fin k → E)) :
    U.map ((LinearEquiv.refl E (Fin k → E)).restrictScalars F).toLinearMap = U := by
  ext x; simp

/-- Well-definedness of `Ψ` and `Phi` (**Theorem 3.7 / `thm:1-1corr`**): two nondegenerate codes
are sum-rank equivalent if and only if their associated systems are equivalent. -/
theorem areSumRankEquivalent_iff_areEquivalentSystems {k t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i)
    {C₁ C₂ : Submodule E (VecSumRank E n)}
    (hnd₁ : IsVecSumRankNondegenerate F C₁) (hnd₂ : IsVecSumRankNondegenerate F C₂)
    (hk₂ : Module.finrank E C₂ = k)
    {G₁ G₂ : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E}
    (hG₁ : (flatCode C₁).IsGeneratorMatrix (blockMatrix G₁))
    (hG₂ : (flatCode C₂).IsGeneratorMatrix (blockMatrix G₂)) :
    AreSumRankEquivalent F C₁ C₂ ↔
      AreEquivalentSystems F E (systemOfGeneratorMatrix F G₁) (systemOfGeneratorMatrix F G₂) := by
  constructor
  · intro heq
    obtain ⟨a, A, π, hmap⟩ := (areSumRankEquivalent_iff_exists_isoEquiv hn C₁ C₂).mp heq
    let G_act : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E := fun i ↦
      Matrix.of fun r j ↦
        (a i : E) * ∑ s : Fin (n (π.1 i)),
          G₁ (π.1 i) r s * algebraMap F E ((A i).1 (Fin.cast (π.2 i) s) j)
    have hmul_iso (v : Fin k → E) :
        vecFlatEquiv.symm (v ᵥ* blockMatrix G_act) =
          sumRankIsoEquiv a A π (vecFlatEquiv.symm (v ᵥ* blockMatrix G₁)) := by
      ext i j
      simp only [vecFlatEquiv_symm_apply, sumRankIsoEquiv_apply, vecMul, dotProduct,
        blockMatrix_apply_local, G_act, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr (M := E) rfl fun (r : Fin k) _ ↦ ?_
      refine Fintype.sum_equiv (finCongr (π.2 i)) _ _ fun s ↦ ?_
      change v r * ((a i : E) *
          (G₁ (π.1 i) r s * algebraMap F E ((A i).1 (Fin.cast (π.2 i) s) j))) =
        (a i : E) * (v r * G₁ (π.1 i) r (Fin.cast (π.2 i).symm (finCongr (π.2 i) s)) *
          algebraMap F E ((A i).1 (finCongr (π.2 i) s) j))
      have hcast_s : Fin.cast (π.2 i).symm (finCongr (π.2 i) s) = s := Fin.ext rfl
      have hcast_s2 : finCongr (π.2 i) s = Fin.cast (π.2 i) s := Fin.ext rfl
      rw [hcast_s, hcast_s2]
      ring
    have hG_act : (flatCode C₂).IsGeneratorMatrix (blockMatrix G_act) := by
      rw [← hmap, TauCeti.LinearCode.isGeneratorMatrix_def]
      ext y
      have hy_eq : vecFlatEquiv (vecFlatEquiv.symm y) = y := vecFlatEquiv.apply_symm_apply y
      conv_lhs => pattern y; rw [← hy_eq]
      rw [mem_flatCode_iff, Submodule.mem_map_equiv]
      conv_rhs =>
        rw [← LinearEquiv.symm_apply_apply vecFlatEquiv
          ((sumRankIsoEquiv a A π).symm (vecFlatEquiv.symm y)), ← mem_flatCode_iff,
          ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG₁]
      rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨v, funext fun p ↦ ?_⟩
        have h1 := congrArg (vecFlatEquiv ∘ (sumRankIsoEquiv a A π).symm) (hmul_iso v)
        simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, hv, hy_eq] at h1
        exact (congrFun h1 p).symm
      · rintro ⟨v, hv⟩
        refine ⟨v, funext fun p ↦ ?_⟩
        have hv' := congrArg vecFlatEquiv.symm hv
        rw [LinearEquiv.symm_apply_apply] at hv'
        have h1 := congrArg vecFlatEquiv (hmul_iso v)
        rw [hv', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
        exact congrFun h1 p
    have hsys_act : AreEquivalentSystems F E
        (systemOfGeneratorMatrix F G₁) (systemOfGeneratorMatrix F G_act) := by
      refine ⟨LinearEquiv.refl E _, fun i ↦ (a (π.1⁻¹ i))⁻¹, π.1⁻¹, fun i ↦ ?_⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin t, j₀ = π.1⁻¹ i := ⟨π.1⁻¹ i, rfl⟩
      rw [← hj₀]
      obtain ⟨M₀, M₀_inv, hM₀, hM₀_inv⟩ :
          ∃ (M₀ M₀_inv : Fin (n j₀) → Fin (n j₀) → F),
            M₀ = (A j₀).1 ∧ M₀_inv = (A j₀)⁻¹.1 := ⟨_, _, rfl, rfl⟩
      have hp : π.1 j₀ = i := by rw [hj₀]; exact π.1.apply_symm_apply i
      have hpi_inv : n j₀ = n i := by rw [hj₀]; exact (π⁻¹).2 i
      let cast_u : Fin (n (π.1 j₀)) → Fin (n j₀) := Fin.cast (π.2 j₀)
      let cast_s : Fin (n i) → Fin (n j₀) := Fin.cast hpi_inv.symm
      rw [map_restrictScalars_refl]
      simp only [systemOfGeneratorMatrix_apply, genBlockSubspace_def]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_map]
        let s' : Fin (n (π.1 j₀)) := Fin.cast (congrArg n hp.symm) s
        let y' : Fin k → E :=
          ∑ j : Fin (n j₀),
            M₀_inv j (cast_s s) • (G_act j₀).col j
        refine ⟨y', Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)), ?_⟩
        ext r
        simp only [y', G_act, Matrix.col_apply, LinearMap.restrictScalars_apply,
          LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, Matrix.of_apply]
        simp only [Algebra.smul_def, ← hj₀, ← hM₀]
        have hswap :
            (∑ j : Fin (n j₀),
              algebraMap F E (M₀_inv j (cast_s s)) *
                ((a j₀ : E) *
                  ∑ u : Fin (n (π.1 j₀)),
                    G₁ (π.1 j₀) r u *
                      algebraMap F E (M₀ (cast_u u) j))) =
            (a j₀ : E) *
              ∑ u : Fin (n (π.1 j₀)),
                G₁ (π.1 j₀) r u *
                  algebraMap F E (∑ j : Fin (n j₀),
                    M₀ (cast_u u) j *
                      M₀_inv j (cast_s s)) := by
          simp only [Finset.mul_sum, map_sum, map_mul]
          have hterm_eq : ∀ (j : Fin (n j₀)) (u : Fin (n (π.1 j₀))),
              algebraMap F E (M₀_inv j (cast_s s)) *
                ((a j₀ : E) * (G₁ (π.1 j₀) r u * algebraMap F E (M₀ (cast_u u) j))) =
              (a j₀ : E) * (G₁ (π.1 j₀) r u *
                (algebraMap F E (M₀ (cast_u u) j) * algebraMap F E (M₀_inv j (cast_s s)))) :=
            fun _ _ ↦ by ring
          simp_rw [hterm_eq]
          exact Finset.sum_comm
        rw [hswap, ← mul_assoc, Units.inv_mul, one_mul]
        have hmul1 : ∀ p q : Fin (n j₀),
            ∑ j : Fin (n j₀), M₀ q j * M₀_inv j p =
              if q = p then 1 else 0 := by
          intro p q
          have hent := congrFun (congrFun (Units.mul_inv (A j₀)) q) p
          simpa [hM₀_inv, hM₀, Matrix.mul_apply, Matrix.one_apply] using hent
        simp_rw [hmul1]
        rw [Finset.sum_eq_single s']
        · have hcast_eq : cast_u s' = cast_s s := Fin.ext rfl
          simp only [hcast_eq, ↓reduceIte, map_one, mul_one]
          exact congrFun (col_cast G₁ hp s') r
        · intro u _ hus'
          have hne : cast_u u ≠ cast_s s := by
            intro heq'; exact hus' (Fin.ext (congrArg (Fin.val : Fin (n j₀) → ℕ) heq'))
          simp [hne]
        · intro hs'; exact absurd (Finset.mem_univ s') hs'
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        have hcol' : (((a j₀)⁻¹ : Eˣ).1 • (G_act j₀).col j) ∈
            Submodule.span F (Set.range (G₁ i).col) := by
          have heq_vec : (((a j₀)⁻¹ : Eˣ).1 • (G_act j₀).col j) =
              ∑ u : Fin (n (π.1 j₀)),
                (M₀ (Fin.cast (π.2 j₀) u) j) •
                  (G₁ (π.1 j₀)).col u := by
            ext r
            simp only [Pi.smul_apply, smul_eq_mul, G_act, Matrix.col_apply, Matrix.of_apply,
              Finset.sum_apply, Algebra.smul_def, hM₀]
            rw [← mul_assoc, Units.inv_mul, one_mul]
            exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
          rw [heq_vec]
          refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨Fin.cast (congrArg n hp) u, (col_cast G₁ hp u).symm⟩
        simpa [hj₀] using hcol'
    exact hsys_act.trans (areEquivalentSystems_of_same_code hk₂ hG_act hG₂)
  · intro heq
    obtain ⟨φ, a, σ, hφ⟩ := heq
    have hli₁ := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
      (F := F) C₁).mp hnd₁ G₁ hG₁
    have hli₂ := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
      (F := F) C₂).mp hnd₂ G₂ hG₂
    have hdim_eq (i : Fin t) : n (σ i) = n i := by
      have h1 := congrArg (fun S : Submodule F (Fin k → E) ↦ Module.finrank F S) (hφ i)
      let sE := scalarLinearEquiv_local (F := F) k (a i)
      have hs_eq : sE.toLinearMap =
          (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := rfl
      rw [← hs_eq, LinearEquiv.finrank_map_eq, sE.finrank_map_eq,
        systemOfGeneratorMatrix_apply, systemOfGeneratorMatrix_apply,
        finrank_genBlockSubspace_eq (hli₁ i), finrank_genBlockSubspace_eq (hli₂ (σ i))] at h1
      exact h1.symm
    let π : SumRankPermSubgroup n :=
      ⟨σ⁻¹, fun i ↦ (hdim_eq (σ⁻¹ i)).symm.trans (congrArg n (σ.apply_symm_apply i))⟩
    have hbasis_rel (i : Fin t) (j : Fin (n (σ i))) :
        ∃ colF : Fin (n i) → F,
          (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)
              ((G₂ (σ i)).col j) =
            ∑ s : Fin (n i), colF s • (φ.restrictScalars F) ((G₁ i).col s) := by
      have hmem :
          (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)
            ((G₂ (σ i)).col j) ∈
          (systemOfGeneratorMatrix F G₂ (σ i)).map
            (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) :=
        Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self j))
      rw [← hφ i, systemOfGeneratorMatrix_apply, genBlockSubspace_def] at hmem
      obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hmem
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨fun s ↦ c s, ?_⟩
      rw [← hy_eq]
      simp [Finsupp.sum_fintype, map_sum, map_smul]
    choose M_col hM_col using fun i j ↦ hbasis_rel i j
    let A_mat (i : Fin t) : Matrix (Fin (n (σ i))) (Fin (n (σ i))) F :=
      Matrix.of fun r j ↦ M_col i j (Fin.cast (hdim_eq i) r)
    have hA_inj (i : Fin t) : Function.Injective (A_mat i).mulVecLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have hsum : ∑ j : Fin (n (σ i)), u j • (G₂ (σ i)).col j = 0 := by
        have h0 : ∑ j : Fin (n (σ i)), u j •
            (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)
              ((G₂ (σ i)).col j) = 0 := by
          simp_rw [hM_col, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hs_zero : ∑ j : Fin (n (σ i)), u j * M_col i j s = 0 := by
            have := congrFun hu (Fin.cast (hdim_eq i).symm s)
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A_mat, mul_comm] using this
          simp_rw [smul_smul]
          rw [← Finset.sum_smul, hs_zero, zero_smul]
        have hpull :
            (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F)
              (∑ j : Fin (n (σ i)), u j • (G₂ (σ i)).col j) = 0 := by
          rw [map_sum]; simpa [map_smul] using h0
        have hpull' : (a i : E) • (∑ j : Fin (n (σ i)), u j • (G₂ (σ i)).col j) = 0 := hpull
        exact (smul_eq_zero.mp hpull').resolve_left (a i).ne_zero
      exact funext ((Fintype.linearIndependent_iff.mp (hli₂ (σ i))) u hsum)
    choose A_gl hA_gl using fun i ↦ Matrix.mulVec_injective_iff_isUnit.mp (hA_inj i)
    let A : ∀ j : Fin t, GL (Fin (n j)) F := fun j ↦
      glCast (congrArg n (σ.apply_symm_apply j)) (A_gl (σ⁻¹ j))
    let b : Fin t → Eˣ := fun j ↦ (a (σ⁻¹ j))⁻¹
    rw [areSumRankEquivalent_iff_exists_isoEquiv hn C₁ C₂]
    refine ⟨b, A, π, ?_⟩
    let Φ_mat : Matrix (Fin k) (Fin k) E := Matrix.of fun r r' ↦ φ (Pi.single r 1) r'
    have hΦ_apply (u : Fin k → E) (r' : Fin k) : φ u r' = ∑ r : Fin k, u r * Φ_mat r r' := by
      have hu : u = ∑ r : Fin k, u r • Pi.single r (1 : E) := by ext s; simp [Pi.single_apply]
      conv_lhs => rw [hu, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Φ_mat]
    have hΦ_inj : Function.Injective Φ_mat.vecMulLinear := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have hφ0 : φ u = 0 := funext fun r' ↦ by
        rw [hΦ_apply]; simpa [Matrix.vecMulLinear_apply, vecMul, dotProduct] using congrFun hu r'
      exact φ.injective (by rw [hφ0, map_zero])
    have hΦT_inj : Function.Injective Φ_mat.transpose.mulVecLin := by
      simpa [Matrix.mulVecLin_transpose] using hΦ_inj
    obtain ⟨ΦT, hΦT⟩ := Matrix.mulVec_injective_iff_isUnit.mp hΦT_inj
    have hΦ_det : Φ_mat.det ≠ 0 := by
      rw [← Matrix.det_transpose, ← hΦT]; exact Matrix.GeneralLinearGroup.det_ne_zero ΦT
    let Φ_gl : GL (Fin k) E := Matrix.GeneralLinearGroup.mkOfDetNeZero Φ_mat hΦ_det
    have hcell (i : Fin t) (r : Fin k) (j : Fin (n (σ i))) :
        (a i : E) * G₂ (σ i) r j =
          ∑ r' : Fin k, ∑ s : Fin (n i),
            G₁ i r' s * Φ_mat r' r *
              algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j) := by
      have hc := congrFun (hM_col i j) r
      simp only [LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Finset.sum_apply] at hc
      simp only [Algebra.smul_def] at hc
      rw [hc, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hA_ent : (A_gl i).1 (Fin.cast (hdim_eq i).symm s) j = M_col i j s := by
        have := congrFun (congrFun (hA_gl i) (Fin.cast (hdim_eq i).symm s)) j
        simpa [A_mat, Matrix.of_apply] using this
      rw [hA_ent]
      have hφ_col : (LinearEquiv.restrictScalars F φ) ((G₁ i).col s) r =
          ∑ r' : Fin k, G₁ i r' s * Φ_mat r' r := by
        rw [LinearEquiv.restrictScalars_apply, hΦ_apply]; simp [Matrix.col_apply]
      rw [hφ_col, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      ring
    have hfwd_coord (v : Fin k → E) (i : Fin t) (j : Fin (n (σ i))) :
        (sumRankIsoEquiv b A π (vecFlatEquiv.symm (v ᵥ* blockMatrix G₁))) (σ i) j =
          ((v ᵥ* (Φ_gl⁻¹).1ᵀ) ᵥ* blockMatrix G₂) ⟨σ i, j⟩ := by
      have hpi_i : π.1 (σ i) = i := σ.symm_apply_apply i
      have hb_i : (b (σ i) : E) = (a i : E)⁻¹ := by simp [b]
      simp only [sumRankIsoEquiv_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        vecMul, dotProduct, blockMatrix_apply_local, Matrix.map_apply,
        vecFlatEquiv_symm_apply, hb_i, Matrix.transpose_apply]
      have hG₂_cell (r : Fin k) : G₂ (σ i) r j = (a i : E)⁻¹ *
          ∑ r' : Fin k, ∑ s : Fin (n i),
            G₁ i r' s * Φ_mat r' r *
              algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j) := by
        rw [← hcell i r j, ← mul_assoc, inv_mul_cancel₀ (a i).ne_zero, one_mul]
      have h_rhs :
          (∑ r : Fin k, (∑ r' : Fin k, v r' * (Φ_gl⁻¹).1 r r') * G₂ (σ i) r j) =
          (a i : E)⁻¹ * ∑ r : Fin k, ∑ r' : Fin k, ∑ s : Fin (n i),
            (∑ r₀ : Fin k, v r₀ * (Φ_gl⁻¹).1 r r₀) *
              (G₁ i r' s * Φ_mat r' r *
                algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr (M := E) rfl fun r _ ↦ ?_
        rw [hG₂_cell r, ← mul_assoc, mul_comm _ (a i : E)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr (M := E) rfl fun r' _ ↦ ?_
        rw [Finset.mul_sum]
      rw [h_rhs]
      congr 1
      have hsum_s :
          (∑ s : Fin (n (σ i)),
            (∑ r' : Fin k, v r' * G₁ (π.1 (σ i)) r' (Fin.cast (π.2 (σ i)).symm s)) *
              algebraMap F E ((A (σ i)).1 s j)) =
          ∑ s : Fin (n i),
            (∑ r' : Fin k, v r' * G₁ i r' s) *
              algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j) := by
        refine Fintype.sum_equiv (finCongr (hdim_eq i)) _ _ fun s ↦ ?_
        have hA_ent : (A (σ i)).1 s j =
            (A_gl i).1 (Fin.cast (hdim_eq i).symm (finCongr (hdim_eq i) s)) j := by
          have h1 : ∀ {n₁ n₂ : ℕ} (h_dim : n₁ = n₂) (M : GL (Fin n₁) F)
              (r' : Fin n₂) (j' : Fin n₂),
              (glCast h_dim M).1 r' j' =
                M.1 (Fin.cast h_dim.symm r') (Fin.cast h_dim.symm j') := by
            intro n₁ n₂ h_dim M r' j'; cases h_dim; rfl
          dsimp only [A]
          rw [h1]
          have h2 : ∀ {k₁ k₂ : Fin t} (hk : k₁ = k₂)
              (r₁ : Fin (n (σ k₁))) (j₁ : Fin (n (σ k₁)))
              (r₂ : Fin (n (σ k₂))) (j₂ : Fin (n (σ k₂))),
              r₁.1 = r₂.1 → j₁.1 = j₂.1 → (A_gl k₁).1 r₁ j₁ = (A_gl k₂).1 r₂ j₂ := by
            intro k₁ k₂ hk; subst hk; intro r₁ j₁ r₂ j₂ hr hj
            rw [Fin.ext hr, Fin.ext hj]
          exact h2 (σ.symm_apply_apply i) _ _ _ _ rfl rfl
        rw [hA_ent]
        congr 1
        refine Finset.sum_congr (M := E) rfl fun r' _ ↦ ?_
        congr 1
        rw [matrix_entry_block_cast G₁ hpi_i r' (Fin.cast (π.2 (σ i)).symm s)]
        exact congrArg (G₁ i r') (Fin.ext rfl)
      rw [hsum_s]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr (M := E) rfl fun r' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := E) rfl fun s _ ↦ ?_
      have hφ_inv : v r' = ∑ r : Fin k, (∑ r₀ : Fin k, v r₀ * (Φ_gl⁻¹).1 r r₀) * Φ_mat r' r := by
        have hmul_id : ∀ r₀ : Fin k,
            ∑ r : Fin k, Φ_mat r' r * (Φ_gl⁻¹).1 r r₀ = if r' = r₀ then 1 else 0 := by
          intro r₀
          have hent := congrFun (congrFun (Units.mul_inv Φ_gl) r') r₀
          simpa [Φ_gl, Matrix.mul_apply, Matrix.one_apply] using hent
        have hrw :
            (∑ r : Fin k, (∑ r₀ : Fin k, v r₀ * (Φ_gl⁻¹).1 r r₀) * Φ_mat r' r) =
            ∑ r₀ : Fin k, v r₀ * ∑ r : Fin k, Φ_mat r' r * (Φ_gl⁻¹).1 r r₀ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr (M := E) rfl fun r₀ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr (M := E) rfl fun r _ ↦ ?_
          ring
        rw [hrw]
        simp_rw [hmul_id]
        simp
      calc
        v r' * G₁ i r' s * algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j)
          = (∑ r : Fin k, (∑ r₀ : Fin k, v r₀ * (Φ_gl⁻¹).1 r r₀) * Φ_mat r' r) *
              (G₁ i r' s * algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j)) := by
            conv_lhs => rw [hφ_inv]
            ring
        _ = ∑ r : Fin k, ∑ r₀ : Fin k, v r₀ * (Φ_gl⁻¹).1 r r₀ *
              (G₁ i r' s * Φ_mat r' r *
                algebraMap F E ((A_gl i).1 (Fin.cast (hdim_eq i).symm s) j)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr (M := E) rfl fun r _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr (M := E) rfl fun r₀ _ ↦ ?_
            ring
    ext y
    rw [Submodule.mem_map_equiv]
    change (sumRankIsoEquiv b A π).symm y ∈ C₁ ↔ y ∈ C₂
    have hmem_flat (D : Submodule E (VecSumRank E n)) (z : VecSumRank E n) :
        z ∈ D ↔ vecFlatEquiv z ∈ flatCode D := by
      rw [mem_flatCode_iff, LinearEquiv.symm_apply_apply]
    rw [hmem_flat C₁, hmem_flat C₂,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def (flatCode C₁) (blockMatrix G₁)).mp hG₁,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def (flatCode C₂) (blockMatrix G₂)).mp hG₂,
      Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v ᵥ* (Φ_gl⁻¹).1ᵀ, funext fun ⟨k_idx, j⟩ ↦ ?_⟩
      obtain ⟨i, rfl⟩ := σ.surjective k_idx
      have hv' : vecFlatEquiv.symm (v ᵥ* blockMatrix G₁) = (sumRankIsoEquiv b A π).symm y :=
        vecFlatEquiv.injective (by simpa [LinearEquiv.apply_symm_apply] using hv)
      have h1 := congrFun (congrFun (congrArg (sumRankIsoEquiv b A π) hv') (σ i)) j
      rw [LinearEquiv.apply_symm_apply] at h1
      exact (hfwd_coord v i j).symm.trans h1
    · rintro ⟨w, hw⟩
      have heq_vec : vecFlatEquiv.symm (w ᵥ* Φ_gl.1ᵀ ᵥ* blockMatrix G₁) =
          (sumRankIsoEquiv b A π).symm y := by
        apply (sumRankIsoEquiv b A π).injective
        rw [LinearEquiv.apply_symm_apply]
        ext k_idx j
        obtain ⟨i, rfl⟩ := σ.surjective k_idx
        have hvw : (w ᵥ* Φ_gl.1ᵀ) ᵥ* (Φ_gl⁻¹).1ᵀ = w := by
          rw [Matrix.vecMul_vecMul, ← Matrix.transpose_mul, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.vecMul_one]
        have h1 := hfwd_coord (w ᵥ* Φ_gl.1ᵀ) i j
        rw [hvw, hw] at h1
        simpa [vecFlatEquiv_apply] using h1
      exact ⟨w ᵥ* Φ_gl.1ᵀ, congrArg vecFlatEquiv heq_vec⟩

/-- Chosen block generator matrix of a nondegenerate code of dimension `k`. -/
noncomputable def chooseBlockGenMatrix {t : ℕ} {n : Fin t → ℕ} {k : ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k) :
    (i : Fin t) → Matrix (Fin k) (Fin (n i)) E :=
  let Gflat := Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix (flatCode C))
  fun i ↦ Matrix.of fun r j ↦ Gflat (Fin.cast (by rw [finrank_flatCode, hk]) r) ⟨i, j⟩

theorem chooseBlockGenMatrix_spec {t : ℕ} {n : Fin t → ℕ} {k : ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k) :
    (flatCode C).IsGeneratorMatrix (blockMatrix (chooseBlockGenMatrix hk)) := by
  have hspec := (Classical.choose_spec (TauCeti.LinearCode.exists_isGeneratorMatrix (flatCode C))).1
  have hdim : Module.finrank E (flatCode C) = k := by rw [finrank_flatCode, hk]
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hspec ⊢
  ext y
  rw [← SetLike.ext_iff.mp hspec y, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  simp only [chooseBlockGenMatrix]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun r ↦ v (Fin.cast hdim r), ?_⟩
    rw [← hv]; ext p
    exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl
  · rintro ⟨v, hv⟩
    refine ⟨fun r ↦ v (Fin.cast hdim.symm r), ?_⟩
    rw [← hv]; ext p
    change ∑ r : Fin k, v (Fin.cast hdim.symm r) *
      Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix (flatCode C))
        (Fin.cast hdim.symm r) p =
      ∑ r : Fin (Module.finrank E (flatCode C)), v r *
        Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix (flatCode C)) r p
    exact Fintype.sum_equiv (finCongr hdim).symm _ _ fun _ ↦ rfl

/-- Chosen $F$-bases for each subspace of an $[\mathbf{n}, k, d]_{E/F}$ system. -/
noncomputable def chooseSystemBases [FiniteDimensional F E] {t k : ℕ} {n : Fin t → ℕ}
    {U : (i : Fin t) → Submodule F (Fin k → E)} (hdim : ∀ i : Fin t, Module.finrank F (U i) = n i) :
    (i : Fin t) → Module.Basis (Fin (n i)) F (U i) :=
  fun i ↦ Module.finBasisOfFinrankEq F (U i) (hdim i)

/-- Chosen system associated with a nondegenerate code via `chooseBlockGenMatrix`. -/
noncomputable def systemOfNondegenerateCode
    {t k d : ℕ} {n : Fin t → ℕ} (hk1 : 1 ≤ k)
    (C : NondegenerateCode (F := F) (E := E) n k d) :
    SumRankSystem (F := F) (E := E) n k d where
  subspaces := systemOfGeneratorMatrix F (chooseBlockGenMatrix C.finrank_eq)
  isSystem := by
    have h := isSumRankSystem_systemOfGeneratorMatrix C.nondegenerate C.finrank_eq hk1
      _ (chooseBlockGenMatrix_spec C.finrank_eq)
    rwa [C.minDist_eq] at h

/-- **Theorem 3.7 (`thm:1-1corr`)**: explicit one-to-one correspondence $\Psi \leftrightarrow \Phi$
between equivalence classes of nondegenerate $[\mathbf{n}, k, d]_{E/F}$ codes and equivalence
classes of $[\mathbf{n}, k, d]_{E/F}$ systems for $1 \le k$ and $1 \le n_i$. -/
noncomputable def codeSystemEquiv [FiniteDimensional F E] {t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {k d : ℕ} (hk1 : 1 ≤ k) :
    Quotient (codeSetoid (F := F) (E := E) n k d) ≃
      Quotient (systemSetoid (F := F) (E := E) n k d) where
  toFun := Quotient.lift
    (fun C ↦ Quotient.mk (systemSetoid (F := F) (E := E) n k d) (systemOfNondegenerateCode hk1 C))
    (fun C₁ C₂ heq ↦ Quotient.sound
      ((areSumRankEquivalent_iff_areEquivalentSystems hn C₁.nondegenerate C₂.nondegenerate
        C₂.finrank_eq (chooseBlockGenMatrix_spec C₁.finrank_eq)
        (chooseBlockGenMatrix_spec C₂.finrank_eq)).mp heq))
  invFun := Quotient.lift
    (fun U ↦ Quotient.mk (codeSetoid (F := F) (E := E) n k d)
      (let b := chooseSystemBases ((isSumRankSystem_def U.subspaces).mp U.isSystem).2.1
       let hsp := codeOfSystemBasis_spec U.isSystem b
       ⟨codeOfSystemBasis U.subspaces b, hsp.2.2.1, hsp.2.1, hsp.2.2.2.1⟩))
    (fun U₁ U₂ heq ↦ Quotient.sound (by
      change AreSumRankEquivalent F _ _
      let b₁ := chooseSystemBases ((isSumRankSystem_def U₁.subspaces).mp U₁.isSystem).2.1
      let b₂ := chooseSystemBases ((isSumRankSystem_def U₂.subspaces).mp U₂.isSystem).2.1
      have hsp₁ := codeOfSystemBasis_spec U₁.isSystem b₁
      have hsp₂ := codeOfSystemBasis_spec U₂.isSystem b₂
      rw [areSumRankEquivalent_iff_areEquivalentSystems hn hsp₁.2.2.1 hsp₂.2.2.1
        hsp₂.2.1 hsp₁.1 hsp₂.1, hsp₁.2.2.2.2, hsp₂.2.2.2.2]
      exact heq))
  left_inv q := Quotient.inductionOn q fun C ↦ Quotient.sound (by
    change AreSumRankEquivalent F _ C.code
    let U := (systemOfNondegenerateCode hk1 C).subspaces
    have hU : IsSumRankSystem F E n k d U := (systemOfNondegenerateCode hk1 C).isSystem
    let b := chooseSystemBases ((isSumRankSystem_def U).mp hU).2.1
    have hsp := codeOfSystemBasis_spec hU b
    rw [areSumRankEquivalent_iff_areEquivalentSystems hn hsp.2.2.1 C.nondegenerate
      C.finrank_eq hsp.1 (chooseBlockGenMatrix_spec C.finrank_eq), hsp.2.2.2.2]
    exact AreEquivalentSystems.refl U)
  right_inv q := Quotient.inductionOn q fun U ↦ Quotient.sound (by
    let b := chooseSystemBases ((isSumRankSystem_def U.subspaces).mp U.isSystem).2.1
    have hsp := codeOfSystemBasis_spec U.isSystem b
    change AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hsp.2.1)) U.subspaces
    have hsys := areEquivalentSystems_of_same_code (F := F) hsp.2.1
      (chooseBlockGenMatrix_spec hsp.2.1) hsp.1
    have hsys_eq : systemOfGeneratorMatrix F (genMatOfSystemBasis U.subspaces b) = U.subspaces :=
      hsp.2.2.2.2
    exact hsys.trans (by rw [hsys_eq]; exact AreEquivalentSystems.refl U.subspaces))

end EquivalenceCorrespondence

end Papers.arxiv_2112_04989
