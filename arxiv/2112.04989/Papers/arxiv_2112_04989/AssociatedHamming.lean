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

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import PaperLib.LinearAlgebra.LinearSet.Scattered
public import Papers.arxiv_2112_04989.SystemSections

/-!
# Associating a Hamming-Metric Code to a Sum-Rank Code

Formalization of Section 5.0–5.1 (`sec:extendHamm`) of Alessandro Neri, Paolo Santonastaso, and
Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`,
JCTA 2023), under standard Lean axioms. Section 5.2 (constant rank-profile parameters and
Example 5.9) continues in `ConstantRankProfile.lean`.

## Main declarations

* `linearSet_card_le_div`, `linearSet_scattered_iff_card_eq_div`,
  `linearSet_blokhuis_lavrauw_bound` (Section 5.0 preliminaries: eqs. `eq:boundsizels` and
  `eq:boundscatt` on `Fin k → E`).
* `ext1PointMultiset`, `extPointMultiset`, `evalSubspace_ext1PointMultiset_div`,
  `evalSubspace_extPointMultiset`, `card_ext1PointMultiset`, `card_extPointMultiset`,
  `card_extPointMultiset_eq_div`, `extPointMultiset_isSpanning`,
  `extPointMultiset_equiv_of_areEquivalentSystems`,
  `isMonomialEquivalent_toLinearCode_extPointMultiset` (Section 5.1, maps `Ext^1`, `Ext`, and
  Proposition 5.2 / `prop:ext_welldefined`).
* `IsAssociatedHammingCode`, `associatedFinHammingCode`, `extGeneratorMatrix`,
  `isAssociatedHammingCode_iff_of_areSumRankEquivalent`, `IsAssociatedHammingCode.finrank_eq`,
  `IsAssociatedHammingCode.card_coord_eq`, `IsAssociatedHammingCode.isFullLength`
  (associated Hamming code `C^H` and generator matrix `G_Ext`).
* `hammingNorm_evalLinearMap_extPointMultiset`, `hammingNorm_vecMul_extGeneratorMatrix_eq_rankList`,
  `codeRankListSet`, `hammingMinDist_associatedHammingCode` (Proposition 5.6 / `prop:weight_G_Ext`).

## Source correspondence

* `main.tex` (Section 5 / `sec:extendHamm`, Subsection 5.1:
  Definition `def:linearset`, eqs. `eq:boundsizels`–`eq:boundscatt`, maps `Ext^1` and `Ext`,
  Proposition `prop:ext_welldefined`, and Proposition `prop:weight_G_Ext`).
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix
open scoped LinearAlgebra.Projectivization

/-! ### 0. Arithmetic helpers for `(q ^ w - 1) / (q - 1)` and Section 5.0 linear-set bridges -/

section ArithmeticAndLinearSets

theorem sub_one_dvd_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (w : ℕ) : q - 1 ∣ q ^ w - 1 :=
  ⟨Projectivization.qSum q w, (Projectivization.mul_sub_one_qSum q w (by omega)).symm⟩

theorem pow_sub_one_div_eq_qSum {q : ℕ} (hq : 2 ≤ q) (w : ℕ) :
    (q ^ w - 1) / (q - 1) = Projectivization.qSum q w := by
  rw [← Projectivization.mul_sub_one_qSum q w (by omega), Nat.mul_div_right _ (by omega)]

theorem sub_one_dvd_pow_sub_pow {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : b ≤ a) :
    q - 1 ∣ q ^ a - q ^ b := by
  have : q ^ b ≤ q ^ a := Nat.pow_le_pow_right (by omega) hab
  have : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
  rw [show q ^ a - q ^ b = (q ^ a - 1) - (q ^ b - 1) by omega]
  exact Nat.dvd_sub (sub_one_dvd_pow_sub_one hq a) (sub_one_dvd_pow_sub_one hq b)

theorem pow_sub_pow_div_eq_sub_qSum {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : b ≤ a) :
    (q ^ a - q ^ b) / (q - 1) = Projectivization.qSum q a - Projectivization.qSum q b := by
  have h1 := Projectivization.mul_sub_one_qSum q a (by omega)
  have h2 := Projectivization.mul_sub_one_qSum q b (by omega)
  have : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
  have : q ^ b ≤ q ^ a := Nat.pow_le_pow_right (by omega) hab
  rw [show q ^ a - q ^ b = (q - 1) * (Projectivization.qSum q a - Projectivization.qSum q b) by
    rw [Nat.mul_sub, h1, h2]; omega, Nat.mul_div_right _ (by omega)]

private theorem sum_pow_sub_one_eq {ι : Type*} [Fintype ι] {q : ℕ} (hq : 2 ≤ q) (f : ι → ℕ) :
    ∑ i : ι, (q ^ f i - 1) = (∑ i : ι, q ^ f i) - Fintype.card ι := by
  have h : ∑ i : ι, ((q ^ f i - 1) + 1) = ∑ i : ι, q ^ f i :=
    Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Nat.one_le_pow (f i) q (by omega))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h; omega

theorem sub_one_dvd_sum_pow_sub_card {ι : Type*} [Fintype ι] {q : ℕ} (hq : 2 ≤ q) (f : ι → ℕ) :
    q - 1 ∣ (∑ i : ι, q ^ f i) - Fintype.card ι := by
  refine ⟨∑ i : ι, Projectivization.qSum q (f i), ?_⟩
  rw [Finset.mul_sum]; simp_rw [Projectivization.mul_sub_one_qSum q _ (by omega : 1 ≤ q)]
  exact (sum_pow_sub_one_eq hq f).symm

theorem sum_pow_sub_one_div_eq_sum_sub_card_div {ι : Type*} [Fintype ι] {q : ℕ} (hq : 2 ≤ q)
    (f : ι → ℕ) :
    ∑ i : ι, (q ^ f i - 1) / (q - 1) = ((∑ i : ι, q ^ f i) - Fintype.card ι) / (q - 1) := by
  have hmul : (q - 1) * ∑ i : ι, (q ^ f i - 1) / (q - 1) = (∑ i : ι, q ^ f i) - Fintype.card ι := by
    rw [Finset.mul_sum]
    simp_rw [Nat.mul_div_cancel' (sub_one_dvd_pow_sub_one hq _)]
    exact sum_pow_sub_one_eq hq f
  rw [← hmul, Nat.mul_div_right _ (by omega)]

/-- **Equation (`eq:boundsizels`)**: size upper bound for an $F$-linear set $L_U \subseteq
\mathrm{PG}(k - 1, E)$ of rank $\dim_F U$. -/
theorem linearSet_card_le_div {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} (U : Submodule F (Fin k → E)) :
    (Projectivization.linearSet E U).ncard ≤
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
  rw [pow_sub_one_div_eq_qSum Fintype.one_lt_card, ← Nat.card_eq_fintype_card,
    Projectivization.qSum_def]
  exact Projectivization.ncard_linearSet_le_sum_pow (E := E) U

/-- **Scattered linear set characterization (Section 5.0)**: an $F$-linear set $L_U \subseteq
\mathrm{PG}(k - 1, E)$ is scattered iff $|L_U| = (|F|^{\dim_F U} - 1) / (|F| - 1)$. -/
theorem linearSet_scattered_iff_card_eq_div {F E : Type*} [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] {k : ℕ} (U : Submodule F (Fin k → E)) :
    Projectivization.IsScatteredLinearSet E U ↔
      (Projectivization.linearSet E U).ncard =
        (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
  rw [pow_sub_one_div_eq_qSum Fintype.one_lt_card, ← Nat.card_eq_fintype_card]
  exact (Projectivization.ncard_linearSet_eq_qSum_iff_isScatteredLinearSet (E := E) U).symm

/-- **Equation (`eq:boundscatt`), Blokhuis–Lavrauw bound**: for a scattered $F$-linear set
$L_U \subseteq \mathrm{PG}(k - 1, E)$ over a nontrivial finite-degree extension ($2 \le [E : F]$),
$2 \dim_F U \le [E : F] \cdot k$. -/
theorem linearSet_blokhuis_lavrauw_bound {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {k : ℕ} (hEF : 2 ≤ Module.finrank F E)
    {U : Submodule F (Fin k → E)} (hU : Projectivization.IsScatteredLinearSet E U) :
    2 * Module.finrank F U ≤ Module.finrank F E * k := by
  have h := hU.two_mul_finrank_le hEF
  rwa [Module.finrank_fin_fun] at h

end ArithmeticAndLinearSets

/-! ### 1. The maps `Ext^1` and `Ext`, and Proposition 5.2 (`prop:ext_welldefined`) -/

section ExtMaps

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- The single-subspace extension map $\mathrm{Ext}^1(\mathcal{U}) = (L_{\mathcal{U}},
\mathrm{m}_{\mathcal{U}})$ sending an $F$-subspace $\mathcal{U} \le E^k$ to the projective
point multiset with multiplicity
$\mathrm{m}_{\mathcal{U}}(P) = \sum_{j=0}^{w_{\mathcal{U}}(P)-1} |F|^j =
(|F|^{w_{\mathcal{U}}(P)} - 1) / (|F| - 1)$. -/
noncomputable def ext1PointMultiset {k : ℕ} (U : Submodule F (Fin k → E)) :
    TauCeti.PointMultiset E (Fin k → E) :=
  fun P ↦ Projectivization.qSum (Fintype.card F) (Projectivization.linearSetWeight E U P)

/-- The multi-subspace extension map $\mathrm{Ext}(\mathcal{U}_1, \dots, \mathcal{U}_t) =
\biguplus_{i=1}^t \mathrm{Ext}^1(\mathcal{U}_i)$ as a pointwise sum of projective point
multisets. -/
noncomputable def extPointMultiset {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) :
    TauCeti.PointMultiset E (Fin k → E) :=
  ∑ i : Fin t, ext1PointMultiset F E (U i)

variable {F E}

theorem ext1PointMultiset_def {k : ℕ} (U : Submodule F (Fin k → E)) (P : ℙ E (Fin k → E)) :
    ext1PointMultiset F E U P =
      Projectivization.qSum (Fintype.card F) (Projectivization.linearSetWeight E U P) := rfl

theorem ext1PointMultiset_apply_div {k : ℕ} (U : Submodule F (Fin k → E)) (P : ℙ E (Fin k → E)) :
    ext1PointMultiset F E U P =
      (Fintype.card F ^ Projectivization.linearSetWeight E U P - 1) / (Fintype.card F - 1) :=
  (pow_sub_one_div_eq_qSum Fintype.one_lt_card _).symm

theorem ext1PointMultiset_pos_iff {k : ℕ} (U : Submodule F (Fin k → E))
    [Module.Finite F U] (P : ℙ E (Fin k → E)) :
    0 < ext1PointMultiset F E U P ↔ P ∈ Projectivization.linearSet E U := by
  rw [ext1PointMultiset_def, ← Projectivization.linearSetWeight_pos_iff_mem_linearSet U P]
  refine ⟨fun h ↦ ?_, fun h ↦ Projectivization.qSum_pos Fintype.card_pos h⟩
  by_contra h0
  have hw0 : Projectivization.linearSetWeight E U P = 0 := by omega
  rw [hw0, Projectivization.qSum_zero] at h
  omega

theorem extPointMultiset_def {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E)) :
    extPointMultiset F E U = ∑ i : Fin t, ext1PointMultiset F E (U i) := rfl

@[simp] theorem extPointMultiset_apply {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    (P : ℙ E (Fin k → E)) :
    extPointMultiset F E U P = ∑ i : Fin t, ext1PointMultiset F E (U i) P := by
  rw [extPointMultiset_def, Finset.sum_apply]

theorem extPointMultiset_pos_iff {t k : ℕ} (U : (i : Fin t) → Submodule F (Fin k → E))
    [∀ i, Module.Finite F (U i)] (P : ℙ E (Fin k → E)) :
    0 < extPointMultiset F E U P ↔ ∃ i : Fin t, P ∈ Projectivization.linearSet E (U i) := by
  rw [extPointMultiset_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and, ext1PointMultiset_pos_iff]

/-- **Proposition 5.2(2) (`prop:ext_welldefined`, projective multiset form)**: equivalent
$[\mathbf{n}, k, d]_{E/F}$ systems produce projectively equivalent multisets under
$\mathrm{Ext}$. -/
theorem extPointMultiset_equiv_of_areEquivalentSystems {t k : ℕ}
    {U V : (i : Fin t) → Submodule F (Fin k → E)} (heq : AreEquivalentSystems F E U V) :
    ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E),
      ∀ P : ℙ E (Fin k → E),
        extPointMultiset F E V (Projectivization.mapEquiv φ P) = extPointMultiset F E U P := by
  obtain ⟨φ, a, σ, hφ⟩ := (areEquivalentSystems_def U V).mp heq
  refine ⟨φ, fun P ↦ ?_⟩
  rw [extPointMultiset_apply, extPointMultiset_apply, ← Fintype.sum_equiv σ
    (fun i ↦ ext1PointMultiset F E (V (σ i)) (Projectivization.mapEquiv φ P))
    (fun j ↦ ext1PointMultiset F E (V j) (Projectivization.mapEquiv φ P)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ext1PointMultiset_def, ext1PointMultiset_def]; congr 1
  let sLin : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
    { toFun := fun x ↦ (a i : E) • x, invFun := fun x ↦ ((a i)⁻¹ : Eˣ).1 • x
      left_inv := fun x ↦ by simp [smul_smul], right_inv := fun x ↦ by simp [smul_smul]
      map_add' := fun x y ↦ smul_add (a i : E) x y
      map_smul' := fun c x ↦ by simp [smul_comm c] }
  have hs_map : (V (σ i)).map (sLin.restrictScalars F).toLinearMap =
      (U i).map (φ.restrictScalars F).toLinearMap := (hφ i).symm
  have hmap_s : Projectivization.mapEquiv sLin (Projectivization.mapEquiv φ P) =
      Projectivization.mapEquiv φ P := by
    induction Projectivization.mapEquiv φ P using Projectivization.ind with | h v hv =>
    rw [Projectivization.mapEquiv_mk]
    exact (Projectivization.mk_eq_mk_iff E _ v _ hv).mpr ⟨a i, rfl⟩
  calc Projectivization.linearSetWeight E (V (σ i)) (Projectivization.mapEquiv φ P)
      = Projectivization.linearSetWeight E ((V (σ i)).map (sLin.restrictScalars F).toLinearMap)
          (Projectivization.mapEquiv sLin (Projectivization.mapEquiv φ P)) :=
        (Projectivization.linearSetWeight_map_linearEquiv sLin (V (σ i)) _).symm
    _ = Projectivization.linearSetWeight E ((U i).map (φ.restrictScalars F).toLinearMap)
          (Projectivization.mapEquiv φ P) := by rw [hs_map, hmap_s]
    _ = Projectivization.linearSetWeight E (U i) P :=
        Projectivization.linearSetWeight_map_linearEquiv φ (U i) P

omit [Field F] [Fintype F] [Algebra F E] in
/-- Projectively equivalent point multisets yield monomially equivalent linear codes. -/
theorem isMonomialEquivalent_toLinearCode_of_mapEquiv {k : ℕ}
    {M₁ M₂ : TauCeti.PointMultiset E (Fin k → E)}
    (φ : (Fin k → E) ≃ₗ[E] (Fin k → E))
    (hM : ∀ P : ℙ E (Fin k → E), M₂ (Projectivization.mapEquiv φ P) = M₁ P) :
    TauCeti.IsMonomialEquivalent M₁.toLinearCode M₂.toLinearCode := by
  let eP : ℙ E (Fin k → E) ≃ ℙ E (Fin k → E) := Projectivization.mapEquiv φ
  let eCoord : M₁.Coord ≃ M₂.Coord := Equiv.sigmaCongr eP fun P ↦ finCongr (hM P).symm
  have hu_ex : ∀ P : ℙ E (Fin k → E), ∃ c : Eˣ, (c : E) • φ P.rep = (eP P).rep := fun P ↦ by
    have hmk : Projectivization.mk E (φ P.rep) (map_zero φ ▸ φ.injective.ne P.rep_ne_zero) = eP P :=
      by simpa [eP, Projectivization.mk_rep] using
        (Projectivization.mapEquiv_mk φ P.rep P.rep_ne_zero).symm
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep E (φ P.rep)
      (map_zero φ ▸ φ.injective.ne P.rep_ne_zero)
    rw [hmk] at hc; exact ⟨c, by simpa [Units.smul_def] using hc⟩
  choose uP huP using hu_ex
  let u : M₁.Coord → Eˣ := fun x ↦ uP x.1
  let Φmat : Matrix (Fin k) (Fin k) E := Matrix.of fun r s ↦ φ (Pi.single s 1) r
  have hφ_apply : ∀ v : Fin k → E, φ v = Φmat *ᵥ v := fun v ↦ by
    have hv : v = ∑ s : Fin k, v s • Pi.single s (1 : E) := by ext r; simp [Pi.single_apply]
    ext r; conv_lhs => rw [hv, map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Φmat, Matrix.of_apply, map_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hΦ_inj : Function.Injective Φmat.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    exact φ.injective (by rw [hφ_apply v, map_zero]; exact hv)
  obtain ⟨Φgl, hΦgl⟩ := Matrix.mulVec_injective_iff_isUnit.mp hΦ_inj
  have hdot : ∀ a v : Fin k → E, a ⬝ᵥ φ v = (a ᵥ* Φmat) ⬝ᵥ v := fun a v ↦ by
    rw [hφ_apply, Matrix.dotProduct_mulVec]
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, eCoord, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, TauCeti.PointMultiset.mem_toLinearCode,
    TauCeti.PointMultiset.mem_toLinearCode]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ᵥ* (Φgl⁻¹).1, funext fun ⟨Q, j⟩ ↦ ?_⟩
    have hinv : (a ᵥ* (Φgl⁻¹).1) ᵥ* Φmat = a := by
      have hΦ : Φgl.1 = Φmat := hΦgl
      rw [Matrix.vecMul_vecMul, ← hΦ, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.vecMul_one]
    have hcoord : a ⬝ᵥ (eP.symm Q).rep =
        (TauCeti.monomialEquiv u eCoord).symm w (eCoord.symm ⟨Q, j⟩) :=
      congrFun ha (eCoord.symm ⟨Q, j⟩)
    have h1 := congrFun ((TauCeti.monomialEquiv u eCoord).apply_symm_apply w) ⟨Q, j⟩
    rw [TauCeti.monomialEquiv_apply] at h1
    have hrepQ : Q.rep = (uP (eP.symm Q) : E) • φ (eP.symm Q).rep := by
      simpa [eP.apply_symm_apply] using (huP (eP.symm Q)).symm
    rw [TauCeti.PointMultiset.evalLinearMap_apply, hrepQ, dotProduct_smul, smul_eq_mul, hdot,
      hinv, hcoord]
    exact h1
  · rintro ⟨b, rfl⟩
    refine ⟨b ᵥ* Φmat, funext fun ⟨P, j⟩ ↦ ?_⟩
    have h1 := congrFun ((TauCeti.monomialEquiv u eCoord).apply_symm_apply
      (M₂.evalLinearMap b)) (eCoord ⟨P, j⟩)
    rw [TauCeti.monomialEquiv_apply, eCoord.symm_apply_apply] at h1
    rw [TauCeti.PointMultiset.evalLinearMap_apply]
    refine mul_left_cancel₀ (uP P).ne_zero ?_
    rw [show (uP P : E) * (TauCeti.monomialEquiv u eCoord).symm (M₂.evalLinearMap b) ⟨P, j⟩ =
      M₂.evalLinearMap b (eCoord ⟨P, j⟩) from h1, TauCeti.PointMultiset.evalLinearMap_apply]
    change (uP P : E) * ((b ᵥ* Φmat) ⬝ᵥ P.rep) = b ⬝ᵥ (eP P).rep
    rw [← huP P, dotProduct_smul, smul_eq_mul, hdot]

/-- **Proposition 5.2(2) (`prop:ext_welldefined`, code-equivalence form)**: equivalent systems
give rise to monomially equivalent associated Hamming codes. -/
theorem isMonomialEquivalent_toLinearCode_extPointMultiset {t k : ℕ}
    {U V : (i : Fin t) → Submodule F (Fin k → E)} (heq : AreEquivalentSystems F E U V) :
    TauCeti.IsMonomialEquivalent (extPointMultiset F E U).toLinearCode
      (extPointMultiset F E V).toLinearCode := by
  obtain ⟨φ, hφ⟩ := extPointMultiset_equiv_of_areEquivalentSystems (F := F) (E := E) heq
  exact isMonomialEquivalent_toLinearCode_of_mapEquiv φ hφ

variable [Finite E]

private theorem evalSubspace_ext1PointMultiset {k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : Submodule F (Fin k → E)) (S : Submodule E (Fin k → E)) :
    (ext1PointMultiset F E U).evalSubspace S =
      Projectivization.qSum (Fintype.card F)
        (Module.finrank F ↥(U ⊓ S.restrictScalars F)) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let W : Submodule F (Fin k → E) := (S.restrictScalars F) ⊓ U
  let _ : Fintype (Projectivization.linearSet E W) := Fintype.ofFinite _
  have hmul_eq : (q - 1) * (ext1PointMultiset F E U).evalSubspace S =
      (q - 1) * Projectivization.qSum q (Module.finrank F W) := by
    rw [TauCeti.PointMultiset.evalSubspace_def, Finset.mul_sum,
      Projectivization.mul_sub_one_qSum q _ (by omega)]
    have hterm : ∀ P : ℙ E (Fin k → E),
        (q - 1) * (if P.submodule ≤ S then ext1PointMultiset F E U P else 0) =
          if P ∈ Projectivization.linearSet E W then
            q ^ Projectivization.linearSetWeight E W P - 1 else 0 := fun P ↦ by
      by_cases hPS : P.submodule ≤ S
      · have hw : Projectivization.linearSetWeight E W P =
            Projectivization.linearSetWeight E U P := by
          simpa [W] using Projectivization.linearSetWeight_inter_subspace
            (S := S.projectivization) U
            ((Submodule.mem_projectivization_iff_submodule_le S P).mpr hPS)
        simp only [hPS, ↓reduceIte]
        rw [ext1PointMultiset_def, Projectivization.mul_sub_one_qSum q _ (by omega), ← hw]
        by_cases hPW : P ∈ Projectivization.linearSet E W
        · simp only [hPW, ↓reduceIte]
        · simp only [hPW, ↓reduceIte,
            (Projectivization.linearSetWeight_eq_zero_iff_notMem W P).mpr hPW, pow_zero,
            Nat.sub_self]
      · have hnotW : P ∉ Projectivization.linearSet E W := fun hmem ↦ by
          have hsub : P ∈ (S.projectivization : Set (ℙ E (Fin k → E))) ∩
              Projectivization.linearSet E U := by
            rw [Projectivization.linearSet_inter_subspace]; simpa [W] using hmem
          exact hPS ((Submodule.mem_projectivization_iff_submodule_le S P).mp hsub.1)
        simp only [hPS, hnotW, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [← Finset.sum_filter, show Finset.filter (· ∈ Projectivization.linearSet E W) Finset.univ =
      (Projectivization.linearSet E W).toFinset by ext P; simp]
    simpa [Nat.card_eq_fintype_card] using
      Projectivization.sum_pow_linearSetWeight_sub_one (E := E) W
  rw [show U ⊓ S.restrictScalars F = W from inf_comm _ _]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul_eq

theorem evalSubspace_ext1PointMultiset_div {k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : Submodule F (Fin k → E)) (S : Submodule E (Fin k → E)) :
    (ext1PointMultiset F E U).evalSubspace S =
      (Fintype.card F ^ Module.finrank F ↥(U ⊓ S.restrictScalars F) - 1) /
        (Fintype.card F - 1) := by
  rw [evalSubspace_ext1PointMultiset, pow_sub_one_div_eq_qSum Fintype.one_lt_card]

theorem evalSubspace_extPointMultiset {t k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : (i : Fin t) → Submodule F (Fin k → E)) (S : Submodule E (Fin k → E)) :
    (extPointMultiset F E U).evalSubspace S =
      ∑ i : Fin t, (Fintype.card F ^ Module.finrank F ↥(U i ⊓ S.restrictScalars F) - 1) /
        (Fintype.card F - 1) := by
  classical
  rw [extPointMultiset_def]
  have hsum_eval : ∀ s : Finset (Fin t),
      TauCeti.PointMultiset.evalSubspace (∑ i ∈ s, ext1PointMultiset F E (U i)) S =
        ∑ i ∈ s, (ext1PointMultiset F E (U i)).evalSubspace S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, TauCeti.PointMultiset.evalSubspace_add, ih, Finset.sum_insert ha]
  rw [hsum_eval Finset.univ]
  exact Finset.sum_congr rfl fun i _ ↦ evalSubspace_ext1PointMultiset_div (U i) S

/-- Cardinality of $\mathrm{Ext}^1(\mathcal{U})$:
$|\mathrm{Ext}^1(\mathcal{U})| = (|F|^{\dim_F \mathcal{U}} - 1) / (|F| - 1)$. -/
theorem card_ext1PointMultiset {k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : Submodule F (Fin k → E)) :
    (ext1PointMultiset F E U).card =
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
  rw [TauCeti.PointMultiset.card_def, evalSubspace_ext1PointMultiset_div,
    show U ⊓ (⊤ : Submodule E (Fin k → E)).restrictScalars F = U by ext x; simp]

/-- Cardinality of $\mathrm{Ext}(\mathcal{U}_1, \dots, \mathcal{U}_t)$:
$|\mathrm{Ext}(\mathcal{U})| = \sum_{i=1}^t (|F|^{\dim_F \mathcal{U}_i} - 1) / (|F| - 1)$. -/
theorem card_extPointMultiset {t k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : (i : Fin t) → Submodule F (Fin k → E)) :
    (extPointMultiset F E U).card =
      ∑ i : Fin t, (Fintype.card F ^ Module.finrank F (U i) - 1) / (Fintype.card F - 1) := by
  rw [TauCeti.PointMultiset.card_def, evalSubspace_extPointMultiset]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show U i ⊓ (⊤ : Submodule E (Fin k → E)).restrictScalars F = U i by ext x; simp]

theorem card_extPointMultiset_eq_div {t k : ℕ} [Fintype (ℙ E (Fin k → E))]
    (U : (i : Fin t) → Submodule F (Fin k → E)) :
    (extPointMultiset F E U).card =
      ((∑ i : Fin t, Fintype.card F ^ Module.finrank F (U i)) - t) / (Fintype.card F - 1) := by
  rw [card_extPointMultiset,
    sum_pow_sub_one_div_eq_sum_sub_card_div Fintype.one_lt_card, Fintype.card_fin]

/-- **Proposition 5.2(1) (`prop:ext_welldefined`)**: if $\mathcal{U}$ is an
$[\mathbf{n}, k, d]_{E/F}$ system, then $\mathrm{Ext}(\mathcal{U})$ is a spanning projective
$[M, k]_E$ multiset with $M = (\sum_{i=1}^t |F|^{n_i} - t) / (|F| - 1)$ and exact divisibility
$|F| - 1 \mid (\sum_{i=1}^t |F|^{n_i}) - t$. -/
theorem extPointMultiset_isSpanning {t k d : ℕ} {n : Fin t → ℕ}
    [Fintype (ℙ E (Fin k → E))] {U : (i : Fin t) → Submodule F (Fin k → E)}
    (hU : IsSumRankSystem F E n k d U) :
    (extPointMultiset F E U).IsSpanning ∧
      (extPointMultiset F E U).card =
        ((∑ i : Fin t, Fintype.card F ^ n i) - t) / (Fintype.card F - 1) ∧
      Fintype.card F - 1 ∣ (∑ i : Fin t, Fintype.card F ^ n i) - t := by
  obtain ⟨_, hdim, hspan_top, _, _⟩ := (isSumRankSystem_def U).mp hU
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.PointMultiset.isSpanning_iff_span_support_eq_top, eq_top_iff, ← hspan_top,
      iSup_le_iff]
    intro i; rw [Submodule.span_le]; intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact Submodule.zero_mem _
    · let P : ℙ E (Fin k → E) := Projectivization.mk E u hu0
      have hP_pos : 0 < extPointMultiset F E U P :=
        (extPointMultiset_pos_iff U P).mpr ⟨i, u, hu, hu0, rfl⟩
      have hrep_mem : P.rep ∈ Submodule.span E
          {v : Fin k → E | ∃ Q : ℙ E (Fin k → E), 0 < extPointMultiset F E U Q ∧ Q.rep = v} :=
        Submodule.subset_span ⟨P, hP_pos, rfl⟩
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep E u hu0
      have hu_eq : u = (c⁻¹ : Eˣ).1 • P.rep := by
        rw [← hc, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_smul]
      rw [hu_eq]; exact Submodule.smul_mem _ _ hrep_mem
  · rw [card_extPointMultiset_eq_div]; congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdim i]
  · simpa only [Fintype.card_fin] using
      sub_one_dvd_sum_pow_sub_card (q := Fintype.card F) Fintype.one_lt_card n

end ExtMaps

/-! ### 2. Associated Hamming code `C^H`, `G_Ext`, and Proposition 5.6 (`prop:weight_G_Ext`) -/

section AssociatedHammingCode

/-- An $E$-linear Hamming-metric code $C^{\mathrm{H}} \le E^\iota$ is an *associated
Hamming-metric code* with a sum-rank code $C \le \mathrm{VecSumRank}\,E\,n$ if for some block
generator matrix $G$ of $C$, $C^{\mathrm{H}}$ is monomially equivalent to
`(extPointMultiset F E (systemOfGeneratorMatrix F G)).toLinearCode`. -/
def IsAssociatedHammingCode (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) {ι : Type*}
    (CH : TauCeti.LinearCode E ι) : Prop :=
  ∃ (G : (i : Fin t) → Matrix (Fin (Module.finrank E C)) (Fin (n i)) E),
    (flatCode C).IsGeneratorMatrix (blockMatrix G) ∧
      TauCeti.IsMonomialEquivalent
        (extPointMultiset F E (systemOfGeneratorMatrix F G)).toLinearCode CH

/-- Canonical associated Hamming code on `Fin M` (`toFinLinearCode`) for a block generator
matrix `G`. -/
noncomputable def associatedFinHammingCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {t k : ℕ} {n : Fin t → ℕ} [Fintype (ℙ E (Fin k → E))]
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) :
    TauCeti.LinearCode E (Fin (extPointMultiset F E (systemOfGeneratorMatrix F G)).card) :=
  (extPointMultiset F E (systemOfGeneratorMatrix F G)).toFinLinearCode

/-- Generator matrix $G_{\mathrm{Ext}} \in E^{k \times \mathrm{Coord}}$ of the projective
multiset $\mathrm{Ext}(\mathcal{U})$ associated with a block generator matrix $G$. -/
noncomputable def extGeneratorMatrix {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {t k : ℕ} {n : Fin t → ℕ} (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) :
    Matrix (Fin k) (extPointMultiset F E (systemOfGeneratorMatrix F G)).Coord E :=
  Matrix.of fun r x ↦ x.1.rep r

/-- The set of rank-lists $S(C) = \{ \rho(c) \mid c \in C \setminus \{0\} \}$ of a vector
sum-rank code $C$. -/
def codeRankListSet (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) : Set (Fin t → ℕ) :=
  {r | ∃ c ∈ C, c ≠ 0 ∧ vecRankList F c = r}

section NoFiniteE

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem mem_codeRankListSet_iff {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {r : Fin t → ℕ} :
    r ∈ codeRankListSet F C ↔ ∃ c ∈ C, c ≠ 0 ∧ vecRankList F c = r := Iff.rfl

theorem vecMulLinear_injective_of_isGeneratorMatrix {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = k)
    {G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E}
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    Function.Injective (blockMatrix G).vecMulLinear := by
  have hrange : LinearMap.range (blockMatrix G).vecMulLinear = flatCode C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
    ext y; simp [LinearMap.mem_range, Matrix.mem_generatedBy_iff]
  have hdim := (blockMatrix G).vecMulLinear.finrank_range_add_finrank_ker
  rw [hrange, finrank_flatCode, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

/-- Blockwise form of Theorem 3.1 (`th:connection`): for any generator matrix $G$ of a
nondegenerate code $C$ and any $v \in E^k$,
$\mathrm{rk}_F(v G_i) + \dim_F(\mathcal{U}_i \cap v^\perp) = n_i$. -/
theorem vecRank_add_finrank_genBlockSubspace_inf_orthHyperplane {k t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G))
    (v : Fin k → E) (i : Fin t) :
    vecRank F (v ᵥ* G i) +
        Module.finrank F ↥(genBlockSubspace F (G i) ⊓
          (TauCeti.orthHyperplane v).restrictScalars F) = n i := by
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd G hG
  rw [← finrank_vecBlockSupport (F := F)]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (vecBlockSupport F (v ᵥ* G i))
  rw [Fintype.card_fin] at hdual
  have heq : Module.finrank F ↥(vecBlockSupport F (v ᵥ* G i)).euclideanDual =
      Module.finrank F ↥(genBlockSubspace F (G i) ⊓
        (TauCeti.orthHyperplane v).restrictScalars F) := by
    rw [← preimage_psiBlock_inter_orthHyperplane]
    have hsub : (genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F) ≤
        LinearMap.range (psiBlock F (G i)) := by rw [range_psiBlock]; exact inf_le_left
    have hinj := psiBlock_injective_of_linearIndependent (hli i)
    let Spre := (genBlockSubspace F (G i) ⊓
      (TauCeti.orthHyperplane v).restrictScalars F).comap (psiBlock F (G i))
    have hmap_eq : LinearMap.range ((psiBlock F (G i)).comp Spre.subtype) =
        genBlockSubspace F (G i) ⊓ (TauCeti.orthHyperplane v).restrictScalars F := by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq_of_le hsub]
    conv_rhs => rw [← hmap_eq]
    exact (LinearMap.finrank_range_of_inj
      (f := (psiBlock F (G i)).comp Spre.subtype) fun x y h ↦ Subtype.ext (hinj h)).symm
  omega

variable [Fintype F]

theorem isAssociatedHammingCode_def {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) {ι : Type*} (CH : TauCeti.LinearCode E ι) :
    IsAssociatedHammingCode F C CH ↔
      ∃ (G : (i : Fin t) → Matrix (Fin (Module.finrank E C)) (Fin (n i)) E),
        (flatCode C).IsGeneratorMatrix (blockMatrix G) ∧
          TauCeti.IsMonomialEquivalent
            (extPointMultiset F E (systemOfGeneratorMatrix F G)).toLinearCode CH := Iff.rfl

theorem vecMul_extGeneratorMatrix {t k : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E) (v : Fin k → E) :
    v ᵥ* extGeneratorMatrix (F := F) G =
      (extPointMultiset F E (systemOfGeneratorMatrix F G)).evalLinearMap v := by
  ext x; rfl

theorem isAssociatedHammingCode_toLinearCode {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)}
    (G : (i : Fin t) → Matrix (Fin (Module.finrank E C)) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    IsAssociatedHammingCode F C
      (extPointMultiset F E (systemOfGeneratorMatrix F G)).toLinearCode :=
  ⟨G, hG, TauCeti.IsMonomialEquivalent.refl _⟩

theorem isAssociatedHammingCode_toFinLinearCode {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} [Fintype (ℙ E (Fin (Module.finrank E C) → E))]
    (G : (i : Fin t) → Matrix (Fin (Module.finrank E C)) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) :
    IsAssociatedHammingCode F C (associatedFinHammingCode (F := F) G) :=
  ⟨G, hG, (TauCeti.isPermutationEquivalent_reindex _ _).symm.isMonomialEquivalent⟩

theorem IsAssociatedHammingCode.of_isMonomialEquivalent {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {ι κ : Type*} {CH : TauCeti.LinearCode E ι}
    {CH' : TauCeti.LinearCode E κ} (hCH : IsAssociatedHammingCode F C CH)
    (hmon : TauCeti.IsMonomialEquivalent CH CH') :
    IsAssociatedHammingCode F C CH' := by
  obtain ⟨G, hG, hGmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  exact ⟨G, hG, hGmon.trans hmon⟩

theorem isAssociatedHammingCode_of_generatorMatrix {t k : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {C : Submodule E (VecSumRank E n)}
    (hnd : IsVecSumRankNondegenerate F C) (hk : Module.finrank E C = k)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G))
    {ι : Type*} {CH : TauCeti.LinearCode E ι} (hCH : IsAssociatedHammingCode F C CH) :
    TauCeti.IsMonomialEquivalent
      (extPointMultiset F E (systemOfGeneratorMatrix F G)).toLinearCode CH := by
  subst hk
  obtain ⟨G', hG', hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  have hsys : AreEquivalentSystems F E (systemOfGeneratorMatrix F G)
      (systemOfGeneratorMatrix F G') :=
    (areSumRankEquivalent_iff_areEquivalentSystems hn hnd hnd rfl hG hG').mp
      (AreSumRankEquivalent.refl C)
  exact (isMonomialEquivalent_toLinearCode_extPointMultiset hsys).trans hmon

private theorem isAssociatedHammingCode_of_areSumRankEquivalent_aux {t k₁ k₂ : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {C₁ C₂ : Submodule E (VecSumRank E n)}
    (hnd₁ : IsVecSumRankNondegenerate F C₁) (hnd₂ : IsVecSumRankNondegenerate F C₂)
    (heq : AreSumRankEquivalent F C₁ C₂) (hk₂ : Module.finrank E C₂ = k₂) (hkk : k₁ = k₂)
    (G₁ : (i : Fin t) → Matrix (Fin k₁) (Fin (n i)) E)
    (hG₁ : (flatCode C₁).IsGeneratorMatrix (blockMatrix G₁))
    {ι : Type*} {CH : TauCeti.LinearCode E ι}
    (hmon : TauCeti.IsMonomialEquivalent
      (extPointMultiset F E (systemOfGeneratorMatrix F G₁)).toLinearCode CH) :
    ∃ G₂ : (i : Fin t) → Matrix (Fin k₂) (Fin (n i)) E,
      (flatCode C₂).IsGeneratorMatrix (blockMatrix G₂) ∧
      TauCeti.IsMonomialEquivalent
        (extPointMultiset F E (systemOfGeneratorMatrix F G₂)).toLinearCode CH := by
  subst hkk
  let G₂ := chooseBlockGenMatrix (C := C₂) hk₂
  have hG₂ := chooseBlockGenMatrix_spec (C := C₂) hk₂
  have hsys := (areSumRankEquivalent_iff_areEquivalentSystems hn hnd₁ hnd₂ hk₂ hG₁ hG₂).mp heq
  exact ⟨G₂, hG₂, (isMonomialEquivalent_toLinearCode_extPointMultiset hsys).symm.trans hmon⟩

/-- Sum-rank equivalent nondegenerate codes have the exact same class of associated
Hamming-metric codes (`\Phi^{\mathrm{H}} \circ \mathrm{Ext}^{\mathrm{H}} \circ \Psi`). -/
theorem isAssociatedHammingCode_iff_of_areSumRankEquivalent {t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i : Fin t, 1 ≤ n i) {C₁ C₂ : Submodule E (VecSumRank E n)}
    (hnd₁ : IsVecSumRankNondegenerate F C₁) (hnd₂ : IsVecSumRankNondegenerate F C₂)
    (heq : AreSumRankEquivalent F C₁ C₂) {ι : Type*} (CH : TauCeti.LinearCode E ι) :
    IsAssociatedHammingCode F C₁ CH ↔ IsAssociatedHammingCode F C₂ CH :=
  ⟨fun ⟨G₁, hG₁, hmon⟩ ↦ isAssociatedHammingCode_of_areSumRankEquivalent_aux hn hnd₁ hnd₂ heq
      rfl heq.finrank_eq G₁ hG₁ hmon,
   fun ⟨G₂, hG₂, hmon⟩ ↦ isAssociatedHammingCode_of_areSumRankEquivalent_aux hn hnd₂ hnd₁ heq.symm
      rfl heq.finrank_eq.symm G₂ hG₂ hmon⟩

/-- Every Hamming code associated with a sum-rank code is Hamming-nondegenerate (full-length). -/
theorem IsAssociatedHammingCode.isFullLength {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {ι : Type*} {CH : TauCeti.LinearCode E ι}
    (hCH : IsAssociatedHammingCode F C CH) :
    CH.IsFullLength := by
  obtain ⟨G, _, hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  obtain ⟨u, e, rfl⟩ := TauCeti.isMonomialEquivalent_iff.mp hmon
  rw [TauCeti.LinearCode.isFullLength_iff]
  intro j
  obtain ⟨c, hc, hcj⟩ :=
    (extPointMultiset F E (systemOfGeneratorMatrix F G)).exists_apply_ne_zero_of_coord (e.symm j)
  refine ⟨TauCeti.monomialEquiv u e c, Submodule.mem_map_of_mem hc, ?_⟩
  rw [TauCeti.monomialEquiv_apply]
  exact mul_ne_zero (u _).ne_zero hcj

/-- Exact divisibility companion to **Proposition 5.6(1)**:
$|F| - 1 \mid |F|^{n_0} - |F|^{n_0 - \mathrm{rk}_F(v G)}$. -/
theorem sub_one_dvd_pow_sub_pow_vecRank {k n₀ : ℕ} (G : Matrix (Fin k) (Fin n₀) E)
    (v : Fin k → E) :
    Fintype.card F - 1 ∣ Fintype.card F ^ n₀ - Fintype.card F ^ (n₀ - vecRank F (v ᵥ* G)) :=
  sub_one_dvd_pow_sub_pow Fintype.one_lt_card (Nat.sub_le _ _)

end NoFiniteE

section FiniteE

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- Any Hamming code associated with a nondegenerate sum-rank code $C$ of dimension $k \ge 1$
has dimension $k$. -/
theorem IsAssociatedHammingCode.finrank_eq {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (hk1 : 1 ≤ Module.finrank E C) {ι : Type*} {CH : TauCeti.LinearCode E ι}
    (hCH : IsAssociatedHammingCode F C CH) :
    Module.finrank E CH = Module.finrank E C := by
  classical
  obtain ⟨G, hG, hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  have _ : Fintype (ℙ E (Fin (Module.finrank E C) → E)) := Fintype.ofFinite _
  have hspan := (extPointMultiset_isSpanning
    (isSumRankSystem_systemOfGeneratorMatrix hnd rfl hk1 G hG)).1
  rw [← hmon.finrank_eq, (extPointMultiset F E (systemOfGeneratorMatrix F G)).finrank_toLinearCode
    hspan]

/-- Any Hamming code $C^{\mathrm{H}} \le E^\iota$ associated with a nondegenerate
$[\mathbf{n}, k]_{E/F}$ code has length $|\iota| = (\sum_{i=1}^t |F|^{n_i} - t) / (|F| - 1)$. -/
theorem IsAssociatedHammingCode.card_coord_eq {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    {ι : Type*} [Fintype ι] {CH : TauCeti.LinearCode E ι}
    (hCH : IsAssociatedHammingCode F C CH) :
    Fintype.card ι = ((∑ i : Fin t, Fintype.card F ^ n i) - t) / (Fintype.card F - 1) := by
  classical
  obtain ⟨G, hG, hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  have _ : Fintype (ℙ E (Fin (Module.finrank E C) → E)) := Fintype.ofFinite _
  obtain ⟨_, e, _⟩ := TauCeti.isMonomialEquivalent_iff.mp hmon
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd G hG
  rw [← Fintype.card_congr e, TauCeti.PointMultiset.card_coord, card_extPointMultiset_eq_div]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [systemOfGeneratorMatrix_apply, finrank_genBlockSubspace_eq (hli i)]

/-- **Proposition 5.6(1) (`prop:weight_G_Ext`)**: for a block generator matrix $G$ of a
nondegenerate $[\mathbf{n}, k]_{E/F}$ code and any $v \in E^k$, the Hamming weight of
$v G_{\mathrm{Ext}}$ equals
$\sum_{i=1}^t (|F|^{n_i} - |F|^{n_i - \mathrm{rk}_F(v G_i)}) / (|F| - 1)$. -/
theorem hammingNorm_evalLinearMap_extPointMultiset [DecidableEq E] {t k : ℕ} {n : Fin t → ℕ}
    [Fintype (ℙ E (Fin k → E))] {C : Submodule E (VecSumRank E n)}
    (hnd : IsVecSumRankNondegenerate F C)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) (v : Fin k → E) :
    hammingNorm ((extPointMultiset F E (systemOfGeneratorMatrix F G)).evalLinearMap v) =
      ∑ i : Fin t,
        (Fintype.card F ^ n i - Fintype.card F ^ (n i - vecRank F (v ᵥ* G i))) /
          (Fintype.card F - 1) := by
  have hli := (isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    (F := F) C).mp hnd G hG
  set M := extPointMultiset F E (systemOfGeneratorMatrix F G)
  have hadd := M.hammingNorm_evalLinearMap_add v
  have hcard : M.card = ∑ i : Fin t, Projectivization.qSum (Fintype.card F) (n i) := by
    rw [card_extPointMultiset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [systemOfGeneratorMatrix_apply, finrank_genBlockSubspace_eq (hli i),
      pow_sub_one_div_eq_qSum Fintype.one_lt_card]
  have heval : M.evalSubspace (TauCeti.orthHyperplane v) =
      ∑ i : Fin t, Projectivization.qSum (Fintype.card F) (n i - vecRank F (v ᵥ* G i)) := by
    rw [evalSubspace_extPointMultiset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdim_eq := vecRank_add_finrank_genBlockSubspace_inf_orthHyperplane hnd G hG v i
    have hsub : Module.finrank F ↥(systemOfGeneratorMatrix F G i ⊓
        (TauCeti.orthHyperplane v).restrictScalars F) = n i - vecRank F (v ᵥ* G i) := by
      rw [systemOfGeneratorMatrix_apply]; omega
    rw [hsub, pow_sub_one_div_eq_qSum Fintype.one_lt_card]
  have hrhs_add : (∑ i : Fin t,
        (Fintype.card F ^ n i - Fintype.card F ^ (n i - vecRank F (v ᵥ* G i))) /
          (Fintype.card F - 1)) + M.evalSubspace (TauCeti.orthHyperplane v) = M.card := by
    rw [heval, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : n i - vecRank F (v ᵥ* G i) ≤ n i := Nat.sub_le _ _
    rw [pow_sub_pow_div_eq_sub_qSum Fintype.one_lt_card hle]
    exact Nat.sub_add_cancel ((Projectivization.qSum_strictMono Fintype.card_pos).monotone hle)
  omega

/-- Rank-list form of **Proposition 5.6(1) (`prop:weight_G_Ext`)**:
$\mathrm{w}_{\mathrm{H}}(v G_{\mathrm{Ext}}) =
\sum_{i=1}^t (|F|^{n_i} - |F|^{n_i - \rho(v G)_i}) / (|F| - 1)$. -/
theorem hammingNorm_vecMul_extGeneratorMatrix_eq_rankList [DecidableEq E] {t k : ℕ}
    {n : Fin t → ℕ} [Fintype (ℙ E (Fin k → E))] {C : Submodule E (VecSumRank E n)}
    (hnd : IsVecSumRankNondegenerate F C)
    (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E)
    (hG : (flatCode C).IsGeneratorMatrix (blockMatrix G)) (v : Fin k → E) :
    hammingNorm (v ᵥ* extGeneratorMatrix (F := F) G) =
      ∑ i : Fin t,
        (Fintype.card F ^ n i -
          Fintype.card F ^ (n i - vecRankList F (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i)) /
          (Fintype.card F - 1) := by
  rw [vecMul_extGeneratorMatrix, hammingNorm_evalLinearMap_extPointMultiset hnd G hG v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hblk : (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i = v ᵥ* G i :=
    funext fun j ↦ by simp [vecMul, dotProduct]
  rw [show vecRankList F (vecFlatEquiv.symm (v ᵥ* blockMatrix G)) i = vecRank F (v ᵥ* G i) from
    congrArg (vecRank F) hblk]

/-- **Proposition 5.6(2) (`prop:weight_G_Ext`)**: the minimum Hamming distance of any Hamming
code $C^{\mathrm{H}}$ associated with a nondegenerate $[\mathbf{n}, k]_{E/F}$ code $C$ ($k \ge 1$)
equals $\min_{\mathbf{r} \in S(C)} \sum_{i=1}^t (|F|^{n_i} - |F|^{n_i - r_i}) / (|F| - 1)$. -/
theorem hammingMinDist_associatedHammingCode [DecidableEq E] {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hnd : IsVecSumRankNondegenerate F C)
    (hk1 : 1 ≤ Module.finrank E C) {ι : Type*} [Fintype ι] {CH : TauCeti.LinearCode E ι}
    (hCH : IsAssociatedHammingCode F C CH) :
    (CH : Set (ι → E)).hammingMinDist =
      sInf {w | ∃ r ∈ codeRankListSet F C,
        w = ∑ i : Fin t, (Fintype.card F ^ n i - Fintype.card F ^ (n i - r i)) /
          (Fintype.card F - 1)} := by
  classical
  obtain ⟨G, hG, hmon⟩ := (isAssociatedHammingCode_def C CH).mp hCH
  set M := extPointMultiset F E (systemOfGeneratorMatrix F G)
  have _ : Fintype (ℙ E (Fin (Module.finrank E C) → E)) := Fintype.ofFinite _
  have hinjM : Function.Injective M.evalLinearMap := M.isSpanning_iff_injective_evalLinearMap.mp
    (extPointMultiset_isSpanning (isSumRankSystem_systemOfGeneratorMatrix hnd rfl hk1 G hG)).1
  have hinjG := vecMulLinear_injective_of_isGeneratorMatrix rfl hG
  rw [← hmon.hammingMinDist_eq]
  change (M.toLinearCode.toAddSubgroup : Set (M.Coord → E)).hammingMinDist = _
  rw [Set.hammingMinDist_eq_sInf_hammingNorm]; congr 1; ext w
  simp only [Set.mem_ofPred_eq, Submodule.mem_toAddSubgroup,
    TauCeti.PointMultiset.mem_toLinearCode, mem_codeRankListSet_iff]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hvM, rfl⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hvM (by simp [h0])
    have hc_mem : vecFlatEquiv.symm (v ᵥ* blockMatrix G) ∈ C := by
      rw [← mem_flatCode_iff, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩
    have hc0 : vecFlatEquiv.symm (v ᵥ* blockMatrix G) ≠ 0 := fun h0 ↦ hv0 <| hinjG <| by
      have h1 := congrArg vecFlatEquiv h0
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      simpa [Matrix.vecMulLinear_apply] using h1
    refine ⟨vecRankList F (vecFlatEquiv.symm (v ᵥ* blockMatrix G)), ⟨_, hc_mem, hc0, rfl⟩, ?_⟩
    simpa [vecMul_extGeneratorMatrix] using
      hammingNorm_vecMul_extGeneratorMatrix_eq_rankList (F := F) hnd G hG v
  · rintro ⟨r, ⟨c, hcC, hc0, rfl⟩, rfl⟩
    have hc_gen : vecFlatEquiv c ∈ (blockMatrix G).generatedBy := by
      rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
      exact mem_flatCode_iff.mpr (by simpa using hcC)
    obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hc_gen
    have hv0 : v ≠ 0 := fun h0 ↦ hc0 <| vecFlatEquiv.injective <| by
      rw [map_zero, ← hv, h0, Matrix.zero_vecMul]
    have hv_eq : vecFlatEquiv.symm (v ᵥ* blockMatrix G) = c := by
      rw [hv, LinearEquiv.symm_apply_apply]
    refine ⟨M.evalLinearMap v, ⟨v, rfl⟩, fun h0 ↦ hv0 (hinjM (by simpa using h0)), ?_⟩
    rw [← hv_eq]
    simpa [vecMul_extGeneratorMatrix] using
      hammingNorm_vecMul_extGeneratorMatrix_eq_rankList (F := F) hnd G hG v

end FiniteE

end AssociatedHammingCode

end Papers.arxiv_2112_04989
