module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.HeisenbergModel
public import Papers.arxiv_2108_08159.KirillovRankStructure

import Papers.arxiv_2108_08159.CommutingPencils
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Classification Cases 1 and 2 for Indecomposable $\mathrm{MD}_{n-1}(n)$-Algebras

This module formalizes Cases 1 and 2 in the proof of Theorem 3.6 (`\label{main-theorem}`) of
Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie
Algebras by using Techniques in Matrix Theory* (`arXiv:2108.08159`, staged source
`HieuVuHoa_Ver10.tex`), proved under standard Lean axioms:

1. **Case 1 (`nonempty_lieEquiv_oddHeisenberg_of_finrank_derivedSeries_one_eq_one`)**:
   Every indecomposable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ with $n \ge 4$ and
   $\dim_{\mathbb{R}} L^1 = 1$ satisfies $n = 2m + 1$ for some $m \ge 2$ and is isomorphic to
   the odd-dimensional Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$ (`OddHeisenberg ℝ m`).
2. **Case 2 (`false_of_isStepSolvable_one_of_finrank_derivedSeries_one_ge_two`)**:
   No indecomposable $1$-step solvable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ with $n \ge 4$
   satisfies $\dim_{\mathbb{R}} L^1 \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra Module.Dual TauCeti

/-! ### 1. Case 1: $\dim_{\mathbb{R}} L^1 = 1$ Yields $\mathfrak{h}_{2m+1}$ ($m \ge 2$) -/

section CaseOneHeisenberg

private lemma lie_mem_derivedSeries_one_hc {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private lemma mem_lieAnnihilator_iff_hc {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (F : Module.Dual R L) (u : L) :
    u ∈ lieAnnihilator R L F ↔ ∀ v : L, F ⁅u, v⁆ = 0 := by
  change u ∈ (lieAnnihilator R L F).toSubmodule ↔ ∀ v : L, F ⁅u, v⁆ = 0
  rw [← ker_kirillovForm F, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [kirillovForm_apply, LinearMap.zero_apply]

private noncomputable def quotientKirillovBilinForm {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (F : Module.Dual K L) (C : LieIdeal K L)
    (hC : C ≤ lieAnnihilator K L F) :
    LinearMap.BilinForm K (L ⧸ C.toSubmodule) :=
  Submodule.liftQ C.toSubmodule
    { toFun := fun u ↦ Submodule.liftQ C.toSubmodule (F.kirillovForm u) fun v hv ↦ by
        rw [LinearMap.mem_ker, kirillovForm_apply, ← lie_skew u v, map_neg, neg_eq_zero]
        exact (mem_lieAnnihilator_iff_hc F v).mp (hC hv) u
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on C.toSubmodule q fun v ↦ by
          simp only [Submodule.liftQ_apply, map_add, LinearMap.add_apply, kirillovForm_apply]
      map_smul' := fun r u ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on C.toSubmodule q fun v ↦ by
          simp only [Submodule.liftQ_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            RingHom.id_apply, kirillovForm_apply] }
    fun u hu ↦ by
      rw [LinearMap.mem_ker]
      ext v
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, kirillovForm_apply,
        LinearMap.zero_comp, LinearMap.zero_apply]
      exact (mem_lieAnnihilator_iff_hc F u).mp (hC hu) v

private lemma quotientKirillovBilinForm_mk {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (F : Module.Dual K L) (C : LieIdeal K L)
    (hC : C ≤ lieAnnihilator K L F) (u v : L) :
    quotientKirillovBilinForm F C hC (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      F ⁅u, v⁆ :=
  kirillovForm_apply F u v

private lemma isAlt_quotientKirillovBilinForm {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (F : Module.Dual K L) (C : LieIdeal K L)
    (hC : C ≤ lieAnnihilator K L F) :
    (quotientKirillovBilinForm F C hC).IsAlt := fun q ↦
  Submodule.Quotient.induction_on C.toSubmodule q fun u ↦ by
    rw [quotientKirillovBilinForm_mk, lie_self, map_zero]

private lemma nondegenerate_quotientKirillovBilinForm {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (F : Module.Dual K L) (C : LieIdeal K L)
    (hC : C ≤ lieAnnihilator K L F) (hC_eq : lieAnnihilator K L F ≤ C) :
    (quotientKirillovBilinForm F C hC).Nondegenerate :=
  ⟨fun q₁ hq₁ ↦ by
      revert hq₁
      refine Submodule.Quotient.induction_on C.toSubmodule q₁ fun u hq₁ ↦ ?_
      rw [Submodule.Quotient.mk_eq_zero]
      refine hC_eq ((mem_lieAnnihilator_iff_hc F u).mpr fun v ↦ ?_)
      have h0 := hq₁ (Submodule.Quotient.mk v)
      rwa [quotientKirillovBilinForm_mk] at h0,
    fun q₂ hq₂ ↦ by
      revert hq₂
      refine Submodule.Quotient.induction_on C.toSubmodule q₂ fun v hq₂ ↦ ?_
      rw [Submodule.Quotient.mk_eq_zero]
      refine hC_eq ((mem_lieAnnihilator_iff_hc F v).mpr fun u ↦ ?_)
      have h0 := hq₂ (Submodule.Quotient.mk u)
      rw [quotientKirillovBilinForm_mk, ← lie_skew u v, map_neg, neg_eq_zero] at h0
      exact h0⟩

/-- **Theorem 3.6, Case 1**: Any indecomposable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ with
$n \ge 4$ and $\dim_{\mathbb{R}} L^1 = 1$ has $n = 2m + 1$ for some $m \ge 2$ and is isomorphic to
the real Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$ (`OddHeisenberg ℝ m`). -/
theorem nonempty_lieEquiv_oddHeisenberg_of_finrank_derivedSeries_one_eq_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (hind : IsIndecomposable ℝ L) (hMDn : IsMDkNAlgebra ℝ L (n - 1) n)
    (hn4 : 4 ≤ n) (hm1 : Module.finrank ℝ (derivedSeries ℝ L 1) = 1) :
    ∃ m : ℕ, 2 ≤ m ∧ n = 2 * m + 1 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ OddHeisenberg ℝ m) := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  have hnt1 : Nontrivial (derivedSeries ℝ L 1) :=
    Module.nontrivial_of_finrank_pos (hm1 ▸ Nat.zero_lt_one)
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : derivedSeries ℝ L 1)
  let zL : L := (z : L)
  have hzL_ne : zL ≠ 0 := fun h0 ↦ hz_ne (Subtype.ext h0)
  have hI1_span : (derivedSeries ℝ L 1).toSubmodule = ℝ ∙ zL :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem zL _).mpr z.2)
      (by rw [finrank_span_singleton hzL_ne]; exact hm1.symm)).symm
  obtain ⟨φ', hφ'z, -⟩ :=
    (⊥ : Submodule ℝ (derivedSeries ℝ L 1)).exists_dual_map_eq_bot_of_notMem
      (fun h ↦ hz_ne ((Submodule.mem_bot ℝ).mp h)) inferInstance
  let φ₀ : Module.Dual ℝ (derivedSeries ℝ L 1) := (φ' z)⁻¹ • φ'
  have hφ₀z : φ₀ z = 1 := by simp [φ₀, inv_mul_cancel₀ hφ'z]
  obtain ⟨F, hFres⟩ := restrictDerivedOne_surjective φ₀
  have hFz : F zL = 1 := by
    change restrictDerivedOne F z = 1
    rw [hFres, hφ₀z]
  have hF_ne : restrictDerivedOne F ≠ 0 := fun h0 ↦ by
    have : φ₀ z = 0 := by rw [← hFres, h0, LinearMap.zero_apply]
    linarith
  have hFk : coadjointOrbitDim F = n - 1 :=
    hMDk.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero hF_ne
  have hAnn_dim : Module.finrank ℝ (lieAnnihilator ℝ L F) = 1 := by
    rw [coadjointOrbitDim_def] at hFk
    have hsum := Submodule.finrank_quotient_add_finrank (lieAnnihilator ℝ L F).toSubmodule
    change Module.finrank ℝ (L ⧸ (lieAnnihilator ℝ L F).toSubmodule) +
      Module.finrank ℝ (lieAnnihilator ℝ L F) = Module.finrank ℝ L at hsum
    omega
  have hbr_eq : ∀ x y : L, ⁅x, y⁆ = F ⁅x, y⁆ • zL := by
    intro x y
    have hmem : ⁅x, y⁆ ∈ (derivedSeries ℝ L 1).toSubmodule := lie_mem_derivedSeries_one_hc x y
    rw [hI1_span] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hFc : F ⁅x, y⁆ = c := by
      rw [← hc, map_smul, smul_eq_mul, hFz, mul_one]
    rw [hFc, ← hc]
  have hAnn_eq_cen : lieAnnihilator ℝ L F = center ℝ L := by
    ext u
    rw [mem_lieAnnihilator_iff_hc]
    change (∀ v : L, F ⁅u, v⁆ = 0) ↔ u ∈ LieModule.maxTrivSubmodule ℝ L L
    rw [LieModule.mem_maxTrivSubmodule]
    refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
    · rw [hbr_eq v u, ← lie_skew v u, map_neg, h v, neg_zero, zero_smul]
    · rw [← lie_skew u v, h v, neg_zero, map_zero]
  have hCen_dim : Module.finrank ℝ (center ℝ L) = 1 := by
    have hsub : (lieAnnihilator ℝ L F).toSubmodule = (center ℝ L).toSubmodule :=
      congrArg LieSubalgebra.toSubmodule hAnn_eq_cen
    change Module.finrank ℝ (center ℝ L).toSubmodule = 1
    rw [← hsub]
    exact hAnn_dim
  have hI1_eq_cen : derivedSeries ℝ L 1 = center ℝ L := by
    by_contra hne
    have hsub_ne : (derivedSeries ℝ L 1).toSubmodule ≠ (center ℝ L).toSubmodule :=
      fun h ↦ hne (LieSubmodule.toSubmodule_injective h)
    have hdisj : Disjoint (derivedSeries ℝ L 1).toSubmodule (center ℝ L).toSubmodule := by
      rw [disjoint_iff]
      by_contra hinf
      have hnt_inf : Nontrivial ↥((derivedSeries ℝ L 1).toSubmodule ⊓ (center ℝ L).toSubmodule) :=
        Submodule.nontrivial_iff_ne_bot.mpr hinf
      have hinf_pos : 1 ≤ Module.finrank ℝ
          ↥((derivedSeries ℝ L 1).toSubmodule ⊓ (center ℝ L).toSubmodule) :=
        Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hnt_inf)
      have hinf_le : Module.finrank ℝ
          ↥((derivedSeries ℝ L 1).toSubmodule ⊓ (center ℝ L).toSubmodule) ≤ 1 := by
        calc Module.finrank ℝ ↥((derivedSeries ℝ L 1).toSubmodule ⊓ (center ℝ L).toSubmodule)
              ≤ Module.finrank ℝ (center ℝ L).toSubmodule :=
              Submodule.finrank_mono inf_le_right
          _ = Module.finrank ℝ (center ℝ L) := rfl
          _ = 1 := hCen_dim
      have hinf_eq_cen : (derivedSeries ℝ L 1).toSubmodule ⊓ (center ℝ L).toSubmodule =
          (center ℝ L).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right
          ((le_antisymm hinf_le hinf_pos).trans hCen_dim.symm)
      have hcen_le_I1 : (center ℝ L).toSubmodule ≤ (derivedSeries ℝ L 1).toSubmodule := by
        rw [← hinf_eq_cen]
        exact inf_le_left
      exact hsub_ne (Submodule.eq_of_le_of_finrank_eq hcen_le_I1 (by
        change Module.finrank ℝ (center ℝ L) = Module.finrank ℝ (derivedSeries ℝ L 1)
        omega)).symm
    obtain ⟨W, hSW⟩ := Submodule.exists_isCompl
      ((derivedSeries ℝ L 1).toSubmodule ⊔ (center ℝ L).toSubmodule)
    let I_id : LieIdeal ℝ L :=
      { ((derivedSeries ℝ L 1).toSubmodule ⊔ W) with
        lie_mem := fun {x y} _ ↦ Submodule.mem_sup_left (lie_mem_derivedSeries_one_hc x y) }
    have hCompl : IsCompl I_id.toSubmodule (center ℝ L).toSubmodule := by
      refine ⟨Submodule.disjoint_def.mpr fun u huI huC ↦ ?_,
        codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ ?_)⟩
      · obtain ⟨d, hd, w, hw, rfl⟩ := Submodule.mem_sup.mp huI
        have hw_memS : w ∈ (derivedSeries ℝ L 1).toSubmodule ⊔ (center ℝ L).toSubmodule := by
          have hsub : (d + w) - d ∈ (derivedSeries ℝ L 1).toSubmodule ⊔ (center ℝ L).toSubmodule :=
            Submodule.sub_mem _ (Submodule.mem_sup_right huC) (Submodule.mem_sup_left hd)
          simpa using hsub
        have hw0 : w = 0 := Submodule.disjoint_def.mp hSW.disjoint w hw_memS hw
        rw [hw0, add_zero] at huC ⊢
        exact Submodule.disjoint_def.mp hdisj d hd huC
      · have hu_top : u ∈ ((derivedSeries ℝ L 1).toSubmodule ⊔ (center ℝ L).toSubmodule) ⊔ W :=
          hSW.sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.mp hu_top
        obtain ⟨d, hd, c, hc, rfl⟩ := Submodule.mem_sup.mp hs
        have hre : (d + c) + w = (d + w) + c := by abel
        have hdw : d + w ∈ I_id.toSubmodule := Submodule.add_mem_sup hd hw
        rw [hre]
        exact Submodule.add_mem_sup hdw hc
    have hI_ne : I_id ≠ ⊥ := by
      intro hbot
      have hzI : zL ∈ I_id := Submodule.mem_sup_left z.2
      rw [hbot, LieSubmodule.mem_bot] at hzI
      exact hzL_ne hzI
    have hC_ne : center ℝ L ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℝ (center ℝ L) = 0 := by
        change Module.finrank ℝ (center ℝ L).toSubmodule = 0
        rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
      omega
    exact ((isIndecomposable_iff ℝ L).mp hind).2
      ((isDecomposable_iff ℝ L).mpr ⟨I_id, center ℝ L, hI_ne, hC_ne, hCompl⟩)
  let C := center ℝ L
  let ω := quotientKirillovBilinForm F C (hAnn_eq_cen ▸ le_rfl)
  have hω_alt : ω.IsAlt := isAlt_quotientKirillovBilinForm F C (hAnn_eq_cen ▸ le_rfl)
  have hω_nd : ω.Nondegenerate :=
    nondegenerate_quotientKirillovBilinForm F C (hAnn_eq_cen ▸ le_rfl) (hAnn_eq_cen ▸ le_rfl)
  obtain ⟨m, bQ, hbQ⟩ := hω_alt.exists_basis_toMatrix_eq_J hω_nd
  have hQ_dim : Module.finrank ℝ (L ⧸ C.toSubmodule) = n - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank C.toSubmodule
    change Module.finrank ℝ (L ⧸ C.toSubmodule) + Module.finrank ℝ (center ℝ L) =
      Module.finrank ℝ L at hsum
    omega
  have hm_eq : 2 * m = n - 1 := by
    have hcard := Module.finrank_eq_card_basis bQ
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  have hm2 : 2 ≤ m := by omega
  have hn_eq : n = 2 * m + 1 := by omega
  let v : (Fin m ⊕ Fin m) ⊕ Unit → L :=
    Sum.elim (fun idx ↦ Quotient.out (bQ idx)) (fun _ ↦ -zL)
  have hv_mk : ∀ idx : Fin m ⊕ Fin m, Submodule.Quotient.mk (v (Sum.inl idx)) = bQ idx :=
    fun idx ↦ Submodule.Quotient.mk_out (bQ idx)
  have hnzL_ne : -zL ≠ 0 := neg_ne_zero.mpr hzL_ne
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hq0 : C.toSubmodule.mkQ (∑ idx, c idx • v idx) = 0 := by
      rw [hc, map_zero]
    rw [map_sum, Fintype.sum_sum_type] at hq0
    simp only [map_smul, Submodule.mkQ_apply, hv_mk] at hq0
    have hz_memC : zL ∈ C.toSubmodule := by
      change zL ∈ center ℝ L
      rw [← hI1_eq_cen]
      exact z.2
    have hnz_mk : (Submodule.Quotient.mk (-zL) : L ⧸ C.toSubmodule) = 0 :=
      (Submodule.Quotient.mk_eq_zero C.toSubmodule).mpr (C.toSubmodule.neg_mem hz_memC)
    simp only [v, Sum.elim_inr, hnz_mk, smul_zero, Finset.sum_const_zero, add_zero] at hq0
    have hc_inl : ∀ idx : Fin m ⊕ Fin m, c (Sum.inl idx) = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hq0
    intro idx
    rcases idx with idx | ⟨⟩
    · exact hc_inl idx
    · rw [Fintype.sum_sum_type] at hc
      simp only [hc_inl, zero_smul, Finset.sum_const_zero, zero_add, v, Sum.elim_inr] at hc
      rw [show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right hnzL_ne
  let bL : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) ℝ L :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega)
  have hbL_inl : ∀ idx : Fin m ⊕ Fin m, bL (Sum.inl idx) = v (Sum.inl idx) :=
    fun idx ↦ congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_li _) (Sum.inl idx)
  have hbL_inr : bL (Sum.inr ()) = -zL :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_li _) (Sum.inr ())
  have hω_bQ : ∀ i j : Fin m ⊕ Fin m, ω (bQ i) (bQ j) = Matrix.J (Fin m) ℝ i j := by
    intro i j
    have hij := congrFun (congrFun hbQ i) j
    simpa [LinearMap.BilinForm.toMatrix_apply] using hij
  have hnz_cen : ∀ u : L, ⁅-zL, u⁆ = 0 := fun u ↦ by
    have hz_memC : zL ∈ center ℝ L := hI1_eq_cen ▸ z.2
    rw [neg_lie, ← lie_skew zL u, (LieModule.mem_maxTrivSubmodule ℝ L L zL).mp hz_memC u,
      neg_zero, neg_zero]
  let e := OddHeisenberg.lieEquivOfBasis bL
    (fun i j ↦ by
      rw [hbL_inl, hbL_inl, hbL_inr, hbr_eq,
        ← quotientKirillovBilinForm_mk F C (hAnn_eq_cen ▸ le_rfl), hv_mk, hv_mk, hω_bQ]
      by_cases hij : i = j <;> simp [Matrix.J, Matrix.fromBlocks, hij])
    (fun i j ↦ by
      rw [hbL_inl, hbL_inl, hbr_eq,
        ← quotientKirillovBilinForm_mk F C (hAnn_eq_cen ▸ le_rfl), hv_mk, hv_mk, hω_bQ]
      simp [Matrix.J, Matrix.fromBlocks])
    (fun i j ↦ by
      rw [hbL_inl, hbL_inl, hbr_eq,
        ← quotientKirillovBilinForm_mk F C (hAnn_eq_cen ▸ le_rfl), hv_mk, hv_mk, hω_bQ]
      simp [Matrix.J, Matrix.fromBlocks])
    (fun i ↦ by rw [hbL_inr, hbL_inl]; exact hnz_cen _)
    (fun i ↦ by rw [hbL_inr, hbL_inl]; exact hnz_cen _)
  exact ⟨m, hm2, hn_eq, ⟨e.symm⟩⟩

end CaseOneHeisenberg

/-! ### 2. Case 2: 1-Step Solvable with $\dim_{\mathbb{R}} L^1 \ge 2$ Is Impossible -/

section CaseTwoExclusion

/-- **Theorem 3.6, Case 2**: There is no indecomposable $1$-step solvable real
$\mathrm{MD}_{n-1}(n)$-algebra $L$ with $n \ge 4$ and $\dim_{\mathbb{R}} L^1 \ge 2$. -/
theorem false_of_isStepSolvable_one_of_finrank_derivedSeries_one_ge_two
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (hind : IsIndecomposable ℝ L) (hMDn : IsMDkNAlgebra ℝ L (n - 1) n)
    (hn4 : 4 ≤ n) (hstep : IsStepSolvable ℝ L 1)
    (hm2 : 2 ≤ Module.finrank ℝ (derivedSeries ℝ L 1)) : False := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  have : IsLieAbelian (derivedSeries ℝ L 1) := ((isStepSolvable_iff ℝ L).mp hstep).2.2
  have hdim : n - (n - 1) < Module.finrank ℝ (derivedSeries ℝ L 1) := by omega
  obtain ⟨⟨hlow, _⟩, hind_iff, hbij_iff⟩ :=
    hMDn.finrank_range_adDerivedOne_bounds_and_iffs hstep hdim
  have hr_eq : Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) =
      n - Module.finrank ℝ (derivedSeries ℝ L 1) :=
    hind_iff.mpr hind
  have hnt1 : Nontrivial (derivedSeries ℝ L 1) :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le Nat.zero_lt_two hm2)
  let W : Submodule ℝ (Module.End ℝ (derivedSeries ℝ L 1)) :=
    LinearMap.range (adDerivedOneHom ℝ L)
  have hW_comm : ∀ f ∈ W, ∀ g ∈ W, f ∘ₗ g = g ∘ₗ f :=
    fun f hf g hg ↦ commute_of_mem_range_adDerivedOneHom hstep hf hg
  obtain ⟨φ, hφ_ne, hφ_le⟩ :=
    exists_dual_ne_zero_finrank_span_comp_le_two_of_commute W hW_comm
  dsimp only [W] at hφ_le
  obtain ⟨F, hFres⟩ := restrictDerivedOne_surjective φ
  have hF_ne : restrictDerivedOne F ≠ 0 := hFres.symm ▸ hφ_ne
  have hFk : coadjointOrbitDim F = n - 1 :=
    hMDk.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero hF_ne
  have horb := coadjointOrbitDim_eq_two_mul_finrank_span_of_isStepSolvable_one hstep hMDn hdim F
  rw [hFk, hFres, span_range_adDerivedOne] at horb
  have hn_le5 : n ≤ 5 := by omega
  obtain ⟨d, hd⟩ := even_coadjointOrbitDim F
  rw [hFk] at hd
  have hn5 : n = 5 := by omega
  have hm_le3 : Module.finrank ℝ (derivedSeries ℝ L 1) ≤ 3 := by omega
  have hm_cases : Module.finrank ℝ (derivedSeries ℝ L 1) = 2 ∨
      Module.finrank ℝ (derivedSeries ℝ L 1) = 3 := by omega
  rcases hm_cases with hm_eq2 | hm_eq3
  · have hr3 : Module.finrank ℝ W = 3 := by
      change Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) = 3
      omega
    have hr_le2 : Module.finrank ℝ W ≤ 2 :=
      finrank_le_two_of_commute_of_finrank_eq_two hm_eq2 W hW_comm
    omega
  · have hr2 : Module.finrank ℝ W = 2 := by
      change Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) = 2
      omega
    have hall_bij : ∀ f ∈ W, f ≠ 0 → Function.Bijective f :=
      hbij_iff.mp (by rw [hn5]; change 2 * Module.finrank ℝ W = 5 - 1; omega)
    have hodd : Odd (Module.finrank ℝ (derivedSeries ℝ L 1)) := by
      rw [hm_eq3]
      exact ⟨1, rfl⟩
    obtain ⟨f₀, hf₀W, hf₀_ne, hf₀_not_bij⟩ :=
      exists_ne_zero_not_bijective_of_odd_finrank hodd W (by omega)
    exact hf₀_not_bij (hall_bij f₀ hf₀W hf₀_ne)

end CaseTwoExclusion

end Papers.arxiv_2108_08159
