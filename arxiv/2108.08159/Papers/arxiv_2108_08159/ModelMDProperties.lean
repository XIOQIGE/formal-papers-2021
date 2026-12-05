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

public import Mathlib.Algebra.Lie.Prod
public import Papers.arxiv_2108_08159.AffineModels
public import Papers.arxiv_2108_08159.KirillovRankStructure

/-!
# MD-Algebra and Indecomposability Properties of Target Classification Models

This module verifies the exact $\mathrm{MD}_k(n)$, $\mathrm{SMD}$, indecomposability, and
decomposability properties of the target Lie algebra models of Hieu Ha Van, Vu Le Anh, and
Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using Techniques in
Matrix Theory* (`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard
Lean axioms:

1. **Odd-dimensional Heisenberg algebras $\mathfrak{h}_{2m+1}$ (`OddHeisenberg ℝ m`, `1 ≤ m`)**:
   `isMDkNAlgebra_oddHeisenberg` and `isIndecomposable_oddHeisenberg` establish that
   $\mathfrak{h}_{2m+1}$ is an indecomposable $\mathrm{MD}_{2m}(2m+1)$-algebra.
2. **The $5$-dimensional solvable Lie algebra $\mathfrak{s}_{5,45}$ (`S545 ℝ`)**:
   `isMDkNAlgebra_s545` and `isIndecomposable_s545` establish that $\mathfrak{s}_{5,45}$ is an
   indecomposable $\mathrm{MD}_4(5)$-algebra.
3. **Affine Lie algebras $\mathfrak{aff}(\mathbb{R})$ and $\mathfrak{aff}(\mathbb{C})$**:
   `isSMDAlgebra_affReal`, `isIndecomposable_affReal`, `isSMDAlgebra_affComplex`,
   `isIndecomposable_affComplex`, `isDecomposable_and_isMDkNAlgebra_affReal_prod_real`, and
   `isDecomposable_and_isMDkNAlgebra_affComplex_prod_real` establish the $\mathrm{SMD}$ and
   decomposable $\mathrm{MD}_{n-1}(n)$ properties for Remark 3.7(2).
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra Module.Dual TauCeti

/-! ### 1. Odd-Dimensional Heisenberg Lie Algebras $\mathfrak{h}_{2m+1}$ -/

section OddHeisenbergMD

private lemma mem_lieAnnihilator_iff' {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (F : Module.Dual R L) (u : L) :
    u ∈ lieAnnihilator R L F ↔ ∀ v : L, F ⁅u, v⁆ = 0 := by
  change u ∈ (lieAnnihilator R L F).toSubmodule ↔ ∀ v : L, F ⁅u, v⁆ = 0
  rw [← ker_kirillovForm F, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [LinearMap.zero_apply, kirillovForm_apply]

private theorem finrank_lieAnnihilator_oddHeisenberg {m : ℕ}
    {F : Module.Dual ℝ (OddHeisenberg ℝ m)} (hFz : F (OddHeisenberg.genZ ℝ m) ≠ 0) :
    Module.finrank ℝ (lieAnnihilator ℝ (OddHeisenberg ℝ m) F) = 1 := by
  have hAnn : lieAnnihilator ℝ (OddHeisenberg ℝ m) F = center ℝ (OddHeisenberg ℝ m) := by
    ext u
    rw [mem_lieAnnihilator_iff']
    change (∀ v : OddHeisenberg ℝ m, F ⁅u, v⁆ = 0) ↔
      u ∈ (center ℝ (OddHeisenberg ℝ m)).toSubmodule
    rw [LieSubmodule.mem_toSubmodule, OddHeisenberg.mem_center_iff]
    constructor
    · intro hu
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have h0 := hu (OddHeisenberg.genY ℝ m i)
        rw [OddHeisenberg.lie_eq_smul_genZ, map_smul, smul_eq_mul, mul_eq_zero] at h0
        rcases h0 with hsum | hFz0
        · simpa [OddHeisenberg.genY_x, OddHeisenberg.genY_y, Pi.single_apply] using hsum
        · exact absurd hFz0 hFz
      · have h0 := hu (OddHeisenberg.genX ℝ m i)
        rw [OddHeisenberg.lie_eq_smul_genZ, map_smul, smul_eq_mul, mul_eq_zero] at h0
        rcases h0 with hsum | hFz0
        · simpa [OddHeisenberg.genX_x, OddHeisenberg.genX_y, Pi.single_apply] using hsum
        · exact absurd hFz0 hFz
    · rintro ⟨hx, hy⟩ v
      rw [OddHeisenberg.lie_eq_smul_genZ, hx, hy]
      simp
  rw [hAnn]
  exact OddHeisenberg.finrank_center ℝ m

/-- For every $m \ge 1$, the $(2m+1)$-dimensional real Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$
is an $\mathrm{MD}_{2m}(2m+1)$-algebra. -/
theorem isMDkNAlgebra_oddHeisenberg {m : ℕ} (hm : 1 ≤ m) :
    IsMDkNAlgebra ℝ (OddHeisenberg ℝ m) (2 * m) (2 * m + 1) := by
  rw [isMDkNAlgebra_iff, isMDkAlgebra_iff, OddHeisenberg.finrank_eq]
  refine ⟨⟨inferInstance, inferInstance, by omega, ?_, ?_⟩, rfl⟩
  · let F₀ : Module.Dual ℝ (OddHeisenberg ℝ m) :=
      (OddHeisenberg.basis ℝ m).coord (Sum.inr ())
    have hF₀z : F₀ (OddHeisenberg.genZ ℝ m) ≠ 0 := by
      change ((OddHeisenberg.basis ℝ m).repr (OddHeisenberg.genZ ℝ m)) (Sum.inr ()) ≠ 0
      rw [← OddHeisenberg.basis_inr (R := ℝ) (m := m) (), Module.Basis.repr_self,
        Finsupp.single_eq_same]
      exact one_ne_zero
    refine ⟨F₀, ?_⟩
    rw [coadjointOrbitDim_def]
    have hsum := Submodule.finrank_quotient_add_finrank
      (lieAnnihilator ℝ (OddHeisenberg ℝ m) F₀).toSubmodule
    have hAnn := finrank_lieAnnihilator_oddHeisenberg hF₀z
    have hdim := OddHeisenberg.finrank_eq ℝ m
    change Module.finrank ℝ (OddHeisenberg ℝ m ⧸
        (lieAnnihilator ℝ (OddHeisenberg ℝ m) F₀).toSubmodule) +
      Module.finrank ℝ (lieAnnihilator ℝ (OddHeisenberg ℝ m) F₀) =
      Module.finrank ℝ (OddHeisenberg ℝ m) at hsum
    omega
  · intro F
    by_cases hFz : F (OddHeisenberg.genZ ℝ m) = 0
    · left
      rw [coadjointOrbitDim_eq_zero_iff, restrictDerivedOne_eq_zero_iff]
      intro u v
      rw [OddHeisenberg.lie_eq_smul_genZ, map_smul, hFz, smul_zero]
    · right
      rw [coadjointOrbitDim_def]
      have hsum := Submodule.finrank_quotient_add_finrank
        (lieAnnihilator ℝ (OddHeisenberg ℝ m) F).toSubmodule
      have hAnn := finrank_lieAnnihilator_oddHeisenberg hFz
      have hdim := OddHeisenberg.finrank_eq ℝ m
      change Module.finrank ℝ (OddHeisenberg ℝ m ⧸
          (lieAnnihilator ℝ (OddHeisenberg ℝ m) F).toSubmodule) +
        Module.finrank ℝ (lieAnnihilator ℝ (OddHeisenberg ℝ m) F) =
        Module.finrank ℝ (OddHeisenberg ℝ m) at hsum
      omega

/-- For every $m \ge 1$, the $(2m+1)$-dimensional real Heisenberg Lie algebra $\mathfrak{h}_{2m+1}$
is indecomposable. -/
theorem isIndecomposable_oddHeisenberg {m : ℕ} (hm : 1 ≤ m) :
    IsIndecomposable ℝ (OddHeisenberg ℝ m) := by
  have hnt : Nontrivial (OddHeisenberg ℝ m) :=
    Module.nontrivial_of_finrank_pos (by rw [OddHeisenberg.finrank_eq]; omega)
  rw [isIndecomposable_iff]
  refine ⟨hnt, fun hdec ↦ ?_⟩
  have hMD := ((isMDkNAlgebra_iff ℝ (OddHeisenberg ℝ m)).mp (isMDkNAlgebra_oddHeisenberg hm)).1
  obtain ⟨I, J, hIJ, -, -, hntJ, -, habJ⟩ :=
    isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, hMD⟩
  have hJcen : J ≤ center ℝ (OddHeisenberg ℝ m) := le_center_of_isCompl_of_isLieAbelian hIJ
  have hJcen_sub : J.toSubmodule ≤ (center ℝ (OddHeisenberg ℝ m)).toSubmodule :=
    (LieSubmodule.toSubmodule_le_toSubmodule J (center ℝ (OddHeisenberg ℝ m))).mpr hJcen
  have hJdim_pos : 1 ≤ Module.finrank ℝ ↥J.toSubmodule :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr hntJ)
  have hcen_dim : Module.finrank ℝ ↥(center ℝ (OddHeisenberg ℝ m)).toSubmodule = 1 :=
    OddHeisenberg.finrank_center ℝ m
  have hJdim_le : Module.finrank ℝ ↥J.toSubmodule ≤ 1 :=
    (Submodule.finrank_mono hJcen_sub).trans_eq hcen_dim
  have hJeq : J = center ℝ (OddHeisenberg ℝ m) :=
    LieSubmodule.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hJcen_sub (by omega))
  have hzJ : OddHeisenberg.genZ ℝ m ∈ J := by
    rw [hJeq, OddHeisenberg.mem_center_iff]
    exact ⟨rfl, rfl⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  have hx_mem : OddHeisenberg.genX ℝ m i₀ ∈ I.toSubmodule ⊔ J.toSubmodule :=
    hIJ.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨uI, huI, uJ, huJ, hxu⟩ := Submodule.mem_sup.mp hx_mem
  have hzI : OddHeisenberg.genZ ℝ m ∈ I := by
    have hbr : ⁅OddHeisenberg.genX ℝ m i₀, OddHeisenberg.genY ℝ m i₀⁆ =
        OddHeisenberg.genZ ℝ m := by simp
    rw [← hbr, ← hxu, add_lie]
    have huJ_lie : ⁅uJ, OddHeisenberg.genY ℝ m i₀⁆ = 0 := by
      rw [← lie_skew uJ, (LieModule.mem_maxTrivSubmodule ℝ _ _ uJ).mp (hJcen huJ), neg_zero]
    rw [huJ_lie, add_zero, ← lie_skew uI]
    exact I.neg_mem (I.lie_mem huI)
  have hz0 : OddHeisenberg.genZ ℝ m = 0 :=
    Submodule.disjoint_def.mp hIJ.disjoint (OddHeisenberg.genZ ℝ m) hzI hzJ
  exact one_ne_zero (congrArg OddHeisenberg.z hz0)

end OddHeisenbergMD

/-! ### 2. The 5-Dimensional Solvable Lie Algebra $\mathfrak{s}_{5,45}$ -/

section S545MD

private theorem dual_lie_s545_eq (F : Module.Dual ℝ (S545 ℝ)) (u v : S545 ℝ) :
    F ⁅u, v⁆ =
      F (S545.eY1 ℝ) * ((u.x1 * v.y1 - v.x1 * u.y1) - (u.x2 * v.y2 - v.x2 * u.y2)) +
      F (S545.eY2 ℝ) * ((u.x1 * v.y2 - v.x1 * u.y2) + (u.x2 * v.y1 - v.x2 * u.y1)) +
      F (S545.eZ ℝ) * (2 * (u.x1 * v.z - v.x1 * u.z) + (u.y1 * v.y2 - v.y1 * u.y2)) := by
  have hw : ⁅u, v⁆ =
      ((u.x1 * v.y1 - v.x1 * u.y1) - (u.x2 * v.y2 - v.x2 * u.y2)) • S545.eY1 ℝ +
      ((u.x1 * v.y2 - v.x1 * u.y2) + (u.x2 * v.y1 - v.x2 * u.y1)) • S545.eY2 ℝ +
      (2 * (u.x1 * v.z - v.x1 * u.z) + (u.y1 * v.y2 - v.y1 * u.y2)) • S545.eZ ℝ := by
    ext <;> simp [S545.eY1_def, S545.eY2_def, S545.eZ_def]
  rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private theorem finrank_lieAnnihilator_s545_of_ne_zero
    {F : Module.Dual ℝ (S545 ℝ)}
    (hne : ¬ (F (S545.eY1 ℝ) = 0 ∧ F (S545.eY2 ℝ) = 0 ∧ F (S545.eZ ℝ) = 0)) :
    Module.finrank ℝ (lieAnnihilator ℝ (S545 ℝ) F) = 1 := by
  have heX1 : (S545.eX1 ℝ).x1 = 1 ∧ (S545.eX1 ℝ).x2 = 0 ∧ (S545.eX1 ℝ).y1 = 0 ∧
      (S545.eX1 ℝ).y2 = 0 ∧ (S545.eX1 ℝ).z = 0 := by simp [S545.eX1_def]
  have heX2 : (S545.eX2 ℝ).x1 = 0 ∧ (S545.eX2 ℝ).x2 = 1 ∧ (S545.eX2 ℝ).y1 = 0 ∧
      (S545.eX2 ℝ).y2 = 0 ∧ (S545.eX2 ℝ).z = 0 := by simp [S545.eX2_def]
  have heY1 : (S545.eY1 ℝ).x1 = 0 ∧ (S545.eY1 ℝ).x2 = 0 ∧ (S545.eY1 ℝ).y1 = 1 ∧
      (S545.eY1 ℝ).y2 = 0 ∧ (S545.eY1 ℝ).z = 0 := by simp [S545.eY1_def]
  have heY2 : (S545.eY2 ℝ).x1 = 0 ∧ (S545.eY2 ℝ).x2 = 0 ∧ (S545.eY2 ℝ).y1 = 0 ∧
      (S545.eY2 ℝ).y2 = 1 ∧ (S545.eY2 ℝ).z = 0 := by simp [S545.eY2_def]
  have heZ : (S545.eZ ℝ).x1 = 0 ∧ (S545.eZ ℝ).x2 = 0 ∧ (S545.eZ ℝ).y1 = 0 ∧
      (S545.eZ ℝ).y2 = 0 ∧ (S545.eZ ℝ).z = 1 := by simp [S545.eZ_def]
  let a := F (S545.eY1 ℝ)
  let b := F (S545.eY2 ℝ)
  let c := F (S545.eZ ℝ)
  by_cases hc : c ≠ 0
  · have hc' : F (S545.eZ ℝ) ≠ 0 := hc
    let v₀ : S545 ℝ := ⟨0, 1, a / c, b / c, -(a ^ 2 + b ^ 2) / (2 * c ^ 2)⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrArg S545.x2 h0)
    have hAnn : (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule = ℝ ∙ v₀ := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      · intro u hu
        change u ∈ lieAnnihilator ℝ (S545 ℝ) F at hu
        rw [mem_lieAnnihilator_iff'] at hu
        have hZ : F ⁅u, S545.eZ ℝ⁆ = 0 := hu (S545.eZ ℝ)
        have hY2 : F ⁅u, S545.eY2 ℝ⁆ = 0 := hu (S545.eY2 ℝ)
        have hY1 : F ⁅u, S545.eY1 ℝ⁆ = 0 := hu (S545.eY1 ℝ)
        have hX1 : F ⁅u, S545.eX1 ℝ⁆ = 0 := hu (S545.eX1 ℝ)
        rw [dual_lie_s545_eq] at hZ hY2 hY1 hX1
        simp only [heZ, heY2, heY1, heX1] at hZ hY2 hY1 hX1
        have hx1 : u.x1 = 0 := by
          have h2c : (2 * c) * u.x1 = 0 := by
            have hZ' : 2 * F (S545.eZ ℝ) * u.x1 = 0 := by linarith
            exact hZ'
          exact (mul_eq_zero.mp h2c).resolve_left (mul_ne_zero two_ne_zero hc)
        have hy1 : u.y1 = u.x2 * (a / c) := by
          have hc1 : c * u.y1 = u.x2 * a := by
            have hlin : -F (S545.eY1 ℝ) * u.x2 + F (S545.eZ ℝ) * u.y1 = 0 := by
              rw [hx1] at hY2; linarith
            exact by linarith
          rw [mul_div_assoc', eq_div_iff hc, mul_comm, hc1]
        have hy2 : u.y2 = u.x2 * (b / c) := by
          have hc2 : c * u.y2 = u.x2 * b := by
            have hlin : F (S545.eY2 ℝ) * u.x2 - F (S545.eZ ℝ) * u.y2 = 0 := by
              rw [hx1] at hY1; linarith
            exact by linarith
          rw [mul_div_assoc', eq_div_iff hc, mul_comm, hc2]
        have hz : u.z = u.x2 * (-(a ^ 2 + b ^ 2) / (2 * c ^ 2)) := by
          have hc3 : 2 * c * u.z = -(a * u.y1 + b * u.y2) := by
            have hlin :
                -F (S545.eY1 ℝ) * u.y1 - F (S545.eY2 ℝ) * u.y2 - 2 * F (S545.eZ ℝ) * u.z = 0 := by
              rw [hx1] at hX1; linarith
            exact by linarith
          rw [hy1, hy2] at hc3
          simp only [a, b, c] at hc3 ⊢
          field_simp [hc'] at hc3 ⊢
          linarith
        refine Submodule.mem_span_singleton.mpr ⟨u.x2, ?_⟩
        ext <;> simp [v₀, hx1, hy1, hy2, hz]
      · change v₀ ∈ lieAnnihilator ℝ (S545 ℝ) F
        rw [mem_lieAnnihilator_iff']
        intro w
        rw [dual_lie_s545_eq]
        simp only [v₀, a, b, c]
        field_simp [hc']
        ring
    change Module.finrank ℝ (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule = 1
    rw [hAnn, finrank_span_singleton hv₀_ne]
  · push Not at hc
    have hc' : F (S545.eZ ℝ) = 0 := hc
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      intro hsq
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hne ⟨ha, hb, hc⟩
    have hAnn : (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule = ℝ ∙ S545.eZ ℝ := by
      refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      · intro u hu
        change u ∈ lieAnnihilator ℝ (S545 ℝ) F at hu
        rw [mem_lieAnnihilator_iff'] at hu
        have hY1 : F ⁅u, S545.eY1 ℝ⁆ = 0 := hu (S545.eY1 ℝ)
        have hY2 : F ⁅u, S545.eY2 ℝ⁆ = 0 := hu (S545.eY2 ℝ)
        have hX1 : F ⁅u, S545.eX1 ℝ⁆ = 0 := hu (S545.eX1 ℝ)
        have hX2 : F ⁅u, S545.eX2 ℝ⁆ = 0 := hu (S545.eX2 ℝ)
        rw [dual_lie_s545_eq] at hY1 hY2 hX1 hX2
        simp only [heY1, heY2, heX1, heX2, hc'] at hY1 hY2 hX1 hX2
        have h1 : a * u.x1 + b * u.x2 = 0 := by
          change F (S545.eY1 ℝ) * u.x1 + F (S545.eY2 ℝ) * u.x2 = 0; linarith
        have h2 : b * u.x1 - a * u.x2 = 0 := by
          change F (S545.eY2 ℝ) * u.x1 - F (S545.eY1 ℝ) * u.x2 = 0; linarith
        have h3 : a * u.y1 + b * u.y2 = 0 := by
          change F (S545.eY1 ℝ) * u.y1 + F (S545.eY2 ℝ) * u.y2 = 0; linarith
        have h4 : -b * u.y1 + a * u.y2 = 0 := by
          change -F (S545.eY2 ℝ) * u.y1 + F (S545.eY1 ℝ) * u.y2 = 0; linarith
        have hx1 : u.x1 = 0 :=
          (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * u.x1 = 0 by
            linear_combination a * h1 + b * h2)).resolve_left hab
        have hx2 : u.x2 = 0 :=
          (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * u.x2 = 0 by
            linear_combination b * h1 - a * h2)).resolve_left hab
        have hy1 : u.y1 = 0 :=
          (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * u.y1 = 0 by
            linear_combination a * h3 - b * h4)).resolve_left hab
        have hy2 : u.y2 = 0 :=
          (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * u.y2 = 0 by
            linear_combination b * h3 + a * h4)).resolve_left hab
        refine Submodule.mem_span_singleton.mpr ⟨u.z, ?_⟩
        ext <;> simp [S545.eZ_def, hx1, hx2, hy1, hy2]
      · change S545.eZ ℝ ∈ lieAnnihilator ℝ (S545 ℝ) F
        rw [mem_lieAnnihilator_iff']
        intro w
        rw [dual_lie_s545_eq]
        simp only [heZ, hc', mul_zero, zero_mul, sub_zero, add_zero]
    have heZ_ne : S545.eZ ℝ ≠ 0 := fun h0 ↦ one_ne_zero (congrArg S545.z h0)
    change Module.finrank ℝ (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule = 1
    rw [hAnn, finrank_span_singleton heZ_ne]

/-- The $5$-dimensional solvable real Lie algebra $\mathfrak{s}_{5,45}$ (`S545 ℝ`) is an
$\mathrm{MD}_4(5)$-algebra. -/
theorem isMDkNAlgebra_s545 : IsMDkNAlgebra ℝ (S545 ℝ) 4 5 := by
  rw [isMDkNAlgebra_iff, isMDkAlgebra_iff, S545.finrank_eq]
  refine ⟨⟨inferInstance, inferInstance, by decide, ?_, ?_⟩, rfl⟩
  · let F₀ : Module.Dual ℝ (S545 ℝ) := (S545.basis ℝ).coord 4
    have hF₀z : F₀ (S545.eZ ℝ) ≠ 0 := by
      change ((S545.basis ℝ).repr (S545.eZ ℝ)) 4 ≠ 0
      rw [← S545.basis_four (R := ℝ), Module.Basis.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero
    refine ⟨F₀, ?_⟩
    rw [coadjointOrbitDim_def]
    have hsum := Submodule.finrank_quotient_add_finrank
      (lieAnnihilator ℝ (S545 ℝ) F₀).toSubmodule
    have hAnn := finrank_lieAnnihilator_s545_of_ne_zero (fun h ↦ hF₀z h.2.2)
    have hdim := S545.finrank_eq ℝ
    change Module.finrank ℝ (S545 ℝ ⧸ (lieAnnihilator ℝ (S545 ℝ) F₀).toSubmodule) +
      Module.finrank ℝ (lieAnnihilator ℝ (S545 ℝ) F₀) = Module.finrank ℝ (S545 ℝ) at hsum
    omega
  · intro F
    by_cases hall : F (S545.eY1 ℝ) = 0 ∧ F (S545.eY2 ℝ) = 0 ∧ F (S545.eZ ℝ) = 0
    · left
      rw [coadjointOrbitDim_eq_zero_iff, restrictDerivedOne_eq_zero_iff]
      intro u v
      rw [dual_lie_s545_eq, hall.1, hall.2.1, hall.2.2]
      ring
    · right
      rw [coadjointOrbitDim_def]
      have hsum := Submodule.finrank_quotient_add_finrank
        (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule
      have hAnn := finrank_lieAnnihilator_s545_of_ne_zero hall
      have hdim := S545.finrank_eq ℝ
      change Module.finrank ℝ (S545 ℝ ⧸ (lieAnnihilator ℝ (S545 ℝ) F).toSubmodule) +
        Module.finrank ℝ (lieAnnihilator ℝ (S545 ℝ) F) = Module.finrank ℝ (S545 ℝ) at hsum
      omega

/-- The $5$-dimensional solvable real Lie algebra $\mathfrak{s}_{5,45}$ (`S545 ℝ`) is
indecomposable. -/
theorem isIndecomposable_s545 : IsIndecomposable ℝ (S545 ℝ) := by
  have hnt : Nontrivial (S545 ℝ) :=
    Module.nontrivial_of_finrank_pos (by rw [S545.finrank_eq]; decide)
  rw [isIndecomposable_iff]
  refine ⟨hnt, fun hdec ↦ ?_⟩
  have hMD := ((isMDkNAlgebra_iff ℝ (S545 ℝ)).mp isMDkNAlgebra_s545).1
  obtain ⟨I, J, hIJ, -, -, hntJ, -, habJ⟩ :=
    isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, hMD⟩
  have hJcen : J ≤ center ℝ (S545 ℝ) := le_center_of_isCompl_of_isLieAbelian hIJ
  rw [S545.center_eq_bot ℝ, le_bot_iff] at hJcen
  exact not_subsingleton ↥J (hJcen ▸ inferInstance)

end S545MD

/-! ### 3. Affine Lie Algebras $\mathfrak{aff}(\mathbb{R})$ and $\mathfrak{aff}(\mathbb{C})$ -/

section AffineMD

/-- The $2$-dimensional real affine Lie algebra $\mathfrak{aff}(\mathbb{R})$ is an
$\mathrm{MD}_2(2)$-algebra (hence an $\mathrm{SMD}$-algebra). -/
theorem isMDkNAlgebra_affReal :
    IsMDkNAlgebra ℝ (TauCeti.LieAlgebra.AffineLine ℝ) 2 2 := by
  rw [isMDkNAlgebra_iff, isMDkAlgebra_iff, finrank_affReal]
  refine ⟨⟨inferInstance, inferInstance, by decide, ?_, ?_⟩, rfl⟩
  · let F₀ : Module.Dual ℝ (TauCeti.LieAlgebra.AffineLine ℝ) := affRealBasis.coord 1
    have hF₀_ne : restrictDerivedOne F₀ ≠ 0 := by
      intro h0
      have hbr : ⁅TauCeti.LieAlgebra.AffineLine.dilation ℝ,
          TauCeti.LieAlgebra.AffineLine.translation ℝ⁆ =
          TauCeti.LieAlgebra.AffineLine.translation ℝ :=
        TauCeti.LieAlgebra.AffineLine.lie_dilation_translation (K := ℝ)
      have h1 := (restrictDerivedOne_eq_zero_iff F₀).mp h0
        (TauCeti.LieAlgebra.AffineLine.dilation ℝ)
        (TauCeti.LieAlgebra.AffineLine.translation ℝ)
      rw [hbr] at h1
      have hcoord : F₀ (TauCeti.LieAlgebra.AffineLine.translation ℝ) = 1 := by
        change (affRealBasis.repr (TauCeti.LieAlgebra.AffineLine.translation ℝ)) 1 = 1
        rw [← affRealBasis_one, Module.Basis.repr_self, Finsupp.single_eq_same]
      linarith
    have hpos : 0 < coadjointOrbitDim F₀ := (coadjointOrbitDim_pos_iff F₀).mpr hF₀_ne
    have hev : Even (coadjointOrbitDim F₀) := even_coadjointOrbitDim F₀
    have hle : coadjointOrbitDim F₀ ≤ 2 := finrank_affReal ▸ coadjointOrbitDim_le_finrank F₀
    obtain ⟨m, hm⟩ := hev
    exact ⟨F₀, by omega⟩
  · intro F
    by_cases h0 : restrictDerivedOne F = 0
    · left; exact (coadjointOrbitDim_eq_zero_iff F).mpr h0
    · right
      have hpos : 0 < coadjointOrbitDim F := (coadjointOrbitDim_pos_iff F).mpr h0
      have hev : Even (coadjointOrbitDim F) := even_coadjointOrbitDim F
      have hle : coadjointOrbitDim F ≤ 2 := finrank_affReal ▸ coadjointOrbitDim_le_finrank F
      obtain ⟨m, hm⟩ := hev
      omega

theorem isSMDAlgebra_affReal :
    IsSMDAlgebra ℝ (TauCeti.LieAlgebra.AffineLine ℝ) := by
  have h := ((isMDkNAlgebra_iff ℝ (TauCeti.LieAlgebra.AffineLine ℝ)).mp isMDkNAlgebra_affReal).1
  rw [isSMDAlgebra_iff, finrank_affReal]
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

theorem isIndecomposable_affReal :
    IsIndecomposable ℝ (TauCeti.LieAlgebra.AffineLine ℝ) := by
  have h := ((isMDkNAlgebra_iff ℝ (TauCeti.LieAlgebra.AffineLine ℝ)).mp isMDkNAlgebra_affReal).1
  rw [← finrank_affReal] at h
  exact h.isIndecomposable_of_finrank

private theorem dual_lie_affComplex_basis_eq {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2) (h23 : ⁅b 2, b 3⁆ = 0)
    (F : Module.Dual ℝ L) (u v : L) :
    F ⁅u, v⁆ =
      F (b 2) * ((b.repr u 0 * b.repr v 2 - b.repr v 0 * b.repr u 2) -
        (b.repr u 1 * b.repr v 3 - b.repr v 1 * b.repr u 3)) +
      F (b 3) * ((b.repr u 0 * b.repr v 3 - b.repr v 0 * b.repr u 3) +
        (b.repr u 1 * b.repr v 2 - b.repr v 1 * b.repr u 2)) := by
  have hu : u = b.repr u 0 • b 0 + b.repr u 1 • b 1 + b.repr u 2 • b 2 + b.repr u 3 • b 3 :=
    (b.sum_repr u).symm.trans (Fin.sum_univ_four fun i ↦ b.repr u i • b i)
  have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 + b.repr v 2 • b 2 + b.repr v 3 • b 3 :=
    (b.sum_repr v).symm.trans (Fin.sum_univ_four fun i ↦ b.repr v i • b i)
  have h10 : ⁅b 1, b 0⁆ = 0 := by rw [← lie_skew, h01, neg_zero]
  have h20 : ⁅b 2, b 0⁆ = -b 2 := by rw [← lie_skew, h02]
  have h30 : ⁅b 3, b 0⁆ = -b 3 := by rw [← lie_skew, h03]
  have h21 : ⁅b 2, b 1⁆ = -b 3 := by rw [← lie_skew, h12]
  have h31 : ⁅b 3, b 1⁆ = b 2 := by rw [← lie_skew, h13, neg_neg]
  have h32 : ⁅b 3, b 2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
  have hw : ⁅u, v⁆ =
      ((b.repr u 0 * b.repr v 2 - b.repr v 0 * b.repr u 2) -
        (b.repr u 1 * b.repr v 3 - b.repr v 1 * b.repr u 3)) • b 2 +
      ((b.repr u 0 * b.repr v 3 - b.repr v 0 * b.repr u 3) +
        (b.repr u 1 * b.repr v 2 - b.repr v 1 * b.repr u 2)) • b 3 := by
    conv_lhs => rw [hu, hv]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32, smul_zero, smul_neg, add_zero]
    module
  rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

private theorem isMDkNAlgebra_of_affComplex_basis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 4) ℝ L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2) (h23 : ⁅b 2, b 3⁆ = 0) :
    IsMDkNAlgebra ℝ L 4 4 := by
  have : FiniteDimensional ℝ L := Module.Finite.of_basis b
  have hfin : Module.finrank ℝ L = 4 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsolv : LieAlgebra.IsSolvable L :=
    (solvable_iff_equiv_solvable (affComplexLieEquivOfBasis b h01 h02 h03 h12 h13 h23)).mp
      isSolvable_affComplex
  have horb_of_ne : ∀ F : Module.Dual ℝ L, ¬ (F (b 2) = 0 ∧ F (b 3) = 0) →
      coadjointOrbitDim F = 4 := by
    intro F hall
    rw [coadjointOrbitDim_def]
    have hAnn : lieAnnihilator ℝ L F = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [mem_lieAnnihilator_iff'] at hu
      have hY1 := hu (b 2)
      have hY2 := hu (b 3)
      have hX1 := hu (b 0)
      have hX2 := hu (b 1)
      rw [dual_lie_affComplex_basis_eq b h01 h02 h03 h12 h13 h23] at hY1 hY2 hX1 hX2
      simp only [Module.Basis.repr_self, Finsupp.single_apply] at hY1 hY2 hX1 hX2
      norm_num at hY1 hY2 hX1 hX2
      let a := F (b 2)
      let c := F (b 3)
      have hab : a ^ 2 + c ^ 2 ≠ 0 := by
        intro hsq
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
        have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
        exact hall ⟨ha, hc⟩
      have h1 : a * b.repr u 0 + c * b.repr u 1 = 0 := hY1
      have h2 : c * b.repr u 0 - a * b.repr u 1 = 0 := by
        calc c * b.repr u 0 - a * b.repr u 1 = _ := by dsimp [a, c]; ring
          _ = 0 := hY2
      have h3 : a * b.repr u 2 + c * b.repr u 3 = 0 := by linarith
      have h4 : -c * b.repr u 2 + a * b.repr u 3 = 0 := by
        calc -c * b.repr u 2 + a * b.repr u 3 = _ := by dsimp [a, c]; ring
          _ = 0 := hX2
      have hr0 : b.repr u 0 = 0 :=
        (mul_eq_zero.mp (show (a ^ 2 + c ^ 2) * b.repr u 0 = 0 by
          linear_combination a * h1 + c * h2)).resolve_left hab
      have hr1 : b.repr u 1 = 0 :=
        (mul_eq_zero.mp (show (a ^ 2 + c ^ 2) * b.repr u 1 = 0 by
          linear_combination c * h1 - a * h2)).resolve_left hab
      have hr2 : b.repr u 2 = 0 :=
        (mul_eq_zero.mp (show (a ^ 2 + c ^ 2) * b.repr u 2 = 0 by
          linear_combination a * h3 - c * h4)).resolve_left hab
      have hr3 : b.repr u 3 = 0 :=
        (mul_eq_zero.mp (show (a ^ 2 + c ^ 2) * b.repr u 3 = 0 by
          linear_combination c * h3 + a * h4)).resolve_left hab
      rw [LieSubalgebra.mem_bot]
      apply b.repr.injective
      ext i
      fin_cases i <;> simp [hr0, hr1, hr2, hr3]
    have hsum := Submodule.finrank_quotient_add_finrank (lieAnnihilator ℝ L F).toSubmodule
    have hAnn0 : Module.finrank ℝ (lieAnnihilator ℝ L F).toSubmodule = 0 := by
      rw [hAnn, LieSubalgebra.bot_toSubmodule, finrank_bot]
    omega
  rw [isMDkNAlgebra_iff, isMDkAlgebra_iff, hfin]
  refine ⟨⟨inferInstance, hsolv, by decide, ?_, ?_⟩, rfl⟩
  · let F₀ : Module.Dual ℝ L := b.coord 2
    have hF₀_ne : ¬ (F₀ (b 2) = 0 ∧ F₀ (b 3) = 0) := by
      intro h
      have h1 : F₀ (b 2) = 1 := by
        change (b.repr (b 2)) 2 = 1
        rw [Module.Basis.repr_self, Finsupp.single_eq_same]
      linarith [h.1]
    exact ⟨F₀, horb_of_ne F₀ hF₀_ne⟩
  · intro F
    by_cases hall : F (b 2) = 0 ∧ F (b 3) = 0
    · left
      rw [coadjointOrbitDim_eq_zero_iff, restrictDerivedOne_eq_zero_iff]
      intro u v
      rw [dual_lie_affComplex_basis_eq b h01 h02 h03 h12 h13 h23, hall.1, hall.2]
      ring
    · right
      exact horb_of_ne F hall

/-- The $4$-dimensional real Lie algebra $\mathfrak{aff}(\mathbb{C})$ is an
$\mathrm{MD}_4(4)$-algebra (hence an $\mathrm{SMD}$-algebra). -/
theorem isMDkNAlgebra_affComplex :
    IsMDkNAlgebra ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) 4 4 := by
  let b : @Module.Basis (Fin 4) ℝ
      (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) _
      LieRing.toAddCommGroup.toAddCommMonoid LieAlgebra.toModule := affComplexBasis
  have hb0 : b 0 = affComplexX1 := affComplexBasis_zero
  have hb1 : b 1 = affComplexX2 := affComplexBasis_one
  have hb2 : b 2 = affComplexY1 := affComplexBasis_two
  have hb3 : b 3 = affComplexY2 := affComplexBasis_three
  exact isMDkNAlgebra_of_affComplex_basis b
    (by rw [hb0, hb1]; exact lie_affComplexX1_affComplexX2)
    (by rw [hb0, hb2]; exact lie_affComplexX1_affComplexY1)
    (by rw [hb0, hb3]; exact lie_affComplexX1_affComplexY2)
    (by rw [hb1, hb2, hb3]; exact lie_affComplexX2_affComplexY1)
    (by rw [hb1, hb3, hb2]; exact lie_affComplexX2_affComplexY2)
    (by rw [hb2, hb3]; exact lie_affComplexY1_affComplexY2)

theorem isSMDAlgebra_affComplex :
    IsSMDAlgebra ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) := by
  have h := ((isMDkNAlgebra_iff ℝ
    (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ))).mp isMDkNAlgebra_affComplex).1
  rw [isSMDAlgebra_iff]
  exact ⟨h.1, h.2.1, fun F ↦ (h.2.2.2.2 F).imp_right fun h4 ↦ h4.trans finrank_affComplex.symm⟩

theorem isIndecomposable_affComplex :
    IsIndecomposable ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) := by
  have h := ((isMDkNAlgebra_iff ℝ
    (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ))).mp isMDkNAlgebra_affComplex).1
  rw [← finrank_affComplex] at h
  exact h.isIndecomposable_of_finrank

private instance instIsLieAbelianOddHeisenbergZero : IsLieAbelian (OddHeisenberg ℝ 0) :=
  ⟨fun u v ↦ by
    rw [OddHeisenberg.lie_eq_smul_genZ]
    simp⟩

/-- $\mathfrak{aff}(\mathbb{R}) \oplus \mathbb{R}$ is a decomposable
$\mathrm{MD}_2(3)$-algebra. -/
theorem isDecomposable_and_isMDkNAlgebra_affReal_prod_real :
    IsDecomposable ℝ (TauCeti.LieAlgebra.AffineLine ℝ × OddHeisenberg ℝ 0) ∧
      IsMDkNAlgebra ℝ (TauCeti.LieAlgebra.AffineLine ℝ × OddHeisenberg ℝ 0) 2 3 := by
  have hMD2 := ((isMDkNAlgebra_iff ℝ (TauCeti.LieAlgebra.AffineLine ℝ)).mp isMDkNAlgebra_affReal).1
  refine ⟨isDecomposable_of_lieEquiv_prod (LieEquiv.refl (R := ℝ)), ?_⟩
  rw [isMDkNAlgebra_iff, Module.finrank_prod, finrank_affReal, OddHeisenberg.finrank_eq]
  exact ⟨hMD2.prod_of_isLieAbelian, rfl⟩

/-- $\mathfrak{aff}(\mathbb{C}) \oplus \mathbb{R}$ is a decomposable
$\mathrm{MD}_4(5)$-algebra. -/
theorem isDecomposable_and_isMDkNAlgebra_affComplex_prod_real :
    IsDecomposable ℝ
        (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) × OddHeisenberg ℝ 0) ∧
      IsMDkNAlgebra ℝ
        (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) × OddHeisenberg ℝ 0) 4 5 := by
  have hMD4 := ((isMDkNAlgebra_iff ℝ
    (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ))).mp isMDkNAlgebra_affComplex).1
  have : Module.Free ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
    Module.Free.of_equiv affComplexToFunLinearEquiv.symm
  have : Module.Finite ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
    Module.Finite.equiv affComplexToFunLinearEquiv.symm
  have : Nontrivial (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) :=
    affComplexToFunLinearEquiv.symm.injective.nontrivial
  have hfin : Module.finrank ℝ (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) = 4 :=
    finrank_affComplex
  refine ⟨isDecomposable_of_lieEquiv_prod (LieEquiv.refl (R := ℝ)), ?_⟩
  rw [isMDkNAlgebra_iff, Module.finrank_prod, hfin, OddHeisenberg.finrank_eq]
  exact ⟨hMD4.prod_of_isLieAbelian, rfl⟩

end AffineMD

end Papers.arxiv_2108_08159
