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

public import Papers.arxiv_2108_08159.SemidirectStructure

/-!
# Kirillov Rank Formula and $\langle \mathcal{S} \rangle$-Dimension Characterizations

This module formalizes the Kirillov coadjoint-orbit rank formula (Eq. (3.16)) and the
dimension, indecomposability, and automorphism characterizations for $\langle \mathcal{S} \rangle$
(Theorem 3.4, `\label{theorem2}`) on $1$-step solvable real $\mathrm{MD}_k(n)$-algebras with
$\dim_{\mathbb{R}} L^1 > n - k$ of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
*Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*
(`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard Lean axioms.

## Main declarations

- **Kirillov rank formula (Eq. (3.16), `\label{equ37}`)**:
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_two_mul_finrank_map_of_isCompl`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_two_mul_finrank_span_of_isStepSolvable_one`.
- **Dimension bounds and characterizations of $\langle \mathcal{S} \rangle$
  (Theorem 3.4, `\label{theorem2}`)**:
  `Papers.arxiv_2108_08159.le_two_mul_finrank_range_adDerivedOne`,
  `Papers.arxiv_2108_08159.finrank_range_adDerivedOne_le`,
  `Papers.arxiv_2108_08159.two_mul_finrank_range_adDerivedOne_le`,
  `Papers.arxiv_2108_08159.finrank_range_adDerivedOne_eq_iff_isIndecomposable`,
  `Papers.arxiv_2108_08159.two_mul_finrank_range_adDerivedOne_eq_iff_bijective`,
  `Papers.arxiv_2108_08159.IsMDkNAlgebra.finrank_range_adDerivedOne_bounds_and_iffs`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra Module.Dual TauCeti

/-! ### 1. Kirillov Rank Formula (Eq. (3.16)) -/

section KirillovRankSplit
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsLieAbelian (derivedSeries K L 1)]

private noncomputable def dualProdEquivOfIsCompl {U V : Submodule K L} (hUV : IsCompl U V) :
    Module.Dual K L ≃ₗ[K] (Module.Dual K ↥U × Module.Dual K ↥V) where
  toFun g := (g.comp U.subtype, g.comp V.subtype)
  invFun p := (p.1.coprod p.2).comp (Submodule.prodEquivOfIsCompl U V hUV).symm.toLinearMap
  left_inv g := LinearMap.ext fun x ↦ by
    let q := (Submodule.prodEquivOfIsCompl U V hUV).symm x
    have hq : (q.1 : L) + (q.2 : L) = x :=
      (Submodule.prodEquivOfIsCompl U V hUV).apply_symm_apply x
    change g (q.1 : L) + g (q.2 : L) = g x
    rw [← map_add, hq]
  right_inv p := Prod.ext
    (LinearMap.ext fun u ↦ by
      have hu : (Submodule.prodEquivOfIsCompl U V hUV).symm (u : L) = (u, 0) :=
        (Submodule.prodEquivOfIsCompl U V hUV).symm_apply_eq.mpr (by simp)
      change (p.1.coprod p.2) ((Submodule.prodEquivOfIsCompl U V hUV).symm (u : L)) = p.1 u
      rw [hu, LinearMap.coprod_apply, map_zero, add_zero])
    (LinearMap.ext fun v ↦ by
      have hv : (Submodule.prodEquivOfIsCompl U V hUV).symm (v : L) = (0, v) :=
        (Submodule.prodEquivOfIsCompl U V hUV).symm_apply_eq.mpr (by simp)
      change (p.1.coprod p.2) ((Submodule.prodEquivOfIsCompl U V hUV).symm (v : L)) = p.2 v
      rw [hv, LinearMap.coprod_apply, map_zero, zero_add])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When a finite-dimensional Lie algebra $L$ over $K$ has abelian derived ideal $L^1$ and admits a
complementary abelian Lie subalgebra $A \le L$, the coadjoint orbit dimension of every $F \in L^*$
equals $2 \dim_K \{F|_{L^1} \circ f \mid f \in \langle \mathcal{S} \rangle\}$. -/
theorem coadjointOrbitDim_eq_two_mul_finrank_map_of_isCompl {A : LieSubalgebra K L}
    [IsLieAbelian ↥A] (F : Module.Dual K L)
    (hCompl : IsCompl (derivedSeries K L 1).toSubmodule A.toSubmodule) :
    coadjointOrbitDim F =
      2 * Module.finrank K
        ((LinearMap.range (adDerivedOneHom K L)).map
          (LinearMap.llcomp K (derivedSeries K L 1)
            (derivedSeries K L 1) K (restrictDerivedOne F))) := by
  let I₁ := derivedSeries K L 1
  let eSum : (↥I₁ × ↥A) ≃ₗ[K] L := Submodule.prodEquivOfIsCompl I₁.toSubmodule A.toSubmodule hCompl
  let eDual := dualProdEquivOfIsCompl hCompl
  let θ : ↥A →ₗ[K] Module.End K I₁ := (adDerivedOneHom K L).comp A.toSubmodule.subtype
  let L_F : Module.End K I₁ →ₗ[K] Module.Dual K I₁ :=
    LinearMap.llcomp K I₁ I₁ K (restrictDerivedOne F)
  let Φ : ↥A →ₗ[K] Module.Dual K I₁ := L_F.comp θ
  have hW_eq : (LinearMap.range (adDerivedOneHom K L)).map L_F = LinearMap.range Φ := by
    rw [range_adDerivedOneHom_eq_range_comp_of_isCompl hCompl]
    exact (LinearMap.range_comp θ L_F).symm
  let Ψ : (↥I₁ × ↥A) →ₗ[K] (Module.Dual K ↥I₁ × Module.Dual K ↥A) :=
    eDual.toLinearMap ∘ₗ F.kirillovForm ∘ₗ eSum.toLinearMap
  have hΨ_eq : Ψ = (Φ.prodMap (-Φ.flip)) ∘ₗ (LinearEquiv.prodComm K ↥I₁ ↥A).toLinearMap :=
    LinearMap.ext fun ⟨z, a⟩ ↦ Prod.ext
      (LinearMap.ext fun z' ↦ by
        change F.kirillovForm ((z : L) + (a : L)) (z' : L) = Φ a z'
        rw [map_add, LinearMap.add_apply, kirillovForm_apply, kirillovForm_apply,
          LieIdeal.lie_eq_zero_of_mem z.2 z'.2, map_zero, zero_add]
        rfl)
      (LinearMap.ext fun a' ↦ by
        change F.kirillovForm ((z : L) + (a : L)) (a' : L) = -Φ a' z
        have haa' : ⁅(a : L), (a' : L)⁆ = 0 := by
          change ((⁅a, a'⁆ : ↥A) : L) = 0
          rw [trivial_lie_zero, ZeroMemClass.coe_zero]
        rw [map_add, LinearMap.add_apply, kirillovForm_apply, kirillovForm_apply, haa', map_zero,
          add_zero, ← lie_skew (z : L) (a' : L), map_neg]
        rfl)
  have hrange_Ψ : LinearMap.range Ψ = (LinearMap.range Φ).prod (LinearMap.range Φ.flip) := by
    rw [hΨ_eq, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      LinearMap.range_prodMap, LinearMap.range_neg]
  have hflip_eq : LinearMap.range Φ.flip = LinearMap.range Φ.dualMap := by
    change LinearMap.range (Φ.dualMap.comp (Module.evalEquiv K ↥I₁).toLinearMap) = _
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have hdim_Ψ : Module.finrank K (LinearMap.range Ψ) = coadjointOrbitDim F := by
    rw [coadjointOrbitDim_eq_finrank_range_kirillovForm]
    have hr1 : LinearMap.range (F.kirillovForm ∘ₗ eSum.toLinearMap) =
        LinearMap.range F.kirillovForm :=
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    have hr2 : LinearMap.range Ψ =
        (LinearMap.range (F.kirillovForm ∘ₗ eSum.toLinearMap)).map eDual.toLinearMap :=
      LinearMap.range_comp _ _
    rw [hr2, hr1, LinearEquiv.finrank_map_eq]
  have : Module.Finite K ↥(LinearMap.range Φ) := Module.Finite.range Φ
  have : Module.Finite K ↥(LinearMap.range Φ.flip) := Module.Finite.range Φ.flip
  have : Module.Free K ↥(LinearMap.range Φ) := Module.Free.of_divisionRing K ↥(LinearMap.range Φ)
  have : Module.Free K ↥(LinearMap.range Φ.flip) :=
    Module.Free.of_divisionRing K ↥(LinearMap.range Φ.flip)
  rw [← hdim_Ψ, hW_eq, hrange_Ψ,
    ((LinearMap.range Φ).prodEquiv (LinearMap.range Φ.flip)).finrank_eq, Module.finrank_prod,
    hflip_eq, LinearMap.finrank_range_dualMap_eq_finrank_range, two_mul]

end KirillovRankSplit

/-! ### 2. Dimension Bounds and Characterizations of $\langle \mathcal{S} \rangle$ (Theorem 3.4) -/

section StructureTheoremTwo

private theorem lie_mem_derivedSeries_one' {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- For any $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$ and any $F \in L^*$, the coadjoint orbit dimension of $F$ equals
$2 \dim_{\mathbb{R}} \{F|_{L^1} \circ f \mid f \in \langle \mathcal{S} \rangle\}$. -/
theorem coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) (F : Module.Dual ℝ L) :
    coadjointOrbitDim F =
      2 * Module.finrank ℝ
        ((LinearMap.range (adDerivedOneHom ℝ L)).map
          (LinearMap.llcomp ℝ (derivedSeries ℝ L 1)
            (derivedSeries ℝ L 1) ℝ (restrictDerivedOne F))) := by
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp ((isMDkNAlgebra_iff ℝ L).mp hMDn).1).1
  have : IsLieAbelian (derivedSeries ℝ L 1) := ((isStepSolvable_iff ℝ L).mp hstep).2.2
  obtain ⟨A, habA, hCompl, -⟩ :=
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim
  exact coadjointOrbitDim_eq_two_mul_finrank_map_of_isCompl F hCompl

/-- Span formulation of `coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one`: for any
$1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with $n - k < \dim_{\mathbb{R}} L^1$ and any
$F \in L^*$, $\dim \Omega_F = 2 \dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}
\{F|_{L^1} \circ f \mid f \in \mathrm{span}_{\mathbb{R}} \{\mathrm{ad}^1_x : x \in L\}\}$. -/
theorem coadjointOrbitDim_eq_two_mul_finrank_span_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) (F : Module.Dual ℝ L) :
    coadjointOrbitDim F =
      2 * Module.finrank ℝ
        (Submodule.span ℝ
          {ψ : Module.Dual ℝ (derivedSeries ℝ L 1) |
            ∃ f ∈ Submodule.span ℝ (Set.range (adDerivedOne ℝ L)),
              ψ = (restrictDerivedOne F).comp f}) := by
  rw [coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one hstep hMDn hdim F,
    span_range_adDerivedOne]
  let W := LinearMap.range (adDerivedOneHom ℝ L)
  have hset : {ψ : Module.Dual ℝ (derivedSeries ℝ L 1) |
      ∃ f ∈ W, ψ = (restrictDerivedOne F).comp f} =
      (W.map (LinearMap.llcomp ℝ (derivedSeries ℝ L 1) (derivedSeries ℝ L 1) ℝ
        (restrictDerivedOne F)) : Set (Module.Dual ℝ (derivedSeries ℝ L 1))) := by
    ext ψ
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩, fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩⟩
  rw [hset, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

/-- Lower bound $k \le 2r$ on $r = \dim_{\mathbb{R}} \langle \mathcal{S} \rangle$ for a $1$-step
solvable real $\mathrm{MD}_k(n)$-algebra $L$ with $n - k < \dim_{\mathbb{R}} L^1$. -/
theorem le_two_mul_finrank_range_adDerivedOne
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    k ≤ 2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) := by
  have hMDk := ((isMDkNAlgebra_iff ℝ L).mp hMDn).1
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  obtain ⟨F, rfl⟩ := ((isMDkAlgebra_iff ℝ L).mp hMDk).2.2.2.1
  rw [coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one hstep hMDn hdim F]
  let S := LinearMap.range (adDerivedOneHom ℝ L)
  let g : Module.End ℝ (derivedSeries ℝ L 1) →ₗ[ℝ] Module.Dual ℝ (derivedSeries ℝ L 1) :=
    LinearMap.llcomp ℝ (derivedSeries ℝ L 1) (derivedSeries ℝ L 1) ℝ (restrictDerivedOne F)
  have hmap : S.map g = LinearMap.range (g.comp S.subtype) := by ext ψ; simp
  rw [show (LinearMap.range (adDerivedOneHom ℝ L)).map g = LinearMap.range (g.comp S.subtype) from
    hmap]
  exact Nat.mul_le_mul_left 2 (LinearMap.finrank_range_le (g.comp S.subtype))

/-- Upper bound $r \le n - m$ on $r = \dim_{\mathbb{R}} \langle \mathcal{S} \rangle$ and
$m = \dim_{\mathbb{R}} L^1$ for a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$. -/
theorem finrank_range_adDerivedOne_le
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) ≤
      n - Module.finrank ℝ (derivedSeries ℝ L 1) := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  have : IsLieAbelian (derivedSeries ℝ L 1) := ((isStepSolvable_iff ℝ L).mp hstep).2.2
  obtain ⟨A, -, hCompl, -⟩ :=
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim
  rw [range_adDerivedOneHom_eq_range_comp_of_isCompl hCompl]
  have hle : Module.finrank ℝ
      (LinearMap.range ((adDerivedOneHom ℝ L).comp A.toSubmodule.subtype)) ≤
      Module.finrank ℝ ↥A :=
    LinearMap.finrank_range_le ((adDerivedOneHom ℝ L).comp A.toSubmodule.subtype)
  have hsum : Module.finrank ℝ (derivedSeries ℝ L 1) + Module.finrank ℝ ↥A = n := by
    rw [← hn, ← (Submodule.prodEquivOfIsCompl (derivedSeries ℝ L 1).toSubmodule A.toSubmodule
      hCompl).finrank_eq, Module.finrank_prod]
    rfl
  omega

/-- Doubled upper bound $2r \le 2(n - m)$ on $r = \dim_{\mathbb{R}} \langle \mathcal{S} \rangle$ and
$m = \dim_{\mathbb{R}} L^1$ for a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$. -/
theorem two_mul_finrank_range_adDerivedOne_le
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) ≤
      2 * (n - Module.finrank ℝ (derivedSeries ℝ L 1)) :=
  Nat.mul_le_mul_left 2 (finrank_range_adDerivedOne_le hstep hMDn hdim)

private theorem isCompl_ker_dual_span_singleton {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {φ : Module.Dual K V} {v : V} (hφv : φ v ≠ 0) :
    IsCompl (LinearMap.ker φ) (K ∙ v) := by
  refine ⟨Submodule.disjoint_def.mpr fun u hu_ker hu_span ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_span
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hu_ker
    rcases mul_eq_zero.mp hu_ker with rfl | h0
    · exact zero_smul K v
    · exact absurd h0 hφv
  · let c : K := φ x * (φ v)⁻¹
    have hx_ker : x - c • v ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hφv, sub_self]
    have hdecomp : x = (x - c • v) + c • v := (sub_add_cancel x (c • v)).symm
    rw [hdecomp]
    exact Submodule.add_mem_sup hx_ker (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private theorem derivedSeries_one_le_of_isCompl_of_isLieAbelian {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {P Q : LieIdeal R L}
    (hPQ : IsCompl P.toSubmodule Q.toSubmodule) [IsLieAbelian ↥Q] :
    derivedSeries R L 1 ≤ P := by
  have hQcen : Q ≤ center R L := le_center_of_isCompl_of_isLieAbelian hPQ
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, -, y, -, rfl⟩
  have hx : x ∈ P.toSubmodule ⊔ Q.toSubmodule := hPQ.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
  have hqy : ⁅q, y⁆ = 0 := by
    rw [← lie_skew q y, (LieModule.mem_maxTrivSubmodule R L L q).mp (hQcen hq) y, neg_zero]
  rw [add_lie, hqy, add_zero, ← lie_skew p y]
  exact P.neg_mem (P.lie_mem hp)

/-- For a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$, the dimension $r = \dim_{\mathbb{R}} \langle \mathcal{S} \rangle$
equals $n - \dim_{\mathbb{R}} L^1$ if and only if $L$ is indecomposable. -/
theorem finrank_range_adDerivedOne_eq_iff_isIndecomposable
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) =
      n - Module.finrank ℝ (derivedSeries ℝ L 1) ↔ IsIndecomposable ℝ L := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  have hk_pos : 0 < k := ((isMDkAlgebra_iff ℝ L).mp hMDk).2.2.1
  have hI₁_ne : derivedSeries ℝ L 1 ≠ ⊥ := ((isStepSolvable_iff ℝ L).mp hstep).2.1
  have : IsLieAbelian (derivedSeries ℝ L 1) := ((isStepSolvable_iff ℝ L).mp hstep).2.2
  have hntL : Nontrivial L :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le hk_pos hMDk.le_finrank)
  obtain ⟨A, habA, hCompl, -⟩ :=
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim
  let I₁ := derivedSeries ℝ L 1
  let θ : ↥A →ₗ[ℝ] Module.End ℝ I₁ := (adDerivedOneHom ℝ L).comp A.toSubmodule.subtype
  have hrange : LinearMap.range (adDerivedOneHom ℝ L) = LinearMap.range θ :=
    range_adDerivedOneHom_eq_range_comp_of_isCompl hCompl
  have hsumA : Module.finrank ℝ I₁ + Module.finrank ℝ ↥A = n := by
    rw [← hn, ← (Submodule.prodEquivOfIsCompl I₁.toSubmodule A.toSubmodule hCompl).finrank_eq,
      Module.finrank_prod]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker θ
  have heq_ker : (Module.finrank ℝ (LinearMap.range θ) = n - Module.finrank ℝ I₁) ↔
      LinearMap.ker θ = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  rw [hrange, heq_ker, isIndecomposable_iff ℝ L, and_iff_right hntL, ← not_iff_not,
    Classical.not_not]
  constructor
  · intro hker_ne
    obtain ⟨a₀, ha₀_ker, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let v : L := (a₀ : L)
    have hv_ne : v ≠ 0 := fun h0 ↦ ha₀_ne (Subtype.ext h0)
    have hv_not_I₁ : v ∉ I₁.toSubmodule := fun hvI ↦
      hv_ne (Submodule.disjoint_def.mp hCompl.disjoint v hvI a₀.2)
    have hv_cen : ∀ x : L, ⁅x, v⁆ = 0 := fun x ↦ by
      have hx : x ∈ I₁.toSubmodule ⊔ A.toSubmodule := hCompl.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨z, hz, a, ha, rfl⟩ := Submodule.mem_sup.mp hx
      have hzv : ⁅z, v⁆ = 0 := by
        rw [← lie_skew z v]
        have hθ0 : θ a₀ ⟨z, hz⟩ = 0 := by rw [LinearMap.mem_ker.mp ha₀_ker, LinearMap.zero_apply]
        exact neg_eq_zero.mpr (congrArg Subtype.val hθ0)
      have hav : ⁅a, v⁆ = 0 := by
        change ((⁅(⟨a, ha⟩ : ↥A), a₀⁆ : ↥A) : L) = 0
        rw [trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [add_lie, hzv, hav, add_zero]
    obtain ⟨φ, hφv, hφmap⟩ :=
      I₁.toSubmodule.exists_dual_map_eq_bot_of_notMem hv_not_I₁ inferInstance
    have hI₁_le_ker : I₁.toSubmodule ≤ LinearMap.ker φ := fun z hz ↦
      (Submodule.mem_bot ℝ).mp (hφmap ▸ Submodule.mem_map_of_mem hz)
    let I_id : LieIdeal ℝ L :=
      { LinearMap.ker φ with
        lie_mem := fun {x y} _ ↦ hI₁_le_ker (lie_mem_derivedSeries_one' x y) }
    let J_id : LieIdeal ℝ L :=
      { (ℝ ∙ v) with
        lie_mem := fun {x y} hy ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [lie_smul, hv_cen x, smul_zero]
          exact Submodule.zero_mem _ }
    have hI_ne : I_id ≠ ⊥ := fun hbot ↦ hI₁_ne <| le_bot_iff.mp <| by
      rw [← LieSubmodule.toSubmodule_le_toSubmodule]
      exact hI₁_le_ker.trans (congrArg LieSubmodule.toSubmodule hbot).le
    have hJ_ne : J_id ≠ ⊥ := by
      intro hbot
      have hvJ : v ∈ J_id := Submodule.mem_span_singleton_self v
      rw [hbot, LieSubmodule.mem_bot] at hvJ
      exact hv_ne hvJ
    exact (isDecomposable_iff ℝ L).mpr
      ⟨I_id, J_id, hI_ne, hJ_ne, isCompl_ker_dual_span_singleton hφv⟩
  · intro hdec
    obtain ⟨P, Q, hPQ, -, -, hntQ, -, habQ⟩ :=
      isDecomposable_and_isMDkAlgebra_iff.mp ⟨hdec, hMDk⟩
    obtain ⟨q, hq_ne⟩ := exists_ne (0 : ↥Q)
    have hqL_ne : (q : L) ≠ 0 := fun h0 ↦ hq_ne (Subtype.ext h0)
    have hQcen : Q ≤ center ℝ L := le_center_of_isCompl_of_isLieAbelian hPQ
    have hI₁_le_P : I₁ ≤ P := derivedSeries_one_le_of_isCompl_of_isLieAbelian hPQ
    have hq_not_I₁ : (q : L) ∉ I₁ := fun hqI ↦
      hqL_ne (Submodule.disjoint_def.mp hPQ.disjoint (q : L) (hI₁_le_P hqI) q.2)
    have hq_mem : (q : L) ∈ I₁.toSubmodule ⊔ A.toSubmodule :=
      hCompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, a, ha, hza⟩ := Submodule.mem_sup.mp hq_mem
    have ha_ne : (⟨a, ha⟩ : ↥A) ≠ 0 := by
      intro ha0
      have ha0' : a = 0 := congrArg Subtype.val ha0
      rw [ha0', add_zero] at hza
      exact hq_not_I₁ (hza ▸ hz)
    have ha_ker : (⟨a, ha⟩ : ↥A) ∈ LinearMap.ker θ := by
      rw [LinearMap.mem_ker]
      have ha_eq : a = (q : L) - z := eq_sub_of_add_eq' hza
      change adDerivedOneHom ℝ L a = 0
      rw [ha_eq, map_sub, adDerivedOneHom_apply, adDerivedOneHom_apply,
        adDerivedOne_eq_zero_of_mem hz, sub_zero]
      ext w
      change ⁅(q : L), (w : L)⁆ = 0
      rw [← lie_skew (q : L) (w : L),
        (LieModule.mem_maxTrivSubmodule ℝ L L (q : L)).mp (hQcen q.2) (w : L), neg_zero]
    rw [← Ne]
    intro hbot
    rw [hbot, Submodule.mem_bot] at ha_ker
    exact ha_ne ha_ker

/-- For a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$, $2 \dim_{\mathbb{R}} \langle \mathcal{S} \rangle = k$ if and only
if every nonzero operator in $\langle \mathcal{S} \rangle$ is a linear automorphism of $L^1$. -/
theorem two_mul_finrank_range_adDerivedOne_eq_iff_bijective
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) = k ↔
      ∀ f ∈ LinearMap.range (adDerivedOneHom ℝ L),
        f ≠ 0 → Function.Bijective f := by
  have hMDk := ((isMDkNAlgebra_iff ℝ L).mp hMDn).1
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  have hk_pos : 0 < k := ((isMDkAlgebra_iff ℝ L).mp hMDk).2.2.1
  let I₁ := derivedSeries ℝ L 1
  let S := LinearMap.range (adDerivedOneHom ℝ L)
  constructor
  · intro h2r f hf_mem hf_ne
    by_contra hnot_bij
    have hnot_surj : ¬ Function.Surjective f :=
      fun hsurj ↦ hnot_bij ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hrange_ne : LinearMap.range f ≠ ⊤ := mt LinearMap.range_eq_top.mp hnot_surj
    obtain ⟨w₀, -, hw₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hrange_ne)
    obtain ⟨φ, hφw₀, hφmap⟩ :=
      (LinearMap.range f).exists_dual_map_eq_bot_of_notMem hw₀ inferInstance
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hφw₀ (by rw [h0, LinearMap.zero_apply])
    have hφf : φ.comp f = 0 := LinearMap.ext fun z ↦
      (Submodule.mem_bot ℝ).mp (hφmap ▸ Submodule.mem_map_of_mem ⟨z, rfl⟩)
    obtain ⟨F, hFres⟩ := restrictDerivedOne_surjective φ
    have hFk : coadjointOrbitDim F = k :=
      hMDk.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero (hFres ▸ hφ_ne)
    let L_φ : ↥S →ₗ[ℝ] Module.Dual ℝ I₁ := (LinearMap.llcomp ℝ I₁ I₁ ℝ φ).comp S.subtype
    have hmap_eq : (LinearMap.range (adDerivedOneHom ℝ L)).map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) =
        LinearMap.range L_φ := by
      change S.map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) = LinearMap.range L_φ
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have horb := coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one hstep hMDn hdim F
    rw [hFk, hFres, hmap_eq] at horb
    have hrn : Module.finrank ℝ (LinearMap.range L_φ) + Module.finrank ℝ (LinearMap.ker L_φ) =
        Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) :=
      LinearMap.finrank_range_add_finrank_ker L_φ
    rw [← hrn, horb] at h2r
    have hker_zero : Module.finrank ℝ (LinearMap.ker L_φ) = 0 :=
      Nat.add_left_cancel ((Nat.mul_left_cancel Nat.two_pos h2r).trans (Nat.add_zero _).symm)
    have hker_bot : LinearMap.ker L_φ = ⊥ := Submodule.finrank_eq_zero.mp hker_zero
    have hf_ker : (⟨f, hf_mem⟩ : ↥S) ∈ LinearMap.ker L_φ := LinearMap.mem_ker.mpr hφf
    rw [hker_bot, Submodule.mem_bot] at hf_ker
    exact hf_ne (congrArg Subtype.val hf_ker)
  · intro hall
    obtain ⟨F, hFk⟩ := ((isMDkAlgebra_iff ℝ L).mp hMDk).2.2.2.1
    have hF_ne : restrictDerivedOne F ≠ 0 := (coadjointOrbitDim_pos_iff F).mp (hFk ▸ hk_pos)
    let φ := restrictDerivedOne F
    let L_φ : ↥S →ₗ[ℝ] Module.Dual ℝ I₁ := (LinearMap.llcomp ℝ I₁ I₁ ℝ φ).comp S.subtype
    have hmap_eq : (LinearMap.range (adDerivedOneHom ℝ L)).map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) =
        LinearMap.range L_φ := by
      change S.map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) = LinearMap.range L_φ
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hLφ_inj : Function.Injective L_φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨f, hf_mem⟩ hφf
      by_contra hne
      have hf_ne : f ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      have hf_surj : Function.Surjective f := (hall f hf_mem hf_ne).2
      apply hF_ne
      ext w
      obtain ⟨z, rfl⟩ := hf_surj w
      exact LinearMap.congr_fun hφf z
    have horb := coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one hstep hMDn hdim F
    rw [hFk, hmap_eq, LinearMap.finrank_range_of_inj hLφ_inj] at horb
    exact horb.symm

/-- Combined dimension bounds, indecomposability criterion, and automorphism criterion for
$\langle \mathcal{S} \rangle = \mathrm{Im}(x \mapsto \mathrm{ad}^1_x)$ on a $1$-step solvable real
$\mathrm{MD}_k(n)$-algebra $L$ with $n - k < \dim_{\mathbb{R}} L^1$. -/
theorem IsMDkNAlgebra.finrank_range_adDerivedOne_bounds_and_iffs
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hMDn : IsMDkNAlgebra ℝ L k n) (hstep : IsStepSolvable ℝ L 1)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    (k ≤ 2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) ∧
      2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) ≤
        2 * (n - Module.finrank ℝ (derivedSeries ℝ L 1))) ∧
      (Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) =
          n - Module.finrank ℝ (derivedSeries ℝ L 1) ↔
        IsIndecomposable ℝ L) ∧
      (2 * Module.finrank ℝ (LinearMap.range (adDerivedOneHom ℝ L)) = k ↔
        ∀ f ∈ LinearMap.range (adDerivedOneHom ℝ L), f ≠ 0 → Function.Bijective f) :=
  ⟨⟨le_two_mul_finrank_range_adDerivedOne hstep hMDn hdim,
      two_mul_finrank_range_adDerivedOne_le hstep hMDn hdim⟩,
    finrank_range_adDerivedOne_eq_iff_isIndecomposable hstep hMDn hdim,
    two_mul_finrank_range_adDerivedOne_eq_iff_bijective hstep hMDn hdim⟩

end StructureTheoremTwo

end Papers.arxiv_2108_08159
