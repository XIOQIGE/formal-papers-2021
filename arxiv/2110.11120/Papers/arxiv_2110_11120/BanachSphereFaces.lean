module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.Zorn

/-!
# Maximal Convex Subsets and Faces of Banach Unit Balls (`arXiv:2110.11120`, Section 3)

Self-contained proofs (under standard Lean axioms) of the general Banach-space facial lemmas
invoked in Section 3 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021), *Exploring new
solutions to Tingley's problem for function algebras* (`arXiv:2110.11120`):

1. **Eidelheit–Tanaka equivalence** (`[Tan2016Mn, Lemma 3.3]`): maximal convex subsets of the unit
   sphere `S(E)` coincide with maximal proper (norm-closed) faces of the closed unit ball `B_E`.
2. **Cheng–Dong–Tanaka invariance** (`Proposition \ref{p faces ChengDong11}`,
   `[ChenDong2011, Lemma 5.1]`, `[Tanaka2014, Lemma 3.5]`): any surjective isometry
   `Δ : S(E) ≃ᵢ S(F)` preserves maximal convex subsets of the unit sphere and maximal proper
   norm-closed faces of the closed unit ball.
3. **Mori's antipodal face identity** (`[Mori2017, Proposition 2.3(a)]`): for every maximal
   convex subset `M` of `S(E)` (equivalently, every maximal proper face of `B_E`),
   `Δ(-M) = -Δ(M)`.
-/

public section

namespace Papers.arxiv_2110_11120

open scoped Pointwise

section FacialStructure

private lemma scale_norm_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : ‖x‖ ≠ 0) : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hx]

private lemma sphere_dist_eq {E : Type*} [SeminormedAddCommGroup E]
    (u v : Metric.sphere (0 : E) 1) : dist u v = ‖(u : E) - (v : E)‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

/-- A subset `M` of a real normed space `E` is a *maximal convex subset of the unit sphere* if it
is maximal among convex subsets of `Metric.sphere (0 : E) 1`. -/
def IsMaximalConvexSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) : Prop :=
  Maximal (fun S : Set E ↦ S ⊆ Metric.sphere (0 : E) 1 ∧ Convex ℝ S) M

lemma isMaximalConvexSphere_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) :
    IsMaximalConvexSphere E M ↔
      Maximal (fun S : Set E ↦ S ⊆ Metric.sphere (0 : E) 1 ∧ Convex ℝ S) M :=
  Iff.rfl

/-- A subset `F` of a real normed space `E` is a *maximal proper norm-closed face* of the closed
unit ball `Metric.closedBall (0 : E) 1`. -/
def IsMaximalClosedProperFace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Set E) : Prop :=
  Maximal (fun S : Set E ↦
    IsFaceOf (Metric.closedBall (0 : E) 1) S ∧ IsClosed S ∧ S ≠ Metric.closedBall (0 : E) 1) F

lemma isMaximalClosedProperFace_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Set E) :
    IsMaximalClosedProperFace E F ↔
      Maximal (fun S : Set E ↦
        IsFaceOf (Metric.closedBall (0 : E) 1) S ∧ IsClosed S ∧ S ≠ Metric.closedBall (0 : E) 1)
        F :=
  Iff.rfl

/-- Image of a subset `S ⊆ E` under a sphere map `Δ : S(E) ≃ᵢ S(F)`, collecting `Δ(u)` for
`u ∈ S(E) ∩ S`. -/
def sphereImg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) (S : Set E) : Set F :=
  {y : F | ∃ u : Metric.sphere (0 : E) 1, (u : E) ∈ S ∧ (Δ u : F) = y}

@[simp]
theorem mem_sphereImg_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1} {S : Set E} {y : F} :
    y ∈ sphereImg Δ S ↔ ∃ u : Metric.sphere (0 : E) 1, (u : E) ∈ S ∧ (Δ u : F) = y :=
  Iff.rfl

theorem sphereImg_subset_sphere {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) (S : Set E) :
    sphereImg Δ S ⊆ Metric.sphere (0 : F) 1 := by
  rintro y ⟨u, _, rfl⟩; exact (Δ u).2

theorem sphereImg_apply_mem {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {S : Set E}
    {u : Metric.sphere (0 : E) 1} (hu : (u : E) ∈ S) :
    (Δ u : F) ∈ sphereImg Δ S :=
  ⟨u, hu, rfl⟩

theorem sphereImg_mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) :
    sphereImg Δ S₁ ⊆ sphereImg Δ S₂ :=
  fun _ ⟨u, hu, hy⟩ ↦ ⟨u, h hu, hy⟩

theorem sphereImg_symm_sphereImg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {S : Set E}
    (hS : S ⊆ Metric.sphere (0 : E) 1) :
    sphereImg Δ.symm (sphereImg Δ S) = S := by
  ext x; constructor
  · rintro ⟨v, ⟨u, hu, huv⟩, rfl⟩
    have hv : v = Δ u := Subtype.ext huv.symm
    simpa [hv] using hu
  · intro hx
    let u : Metric.sphere (0 : E) 1 := ⟨x, hS hx⟩
    exact ⟨Δ u, ⟨u, hx, rfl⟩, by simp [u]⟩

theorem sphereImg_nonempty {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {S : Set E}
    (hS : S ⊆ Metric.sphere (0 : E) 1) (hne : S.Nonempty) :
    (sphereImg Δ S).Nonempty := by
  obtain ⟨x, hx⟩ := hne; exact ⟨(Δ ⟨x, hS hx⟩ : F), ⟨⟨x, hS hx⟩, hx, rfl⟩⟩

/-! ### 1. Eidelheit–Tanaka correspondence between maximal convex sets and maximal faces -/

/-- Any proper face of the closed unit ball `Metric.closedBall (0 : E) 1` is contained in the unit
sphere `Metric.sphere (0 : E) 1`. -/
theorem isFaceOf_closedBall_subset_sphere_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} (hF : IsFaceOf (Metric.closedBall (0 : E) 1) F)
    (hne : F ≠ Metric.closedBall (0 : E) 1) :
    F ⊆ Metric.sphere (0 : E) 1 := by
  obtain ⟨hF_sub, _, hF_face⟩ := (isFaceOf_def _ _).mp hF
  have h0_not : (0 : E) ∉ F := by
    intro h0F; apply hne; refine Set.Subset.antisymm hF_sub fun y hy ↦ ?_
    have hmy : -y ∈ Metric.closedBall (0 : E) 1 := by
      simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hy
    have hmid : (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • (-y) = 0 := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← smul_add, add_neg_cancel, smul_zero]
    exact (hF_face hy hmy (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by rwa [hmid])).1
  intro x hxF; rw [mem_sphere_zero_iff_norm]
  have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_sub hxF)
  by_contra hx_ne
  have hx_lt : ‖x‖ < 1 := lt_of_le_of_ne hx_le hx_ne
  have hx_ne0 : x ≠ 0 := fun h0 ↦ h0_not (h0 ▸ hxF)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne0
  let u : E := (‖x‖⁻¹ : ℝ) • x
  have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) 1 := by simp
  have hcomb : (1 - ‖x‖) • (0 : E) + ‖x‖ • u = x := by
    rw [smul_zero, zero_add]; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  exact h0_not (hF_face h0_mem hu_mem hx_pos hx_lt (by rwa [hcomb])).1

/-- Eidelheit / geometric Hahn–Banach separation (`[Tan2016Mn, Lemma 3.3]`): every nonempty
convex subset `C` of `Metric.sphere (0 : E) 1` is supported by a unit-norm functional
`ψ : StrongDual ℝ E`. -/
theorem convex_unitSphere_exists_supporting_functional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC_sub : C ⊆ Metric.sphere (0 : E) 1)
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    ∃ ψ : StrongDual ℝ E, ‖ψ‖ = 1 ∧ C ⊆ {x ∈ Metric.closedBall (0 : E) 1 | ψ x = 1} := by
  have hdisj : Disjoint (Metric.ball (0 : E) 1) C := by
    rw [Set.disjoint_left]; intro x hx1 hxC
    have hx2 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hC_sub hxC)
    have hx1' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx1
    linarith
  obtain ⟨f, u, hf_lt, hf_ge⟩ :=
    geometric_hahn_banach_open (convex_ball (0 : E) 1) Metric.isOpen_ball hC_conv hdisj
  have hu_pos : 0 < u := by simpa using hf_lt 0 (Metric.mem_ball_self zero_lt_one)
  have hf_le_u : ∀ x : E, ‖x‖ ≤ 1 → f x ≤ u := by
    intro x hx; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht0, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 - t ≤ ε / (‖f‖ + 1) := by
      let δ := min (1 / 2) (ε / (‖f‖ + 1))
      refine ⟨1 - δ, by linarith [min_le_left (1 / 2 : ℝ) (ε / (‖f‖ + 1))], ?_, ?_⟩
      · have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        linarith
      · simp only [δ, sub_sub_cancel]; exact min_le_right _ _
    have htx : t • x ∈ Metric.ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      calc t * ‖x‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hx ht0.le
        _ < 1 := by linarith
    have hft := hf_lt (t • x) htx
    rw [map_smul, smul_eq_mul] at hft
    have hfx_le : f x ≤ ‖f‖ :=
      (le_abs_self (f x)).trans ((f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg f) hx))
    have h1tfx : (1 - t) * f x ≤ ε := by
      calc (1 - t) * f x ≤ (1 - t) * (‖f‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith [ht1.1])
        _ ≤ (ε / (‖f‖ + 1)) * (‖f‖ + 1) := mul_le_mul_of_nonneg_right ht1.2 (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hf_norm_le : ‖f‖ ≤ u := f.opNorm_le_bound hu_pos.le fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 := hf_le_u ((‖x‖⁻¹ : ℝ) • x) (scale_norm_le_one x hpos.ne')
      have h2 := hf_le_u (-((‖x‖⁻¹ : ℝ) • x))
        (by simpa [norm_neg] using scale_norm_le_one x hpos.ne')
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos] at h1
      have h2' : ‖x‖⁻¹ * (-f x) ≤ u := by
        simpa [map_neg, map_smul, smul_eq_mul, mul_neg] using h2
      rw [inv_mul_le_iff₀ hpos] at h2'
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨b₀, hb₀C⟩ := hC_ne
  have hb₀_norm : ‖b₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hC_sub hb₀C)
  have hu_le_f : u ≤ ‖f‖ := (hf_ge b₀ hb₀C).trans
    ((le_abs_self (f b₀)).trans ((f.le_opNorm b₀).trans (by rw [hb₀_norm, mul_one])))
  have hf_norm : ‖f‖ = u := le_antisymm hf_norm_le hu_le_f
  let ψ : StrongDual ℝ E := u⁻¹ • f
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), hf_norm,
      inv_mul_cancel₀ hu_pos.ne']
  refine ⟨ψ, hψ_norm, fun x hxC ↦ ⟨mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp
    (hC_sub hxC)).le, ?_⟩⟩
  have h1 : 1 ≤ ψ x := by
    change u⁻¹ * f x ≥ 1
    rw [← inv_mul_cancel₀ hu_pos.ne']; exact mul_le_mul_of_nonneg_left (hf_ge x hxC)
      (inv_pos.mpr hu_pos).le
  have h2 : ψ x ≤ 1 := (le_abs_self (ψ x)).trans ((ψ.le_opNorm x).trans (by
    rw [hψ_norm, one_mul, mem_sphere_zero_iff_norm.mp (hC_sub hxC)]))
  exact le_antisymm h2 h1

private lemma exposedFace_properties {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : StrongDual ℝ E} (hψ : ‖ψ‖ = 1) :
    let F : Set E := {x ∈ Metric.closedBall (0 : E) 1 | ψ x = 1}
    F ⊆ Metric.sphere (0 : E) 1 ∧ IsFaceOf (Metric.closedBall (0 : E) 1) F ∧
      IsClosed F ∧ F ≠ Metric.closedBall (0 : E) 1 := by
  intro F; have hsub : F ⊆ Metric.sphere (0 : E) 1 := by
    rintro x ⟨hxB, hx1⟩; rw [mem_sphere_zero_iff_norm]
    have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxB
    have h1_le : 1 ≤ ‖x‖ := by
      have h := ψ.le_opNorm x; rw [hx1, norm_one, hψ, one_mul] at h; exact h
    exact le_antisymm hx_le h1_le
  have hconv : Convex ℝ F := by
    rintro x ⟨hxB, hx1⟩ y ⟨hyB, hy1⟩ a b ha hb hab
    refine ⟨(convex_closedBall (0 : E) 1) hxB hyB ha hb hab, ?_⟩
    show ψ (a • x + b • y) = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx1, hy1]; linarith
  have hface : IsFaceOf (Metric.closedBall (0 : E) 1) F := by
    rw [isFaceOf_def]; refine ⟨fun _ hx ↦ hx.1, hconv, fun x y hx hy t ht0 ht1 hcomb ↦ ?_⟩
    have hpx : ψ x ≤ 1 := (le_abs_self (ψ x)).trans
      ((ψ.le_opNorm x).trans (by rw [hψ, one_mul]; exact mem_closedBall_zero_iff.mp hx))
    have hpy : ψ y ≤ 1 := (le_abs_self (ψ y)).trans
      ((ψ.le_opNorm y).trans (by rw [hψ, one_mul]; exact mem_closedBall_zero_iff.mp hy))
    have hsum : (1 - t) * ψ x + t * ψ y = 1 := by
      simpa [map_add, map_smul, smul_eq_mul] using hcomb.2
    exact ⟨⟨hx, by nlinarith⟩, ⟨hy, by nlinarith⟩⟩
  have hclosed : IsClosed F :=
    Metric.isClosed_closedBall.inter (isClosed_eq ψ.continuous continuous_const)
  have hne : F ≠ Metric.closedBall (0 : E) 1 := fun heq ↦ by
    have h0 : (0 : E) ∈ F := heq ▸ Metric.mem_closedBall_self zero_le_one
    have h01 : ψ 0 = 1 := h0.2; simp at h01
  exact ⟨hsub, hface, hclosed, hne⟩

/-- Every convex subset of `Metric.sphere (0 : E) 1` is contained in a maximal convex subset of
`Metric.sphere (0 : E) 1`. -/
theorem exists_isMaximalConvexSphere_superset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_sub : C ⊆ Metric.sphere (0 : E) 1) (hC_conv : Convex ℝ C) :
    ∃ M : Set E, C ⊆ M ∧ IsMaximalConvexSphere E M := by
  refine zorn_subset_nonempty {S : Set E | S ⊆ Metric.sphere (0 : E) 1 ∧ Convex ℝ S}
    (fun c hc_sub hc_chain hc_ne ↦ ?_) C ⟨hC_sub, hC_conv⟩
  refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun S hS ↦ (hc_sub hS).1, ?_⟩,
    fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
  exact hc_chain.directedOn.convex_sUnion fun S hS ↦ (hc_sub hS).2

/-- **Eidelheit–Tanaka equivalence** (`[Tan2016Mn, Lemma 3.3]`): in a nontrivial real normed
space `E`, maximal convex subsets of `Metric.sphere (0 : E) 1` coincide with maximal norm-closed
proper faces of `Metric.closedBall (0 : E) 1`. -/
theorem isMaximalConvexSphere_iff_isMaximalClosedProperFace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (M : Set E) :
    IsMaximalConvexSphere E M ↔ IsMaximalClosedProperFace E M := by
  have hunit_ne : ∃ e : E, ‖e‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E); exact ⟨‖x‖⁻¹ • x, by
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩
  constructor
  · intro hM
    have hM_ne : M.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨e, he⟩ := hunit_ne
      have he_sub : ({e} : Set E) ⊆ Metric.sphere (0 : E) 1 ∧ Convex ℝ ({e} : Set E) :=
        ⟨Set.singleton_subset_iff.mpr (mem_sphere_zero_iff_norm.mpr he), convex_singleton e⟩
      have hsub := hM.2 he_sub (by simp [hemp])
      have : e ∈ (∅ : Set E) := hemp ▸ hsub (Set.mem_singleton e); simp at this
    obtain ⟨ψ, hψ, hM_sub⟩ := convex_unitSphere_exists_supporting_functional hM.1.1 hM_ne hM.1.2
    obtain ⟨hF_sub, hF_face, hF_closed, hF_ne⟩ := exposedFace_properties hψ
    let F : Set E := {x ∈ Metric.closedBall (0 : E) 1 | ψ x = 1}
    have hF_conv : F ⊆ Metric.sphere (0 : E) 1 ∧ Convex ℝ F :=
      ⟨hF_sub, (isFaceOf_def _ _).mp hF_face |>.2.1⟩
    have hM_eq_F : M = F := Set.Subset.antisymm hM_sub (hM.2 hF_conv hM_sub)
    refine ⟨⟨hM_eq_F ▸ hF_face, hM_eq_F ▸ hF_closed, hM_eq_F ▸ hF_ne⟩, ?_⟩
    rintro S ⟨hS_face, _, hS_ne⟩ hMS
    have hS_sub : S ⊆ Metric.sphere (0 : E) 1 :=
      isFaceOf_closedBall_subset_sphere_of_ne hS_face hS_ne
    have hS_conv : Convex ℝ S := (isFaceOf_def _ _).mp hS_face |>.2.1
    exact hM.2 ⟨hS_sub, hS_conv⟩ hMS
  · intro hM
    have hM_sub : M ⊆ Metric.sphere (0 : E) 1 :=
      isFaceOf_closedBall_subset_sphere_of_ne hM.1.1 hM.1.2.2
    have hM_conv : Convex ℝ M := (isFaceOf_def _ _).mp hM.1.1 |>.2.1
    have hM_ne : M.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨e, he⟩ := hunit_ne
      obtain ⟨ψ, hψ, hψe⟩ := exists_dual_vector ℝ e (by rw [he]; norm_num)
      obtain ⟨_, hF_face, hF_closed, hF_ne⟩ := exposedFace_properties hψ
      have hsub := hM.2 ⟨hF_face, hF_closed, hF_ne⟩ (by simp [hemp])
      have he_mem : e ∈ ({x ∈ Metric.closedBall (0 : E) 1 | ψ x = 1} : Set E) :=
        ⟨mem_closedBall_zero_iff.mpr he.le, by simpa [he] using hψe⟩
      have : e ∈ (∅ : Set E) := hemp ▸ hsub he_mem; simp at this
    refine ⟨⟨hM_sub, hM_conv⟩, fun S ⟨hS_sub, hS_conv⟩ hMS ↦ ?_⟩
    have hS_ne : S.Nonempty := hM_ne.mono hMS
    obtain ⟨ψ, hψ, hS_exposed⟩ :=
      convex_unitSphere_exists_supporting_functional hS_sub hS_ne hS_conv
    obtain ⟨_, hF_face, hF_closed, hF_ne⟩ := exposedFace_properties hψ
    exact hS_exposed.trans (hM.2 ⟨hF_face, hF_closed, hF_ne⟩ (hMS.trans hS_exposed))

/-! ### 2. Cheng–Dong–Tanaka and Mori antipodal face theorems -/

private def antipodalSet (E : Type*) [NormedAddCommGroup E] (u : E) : Set E :=
  {z : E | z ∈ Metric.sphere (0 : E) 1 ∧ ‖u - z‖ = 2}

private lemma segment_norm_eq_one_of_norm_add_eq_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u + v‖ = 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖(1 - t) • u + t • v‖ = 1 := by
  let x := (1 - t) • u + t • v; let y := t • u + (1 - t) • v
  have hxy : x + y = u + v := by
    calc x + y = ((1 - t) + t) • u + (t + (1 - t)) • v := by simp only [x, y]; module
      _ = u + v := by norm_num
  have hx_le : ‖x‖ ≤ 1 := by
    calc ‖x‖ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
      _ = (1 - t) * 1 + t * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0, hu, hv]
      _ = 1 := by ring
  have hy_le : ‖y‖ ≤ 1 := by
    calc ‖y‖ ≤ ‖t • u‖ + ‖(1 - t) • v‖ := norm_add_le _ _
      _ = t * 1 + (1 - t) * 1 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0,
            Real.norm_of_nonneg (sub_nonneg.mpr ht1), hu, hv]
      _ = 1 := by ring
  have h2_le : 2 ≤ ‖x‖ + ‖y‖ := by rw [← huv, ← hxy]; exact norm_add_le x y
  linarith

private lemma mem_of_forall_norm_add_eq_two_of_isMaximalConvexSphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E} (hM : IsMaximalConvexSphere E M)
    (hM_ne : M.Nonempty) {v : E} (hv : v ∈ Metric.sphere (0 : E) 1)
    (hall : ∀ x ∈ M, ‖x + v‖ = 2) : v ∈ M := by
  let C : Set E := {y : E | ∃ x ∈ M, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = (1 - t) • x + t • v}
  have hMC : M ⊆ C := fun x hx ↦ ⟨x, hx, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hvC : v ∈ C := let ⟨x₀, hx₀⟩ := hM_ne; ⟨x₀, hx₀, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hC_sph : C ⊆ Metric.sphere (0 : E) 1 := by
    rintro y ⟨x, hx, t, ⟨ht0, ht1⟩, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (segment_norm_eq_one_of_norm_add_eq_two
      (mem_sphere_zero_iff_norm.mp (hM.1.1 hx)) (mem_sphere_zero_iff_norm.mp hv) (hall x hx)
      ht0 ht1)
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨x₁, hx₁, t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ _ ⟨x₂, hx₂, t₂, ⟨ht₂0, ht₂1⟩, rfl⟩ a b ha hb hab
    set α : ℝ := a * (1 - t₁) + b * (1 - t₂); set t' : ℝ := a * t₁ + b * t₂
    have hα0 : 0 ≤ α := add_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁1))
      (mul_nonneg hb (sub_nonneg.mpr ht₂1))
    have ht'0 : 0 ≤ t' := add_nonneg (mul_nonneg ha ht₁0) (mul_nonneg hb ht₂0)
    have ht'1 : t' ≤ 1 := by nlinarith
    have hαt' : α + t' = 1 := by simp only [α, t']; linarith
    by_cases hαz : α = 0
    · have ht'eq : t' = 1 := by linarith
      have ha1 : a * (1 - t₁) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ht₁1), mul_nonneg hb (sub_nonneg.mpr ht₂1)]
      have hb1 : b * (1 - t₂) = 0 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ht₁1), mul_nonneg hb (sub_nonneg.mpr ht₂1)]
      obtain ⟨x₀, hx₀⟩ := hM_ne; refine ⟨x₀, hx₀, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      calc a • ((1 - t₁) • x₁ + t₁ • v) + b • ((1 - t₂) • x₂ + t₂ • v)
          = (a * (1 - t₁)) • x₁ + (b * (1 - t₂)) • x₂ + t' • v := by
            simp only [smul_add, smul_smul, t', add_smul]; module
        _ = (1 - 1 : ℝ) • x₀ + (1 : ℝ) • v := by rw [ha1, hb1, ht'eq]; simp
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      let x' : E := (a * (1 - t₁) / α) • x₁ + (b * (1 - t₂) / α) • x₂
      have hx'_mem : x' ∈ M := hM.1.2 hx₁ hx₂
        (div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁1)) hα_pos.le)
        (div_nonneg (mul_nonneg hb (sub_nonneg.mpr ht₂1)) hα_pos.le)
        (by rw [← add_div, div_self hαz])
      refine ⟨x', hx'_mem, t', ⟨ht'0, ht'1⟩, ?_⟩
      have h1mt' : 1 - t' = α := by linarith
      rw [h1mt']
      calc a • ((1 - t₁) • x₁ + t₁ • v) + b • ((1 - t₂) • x₂ + t₂ • v)
          = (a * (1 - t₁)) • x₁ + (b * (1 - t₂)) • x₂ + t' • v := by
            simp only [smul_add, smul_smul, t', add_smul]; module
        _ = (α * (a * (1 - t₁) / α)) • x₁ + (α * (b * (1 - t₂) / α)) • x₂ + t' • v := by
            rw [mul_div_cancel₀ _ hαz, mul_div_cancel₀ _ hαz]
        _ = α • x' + t' • v := by simp only [x', smul_add, smul_smul]
  exact hM.2 ⟨hC_sph, hC_conv⟩ hMC hvC

private lemma antipodalIntersect_eq_neg_of_isMaximalConvexSphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E} (hM : IsMaximalConvexSphere E M)
    (hM_ne : M.Nonempty) :
    {z : E | z ∈ Metric.sphere (0 : E) 1 ∧ ∀ x ∈ M, ‖x - z‖ = 2} = -M := by
  ext z; constructor
  · rintro ⟨hz_sph, hall⟩
    have hmz : -z ∈ Metric.sphere (0 : E) 1 := by simpa [mem_sphere_zero_iff_norm] using hz_sph
    exact Set.mem_neg.mpr (mem_of_forall_norm_add_eq_two_of_isMaximalConvexSphere hM hM_ne hmz
      fun x hx ↦ by rw [← sub_eq_add_neg]; exact hall x hx)
  · intro hz; have hmz : -z ∈ M := Set.mem_neg.mp hz
    refine ⟨by simpa [mem_sphere_zero_iff_norm] using hM.1.1 hmz, fun x hx ↦ ?_⟩
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-z) ∈ M :=
      hM.1.2 hx hmz (by norm_num) (by norm_num) (by norm_num)
    have hmid_norm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-z)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hM.1.1 hmid)
    calc ‖x - z‖ = ‖(2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-z))‖ := by
          congr 1; simp only [smul_add, smul_smul]; norm_num; abel
      _ = 2 * ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-z)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = 2 := by rw [hmid_norm, mul_one]

private lemma antipodalKernel_eq_iInter_maximalConvex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : F} (hw : w ∈ Metric.sphere (0 : F) 1) :
    {y : F | y ∈ Metric.sphere (0 : F) 1 ∧ antipodalSet F w ⊆ antipodalSet F y} =
      ⋂ (M : Set F) (_ : IsMaximalConvexSphere F M) (_ : w ∈ M), M := by
  ext y; constructor
  · rintro ⟨hy_sph, hsub⟩; simp only [Set.mem_iInter]; intro M hM hwM
    refine mem_of_forall_norm_add_eq_two_of_isMaximalConvexSphere hM ⟨w, hwM⟩ hy_sph fun x hxM ↦ ?_
    have hmid : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x ∈ M :=
      hM.1.2 hwM hxM (by norm_num) (by norm_num) (by norm_num)
    have hmid_norm : ‖(1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hM.1.1 hmid)
    have hmx_anti : -x ∈ antipodalSet F w := by
      refine ⟨by simpa [mem_sphere_zero_iff_norm] using hM.1.1 hxM, ?_⟩
      calc ‖w - (-x)‖ = ‖(2 : ℝ) • ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x)‖ := by
            congr 1; simp only [smul_add, smul_smul, sub_neg_eq_add]; norm_num
        _ = 2 * ‖(1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = 2 := by rw [hmid_norm, mul_one]
    have hmy_anti := hsub hmx_anti
    simpa [sub_neg_eq_add, add_comm y x] using hmy_anti.2
  · intro hy; simp only [Set.mem_iInter] at hy
    obtain ⟨M₀, hwM₀, hM₀⟩ := exists_isMaximalConvexSphere_superset
      (Set.singleton_subset_iff.mpr hw) (convex_singleton w)
    refine ⟨hM₀.1.1 (hy M₀ hM₀ (hwM₀ rfl)), fun z hz ↦ ⟨hz.1, ?_⟩⟩
    have hw_mz : ‖w + (-z)‖ = 2 := by simpa [sub_eq_add_neg] using hz.2
    have hseg_sub : segment ℝ w (-z) ⊆ Metric.sphere (0 : F) 1 := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      rw [show a = 1 - b by linarith]; exact mem_sphere_zero_iff_norm.mpr
        (segment_norm_eq_one_of_norm_add_eq_two (mem_sphere_zero_iff_norm.mp hw)
          (by simpa [mem_sphere_zero_iff_norm] using hz.1) hw_mz hb (by linarith))
    obtain ⟨M, hsegM, hM⟩ := exists_isMaximalConvexSphere_superset hseg_sub (convex_segment w (-z))
    have hyM := hy M hM (hsegM (left_mem_segment ℝ w (-z)))
    have hmzM := hsegM (right_mem_segment ℝ w (-z))
    have hmid_norm : ‖(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-z)‖ = 1 := mem_sphere_zero_iff_norm.mp
      (hM.1.1 (hM.1.2 hyM hmzM (by norm_num) (by norm_num) (by norm_num)))
    calc ‖y - z‖ = ‖(2 : ℝ) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-z))‖ := by
          congr 1; simp only [smul_add, smul_smul]; norm_num; abel
      _ = 2 * ‖(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-z)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = 2 := by rw [hmid_norm, mul_one]

private lemma convex_antipodalKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : F} (hw : w ∈ Metric.sphere (0 : F) 1) :
    Convex ℝ {y : F | y ∈ Metric.sphere (0 : F) 1 ∧ antipodalSet F w ⊆ antipodalSet F y} := by
  rw [antipodalKernel_eq_iInter_maximalConvex hw]
  exact convex_iInter fun M ↦ convex_iInter fun hM ↦ convex_iInter fun _ ↦ hM.1.2

private lemma convexHull_sphereImg_subset_sphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1)
    {C : Set E} (hC_sub : C ⊆ Metric.sphere (0 : E) 1) (hC_conv : Convex ℝ C) :
    convexHull ℝ (sphereImg Δ C) ⊆ Metric.sphere (0 : F) 1 := by
  classical
  intro y hy; rw [mem_convexHull_iff_exists_fintype] at hy
  obtain ⟨ι, _, w, z, hw0, hw1, hzC, rfl⟩ := hy
  let s : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
  have hs_sum : ∑ i ∈ s, w i = 1 := by
    rw [← hw1]; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw0 i)
  have hsum_eq : ∑ i ∈ Finset.univ, w i • z i = ∑ i ∈ s, w i • z i := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [le_antisymm hi (hw0 i), zero_smul]
  rw [hsum_eq]; choose u huC huy using fun i : ι ↦ hzC i
  let m : E := ∑ i ∈ s, w i • (u i : E)
  have hm_mem : m ∈ C := hC_conv.sum_mem (fun i _ ↦ hw0 i) hs_sum (fun i _ ↦ huC i)
  let mu : Metric.sphere (0 : E) 1 := ⟨m, hC_sub hm_mem⟩
  let K : Set F :=
    {x : F | x ∈ Metric.sphere (0 : F) 1 ∧ antipodalSet F (Δ mu : F) ⊆ antipodalSet F x}
  have hK_conv : Convex ℝ K := convex_antipodalKernel (Δ mu).2
  have hz_mem_K (i : ι) (hi : i ∈ s) : z i ∈ K := by
    refine ⟨huy i ▸ (Δ (u i)).2, fun q hq ↦ ⟨hq.1, ?_⟩⟩
    let vq : Metric.sphere (0 : F) 1 := ⟨q, hq.1⟩
    let p : Metric.sphere (0 : E) 1 := Δ.symm vq
    have hmq_dist : ‖m - (p : E)‖ = 2 := by
      have hd : dist mu p = 2 := by
        calc dist mu p = dist (Δ mu) (Δ p) := (Δ.dist_eq mu p).symm
          _ = dist (Δ mu) vq := by simp [p]
          _ = ‖(Δ mu : F) - q‖ := sphere_dist_eq (Δ mu) vq
          _ = 2 := hq.2
      exact (sphere_dist_eq mu p).symm.trans hd
    have hdiff_eq : m - (p : E) = ∑ j ∈ s, w j • ((u j : E) - (p : E)) := by
      calc m - (p : E) = ∑ j ∈ s, w j • (u j : E) - (∑ j ∈ s, w j) • (p : E) := by
            rw [hs_sum, one_smul]
        _ = ∑ j ∈ s, (w j • (u j : E) - w j • (p : E)) := by
            rw [Finset.sum_smul, Finset.sum_sub_distrib]
        _ = ∑ j ∈ s, w j • ((u j : E) - (p : E)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_sub]
    have hle_two (j : ι) : ‖(u j : E) - (p : E)‖ ≤ 2 := by
      calc ‖(u j : E) - (p : E)‖ ≤ ‖(u j : E)‖ + ‖(p : E)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [mem_sphere_zero_iff_norm.mp (u j).2, mem_sphere_zero_iff_norm.mp p.2]
        _ = 2 := by norm_num
    have hsum_le : ∑ j ∈ s, w j * (2 - ‖(u j : E) - (p : E)‖) ≤ 0 := by
      have htri : 2 ≤ ∑ j ∈ s, w j * ‖(u j : E) - (p : E)‖ := by
        calc 2 = ‖m - (p : E)‖ := hmq_dist.symm
          _ = ‖∑ j ∈ s, w j • ((u j : E) - (p : E))‖ := by rw [hdiff_eq]
          _ ≤ ∑ j ∈ s, ‖w j • ((u j : E) - (p : E))‖ := norm_sum_le _ _
          _ = ∑ j ∈ s, w j * ‖(u j : E) - (p : E)‖ := Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hw0 j)]
      calc ∑ j ∈ s, w j * (2 - ‖(u j : E) - (p : E)‖)
          = ∑ j ∈ s, (w j * 2 - w j * ‖(u j : E) - (p : E)‖) := by simp_rw [mul_sub]
        _ = (∑ j ∈ s, w j) * 2 - ∑ j ∈ s, w j * ‖(u j : E) - (p : E)‖ := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ ≤ 1 * 2 - 2 := by rw [hs_sum]; linarith
        _ = 0 := by norm_num
    have hsum_zero : ∑ j ∈ s, w j * (2 - ‖(u j : E) - (p : E)‖) = 0 := le_antisymm hsum_le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0 j) (sub_nonneg.mpr (hle_two j)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw0 j) (sub_nonneg.mpr (hle_two j))).mp hsum_zero i hi
    have hi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hup : ‖(u i : E) - (p : E)‖ = 2 := by
      rcases mul_eq_zero.mp hterm_zero with h0 | h0
      · exact absurd h0 hi_pos.ne'
      · linarith
    have hd_img : dist (Δ (u i)) vq = 2 := by
      calc dist (Δ (u i)) vq = dist (Δ (u i)) (Δ p) := by simp [p]
        _ = dist (u i) p := Δ.dist_eq _ _
        _ = ‖(u i : E) - (p : E)‖ := sphere_dist_eq (u i) p
        _ = 2 := hup
    rw [← huy i]; exact (sphere_dist_eq (Δ (u i)) vq).symm.trans hd_img
  exact (hK_conv.sum_mem (fun i _ ↦ hw0 i) hs_sum hz_mem_K).1

private lemma sphereImg_isMaximalConvexSphere {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (Ψ : Metric.sphere (0 : A) 1 ≃ᵢ Metric.sphere (0 : B) 1)
    {N : Set A} (hN : IsMaximalConvexSphere A N) :
    IsMaximalConvexSphere B (sphereImg Ψ N) := by
  let C' := convexHull ℝ (sphereImg Ψ N)
  have hC'_sph : C' ⊆ Metric.sphere (0 : B) 1 :=
    convexHull_sphereImg_subset_sphere Ψ hN.1.1 hN.1.2
  have hD_sph : convexHull ℝ (sphereImg Ψ.symm C') ⊆ Metric.sphere (0 : A) 1 :=
    convexHull_sphereImg_subset_sphere Ψ.symm hC'_sph (convex_convexHull ℝ _)
  have hN_sub_D : N ⊆ convexHull ℝ (sphereImg Ψ.symm C') := by
    intro x hx; refine subset_convexHull ℝ _ ⟨Ψ ⟨x, hN.1.1 hx⟩, ?_, by simp⟩
    exact subset_convexHull ℝ _ ⟨⟨x, hN.1.1 hx⟩, hx, rfl⟩
  have hD_eq : convexHull ℝ (sphereImg Ψ.symm C') = N :=
    Set.Subset.antisymm (hN.2 ⟨hD_sph, convex_convexHull ℝ _⟩ hN_sub_D) hN_sub_D
  have hC'_eq : sphereImg Ψ N = C' := by
    refine Set.Subset.antisymm (subset_convexHull ℝ _) fun y hy ↦ ?_
    have hsymm_mem : (Ψ.symm ⟨y, hC'_sph hy⟩ : A) ∈ N :=
      hD_eq ▸ subset_convexHull ℝ _ ⟨⟨y, hC'_sph hy⟩, hy, rfl⟩
    exact ⟨Ψ.symm ⟨y, hC'_sph hy⟩, hsymm_mem, by simp⟩
  refine ⟨⟨sphereImg_subset_sphere Ψ N, hC'_eq ▸ convex_convexHull ℝ _⟩,
    fun D ⟨hD_sph', hD_conv⟩ hSD ↦ ?_⟩
  have hN_sub_symm : N ⊆ convexHull ℝ (sphereImg Ψ.symm D) := by
    rw [← sphereImg_symm_sphereImg Ψ hN.1.1]
    exact (sphereImg_mono Ψ.symm hSD).trans (subset_convexHull ℝ _)
  have hsymm_sub_N : sphereImg Ψ.symm D ⊆ N := (subset_convexHull ℝ _).trans
    (hN.2 ⟨convexHull_sphereImg_subset_sphere Ψ.symm hD_sph' hD_conv, convex_convexHull ℝ _⟩
      hN_sub_symm)
  rw [← sphereImg_symm_sphereImg Ψ.symm hD_sph']; exact sphereImg_mono Ψ hsymm_sub_N

/-- **Cheng–Dong–Tanaka theorem** (`Proposition \ref{p faces ChengDong11}`,
`[ChenDong2011, Lemma 5.1]`, `[Tanaka2014, Lemma 3.5]`): a surjective isometry
`Δ : S(E) ≃ᵢ S(F)` maps maximal convex subsets of `S(E)` bijectively to maximal convex subsets
of `S(F)`. -/
theorem sphereImg_isMaximalConvexSphere_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {M : Set E}
    (hM_sub : M ⊆ Metric.sphere (0 : E) 1) :
    IsMaximalConvexSphere E M ↔ IsMaximalConvexSphere F (sphereImg Δ M) :=
  ⟨sphereImg_isMaximalConvexSphere Δ, fun hImg ↦ by
    simpa [sphereImg_symm_sphereImg Δ hM_sub] using sphereImg_isMaximalConvexSphere Δ.symm hImg⟩

/-- Face version of `sphereImg_isMaximalConvexSphere_iff`: in nontrivial real normed spaces,
`Δ : S(E) ≃ᵢ S(F)` preserves maximal norm-closed proper faces of the closed unit ball. -/
theorem sphereImg_isMaximalClosedProperFace_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial E] [Nontrivial F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {M : Set E}
    (hM_sub : M ⊆ Metric.sphere (0 : E) 1) :
    IsMaximalClosedProperFace E M ↔ IsMaximalClosedProperFace F (sphereImg Δ M) := by
  rw [← isMaximalConvexSphere_iff_isMaximalClosedProperFace,
    ← isMaximalConvexSphere_iff_isMaximalClosedProperFace]
  exact sphereImg_isMaximalConvexSphere_iff Δ hM_sub

/-- **Mori's antipodal face theorem** (`[Mori2017, Proposition 2.3(a)]`): for any surjective
isometry `Δ : S(E) ≃ᵢ S(F)` and any maximal convex subset `M` of `S(E)` (equivalently, any
maximal proper face of `B_E`), `Δ(-M) = -Δ(M)`. -/
theorem sphereImg_neg_of_isMaximalConvexSphere {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Δ : Metric.sphere (0 : E) 1 ≃ᵢ Metric.sphere (0 : F) 1) {M : Set E}
    (hM : IsMaximalConvexSphere E M) (hM_ne : M.Nonempty) :
    sphereImg Δ (-M) = -sphereImg Δ M := by
  have hImg : IsMaximalConvexSphere F (sphereImg Δ M) :=
    (sphereImg_isMaximalConvexSphere_iff Δ hM.1.1).mp hM
  have hImg_ne : (sphereImg Δ M).Nonempty := sphereImg_nonempty Δ hM.1.1 hM_ne
  rw [← antipodalIntersect_eq_neg_of_isMaximalConvexSphere hM hM_ne,
    ← antipodalIntersect_eq_neg_of_isMaximalConvexSphere hImg hImg_ne]
  ext y; constructor
  · rintro ⟨u, ⟨hu_sph, hu_dist⟩, rfl⟩
    refine ⟨(Δ u).2, ?_⟩; rintro _ ⟨x, hxM, rfl⟩
    calc ‖(Δ x : F) - (Δ u : F)‖ = dist (Δ x) (Δ u) := (sphere_dist_eq (Δ x) (Δ u)).symm
      _ = dist x u := Δ.dist_eq x u
      _ = ‖(x : E) - (u : E)‖ := sphere_dist_eq x u
      _ = 2 := hu_dist x hxM
  · rintro ⟨hy_sph, hy_dist⟩
    let v : Metric.sphere (0 : F) 1 := ⟨y, hy_sph⟩
    refine ⟨Δ.symm v, ⟨(Δ.symm v).2, fun x hxM ↦ ?_⟩, by simp [v]⟩
    let u : Metric.sphere (0 : E) 1 := ⟨x, hM.1.1 hxM⟩
    calc ‖x - (Δ.symm v : E)‖ = dist u (Δ.symm v) := (sphere_dist_eq u (Δ.symm v)).symm
      _ = dist (Δ u) v := by simpa using (Δ.dist_eq u (Δ.symm v)).symm
      _ = ‖(Δ u : F) - y‖ := sphere_dist_eq (Δ u) v
      _ = 2 := hy_dist (Δ u : F) ⟨u, hxM, rfl⟩

end FacialStructure

end Papers.arxiv_2110_11120
