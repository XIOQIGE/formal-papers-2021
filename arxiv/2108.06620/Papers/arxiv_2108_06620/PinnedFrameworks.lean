module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.ReflectionSymmetry
public import Papers.arxiv_2108_06620.CyclicSymmetry
public import Papers.arxiv_2108_06620.DihedralC2v

/-!
# Pinned Frameworks, Symmetry-Extended Maxwell Rules, and Example 5

Formalizes Section 5 (``, lines 2266--2372) of Schulze, Millar, Mazurek, and
Baker (`arXiv:2108.06620v1`): pinned rigidity, trivial-motion elimination with $\ge 2$ pins,
Eqs. (14)--(15), Table 4 (``), $\mathcal{C}_s$/$\mathcal{C}_2$/
$\mathcal{C}_{2v}$ pinned formulas, and Example 5 abstract analysis (the concrete 561-vertex
planar witness lives in `Papers.arxiv_2108_06620.PinnedGridshell`).

## Source correspondence
* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Section 5 (lines 2266--2372).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2108_06620
open EuclideanGeometry
open scoped InnerProductSpace

/-! ### Pinned frameworks, trivial-motion elimination, and Equation (14) -/

section PinnedMaxwell
variable {V : Type*}

/-- Subtype of unpinned (internal) vertices of a pinned framework. -/
abbrev InternalVertex (isPinned : V → Bool) : Type _ := {i : V // isPinned i = false}

/-- Extend an internal-vertex velocity assignment by zero on every pinned vertex. -/
noncomputable def extendPinnedZero (isPinned : V → Bool) :
    (InternalVertex isPinned → Plane) →ₗ[ℝ] (V → Plane) where
  toFun u i := if hi : isPinned i = false then u ⟨i, hi⟩ else 0
  map_add' _ _ := by ext i c; by_cases hi : isPinned i = false <;> simp [hi]
  map_smul' _ _ := by ext i c; by_cases hi : isPinned i = false <;> simp [hi]
theorem extendPinnedZero_def (isPinned : V → Bool) (u : InternalVertex isPinned → Plane) :
    (extendPinnedZero isPinned u : V → Plane) =
      fun i ↦ if hi : isPinned i = false then u ⟨i, hi⟩ else 0 := by rfl
@[simp] theorem extendPinnedZero_apply_false (isPinned : V → Bool)
    (u : InternalVertex isPinned → Plane) {i : V} (hi : isPinned i = false) :
    extendPinnedZero isPinned u i = u ⟨i, hi⟩ := by simp [extendPinnedZero_def, hi]
@[simp] theorem extendPinnedZero_apply_true (isPinned : V → Bool)
    (u : InternalVertex isPinned → Plane) {i : V} (hi : isPinned i = true) :
    extendPinnedZero isPinned u i = 0 := by simp [extendPinnedZero_def, hi]
theorem extendPinnedZero_injective (isPinned : V → Bool) :
    Function.Injective (extendPinnedZero isPinned) := fun u v huv ↦ by
  ext ⟨i, hi⟩ c; simpa [hi] using congr_arg (fun f : V → Plane ↦ f i c) huv
@[simp] theorem extendPinnedZero_eq_zero_iff (isPinned : V → Bool)
    {u : InternalVertex isPinned → Plane} : extendPinnedZero isPinned u = 0 ↔ u = 0 :=
  (extendPinnedZero_injective isPinned).eq_iff' (map_zero _)

/-- Pinned bar-joint rigidity operator $R_{\mathrm{pin}}(G, p) = R(G, p) \circ \iota_0$. -/
noncomputable def pinnedRigidityOp (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    (InternalVertex isPinned → Plane) →ₗ[ℝ] (G.edgeSet → ℝ) :=
  (rigidityOp G p).comp (extendPinnedZero isPinned)
theorem pinnedRigidityOp_def (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    pinnedRigidityOp G isPinned p = (rigidityOp G p).comp (extendPinnedZero isPinned) := by rfl
@[simp] theorem pinnedRigidityOp_apply_mk (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) (u : InternalVertex isPinned → Plane) {i j : V} (hij : G.Adj i j) :
    pinnedRigidityOp G isPinned p u ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ =
      ⟪p i - p j, extendPinnedZero isPinned u i - extendPinnedZero isPinned u j⟫_ℝ := by
  rw [pinnedRigidityOp_def, LinearMap.comp_apply]
  exact rigidityOp_apply_mk G p (extendPinnedZero isPinned u) hij

/-- Subspace of infinitesimal mechanisms of a pinned framework $(G, p)$. -/
noncomputable def pinnedFlexSubmodule (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    Submodule ℝ (InternalVertex isPinned → Plane) := LinearMap.ker (pinnedRigidityOp G isPinned p)
theorem pinnedFlexSubmodule_def (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    pinnedFlexSubmodule G isPinned p = LinearMap.ker (pinnedRigidityOp G isPinned p) := by rfl
@[simp] theorem mem_pinnedFlexSubmodule_iff {G : SimpleGraph V} {isPinned : V → Bool}
    {p : V → Plane} {u : InternalVertex isPinned → Plane} :
    u ∈ pinnedFlexSubmodule G isPinned p ↔ pinnedRigidityOp G isPinned p u = 0 := by rfl
/-- Dimension $m$ of the mechanism space of a pinned framework. -/
noncomputable def pinnedMechDim (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) : ℕ :=
  Module.finrank ℝ (pinnedFlexSubmodule G isPinned p)
theorem pinnedMechDim_def (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    pinnedMechDim G isPinned p = Module.finrank ℝ (pinnedFlexSubmodule G isPinned p) := by rfl

private theorem skewSymmetric_eq_smul_planarRotLin {A : Plane →ₗ[ℝ] Plane}
    (hA : IsSkewSymmetricLinearMap A) : ∃ c : ℝ, A = c • planarRotLin := by
  let e₀ : Plane := EuclideanSpace.single 0 1; let e₁ : Plane := EuclideanSpace.single 1 1
  have h00 : A e₀ 0 = 0 := by
    simpa [e₀, EuclideanSpace.inner_single_right] using hA.inner_self_eq_zero e₀
  have h11 : A e₁ 1 = 0 := by
    simpa [e₁, EuclideanSpace.inner_single_right] using hA.inner_self_eq_zero e₁
  have h01 : A e₁ 0 = -A e₀ 1 := by simpa [e₀, e₁, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left, eq_neg_iff_add_eq_zero] using hA e₁ e₀
  refine ⟨A e₀ 1, LinearMap.ext fun x ↦ ?_⟩
  have hx : x = x 0 • e₀ + x 1 • e₁ := by ext c; fin_cases c <;> simp [e₀, e₁]
  ext i; conv_lhs => rw [hx]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, planarRotLin_apply]
  fin_cases i <;> simp [h00, h01, h11, planarRotationMotion_apply_zero,
    planarRotationMotion_apply_one] <;> ring

/-- **Trivial-motion elimination with $\ge 2$ distinct pins**: any ambient infinitesimal rigid
motion vanishing on two pinned vertices at distinct positions vanishes identically. -/
theorem extendPinnedZero_mem_trivialFlexSubmodule_eq_zero {isPinned : V → Bool} {p : V → Plane}
    {k₁ k₂ : V} (hk₁ : isPinned k₁ = true) (hk₂ : isPinned k₂ = true) (hpk : p k₁ ≠ p k₂)
    {u : InternalVertex isPinned → Plane}
    (hu : extendPinnedZero isPinned u ∈ trivialFlexSubmodule p) : u = 0 := by
  obtain ⟨v, hv, hvp⟩ := hu
  obtain ⟨A, hA, b, hvb⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
  obtain ⟨c, rfl⟩ := skewSymmetric_eq_smul_planarRotLin hA
  have hveq : ∀ i : V, extendPinnedZero isPinned u i = c • planarRotLin (p i) + b := fun i ↦ by
    simpa [restrictToConfig_apply, hvb (p i)] using (congr_fun hvp i).symm
  have h1 : c • planarRotLin (p k₁) + b = 0 := by
    rw [← hveq k₁, extendPinnedZero_apply_true _ _ hk₁]
  have h2 : c • planarRotLin (p k₂) + b = 0 := by
    rw [← hveq k₂, extendPinnedZero_apply_true _ _ hk₂]
  have hd : c • planarRotLin (p k₁ - p k₂) = 0 := by
    rw [map_sub, smul_sub]; simpa using congr_arg₂ (· - ·) h1 h2
  have hc0 : c = 0 := by
    by_contra hne
    have h0 : c * -(p k₁ 1 - p k₂ 1) = 0 := by
      simpa [planarRotationMotion_apply_zero] using congr_arg (fun z : Plane ↦ z 0) hd
    have h1' : c * (p k₁ 0 - p k₂ 0) = 0 := by
      simpa [planarRotationMotion_apply_one] using congr_arg (fun z : Plane ↦ z 1) hd
    exact hpk (by ext i; fin_cases i <;>
      [exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hne);
       exact sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne))])
  have hb0 : b = 0 := by simpa [hc0] using h1
  rw [← extendPinnedZero_eq_zero_iff isPinned]; ext i c'; simp [hveq i, hc0, hb0]

theorem trivialFlexSubmodule_comap_extendPinnedZero_eq_bot {isPinned : V → Bool} {p : V → Plane}
    {k₁ k₂ : V} (hk₁ : isPinned k₁ = true) (hk₂ : isPinned k₂ = true) (hpk : p k₁ ≠ p k₂) :
    (trivialFlexSubmodule p).comap (extendPinnedZero isPinned) = ⊥ :=
  eq_bot_iff.mpr fun _ hu ↦
    (Submodule.mem_bot ℝ).mpr (extendPinnedZero_mem_trivialFlexSubmodule_eq_zero hk₁ hk₂ hpk hu)

/-- $\omega \in \mathbb{R}^{E(G)}$ is a pinned self-stress if forces balance at internal nodes. -/
def IsPinnedSelfStress [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane)
    (ω : G.edgeSet → ℝ) : Prop :=
  let _ := Classical.decRel G.Adj; ∀ i : V, isPinned i = false → ∑ j : V,
    (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0
theorem isPinnedSelfStress_def [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) (ω : G.edgeSet → ℝ) : IsPinnedSelfStress G isPinned p ω =
      (let _ := Classical.decRel G.Adj; ∀ i : V, isPinned i = false → ∑ j : V,
        (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0) := by rfl
@[simp] theorem isPinnedSelfStress_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {isPinned : V → Bool} {p : V → Plane} {ω : G.edgeSet → ℝ} :
    IsPinnedSelfStress G isPinned p ω ↔ ∀ i : V, isPinned i = false → ∑ j : V,
      (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j) = 0 := by
  rw [isPinnedSelfStress_def]; refine forall₂_congr fun i _ ↦ ?_
  congr! 2 with j; by_cases h : G.Adj i j <;> simp [h]

/-- Subspace of pinned self-stresses of $(G, p)$ inside $\mathbb{R}^{E(G)}$. -/
noncomputable def pinnedSelfStressSubmodule [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) : Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {ω | IsPinnedSelfStress G isPinned p ω}
  zero_mem' i _ := by simp
  add_mem' {ω₁ ω₂} h₁ h₂ i hi := by
    let _ := Classical.decRel G.Adj; simp only [isPinnedSelfStress_iff] at h₁ h₂ ⊢
    have hadd : ∀ j : V, (if h : G.Adj i j then (ω₁ + ω₂) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
        (p i - p j) = (if h : G.Adj i j then ω₁ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
        (p i - p j) + (if h : G.Adj i j then ω₂ ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
        (p i - p j) := fun j ↦ by split_ifs <;> simp [add_smul]
    simp_rw [hadd, Finset.sum_add_distrib, h₁ i hi, h₂ i hi, add_zero]
  smul_mem' c {ω} hω i hi := by
    let _ := Classical.decRel G.Adj; simp only [isPinnedSelfStress_iff] at hω ⊢
    have hsm : ∀ j : V, (if h : G.Adj i j then (c • ω) ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
        (p i - p j) = c • ((if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
        (p i - p j)) := fun j ↦ by split_ifs <;> simp [mul_smul]
    simp_rw [hsm, ← Finset.smul_sum, hω i hi, smul_zero]
@[simp] theorem mem_pinnedSelfStressSubmodule_iff [Fintype V] {G : SimpleGraph V}
    {isPinned : V → Bool} {p : V → Plane} {ω : G.edgeSet → ℝ} :
    ω ∈ pinnedSelfStressSubmodule G isPinned p ↔ IsPinnedSelfStress G isPinned p ω := by rfl
/-- Dimension $s$ of the space of pinned self-stresses of $(G, p)$. -/
noncomputable def pinnedSelfStressDim [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) : ℕ := Module.finrank ℝ (pinnedSelfStressSubmodule G isPinned p)
theorem pinnedSelfStressDim_def [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) : pinnedSelfStressDim G isPinned p =
      Module.finrank ℝ (pinnedSelfStressSubmodule G isPinned p) := by rfl

theorem isPinnedSelfStress_iff_forall_sum_pinnedRigidityOp_eq_zero [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (isPinned : V → Bool) (p : V → Plane) (ω : G.edgeSet → ℝ) :
    IsPinnedSelfStress G isPinned p ω ↔ ∀ u : InternalVertex isPinned → Plane,
      ∑ e : G.edgeSet, ω e * pinnedRigidityOp G isPinned p u e = 0 := by
  classical
  let _ := Classical.decRel G.Adj; constructor
  · intro hω u; change ∑ e : G.edgeSet, ω e * rigidityOp G p (extendPinnedZero isPinned u) e = 0
    rw [sum_mul_rigidityOp_eq]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases hpi : isPinned i
    · rw [hω i hpi, inner_zero_right]
    · rw [extendPinnedZero_apply_true isPinned u hpi, inner_zero_left]
  · intro horth i hi; apply ext_inner_left ℝ; intro v
    let u : InternalVertex isPinned → Plane := fun x ↦ if x.1 = i then v else 0
    have h := horth u
    change ∑ e : G.edgeSet, ω e * rigidityOp G p (extendPinnedZero isPinned u) e = 0 at h
    rw [sum_mul_rigidityOp_eq] at h
    have hs : ∀ k : V, k ≠ i → extendPinnedZero isPinned u k = 0 := fun k hki ↦ by
      cases hpk : isPinned k <;> simp [u, hpk, hki]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [hs k hk, inner_zero_left]) (by simp)] at h
    simpa [u, extendPinnedZero_apply_false isPinned u hi] using h

theorem isCompl_range_pinnedRigidityOp_pinnedSelfStressSubmodule [Fintype V] (G : SimpleGraph V)
    (isPinned : V → Bool) (p : V → Plane) :
    IsCompl (LinearMap.range (pinnedRigidityOp G isPinned p))
      (pinnedSelfStressSubmodule G isPinned p) := by
  classical
  let φ := (EuclideanSpace.equiv G.edgeSet ℝ).toLinearEquiv
  let U := (LinearMap.range (pinnedRigidityOp G isPinned p)).comap φ.toLinearMap
  have hperp : Uᗮ.map φ.toLinearMap = pinnedSelfStressSubmodule G isPinned p := by
    ext ω; rw [Submodule.mem_map, mem_pinnedSelfStressSubmodule_iff,
      isPinnedSelfStress_iff_forall_sum_pinnedRigidityOp_eq_zero]; constructor
    · rintro ⟨x, hx, rfl⟩ u
      have hmem : φ.symm (pinnedRigidityOp G isPinned p u) ∈ U := by simp [U]
      simpa [φ, PiLp.inner_apply, mul_comm] using hx _ hmem
    · intro hω; refine ⟨φ.symm ω, fun y ⟨u, hu⟩ ↦ ?_, φ.apply_symm_apply ω⟩
      have hy : y = φ.symm (pinnedRigidityOp G isPinned p u) := φ.injective (by simpa using hu.symm)
      rw [hy]; simpa [φ, PiLp.inner_apply, mul_comm] using hω u
  rw [← Submodule.map_comap_eq_of_surjective φ.surjective (LinearMap.range _), ← hperp]
  exact IsCompl.of_eq
    (by rw [← Submodule.map_inf _ φ.injective, U.isCompl_orthogonal.inf_eq_bot, Submodule.map_bot])
    (by rw [← Submodule.map_sup, U.isCompl_orthogonal.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr φ.surjective])

/-- Canonical isomorphism $\mathrm{coker}(R_{\mathrm{pin}}) \simeq \mathrm{pinnedSelfStress}$. -/
noncomputable def cokerEquivPinnedSelfStress [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool)
    (p : V → Plane) : ((G.edgeSet → ℝ) ⧸ LinearMap.range (pinnedRigidityOp G isPinned p)) ≃ₗ[ℝ]
      pinnedSelfStressSubmodule G isPinned p :=
  (LinearMap.range (pinnedRigidityOp G isPinned p)).quotientEquivOfIsCompl _
    (isCompl_range_pinnedRigidityOp_pinnedSelfStressSubmodule G isPinned p)
@[simp] theorem cokerEquivPinnedSelfStress_symm_apply [Fintype V] (G : SimpleGraph V)
    (isPinned : V → Bool) (p : V → Plane) (s : pinnedSelfStressSubmodule G isPinned p) :
    (cokerEquivPinnedSelfStress G isPinned p).symm s = Submodule.Quotient.mk s.1 := by rfl

/-- Freedom number $k = 2 v_{\mathrm{int}} - e$ of a pinned framework (Eq. 14). -/
noncomputable def pinnedFreedomNumber (G : SimpleGraph V) (isPinned : V → Bool) : ℤ :=
  2 * (Nat.card (InternalVertex isPinned) : ℤ) - (Nat.card G.edgeSet : ℤ)
theorem pinnedFreedomNumber_def (G : SimpleGraph V) (isPinned : V → Bool) :
    pinnedFreedomNumber G isPinned =
      2 * (Nat.card (InternalVertex isPinned) : ℤ) - (Nat.card G.edgeSet : ℤ) := by rfl
theorem pinnedFreedomNumber_eq_fintype_card (G : SimpleGraph V) [Fintype G.edgeSet]
    (isPinned : V → Bool) [Fintype (InternalVertex isPinned)] : pinnedFreedomNumber G isPinned =
      2 * (Fintype.card (InternalVertex isPinned) : ℤ) - (Fintype.card G.edgeSet : ℤ) := by
  simp [pinnedFreedomNumber_def, Nat.card_eq_fintype_card]

/-- **Pinned Maxwell rule** (``, Eq. 14):
$m - s = 2 v_{\mathrm{int}} - e$. -/
theorem pinned_maxwell_rule [Fintype V] (G : SimpleGraph V) (isPinned : V → Bool) (p : V → Plane) :
    (pinnedMechDim G isPinned p : ℤ) - (pinnedSelfStressDim G isPinned p : ℤ) =
      pinnedFreedomNumber G isPinned := by
  classical
  have hdom : Module.finrank ℝ (InternalVertex isPinned → Plane) =
      2 * Fintype.card (InternalVertex isPinned) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      finrank_euclideanSpace, Fintype.card_fin, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker (pinnedRigidityOp G isPinned p)
  rw [← pinnedFlexSubmodule_def, ← pinnedMechDim_def, hdom] at hrn
  have hcoker := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (pinnedRigidityOp G isPinned p))
  rw [LinearEquiv.finrank_eq (cokerEquivPinnedSelfStress G isPinned p), ← pinnedSelfStressDim_def,
    Module.finrank_pi, add_comm] at hcoker
  rw [pinnedFreedomNumber_eq_fintype_card]; omega
end PinnedMaxwell

/-! ### Symmetric pinned frameworks, Equation (15), and Table 4 -/

section PinnedSymmetryMaxwell
variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {isPinned : V → Bool}

/-- Lift a $\Gamma$-action preserving `isPinned` to internal vertices. -/
@[instance_reducible]
def pinnedInternalMulAction (hpin : ∀ g : Γ, ∀ i : V, isPinned (g • i) = isPinned i) :
    MulAction Γ (InternalVertex isPinned) where
  smul g i := ⟨g • i.1, by rw [hpin g i.1, i.2]⟩
  one_smul _ := Subtype.ext (one_smul Γ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

theorem isPinned_smul_eq_of_coe [MulAction Γ (InternalVertex isPinned)]
    (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (g : Γ) (i : V) : isPinned (g • i) = isPinned i := by
  cases hpi : isPinned i
  · have h2 := (g • (⟨i, hpi⟩ : InternalVertex isPinned)).2; rwa [hact g ⟨i, hpi⟩] at h2
  · by_contra hne
    have hf : isPinned (g • i) = false := by cases hgi : isPinned (g • i) <;> simp_all
    have hinv := (g⁻¹ • (⟨g • i, hf⟩ : InternalVertex isPinned)).2
    rw [hact g⁻¹ ⟨g • i, hf⟩, inv_smul_smul, hpi] at hinv; cases hinv

section PinnedRepCore
variable [MulAction Γ (InternalVertex isPinned)]
  (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)

include hact in
theorem extendPinnedZero_comp_velocityRep (τ : Representation ℝ Γ Plane) (g : Γ) :
    extendPinnedZero isPinned ∘ₗ velocityRep (InternalVertex isPinned) τ g =
      velocityRep V τ g ∘ₗ extendPinnedZero isPinned := by
  have hpin := isPinned_smul_eq_of_coe hact
  apply LinearMap.ext; intro u; funext i; simp only [LinearMap.comp_apply, velocityRep_apply]
  cases hpi : isPinned i <;> have hgi : isPinned (g⁻¹ • i) = isPinned i := hpin g⁻¹ i
  · rw [hpi] at hgi; rw [extendPinnedZero_apply_false isPinned _ hgi,
      extendPinnedZero_apply_false isPinned _ hpi]
    exact congrArg (τ g) (congrArg u (Subtype.ext (hact g⁻¹ ⟨i, hpi⟩)))
  · rw [hpi] at hgi; rw [extendPinnedZero_apply_true isPinned _ hgi,
      extendPinnedZero_apply_true isPinned _ hpi, map_zero]

variable {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
  (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)

include hact hτ hp in
theorem pinnedRigidityOp_comp_velocityRep (g : Γ) :
    pinnedRigidityOp G isPinned p ∘ₗ velocityRep (InternalVertex isPinned) τ g =
      edgePermRep hG g ∘ₗ pinnedRigidityOp G isPinned p := by
  rw [pinnedRigidityOp_def, LinearMap.comp_assoc, extendPinnedZero_comp_velocityRep hact τ g,
    ← LinearMap.comp_assoc, rigidityOp_comp_velocityRep hG hτ hp g, LinearMap.comp_assoc]

include hact hτ hp in
theorem isIntertwining_pinnedRigidityOp (g : Γ) :
    LinearMap.IsIntertwining (velocityRep (InternalVertex isPinned) τ g) (edgePermRep hG g)
      (pinnedRigidityOp G isPinned p) :=
  (pinnedRigidityOp_comp_velocityRep hact hG hτ hp g).symm

include hact hG hτ hp in
theorem le_comap_pinnedFlexSubmodule_velocityRep (g : Γ) :
    pinnedFlexSubmodule G isPinned p ≤
      (pinnedFlexSubmodule G isPinned p).comap (velocityRep (InternalVertex isPinned) τ g) := by
  intro u hu; rw [Submodule.mem_comap, mem_pinnedFlexSubmodule_iff]
  simpa [mem_pinnedFlexSubmodule_iff.mp hu] using
    DFunLike.congr_fun (pinnedRigidityOp_comp_velocityRep hact hG hτ hp g) u

/-- Pinned mechanism representation $\Gamma(m)$ on `pinnedFlexSubmodule G isPinned p`. -/
noncomputable def pinnedMechRep : Representation ℝ Γ (pinnedFlexSubmodule G isPinned p) :=
  (velocityRep (InternalVertex isPinned) τ).subrepresentation (pinnedFlexSubmodule G isPinned p)
    (le_comap_pinnedFlexSubmodule_velocityRep hact hG hτ hp)
@[simp] theorem coe_pinnedMechRep_apply (g : Γ) (u : pinnedFlexSubmodule G isPinned p) :
    ((pinnedMechRep hact hG hτ hp g u : pinnedFlexSubmodule G isPinned p) :
        InternalVertex isPinned → Plane) = velocityRep (InternalVertex isPinned) τ g u.1 := by rfl
end PinnedRepCore

theorem le_comap_pinnedSelfStressSubmodule_edgePermRep [Fintype V]
    (hpin : ∀ g : Γ, ∀ i : V, isPinned (g • i) = isPinned i) {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ) :
    pinnedSelfStressSubmodule G isPinned p ≤
      (pinnedSelfStressSubmodule G isPinned p).comap (edgePermRep hG g) := by
  classical
  let _ := pinnedInternalMulAction hpin
  have hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1 := fun _ _ ↦ rfl
  intro ω hω; simp only [Submodule.mem_comap, mem_pinnedSelfStressSubmodule_iff,
    isPinnedSelfStress_iff_forall_sum_pinnedRigidityOp_eq_zero] at hω ⊢
  intro u; simp_rw [edgePermRep_apply]
  refine (Fintype.sum_bijective (smulEdge hG g⁻¹) (smulEdge_bijective hG g⁻¹) _ _ fun e ↦ ?_).trans
    (hω (velocityRep (InternalVertex isPinned) τ g⁻¹ u))
  have hc := congr_fun (DFunLike.congr_fun (pinnedRigidityOp_comp_velocityRep hact hG hτ hp g⁻¹) u)
    (smulEdge hG g⁻¹ e)
  simp only [LinearMap.comp_apply, edgePermRep_apply, inv_inv, ← smulEdge_mul, mul_inv_cancel,
    smulEdge_one] at hc; rw [hc]

/-- Pinned self-stress representation $\Gamma(s)$ on `pinnedSelfStressSubmodule G isPinned p`. -/
noncomputable def pinnedSelfStressRep [Fintype V]
    (hpin : ∀ g : Γ, ∀ i : V, isPinned (g • i) = isPinned i) {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) :
    Representation ℝ Γ (pinnedSelfStressSubmodule G isPinned p) :=
  (edgePermRep hG).subrepresentation (pinnedSelfStressSubmodule G isPinned p)
    (le_comap_pinnedSelfStressSubmodule_edgePermRep hpin hG hτ hp)
@[simp] theorem coe_pinnedSelfStressRep_apply [Fintype V]
    (hpin : ∀ g : Γ, ∀ i : V, isPinned (g • i) = isPinned i) {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) (g : Γ)
    (ω : pinnedSelfStressSubmodule G isPinned p) :
    ((pinnedSelfStressRep hpin hG hτ hp g ω : pinnedSelfStressSubmodule G isPinned p) :
        G.edgeSet → ℝ) = edgePermRep hG g ω.1 := by rfl

/-- Virtual character $\Gamma(m) - \Gamma(s)$ of a symmetric pinned framework. -/
noncomputable abbrev pinnedCharDiff [Fintype V] [MulAction Γ (InternalVertex isPinned)]
    (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)
    (g : Γ) : ℝ :=
  (pinnedMechRep hact hG hτ hp).character g -
    (pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp).character g

section Table4
variable [Fintype V] [MulAction Γ (InternalVertex isPinned)]
  (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
  {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
  (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)

theorem conj_cokerEndo_pinnedRigidityOp_eq_pinnedSelfStressRep (g : Γ) :
    (cokerEquivPinnedSelfStress G isPinned p).conj
        (isIntertwining_pinnedRigidityOp hact hG hτ hp g).cokerEndo =
      pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp g := by
  apply LinearMap.ext; intro ω
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cokerEquivPinnedSelfStress_symm_apply, LinearMap.IsIntertwining.cokerEndo_mk]
  change (cokerEquivPinnedSelfStress G isPinned p) (Submodule.Quotient.mk
    (pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp g ω).1) = _
  rw [← cokerEquivPinnedSelfStress_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Pinned symmetry-extended Maxwell rule** (``, Eq. 15). -/
theorem pinned_symmetry_extended_maxwell_rule (g : Γ) : pinnedCharDiff hact hG hτ hp g =
    (vertexPermRep (InternalVertex isPinned) Γ).character g * τ.character g -
      (edgePermRep hG).character g := by
  classical
  let hf := isIntertwining_pinnedRigidityOp hact hG hτ hp g
  have hstress : (pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp).character g =
      LinearMap.trace ℝ _ hf.cokerEndo := by
    change LinearMap.trace ℝ _ (pinnedSelfStressRep _ hG hτ hp g) = _
    rw [← conj_cokerEndo_pinnedRigidityOp_eq_pinnedSelfStressRep hact hG hτ hp g,
      LinearMap.trace_conj']
  change LinearMap.trace ℝ _ hf.kerEndo - _ = _
  rw [hstress, hf.trace_kerEndo_sub_cokerEndo, ← velocityRep_character τ g]; rfl

/-- **Table 4 (``) column $E$**: $\Gamma(m)(1) - \Gamma(s)(1) = k$. -/
theorem pinned_symmetry_extended_maxwell_one :
    pinnedCharDiff hact hG hτ hp 1 = (pinnedFreedomNumber G isPinned : ℝ) := by
  classical
  have hτ1 : τ.character 1 = 2 := by
    rw [Representation.char_one, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  rw [pinned_symmetry_extended_maxwell_rule hact hG hτ hp 1, vertexPermRep_character,
    edgePermRep_character]
  simp [hτ1, pinnedFreedomNumber_eq_fintype_card]; ring

/-- **Table 4 (``) rotation formula**: $2 v_c \cos\theta - e_g$. -/
theorem pinned_symmetry_extended_maxwell_rotPlane {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) :
    pinnedCharDiff hact hG hτ hp g = 2 * (fixedVertexCount (InternalVertex isPinned) g : ℝ) *
      Real.cos θ - (fixedEdgeCount hG g : ℝ) := by
  have htr : τ.character g = 2 * Real.cos θ := by
    change LinearMap.trace ℝ Plane (τ g) = _; rw [hτg, trace_rotPlane]
  rw [pinned_symmetry_extended_maxwell_rule hact hG hτ hp g,
    vertexPermRep_character_eq_fixedVertexCount, edgePermRep_character_eq_fixedEdgeCount, htr]; ring

/-- **Table 4 (``) column $C_{n > 2}$**: $2 v_c \cos\theta$. -/
theorem pinned_symmetry_extended_maxwell_rotPlane_planar (hpl : IsPlanarFramework G p)
    {g : Γ} {θ : ℝ} (hτg : τ g = rotPlane θ) (hcos1 : Real.cos θ ≠ 1)
    (hcos_neg1 : Real.cos θ ≠ -1) : pinnedCharDiff hact hG hτ hp g =
      2 * (fixedVertexCount (InternalVertex isPinned) g : ℝ) * Real.cos θ := by
  rw [pinned_symmetry_extended_maxwell_rotPlane hact hG hτ hp hτg,
    fixedEdgeCount_rotPlane_eq_zero hG hpl.injective hp hτg hcos1 hcos_neg1, Nat.cast_zero,
    sub_zero]

/-- **Table 4 (``) column $C_2$**: $-2 v_c - e_2$. -/
theorem pinned_symmetry_extended_maxwell_halfTurn {g : Γ} (hτg : τ g = rotPlane Real.pi) :
    pinnedCharDiff hact hG hτ hp g =
      -2 * (fixedVertexCount (InternalVertex isPinned) g : ℝ) - (fixedEdgeCount hG g : ℝ) := by
  rw [pinned_symmetry_extended_maxwell_rotPlane hact hG hτ hp hτg, Real.cos_pi]; ring

/-- **Table 4 (``) column $\sigma$**: $-e_\sigma$. -/
theorem pinned_symmetry_extended_maxwell_reflPlane {g : Γ} {θ : ℝ} (hτg : τ g = reflPlane θ) :
    pinnedCharDiff hact hG hτ hp g = -(fixedEdgeCount hG g : ℝ) := by
  have htr : τ.character g = 0 := by
    change LinearMap.trace ℝ Plane (τ g) = _; rw [hτg, trace_reflPlane]
  rw [pinned_symmetry_extended_maxwell_rule hact hG hτ hp g,
    edgePermRep_character_eq_fixedEdgeCount, htr]; ring
end Table4

theorem fixedVertexCount_internal_le [Finite V] [MulAction Γ (InternalVertex isPinned)]
    (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1) (g : Γ) :
    fixedVertexCount (InternalVertex isPinned) g ≤ fixedVertexCount V g := by
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite (InternalVertex isPinned)
  let _ := Classical.decEq V; let _ := Classical.decEq (InternalVertex isPinned)
  rw [fixedVertexCount_eq_card_filter, fixedVertexCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn Subtype.val (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hact g i, hi]
end PinnedSymmetryMaxwell

/-! ### Pinned isotypic blocks and complete character bounds -/

section PinnedIsotypic
variable {Γ V : Type*} [Group Γ] [Fintype Γ] [MulAction Γ V] {isPinned : V → Bool}

/-- Dimension of the $\chi$-isotypic mechanism block of a symmetric pinned framework. -/
noncomputable abbrev pinnedMechBlockDim [MulAction Γ (InternalVertex isPinned)]
    (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
    (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)
    (d : ℕ) (χ : Γ → ℝ) : ℕ :=
  Module.finrank ℝ (isotypicSubmodule (pinnedMechRep hact hG hτ hp) d χ)

/-- Dimension of the $\chi$-isotypic self-stress block $s \cap X_\chi$ of a pinned framework. -/
noncomputable abbrev pinnedStressBlockDim [Fintype V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) (isPinned : V → Bool) (p : V → Plane) (d : ℕ) (χ : Γ → ℝ) : ℕ :=
  Module.finrank ℝ ↥(pinnedSelfStressSubmodule G isPinned p ⊓
    isotypicSubmodule (edgePermRep hG) d χ)

theorem finrank_isotypicSubmodule_pinnedSelfStressRep_eq [Fintype V]
    (hpin : ∀ g : Γ, ∀ i : V, isPinned (g • i) = isPinned i) {G : SimpleGraph V}
    (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane} (hτ : IsOrthogonalRepresentation τ)
    {p : V → Plane} (hp : IsEquivariantConfig τ p) {d : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ)) :
    Module.finrank ℝ (isotypicSubmodule (pinnedSelfStressRep hpin hG hτ hp) d χ) =
      pinnedStressBlockDim hG isPinned p d χ := by
  have halg : ∀ a : MonoidAlgebra ℝ Γ, (pinnedSelfStressSubmodule G isPinned p).subtype ∘ₗ
      (pinnedSelfStressRep hpin hG hτ hp).asAlgebraHom a =
      (edgePermRep hG).asAlgebraHom a ∘ₗ
        (pinnedSelfStressSubmodule G isPinned p).subtype := fun a ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hx hy => simp [LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | single g _ => ext ω; simp
  have hmap : (isotypicSubmodule (pinnedSelfStressRep hpin hG hτ hp) d χ).map
      (pinnedSelfStressSubmodule G isPinned p).subtype =
      pinnedSelfStressSubmodule G isPinned p ⊓ isotypicSubmodule (edgePermRep hG) d χ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨ω, hω⟩, hs, rfl⟩; obtain ⟨s, hs⟩ := mem_isotypicSubmodule_iff.mp hs
      refine ⟨hω, mem_isotypicSubmodule_iff.mpr ⟨s.1, ?_⟩⟩
      simpa [hs] using (DFunLike.congr_fun (halg (charProjector ℝ d χ)) s).symm
    · rintro ω ⟨hω, hv⟩; obtain ⟨v, hv⟩ := mem_isotypicSubmodule_iff.mp hv
      refine ⟨(pinnedSelfStressRep hpin hG hτ hp).asAlgebraHom (charProjector ℝ d χ) ⟨ω, hω⟩,
        mem_isotypicSubmodule_iff.mpr ⟨⟨ω, hω⟩, rfl⟩, ?_⟩
      have hc := DFunLike.congr_fun (halg (charProjector ℝ d χ)) ⟨ω, hω⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hc
      rw [Submodule.coe_subtype, hc, ← hv, ← mul_apply_eq_comp,
        (he.map (edgePermRep hG).asAlgebraHom).eq]
  dsimp only [pinnedStressBlockDim]; rw [← hmap]
  exact (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).finrank_eq

section PinnedIsotypicBounds
variable [Fintype V] [MulAction Γ (InternalVertex isPinned)]
  (hact : ∀ (g : Γ) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
  {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {τ : Representation ℝ Γ Plane}
  (hτ : IsOrthogonalRepresentation τ) {p : V → Plane} (hp : IsEquivariantConfig τ p)

theorem finrank_pinnedMech_sub_pinnedSelfStress_isotypic {d : ℕ} {χ : Γ → ℝ}
    (he : IsIdempotentElem (charProjector ℝ d χ)) : (pinnedMechBlockDim hact hG hτ hp d χ : ℝ) -
      (Module.finrank ℝ (isotypicSubmodule (pinnedSelfStressRep
        (isPinned_smul_eq_of_coe hact) hG hτ hp) d χ) : ℝ) =
      ((d : ℝ) / (Fintype.card Γ : ℝ)) * charInner (pinnedCharDiff hact hG hτ hp) χ := by
  classical
  rw [finrank_isotypicSubmodule (pinnedMechRep hact hG hτ hp) he,
    finrank_isotypicSubmodule (pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp) he,
    ← mul_sub]; congr 1; simp [charInner_def, sub_mul, Finset.sum_sub_distrib]

private theorem pinned_block_sub_eq_div {M : ℕ} (hM : Fintype.card Γ = M) (hM0 : M ≠ 0)
    {χ : Γ → ℝ} (hidem : IsIdempotentElem (charProjector ℝ 1 χ)) (hnorm : charInner χ χ = M)
    {N : ℤ} (hc : charCoeff (pinnedCharDiff hact hG hτ hp) χ = (N : ℝ) / M) :
    (pinnedMechBlockDim hact hG hτ hp 1 χ : ℤ) - (pinnedStressBlockDim hG isPinned p 1 χ : ℤ) =
      N / M ∧ (M : ℤ) * (N / M) = N := by
  have hdiff := finrank_pinnedMech_sub_pinnedSelfStress_isotypic hact hG hτ hp hidem
  rw [finrank_isotypicSubmodule_pinnedSelfStressRep_eq (isPinned_smul_eq_of_coe hact) hG hτ hp
    hidem, hM, Nat.cast_one, one_div] at hdiff
  rw [charCoeff_def, hnorm] at hc
  have hmul : (M : ℤ) * ((pinnedMechBlockDim hact hG hτ hp 1 χ : ℤ) -
      (pinnedStressBlockDim hG isPinned p 1 χ : ℤ)) = N := Int.cast_injective (α := ℝ) (by
    push_cast; rw [hdiff, hc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM0)])
  have hM0z : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM0
  exact ⟨by rw [← hmul, Int.mul_ediv_cancel_left _ hM0z],
    by rw [← hmul, Int.mul_ediv_cancel_left _ hM0z]⟩

theorem IsCompleteCharSystem.sum_neg_part_le_pinnedSelfStressDim {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {χ : ι → Γ → ℝ} (hsys : IsCompleteCharSystem ℝ d χ) (γ : ι → ℤ)
    (hγ : ∀ i : ι, (((d i * γ i : ℤ) : ℝ)) =
      ((d i : ℝ) / (Fintype.card Γ : ℝ)) * charInner (pinnedCharDiff hact hG hτ hp) (χ i)) :
    (∑ i : ι, max (0 : ℤ) (-(d i * γ i : ℤ))) ≤ (pinnedSelfStressDim G isPinned p : ℤ) := by
  classical
  have hpin := isPinned_smul_eq_of_coe hact
  rw [pinnedSelfStressDim_def, ← hsys.sum_finrank_isotypicSubmodule_eq
    (pinnedSelfStressRep hpin hG hτ hp), Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hneg : -(d i * γ i : ℤ) ≤ 0
  · rw [max_eq_left hneg]; exact Nat.cast_nonneg _
  · push Not at hneg; rw [max_eq_right hneg.le]; lift -(d i * γ i : ℤ) to ℕ using hneg.le with c hc
    have hdiff := finrank_pinnedMech_sub_pinnedSelfStress_isotypic hact hG hτ hp (hsys.idempotent i)
    have hnn : (0 : ℝ) ≤ pinnedMechBlockDim hact hG hτ hp (d i) (χ i) := Nat.cast_nonneg _
    have hc' : ((d i * γ i : ℤ) : ℝ) = -(c : ℝ) := by exact_mod_cast (by omega : d i * γ i = -c)
    rw [← hγ i, hc'] at hdiff; exact_mod_cast (by linarith : (c : ℝ) ≤ Module.finrank ℝ
      (isotypicSubmodule (pinnedSelfStressRep hpin hG hτ hp) (d i) (χ i)))

theorem IsCompleteCharSystem.sum_pos_part_le_pinnedMechDim {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {χ : ι → Γ → ℝ} (hsys : IsCompleteCharSystem ℝ d χ) (γ : ι → ℤ)
    (hγ : ∀ i : ι, (((d i * γ i : ℤ) : ℝ)) =
      ((d i : ℝ) / (Fintype.card Γ : ℝ)) * charInner (pinnedCharDiff hact hG hτ hp) (χ i)) :
    (∑ i : ι, max (0 : ℤ) (d i * γ i : ℤ)) ≤ (pinnedMechDim G isPinned p : ℤ) := by
  classical
  rw [pinnedMechDim_def, ← hsys.sum_finrank_isotypicSubmodule_eq (pinnedMechRep hact hG hτ hp),
    Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hpos : (d i * γ i : ℤ) ≤ 0
  · rw [max_eq_left hpos]; exact Nat.cast_nonneg _
  · push Not at hpos; rw [max_eq_right hpos.le]; lift (d i * γ i : ℤ) to ℕ using hpos.le with c hc
    have hdiff := finrank_pinnedMech_sub_pinnedSelfStress_isotypic hact hG hτ hp (hsys.idempotent i)
    have hnn : (0 : ℝ) ≤ Module.finrank ℝ (isotypicSubmodule
        (pinnedSelfStressRep (isPinned_smul_eq_of_coe hact) hG hτ hp) (d i) (χ i)) :=
      Nat.cast_nonneg _
    rw [← hγ i, ← hc] at hdiff; push_cast at hdiff
    exact_mod_cast (by linarith : (c : ℝ) ≤ pinnedMechBlockDim hact hG hτ hp (d i) (χ i))
end PinnedIsotypicBounds
end PinnedIsotypic

/-! ### Pinned $\mathcal{C}_s$, $\mathcal{C}_2$, and $\mathcal{C}_{2v}$ formulas -/

private theorem even_card_edgeSet_iff_of_sq_one {Γ V : Type*} [Group Γ] [Finite V] [MulAction Γ V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) {g : Γ} (hg : g * g = 1) :
    Even (Nat.card G.edgeSet) ↔ Even (fixedEdgeCount hG g) := by
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  let _ := Classical.decEq G.edgeSet
  rw [Nat.card_eq_fintype_card, fixedEdgeCount_eq_card_filter]
  exact even_card_iff_even_card_fixed_of_involutive (f := smulEdge hG g) fun e ↦ by
    rw [← smulEdge_mul, hg, smulEdge_one]
private theorem even_pinnedFreedomNumber_iff_even_edgeSet {V : Type*} (G : SimpleGraph V)
    (isPinned : V → Bool) : Even (pinnedFreedomNumber G isPinned) ↔ Even (Nat.card G.edgeSet) := by
  rw [pinnedFreedomNumber_def, Int.even_iff, Nat.even_iff]; omega

section PinnedCs
private theorem card_d1 : Fintype.card (DihedralGroup 1) = 2 := by rw [DihedralGroup.card, mul_one]
private theorem sum_d1 {M : Type*} [AddCommMonoid M] (f : DihedralGroup 1 → M) :
    (∑ g : DihedralGroup 1, f g) = f csId + f csMirror := by
  have h : (Finset.univ : Finset (DihedralGroup 1)) = {csId, csMirror} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_csId_or_csMirror g
  rw [h, Finset.sum_pair csId_ne_csMirror]

variable {V : Type*}

theorem pinned_cs_even_freedomNumber_iff_even_fixedEdgeCount [Finite V]
    [MulAction (DihedralGroup 1) V] (isPinned : V → Bool) {G : SimpleGraph V}
    (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    Even (pinnedFreedomNumber G isPinned) ↔ Even (fixedEdgeCount hG csMirror) :=
  (even_pinnedFreedomNumber_iff_even_edgeSet G isPinned).trans
    (even_card_edgeSet_iff_of_sq_one hG csMirror_mul_self)

theorem pinned_cs_two_dvd_sub_and_add [Finite V] [MulAction (DihedralGroup 1) V]
    (isPinned : V → Bool) {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    (2 : ℤ) ∣ (pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ)) ∧
    (2 : ℤ) ∣ (pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ)) := by
  rcases Int.even_or_odd (pinnedFreedomNumber G isPinned) with ⟨q, hq⟩ | ⟨q, hq⟩
  · obtain ⟨r, _⟩ := (pinned_cs_even_freedomNumber_iff_even_fixedEdgeCount isPinned hG).mp ⟨q, hq⟩
    exact ⟨⟨q - r, by omega⟩, ⟨q + r, by omega⟩⟩
  · have hne : ¬ Even (fixedEdgeCount hG csMirror) := fun he ↦ Int.not_even_iff_odd.mpr ⟨q, hq⟩
      ((pinned_cs_even_freedomNumber_iff_even_fixedEdgeCount isPinned hG).mpr he)
    obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp hne; exact ⟨⟨q - r, by omega⟩, ⟨q + r + 1, by omega⟩⟩

/-- Total self-stresses detected in a pinned framework under $\mathcal{C}_s$ symmetry. -/
noncomputable def pinnedCsDetectedSelfStresses [Finite V] [MulAction (DihedralGroup 1) V]
    {G : SimpleGraph V} (isPinned : V → Bool) (hG : IsGraphSymmetry (DihedralGroup 1) G) : ℤ :=
  max 0 (-((pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ)) / 2)) +
  max 0 (-((pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ)) / 2))
theorem pinnedCsDetectedSelfStresses_def [Finite V] [MulAction (DihedralGroup 1) V]
    {G : SimpleGraph V} (isPinned : V → Bool) (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    pinnedCsDetectedSelfStresses isPinned hG =
      max 0 (-((pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ)) / 2)) +
      max 0 (-((pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ)) / 2)) := by rfl

section PinnedCsMax
variable [Fintype V] [MulAction (DihedralGroup 1) V] {isPinned : V → Bool}
  [MulAction (DihedralGroup 1) (InternalVertex isPinned)]
  (hact : ∀ (g : DihedralGroup 1) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
  {G : SimpleGraph V} (hG : IsGraphSymmetry (DihedralGroup 1) G)
  {τ : Representation ℝ (DihedralGroup 1) Plane} (hτ : IsOrthogonalRepresentation τ)
  {p : V → Plane} (hp : IsEquivariantConfig τ p) {θ : ℝ} (hτm : τ csMirror = reflPlane θ)

include hτm in
theorem pinned_cs_charCoeff_csCharAp : charCoeff (pinnedCharDiff hact hG hτ hp) csCharAp =
    ((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG csMirror : ℝ)) / 2 := by
  rw [charCoeff_def, charInner_csCharAp_self, charInner_def, sum_d1, csId_eq_one,
    pinned_symmetry_extended_maxwell_one hact hG hτ hp,
    pinned_symmetry_extended_maxwell_reflPlane hact hG hτ hp hτm]; simp; ring
include hτm in
theorem pinned_cs_charCoeff_csCharApp : charCoeff (pinnedCharDiff hact hG hτ hp) csCharApp =
    ((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG csMirror : ℝ)) / 2 := by
  rw [charCoeff_def, charInner_csCharApp_self, charInner_def, sum_d1, csId_eq_one,
    pinned_symmetry_extended_maxwell_one hact hG hτ hp,
    pinned_symmetry_extended_maxwell_reflPlane hact hG hτ hp hτm]; simp; ring
include hτm in
theorem pinned_cs_character_sub_eq (g : DihedralGroup 1) : pinnedCharDiff hact hG hτ hp g =
    (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG csMirror : ℝ)) / 2) * csCharAp g +
    (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG csMirror : ℝ)) / 2) *
      csCharApp g := by
  rcases eq_csId_or_csMirror g with rfl | rfl
  · rw [csId_eq_one, pinned_symmetry_extended_maxwell_one hact hG hτ hp]; simp; ring
  · rw [pinned_symmetry_extended_maxwell_reflPlane hact hG hτ hp hτm]; simp; ring
include hτm in
theorem pinned_cs_finrank_sub_csCharAp_int : (pinnedMechBlockDim hact hG hτ hp 1 csCharAp : ℤ) -
    (pinnedStressBlockDim hG isPinned p 1 csCharAp : ℤ) =
    (pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ)) / 2 :=
  (pinned_block_sub_eq_div hact hG hτ hp card_d1 (by decide)
    isIdempotentElem_charProjector_csCharAp charInner_csCharAp_self
    (by push_cast; exact pinned_cs_charCoeff_csCharAp hact hG hτ hp hτm)).1
include hτm in
theorem pinned_cs_finrank_sub_csCharApp_int : (pinnedMechBlockDim hact hG hτ hp 1 csCharApp : ℤ) -
    (pinnedStressBlockDim hG isPinned p 1 csCharApp : ℤ) =
    (pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ)) / 2 :=
  (pinned_block_sub_eq_div hact hG hτ hp card_d1 (by decide)
    isIdempotentElem_charProjector_csCharApp charInner_csCharApp_self
    (by push_cast; exact pinned_cs_charCoeff_csCharApp hact hG hτ hp hτm)).1

include hact hτ hp hτm in
theorem pinnedCsDetectedSelfStresses_le_pinnedSelfStressDim :
    pinnedCsDetectedSelfStresses isPinned hG ≤ (pinnedSelfStressDim G isPinned p : ℤ) := by
  let γ : Fin 2 → ℤ :=
    ![(pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ)) / 2,
      (pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ)) / 2]
  have hmul (χ : DihedralGroup 1 → ℝ) (N : ℤ) (hi : IsIdempotentElem (charProjector ℝ 1 χ))
      (hn : charInner χ χ = 2) (hc : charCoeff (pinnedCharDiff hact hG hτ hp) χ = (N : ℝ) / 2) :
      ((N / 2 : ℤ) : ℝ) = (1 / (Fintype.card (DihedralGroup 1) : ℝ)) *
        charInner (pinnedCharDiff hact hG hτ hp) χ := by
    have h2 := congr_arg (Int.cast (R := ℝ))
      (pinned_block_sub_eq_div hact hG hτ hp card_d1 (by decide) hi hn hc).2
    push_cast at h2; rw [charCoeff_def, hn] at hc; rw [card_d1]; push_cast; linarith
  have h := isCompleteCharSystem_cs.sum_neg_part_le_pinnedSelfStressDim hact hG hτ hp γ fun i ↦ by
    fin_cases i
    · simpa [γ] using hmul csCharAp
        (pinnedFreedomNumber G isPinned - (fixedEdgeCount hG csMirror : ℤ))
        isIdempotentElem_charProjector_csCharAp charInner_csCharAp_self
        (by push_cast; exact pinned_cs_charCoeff_csCharAp hact hG hτ hp hτm)
    · simpa [γ] using hmul csCharApp
        (pinnedFreedomNumber G isPinned + (fixedEdgeCount hG csMirror : ℤ))
        isIdempotentElem_charProjector_csCharApp charInner_csCharApp_self
        (by push_cast; exact pinned_cs_charCoeff_csCharApp hact hG hτ hp hτm)
  rw [Fin.sum_univ_two] at h; simpa [pinnedCsDetectedSelfStresses_def, γ] using h
end PinnedCsMax
end PinnedCs

section PinnedC2
private theorem card_c2' : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
private theorem sum_c2' {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    (∑ g : Multiplicative (ZMod 2), f g) = f c2Id + f c2HalfTurn := by
  have h : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {c2Id, c2HalfTurn} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_c2Id_or_c2HalfTurn g
  rw [h, Finset.sum_pair c2Id_ne_c2HalfTurn]

variable {V : Type*} [Finite V] [MulAction (Multiplicative (ZMod 2)) V] {isPinned : V → Bool}
  {G : SimpleGraph V}

theorem pinned_c2_even_freedomNumber_iff_even_fixedEdgeCount
    (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G) :
    Even (pinnedFreedomNumber G isPinned) ↔ Even (fixedEdgeCount hG c2HalfTurn) :=
  (even_pinnedFreedomNumber_iff_even_edgeSet G isPinned).trans
    (even_card_edgeSet_iff_of_sq_one hG c2HalfTurn_mul_self)

theorem pinned_c2_planar_trichotomy [MulAction (Multiplicative (ZMod 2)) (InternalVertex isPinned)]
    (hact : ∀ (g : Multiplicative (ZMod 2)) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep 2) p) :
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 0 ∧
      fixedEdgeCount hG c2HalfTurn = 0) ∨
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 0 ∧
      fixedEdgeCount hG c2HalfTurn = 1) ∨
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 1 ∧
      fixedEdgeCount hG c2HalfTurn = 0) := by
  have := fixedVertexCount_internal_le hact c2HalfTurn
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    cyclicPlaneRep_two_c2HalfTurn
  omega
end PinnedC2

section PinnedC2Max
variable {V : Type*} [Fintype V] [MulAction (Multiplicative (ZMod 2)) V] {isPinned : V → Bool}
  {G : SimpleGraph V} [MulAction (Multiplicative (ZMod 2)) (InternalVertex isPinned)]
  (hact : ∀ (g : Multiplicative (ZMod 2)) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
  (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G) {p : V → Plane}
  (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)

theorem pinned_c2_charCoeff_c2CharA :
    charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharA =
      ((pinnedFreedomNumber G isPinned : ℝ) - 2 * (fixedVertexCount (InternalVertex isPinned)
        c2HalfTurn : ℝ) - (fixedEdgeCount hG c2HalfTurn : ℝ)) / 2 := by
  rw [charCoeff_def, charInner_c2CharA_self, charInner_def, sum_c2', c2Id_eq_one,
    pinned_symmetry_extended_maxwell_one hact hG _ hp,
    pinned_symmetry_extended_maxwell_halfTurn hact hG _ hp cyclicPlaneRep_two_c2HalfTurn]
  simp; ring
theorem pinned_c2_charCoeff_c2CharB :
    charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharB =
      ((pinnedFreedomNumber G isPinned : ℝ) + 2 * (fixedVertexCount (InternalVertex isPinned)
        c2HalfTurn : ℝ) + (fixedEdgeCount hG c2HalfTurn : ℝ)) / 2 := by
  rw [charCoeff_def, charInner_c2CharB_self, charInner_def, sum_c2', c2Id_eq_one,
    pinned_symmetry_extended_maxwell_one hact hG _ hp,
    pinned_symmetry_extended_maxwell_halfTurn hact hG _ hp cyclicPlaneRep_two_c2HalfTurn]
  simp; ring

theorem pinned_c2_character_sub_eq (g : Multiplicative (ZMod 2)) :
    pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp g =
      (((pinnedFreedomNumber G isPinned : ℝ) - 2 * (fixedVertexCount (InternalVertex isPinned)
        c2HalfTurn : ℝ) - (fixedEdgeCount hG c2HalfTurn : ℝ)) / 2) * c2CharA g +
      (((pinnedFreedomNumber G isPinned : ℝ) + 2 * (fixedVertexCount (InternalVertex isPinned)
        c2HalfTurn : ℝ) + (fixedEdgeCount hG c2HalfTurn : ℝ)) / 2) * c2CharB g := by
  rcases eq_c2Id_or_c2HalfTurn g with rfl | rfl
  · rw [c2Id_eq_one, pinned_symmetry_extended_maxwell_one hact hG _ hp]; simp; ring
  · rw [pinned_symmetry_extended_maxwell_halfTurn hact hG _ hp cyclicPlaneRep_two_c2HalfTurn]
    simp; ring

theorem pinned_c2_charCoeff_cases (hpl : IsPlanarFramework G p) :
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 0 →
      fixedEdgeCount hG c2HalfTurn = 0 →
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharA =
        (pinnedFreedomNumber G isPinned : ℝ) / 2 ∧
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharB =
        (pinnedFreedomNumber G isPinned : ℝ) / 2) ∧
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 0 →
      fixedEdgeCount hG c2HalfTurn = 1 →
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharA =
        ((pinnedFreedomNumber G isPinned : ℝ) - 1) / 2 ∧
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharB =
        ((pinnedFreedomNumber G isPinned : ℝ) + 1) / 2) ∧
    (fixedVertexCount (InternalVertex isPinned) c2HalfTurn = 1 →
      fixedEdgeCount hG c2HalfTurn = 0 ∧ Even (pinnedFreedomNumber G isPinned) ∧
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharA =
        ((pinnedFreedomNumber G isPinned : ℝ) - 2) / 2 ∧
      charCoeff (pinnedCharDiff hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp) c2CharB =
        ((pinnedFreedomNumber G isPinned : ℝ) + 2) / 2) := by
  have := fixedVertexCount_internal_le hact c2HalfTurn
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    cyclicPlaneRep_two_c2HalfTurn
  refine ⟨fun hvc he2 ↦ by simp [pinned_c2_charCoeff_c2CharA, pinned_c2_charCoeff_c2CharB, hvc,
      he2],
    fun hvc he2 ↦ by simp [pinned_c2_charCoeff_c2CharA, pinned_c2_charCoeff_c2CharB, hvc, he2],
    fun hvc ↦ ?_⟩
  have he2 : fixedEdgeCount hG c2HalfTurn = 0 := by omega
  refine ⟨he2, (pinned_c2_even_freedomNumber_iff_even_fixedEdgeCount hG).mpr (he2 ▸ Even.zero),
    ?_, ?_⟩ <;> simp [pinned_c2_charCoeff_c2CharA, pinned_c2_charCoeff_c2CharB, hvc, he2]

theorem pinned_c2_finrank_sub_c2CharA_int :
    (pinnedMechBlockDim hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp 1 c2CharA : ℤ) -
      (pinnedStressBlockDim hG isPinned p 1 c2CharA : ℤ) = (pinnedFreedomNumber G isPinned -
        2 * (fixedVertexCount (InternalVertex isPinned) c2HalfTurn : ℤ) -
        (fixedEdgeCount hG c2HalfTurn : ℤ)) / 2 :=
  (pinned_block_sub_eq_div hact hG _ hp card_c2' (by decide) isIdempotentElem_charProjector_c2CharA
    charInner_c2CharA_self (by push_cast; exact pinned_c2_charCoeff_c2CharA hact hG hp)).1

theorem pinned_c2_finrank_sub_c2CharB_int :
    (pinnedMechBlockDim hact hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp 1 c2CharB : ℤ) -
      (pinnedStressBlockDim hG isPinned p 1 c2CharB : ℤ) = (pinnedFreedomNumber G isPinned +
        2 * (fixedVertexCount (InternalVertex isPinned) c2HalfTurn : ℤ) +
        (fixedEdgeCount hG c2HalfTurn : ℤ)) / 2 :=
  (pinned_block_sub_eq_div hact hG _ hp card_c2' (by decide) isIdempotentElem_charProjector_c2CharB
    charInner_c2CharB_self (by push_cast; exact pinned_c2_charCoeff_c2CharB hact hG hp)).1
end PinnedC2Max

section PinnedC2v
private theorem eq_c2v (g : DihedralGroup 2) :
    g = c2vE ∨ g = c2vHalfTurn ∨ g = c2vReflH ∨ g = c2vReflV := by
  cases g with
  | r i => fin_cases i <;> [exact Or.inl c2vE_def.symm; exact Or.inr (Or.inl c2vHalfTurn_def.symm)]
  | sr i => fin_cases i <;> [exact Or.inr (Or.inr (Or.inr c2vReflV_def.symm));
      exact Or.inr (Or.inr (Or.inl c2vReflH_def.symm))]
private theorem eq_fin4' (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +revert
private theorem card_c2v : Fintype.card (DihedralGroup 2) = 4 := by rw [DihedralGroup.card]
private theorem inv_c2v (g : DihedralGroup 2) : g⁻¹ = g := by
  rcases eq_c2v g with rfl | rfl | rfl | rfl <;>
    simp only [c2vE_def, c2vHalfTurn_def, c2vReflH_def, c2vReflV_def] <;> decide
private theorem mul_self_c2v (g : DihedralGroup 2) : g * g = 1 := by
  nth_rw 1 [← inv_c2v g]; exact inv_mul_cancel g
private theorem charInner_c2v (a : Fin 4) :
    charInner (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a)
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) = 4 := by
  rw [charInner_def, sum_dihedralGroup_two]; simp only [inv_c2v]
  rcases eq_fin4' a with rfl | rfl | rfl | rfl <;> norm_num

section PinnedC2vParity
variable {V : Type*} [Finite V] [MulAction (DihedralGroup 2) V] {isPinned : V → Bool}
  {G : SimpleGraph V}

theorem pinned_c2v_planar_cases [MulAction (DihedralGroup 2) (InternalVertex isPinned)]
    (hact : ∀ (g : DihedralGroup 2) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 0 ∧
      fixedEdgeCount hG c2vHalfTurn = 0) ∨
    (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 0 ∧
      fixedEdgeCount hG c2vHalfTurn = 1) ∨
    (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 1 ∧
      fixedEdgeCount hG c2vHalfTurn = 0) := by
  have := fixedVertexCount_internal_le hact c2vHalfTurn
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp dihedralPlaneRep_c2vHalfTurn
  omega

theorem pinned_even_freedomNumber_iff_c2v (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    Even (pinnedFreedomNumber G isPinned) ↔ fixedEdgeCount hG c2vHalfTurn = 0 ∧
      Even (fixedEdgeCount hG c2vReflH) ∧ Even (fixedEdgeCount hG c2vReflV) := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have h2 := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vHalfTurn)
  have hh := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vReflH)
  have hv := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vReflV)
  rw [even_pinnedFreedomNumber_iff_even_edgeSet]
  refine ⟨fun hev ↦ ?_, fun ⟨he2, _, _⟩ ↦ h2.mpr (he2 ▸ Even.zero)⟩
  obtain ⟨r, _⟩ := h2.mp hev; exact ⟨by omega, hh.mp hev, hv.mp hev⟩

theorem pinned_odd_freedomNumber_iff_c2v (hG : IsGraphSymmetry (DihedralGroup 2) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) :
    Odd (pinnedFreedomNumber G isPinned) ↔ fixedEdgeCount hG c2vHalfTurn = 1 ∧
      Odd (fixedEdgeCount hG c2vReflH) ∧ Odd (fixedEdgeCount hG c2vReflV) := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    dihedralPlaneRep_c2vHalfTurn
  have h2 := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vHalfTurn)
  have hh := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vReflH)
  have hv := even_card_edgeSet_iff_of_sq_one hG (mul_self_c2v c2vReflV)
  rw [← Int.not_even_iff_odd, even_pinnedFreedomNumber_iff_even_edgeSet, ← Nat.not_even_iff_odd,
    ← Nat.not_even_iff_odd, ← hh, ← hv]
  refine ⟨fun hne ↦ ?_, fun ⟨he2, _, _⟩ hev ↦ ?_⟩
  · have hne2 : ¬ Even (fixedEdgeCount hG c2vHalfTurn) := fun h ↦ hne (h2.mpr h)
    obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp hne2; exact ⟨by omega, hne, hne⟩
  · obtain ⟨r, _⟩ := h2.mp hev; omega
end PinnedC2vParity

section PinnedC2vMax
variable {V : Type*} [Fintype V] [MulAction (DihedralGroup 2) V] (isPinned : V → Bool)
  {G : SimpleGraph V} [MulAction (DihedralGroup 2) (InternalVertex isPinned)]

/-- Integer multiplicity $\alpha_1$ of $A_1$ in $\Gamma(m) - \Gamma(s)$ for a pinned framework. -/
noncomputable def pinnedC2vAlpha1 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vReflH : ℤ)
    - (fixedEdgeCount hG c2vReflV : ℤ)) / 4
/-- Integer multiplicity $\alpha_2$ of $A_2$ in $\Gamma(m) - \Gamma(s)$ for a pinned framework. -/
noncomputable def pinnedC2vAlpha2 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℤ)
    - (fixedEdgeCount hG c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vReflH : ℤ)
    + (fixedEdgeCount hG c2vReflV : ℤ)) / 4
/-- Integer multiplicity $\beta_1$ of $B_1$ in $\Gamma(m) - \Gamma(s)$ for a pinned framework. -/
noncomputable def pinnedC2vBeta1 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vReflH : ℤ)
    + (fixedEdgeCount hG c2vReflV : ℤ)) / 4
/-- Integer multiplicity $\beta_2$ of $B_2$ in $\Gamma(m) - \Gamma(s)$ for a pinned framework. -/
noncomputable def pinnedC2vBeta2 (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  (pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℤ)
    + (fixedEdgeCount hG c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vReflH : ℤ)
    - (fixedEdgeCount hG c2vReflV : ℤ)) / 4
theorem pinnedC2vAlpha1_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vAlpha1 isPinned hG = (pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount
      (InternalVertex isPinned) c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ) -
      (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) / 4 := by rfl
theorem pinnedC2vAlpha2_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vAlpha2 isPinned hG = (pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount
      (InternalVertex isPinned) c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ) +
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ)) / 4 := by rfl
theorem pinnedC2vBeta1_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vBeta1 isPinned hG = (pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount
      (InternalVertex isPinned) c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ) -
      (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ)) / 4 := by rfl
theorem pinnedC2vBeta2_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vBeta2 isPinned hG = (pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount
      (InternalVertex isPinned) c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ) +
      (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) / 4 := by rfl

/-- Total self-stresses detected by $\mathcal{C}_{2v}$ in a pinned framework. -/
noncomputable def pinnedC2vDetectedSelfStresses (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (-pinnedC2vAlpha1 isPinned hG) + max 0 (-pinnedC2vAlpha2 isPinned hG) +
  max 0 (-pinnedC2vBeta1 isPinned hG) + max 0 (-pinnedC2vBeta2 isPinned hG)
/-- Total mechanisms detected by $\mathcal{C}_{2v}$ in a pinned framework. -/
noncomputable def pinnedC2vDetectedMechanisms (hG : IsGraphSymmetry (DihedralGroup 2) G) : ℤ :=
  max 0 (pinnedC2vAlpha1 isPinned hG) + max 0 (pinnedC2vAlpha2 isPinned hG) +
  max 0 (pinnedC2vBeta1 isPinned hG) + max 0 (pinnedC2vBeta2 isPinned hG)
theorem pinnedC2vDetectedSelfStresses_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vDetectedSelfStresses isPinned hG = max 0 (-pinnedC2vAlpha1 isPinned hG) +
      max 0 (-pinnedC2vAlpha2 isPinned hG) + max 0 (-pinnedC2vBeta1 isPinned hG) +
      max 0 (-pinnedC2vBeta2 isPinned hG) := by rfl
theorem pinnedC2vDetectedMechanisms_def (hG : IsGraphSymmetry (DihedralGroup 2) G) :
    pinnedC2vDetectedMechanisms isPinned hG = max 0 (pinnedC2vAlpha1 isPinned hG) +
      max 0 (pinnedC2vAlpha2 isPinned hG) + max 0 (pinnedC2vBeta1 isPinned hG) +
      max 0 (pinnedC2vBeta2 isPinned hG) := by rfl

variable {isPinned}

/-- Virtual character $\Gamma(m) - \Gamma(s)$ of a $\mathcal{C}_{2v}$-pinned framework. -/
noncomputable abbrev pinnedC2vCharDiff
    (hact : ∀ (g : DihedralGroup 2) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (g : DihedralGroup 2) : ℝ :=
  pinnedCharDiff hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp g

variable (hact : ∀ (g : DihedralGroup 2) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
  (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
  (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)

private theorem charCoeff_pinned_c2v_eval (a : Fin 4) (χ : DihedralGroup 2 → ℝ)
    (hχ : χ = ![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) :
    charCoeff (pinnedC2vCharDiff hact hG hp) χ = ((pinnedFreedomNumber G isPinned : ℝ) * χ c2vE +
      (-2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℝ) -
        (fixedEdgeCount hG c2vHalfTurn : ℝ)) * χ c2vHalfTurn +
      (-(fixedEdgeCount hG c2vReflH : ℝ)) * χ c2vReflH +
      (-(fixedEdgeCount hG c2vReflV : ℝ)) * χ c2vReflV) / 4 := by
  rw [charCoeff_def, hχ, charInner_c2v a, ← hχ, charInner_def, sum_dihedralGroup_two]
  dsimp only [pinnedC2vCharDiff]
  rw [c2vE_eq_one, pinned_symmetry_extended_maxwell_one hact hG _ hp,
    pinned_symmetry_extended_maxwell_halfTurn hact hG _ hp dihedralPlaneRep_c2vHalfTurn,
    pinned_symmetry_extended_maxwell_reflPlane hact hG _ hp dihedralPlaneRep_c2vReflH,
    pinned_symmetry_extended_maxwell_reflPlane hact hG _ hp dihedralPlaneRep_c2vReflV]
  simp only [inv_c2v]; ring

theorem charCoeff_pinnedC2vCharDiff :
    charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharA1 = ((pinnedFreedomNumber G isPinned : ℝ) -
      2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℝ) -
      (fixedEdgeCount hG c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
      (fixedEdgeCount hG c2vReflV : ℝ)) / 4 ∧
    charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharA2 = ((pinnedFreedomNumber G isPinned : ℝ) -
      2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℝ) -
      (fixedEdgeCount hG c2vHalfTurn : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
      (fixedEdgeCount hG c2vReflV : ℝ)) / 4 ∧
    charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharB1 = ((pinnedFreedomNumber G isPinned : ℝ) +
      2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℝ) +
      (fixedEdgeCount hG c2vHalfTurn : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
      (fixedEdgeCount hG c2vReflV : ℝ)) / 4 ∧
    charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharB2 = ((pinnedFreedomNumber G isPinned : ℝ) +
      2 * (fixedVertexCount (InternalVertex isPinned) c2vHalfTurn : ℝ) +
      (fixedEdgeCount hG c2vHalfTurn : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
      (fixedEdgeCount hG c2vReflV : ℝ)) / 4 := by
  have h0 := charCoeff_pinned_c2v_eval hact hG hp 0 c2vCharA1 rfl
  have h1 := charCoeff_pinned_c2v_eval hact hG hp 1 c2vCharA2 rfl
  have h2 := charCoeff_pinned_c2v_eval hact hG hp 2 c2vCharB1 rfl
  have h3 := charCoeff_pinned_c2v_eval hact hG hp 3 c2vCharB2 rfl
  simp only [c2vCharA1_apply, c2vCharA2_c2vE, c2vCharA2_c2vHalfTurn, c2vCharA2_c2vReflH,
    c2vCharA2_c2vReflV, c2vCharB1_c2vE, c2vCharB1_c2vHalfTurn, c2vCharB1_c2vReflH,
    c2vCharB1_c2vReflV, c2vCharB2_c2vE, c2vCharB2_c2vHalfTurn, c2vCharB2_c2vReflH,
    c2vCharB2_c2vReflV] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem pinnedC2vCharDiff_eq_linear_combination (g : DihedralGroup 2) :
    pinnedC2vCharDiff hact hG hp g =
      charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharA1 * c2vCharA1 g +
      charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharA2 * c2vCharA2 g +
      charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharB1 * c2vCharB1 g +
      charCoeff (pinnedC2vCharDiff hact hG hp) c2vCharB2 * c2vCharB2 g := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  rw [ha1, ha2, hb1, hb2]; dsimp only [pinnedC2vCharDiff]
  rcases eq_c2v g with rfl | rfl | rfl | rfl
  · rw [c2vE_eq_one, pinned_symmetry_extended_maxwell_one hact hG _ hp]
    simp only [← c2vE_eq_one, c2vCharA1_apply, c2vCharA2_c2vE, c2vCharB1_c2vE, c2vCharB2_c2vE]; ring
  · rw [pinned_symmetry_extended_maxwell_halfTurn hact hG _ hp dihedralPlaneRep_c2vHalfTurn]
    simp; ring
  · rw [pinned_symmetry_extended_maxwell_reflPlane hact hG _ hp dihedralPlaneRep_c2vReflH]
    simp; ring
  · rw [pinned_symmetry_extended_maxwell_reflPlane hact hG _ hp dihedralPlaneRep_c2vReflV]
    simp; ring

theorem pinned_c2v_eq_vc0_e20_charDiff
    (hvc : fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 0)
    (he2 : fixedEdgeCount hG c2vHalfTurn = 0) (g : DihedralGroup 2) :
    pinnedC2vCharDiff hact hG hp g =
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharA1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharA2 g +
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharB1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ)) / 4) * c2vCharB2 g := by
  obtain ⟨h0, h1, h2, h3⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  rw [pinnedC2vCharDiff_eq_linear_combination, h0, h1, h2, h3, hvc, he2]; push_cast; ring

theorem pinned_c2v_eq_vc0_e21_charDiff
    (hvc : fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 0)
    (he2 : fixedEdgeCount hG c2vHalfTurn = 1) (g : DihedralGroup 2) :
    pinnedC2vCharDiff hact hG hp g =
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4) * c2vCharA1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 1) / 4) * c2vCharA2 g +
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) + 1) / 4) * c2vCharB1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 1) / 4) * c2vCharB2 g := by
  obtain ⟨h0, h1, h2, h3⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  rw [pinnedC2vCharDiff_eq_linear_combination, h0, h1, h2, h3, hvc, he2]; push_cast; ring

theorem pinned_c2v_eq_vc1_charDiff (hpl : IsPlanarFramework G p)
    (hvc : fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 1) (g : DihedralGroup 2) :
    pinnedC2vCharDiff hact hG hp g =
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) - 2) / 4) * c2vCharA1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) - 2) / 4) * c2vCharA2 g +
      (((pinnedFreedomNumber G isPinned : ℝ) - (fixedEdgeCount hG c2vReflH : ℝ) +
        (fixedEdgeCount hG c2vReflV : ℝ) + 2) / 4) * c2vCharB1 g +
      (((pinnedFreedomNumber G isPinned : ℝ) + (fixedEdgeCount hG c2vReflH : ℝ) -
        (fixedEdgeCount hG c2vReflV : ℝ) + 2) / 4) * c2vCharB2 g := by
  have := fixedVertexCount_internal_le hact c2vHalfTurn
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp dihedralPlaneRep_c2vHalfTurn
  have he2 : fixedEdgeCount hG c2vHalfTurn = 0 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  rw [pinnedC2vCharDiff_eq_linear_combination, c0, c1, c2, c3, hvc, he2]; push_cast; ring

private theorem finrank_sub_pinned_c2v_aux (a : Fin 4) {N : ℤ}
    (hc : charCoeff (pinnedC2vCharDiff hact hG hp)
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) = (N : ℝ) / 4) :
    (pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) : ℤ) - (pinnedStressBlockDim hG isPinned p 1
      (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) : ℤ) = N / 4 ∧ 4 * (N / 4) = N := by
  have he : IsIdempotentElem
      (charProjector ℝ 1 (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a)) := by
    have h := isCompleteCharSystem_c2v.idempotent a
    have hd : (![1, 1, 1, 1] a : ℕ) = 1 := by rcases eq_fin4' a with rfl | rfl | rfl | rfl <;> rfl
    rwa [hd] at h
  exact pinned_block_sub_eq_div hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp card_c2v
    (by decide) he (charInner_c2v a) hc

theorem finrank_pinnedMech_sub_pinnedSelfStress_c2v :
    ((pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharA1 : ℤ)
      - (pinnedStressBlockDim hG isPinned p 1 c2vCharA1 : ℤ) = pinnedC2vAlpha1 isPinned hG ∧
      4 * pinnedC2vAlpha1 isPinned hG = pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount
        (InternalVertex isPinned) c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ) -
        (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) ∧
    ((pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharA2 : ℤ)
      - (pinnedStressBlockDim hG isPinned p 1 c2vCharA2 : ℤ) = pinnedC2vAlpha2 isPinned hG ∧
      4 * pinnedC2vAlpha2 isPinned hG = pinnedFreedomNumber G isPinned - 2 * (fixedVertexCount
        (InternalVertex isPinned) c2vHalfTurn : ℤ) - (fixedEdgeCount hG c2vHalfTurn : ℤ) +
        (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ)) ∧
    ((pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharB1 : ℤ)
      - (pinnedStressBlockDim hG isPinned p 1 c2vCharB1 : ℤ) = pinnedC2vBeta1 isPinned hG ∧
      4 * pinnedC2vBeta1 isPinned hG = pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount
        (InternalVertex isPinned) c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ) -
        (fixedEdgeCount hG c2vReflH : ℤ) + (fixedEdgeCount hG c2vReflV : ℤ)) ∧
    ((pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharB2 : ℤ)
      - (pinnedStressBlockDim hG isPinned p 1 c2vCharB2 : ℤ) = pinnedC2vBeta2 isPinned hG ∧
      4 * pinnedC2vBeta2 isPinned hG = pinnedFreedomNumber G isPinned + 2 * (fixedVertexCount
        (InternalVertex isPinned) c2vHalfTurn : ℤ) + (fixedEdgeCount hG c2vHalfTurn : ℤ) +
        (fixedEdgeCount hG c2vReflH : ℤ) - (fixedEdgeCount hG c2vReflV : ℤ)) := by
  obtain ⟨c0, c1, c2, c3⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  exact ⟨finrank_sub_pinned_c2v_aux hact hG hp 0 (by push_cast; exact c0),
    finrank_sub_pinned_c2v_aux hact hG hp 1 (by push_cast; exact c1),
    finrank_sub_pinned_c2v_aux hact hG hp 2 (by push_cast; exact c2),
    finrank_sub_pinned_c2v_aux hact hG hp 3 (by push_cast; exact c3)⟩

private theorem pinned_c2v_hγ (a : Fin 4) :
    ((((![1, 1, 1, 1] : Fin 4 → ℕ) a : ℤ) * ![pinnedC2vAlpha1 isPinned hG,
      pinnedC2vAlpha2 isPinned hG, pinnedC2vBeta1 isPinned hG,
      pinnedC2vBeta2 isPinned hG] a : ℤ) : ℝ) =
      (((![1, 1, 1, 1] : Fin 4 → ℕ) a : ℝ) / (Fintype.card (DihedralGroup 2) : ℝ)) *
        charInner (pinnedC2vCharDiff hact hG hp)
          (![c2vCharA1, c2vCharA2, c2vCharB1, c2vCharB2] a) := by
  rw [card_c2v]; have h4 := charInner_c2v a
  obtain ⟨⟨_, ha1⟩, ⟨_, ha2⟩, ⟨_, hb1⟩, ⟨_, hb2⟩⟩ :=
    finrank_pinnedMech_sub_pinnedSelfStress_c2v hact hG hp
  obtain ⟨c0, c1, c2, c3⟩ := charCoeff_pinnedC2vCharDiff hact hG hp
  rw [charCoeff_def] at c0 c1 c2 c3
  rcases eq_fin4' a with rfl | rfl | rfl | rfl <;> (dsimp at h4 ⊢; simp only [h4] at c0 c1 c2 c3)
  · have h := congr_arg (Int.cast (R := ℝ)) ha1; push_cast at h c0 ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ)) ha2; push_cast at h c1 ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ)) hb1; push_cast at h c2 ⊢; linarith
  · have h := congr_arg (Int.cast (R := ℝ)) hb2; push_cast at h c3 ⊢; linarith

include hact hp in
theorem pinnedC2vDetectedSelfStresses_le_pinnedSelfStressDim :
    pinnedC2vDetectedSelfStresses isPinned hG ≤ (pinnedSelfStressDim G isPinned p : ℤ) := by
  have h := isCompleteCharSystem_c2v.sum_neg_part_le_pinnedSelfStressDim hact hG
    (isOrthogonalRepresentation_dihedralPlaneRep 2) hp ![pinnedC2vAlpha1 isPinned hG,
      pinnedC2vAlpha2 isPinned hG, pinnedC2vBeta1 isPinned hG, pinnedC2vBeta2 isPinned hG]
    (pinned_c2v_hγ hact hG hp)
  rw [Fin.sum_univ_four] at h; simpa [pinnedC2vDetectedSelfStresses_def, add_assoc] using h

include hact hp in
theorem pinnedC2vDetectedMechanisms_le_pinnedMechDim :
    pinnedC2vDetectedMechanisms isPinned hG ≤ (pinnedMechDim G isPinned p : ℤ) := by
  have h := isCompleteCharSystem_c2v.sum_pos_part_le_pinnedMechDim hact hG
    (isOrthogonalRepresentation_dihedralPlaneRep 2) hp ![pinnedC2vAlpha1 isPinned hG,
      pinnedC2vAlpha2 isPinned hG, pinnedC2vBeta1 isPinned hG, pinnedC2vBeta2 isPinned hG]
    (pinned_c2v_hγ hact hG hp)
  rw [Fin.sum_univ_four] at h; simpa [pinnedC2vDetectedMechanisms_def, add_assoc] using h

theorem pinnedC2v_isotypic_lower_bounds :
    -pinnedC2vAlpha1 isPinned hG ≤ (pinnedStressBlockDim hG isPinned p 1 c2vCharA1 : ℤ) ∧
    -pinnedC2vBeta2 isPinned hG ≤ (pinnedStressBlockDim hG isPinned p 1 c2vCharB2 : ℤ) ∧
    pinnedC2vAlpha2 isPinned hG ≤ (pinnedMechBlockDim hact hG
      (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharA2 : ℤ) ∧
    pinnedC2vBeta1 isPinned hG ≤ (pinnedMechBlockDim hact hG
      (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1 c2vCharB1 : ℤ) := by
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩⟩ :=
    finrank_pinnedMech_sub_pinnedSelfStress_c2v hact hG hp
  omega
end PinnedC2vMax
end PinnedC2v

/-! ### Example 5 (Figure 12): Abstract $\mathcal{C}_{2v}$ analysis and planar witness -/

section Example5Analysis
private theorem example5_cs_subgroup {V : Type*} [Fintype V] [MulAction (DihedralGroup 2) V]
    {isPinned : V → Bool} {G : SimpleGraph V}
    [MulAction (DihedralGroup 2) (InternalVertex isPinned)]
    (hact : ∀ (g : DihedralGroup 2) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p) (hk : pinnedFreedomNumber G isPinned = 4)
    (j : ZMod 2) {θ : ℝ}
    (hτm : ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 j)) csMirror = reflPlane θ)
    (e_j : ℕ) (hef : fixedEdgeCount hG (DihedralGroup.sr j) = e_j) :
    let _ := MulAction.compHom V (reflSubgroupHom 2 j)
    let _ := MulAction.compHom (InternalVertex isPinned) (reflSubgroupHom 2 j)
    ∃ (hGj : IsGraphSymmetry (DihedralGroup 1) G)
      (hτj : IsOrthogonalRepresentation ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 j)))
      (hpj : IsEquivariantConfig ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 j)) p),
      (∀ g : DihedralGroup 1,
        pinnedCharDiff (fun g i ↦ hact (reflSubgroupHom 2 j g) i) hGj hτj hpj g =
          (((4 : ℝ) - (e_j : ℝ)) / 2) * csCharAp g +
          (((4 : ℝ) + (e_j : ℝ)) / 2) * csCharApp g) ∧
      pinnedCsDetectedSelfStresses isPinned hGj =
        max 0 (-((4 - (e_j : ℤ)) / 2)) + max 0 (-((4 + (e_j : ℤ)) / 2)) := by
  dsimp only; let _ := MulAction.compHom V (reflSubgroupHom 2 j)
  let _ := MulAction.compHom (InternalVertex isPinned) (reflSubgroupHom 2 j)
  obtain ⟨hGj, hτj, hpj, hej⟩ := c2v_restrict_to_reflSubgroup hG hp j
  rw [← csMirror_def] at hej; rw [hef] at hej; refine ⟨hGj, hτj, hpj, fun g ↦ ?_, ?_⟩
  · rw [pinned_cs_character_sub_eq _ hGj hτj hpj hτm g, hk, hej]; push_cast; ring
  · rw [pinnedCsDetectedSelfStresses_def, hk, hej]

/-- **Example 5 (``, lines 2365--2371)**: for any planar $\mathcal{C}_{2v}$
pinned framework with $v_{\mathrm{int}} = 553$, $e = 1102$, $v_c = 1$, $e_{\sigma_v} = 18$, and
$e_{\sigma_h} = 4$, we have $k = 4$, $e_2 = 0$,
$\Gamma(m) - \Gamma(s) = -5A_1 + 6A_2 + 5B_1 - 2B_2$,
$s \ge 7$ ($5$ in $A_1$, $2$ in $B_2$), $m \ge 11$ ($6$ in $A_2$, $5$ in $B_1$), while
$\mathcal{C}_s(\sigma_v)$ detects $7$ and $\mathcal{C}_s(\sigma_h)$ detects $0$. -/
theorem pinned_c2v_example5_analysis {V : Type*} [Fintype V] [MulAction (DihedralGroup 2) V]
    {isPinned : V → Bool} {G : SimpleGraph V}
    [MulAction (DihedralGroup 2) (InternalVertex isPinned)]
    (hact : ∀ (g : DihedralGroup 2) (i : InternalVertex isPinned), (g • i).1 = g • i.1)
    (hG : IsGraphSymmetry (DihedralGroup 2) G) {p : V → Plane} (hpl : IsPlanarFramework G p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 2) p)
    (hv : Nat.card (InternalVertex isPinned) = 553) (he : Nat.card G.edgeSet = 1102)
    (hvc : fixedVertexCount (InternalVertex isPinned) c2vHalfTurn = 1)
    (hev : fixedEdgeCount hG c2vReflV = 18) (heh : fixedEdgeCount hG c2vReflH = 4) :
    pinnedFreedomNumber G isPinned = 4 ∧ fixedEdgeCount hG c2vHalfTurn = 0 ∧
    pinnedC2vAlpha1 isPinned hG = -5 ∧ pinnedC2vAlpha2 isPinned hG = 6 ∧
    pinnedC2vBeta1 isPinned hG = 5 ∧ pinnedC2vBeta2 isPinned hG = -2 ∧
    (∀ g : DihedralGroup 2, pinnedC2vCharDiff hact hG hp g =
      -5 * c2vCharA1 g + 6 * c2vCharA2 g + 5 * c2vCharB1 g - 2 * c2vCharB2 g) ∧
    5 ≤ pinnedStressBlockDim hG isPinned p 1 c2vCharA1 ∧
    2 ≤ pinnedStressBlockDim hG isPinned p 1 c2vCharB2 ∧
    6 ≤ pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1
      c2vCharA2 ∧
    5 ≤ pinnedMechBlockDim hact hG (isOrthogonalRepresentation_dihedralPlaneRep 2) hp 1
      c2vCharB1 ∧
    pinnedC2vDetectedSelfStresses isPinned hG = 7 ∧ 7 ≤ pinnedSelfStressDim G isPinned p ∧
    pinnedC2vDetectedMechanisms isPinned hG = 11 ∧ 11 ≤ pinnedMechDim G isPinned p ∧
    (let _ := MulAction.compHom V (reflSubgroupHom 2 0)
     let _ := MulAction.compHom (InternalVertex isPinned) (reflSubgroupHom 2 0)
     ∃ (hGv : IsGraphSymmetry (DihedralGroup 1) G)
       (hτv : IsOrthogonalRepresentation ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 0)))
       (hpv : IsEquivariantConfig ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 0)) p),
       (∀ g : DihedralGroup 1,
         pinnedCharDiff (fun g i ↦ hact (reflSubgroupHom 2 0 g) i) hGv hτv hpv g =
           -7 * csCharAp g + 11 * csCharApp g) ∧ pinnedCsDetectedSelfStresses isPinned hGv = 7) ∧
    (let _ := MulAction.compHom V (reflSubgroupHom 2 1)
     let _ := MulAction.compHom (InternalVertex isPinned) (reflSubgroupHom 2 1)
     ∃ (hGh : IsGraphSymmetry (DihedralGroup 1) G)
       (hτh : IsOrthogonalRepresentation ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 1)))
       (hph : IsEquivariantConfig ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 1)) p),
       (∀ g : DihedralGroup 1,
         pinnedCharDiff (fun g i ↦ hact (reflSubgroupHom 2 1 g) i) hGh hτh hph g =
           4 * csCharApp g) ∧ pinnedCsDetectedSelfStresses isPinned hGh = 0) := by
  have hk : pinnedFreedomNumber G isPinned = 4 := by rw [pinnedFreedomNumber_def, hv, he]; norm_num
  have := fixedVertexCount_internal_le hact c2vHalfTurn
  have := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp dihedralPlaneRep_c2vHalfTurn
  have he2 : fixedEdgeCount hG c2vHalfTurn = 0 := by omega
  obtain ⟨⟨_, ha1⟩, ⟨_, ha2⟩, ⟨_, hb1⟩, ⟨_, hb2⟩⟩ :=
    finrank_pinnedMech_sub_pinnedSelfStress_c2v hact hG hp
  rw [hk, hvc, he2, hev, heh] at ha1 ha2 hb1 hb2
  have ha1' : pinnedC2vAlpha1 isPinned hG = -5 := by omega
  have ha2' : pinnedC2vAlpha2 isPinned hG = 6 := by omega
  have hb1' : pinnedC2vBeta1 isPinned hG = 5 := by omega
  have hb2' : pinnedC2vBeta2 isPinned hG = -2 := by omega
  have hdet_s : pinnedC2vDetectedSelfStresses isPinned hG = 7 := by
    rw [pinnedC2vDetectedSelfStresses_def, ha1', ha2', hb1', hb2']; decide
  have hdet_m : pinnedC2vDetectedMechanisms isPinned hG = 11 := by
    rw [pinnedC2vDetectedMechanisms_def, ha1', ha2', hb1', hb2']; decide
  have hbs := pinnedC2v_isotypic_lower_bounds hact hG hp; rw [ha1', ha2', hb1', hb2'] at hbs
  have hds := pinnedC2vDetectedSelfStresses_le_pinnedSelfStressDim hact hG hp
  have hdm := pinnedC2vDetectedMechanisms_le_pinnedMechDim hact hG hp
  rw [hdet_s] at hds; rw [hdet_m] at hdm
  have hτ0 : ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 0)) csMirror = reflPlane 0 := by
    rw [csMirror_def, MonoidHom.comp_apply, reflSubgroupHom_sr, ← c2vReflV_def]
    exact dihedralPlaneRep_c2vReflV
  have hτ1 : ((dihedralPlaneRep 2).comp (reflSubgroupHom 2 1)) csMirror = reflPlane Real.pi := by
    rw [csMirror_def, MonoidHom.comp_apply, reflSubgroupHom_sr, ← c2vReflH_def]
    exact dihedralPlaneRep_c2vReflH
  have hev' : fixedEdgeCount hG (DihedralGroup.sr 0) = 18 := by rw [← c2vReflV_def]; exact hev
  have heh' : fixedEdgeCount hG (DihedralGroup.sr 1) = 4 := by rw [← c2vReflH_def]; exact heh
  obtain ⟨hGv, hτv, hpv, hv1, hv2⟩ := example5_cs_subgroup hact hG hp hk 0 hτ0 18 hev'
  obtain ⟨hGh, hτh, hph, hh1, hh2⟩ := example5_cs_subgroup hact hG hp hk 1 hτ1 4 heh'
  refine ⟨hk, he2, ha1', ha2', hb1', hb2', fun g ↦ ?_, by omega, by omega, by omega, by omega,
    hdet_s, by omega, hdet_m, by omega, ⟨hGv, hτv, hpv, fun g ↦ by rw [hv1]; ring, by
      rw [hv2]; decide⟩, ⟨hGh, hτh, hph, fun g ↦ by rw [hh1]; ring, by rw [hh2]; decide⟩⟩
  rw [pinned_c2v_eq_vc1_charDiff hact hG hp hpl hvc g, hk, heh, hev]; push_cast; ring
end Example5Analysis

end Papers.arxiv_2108_06620
