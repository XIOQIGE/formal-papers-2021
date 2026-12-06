module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.Preliminaries

/-!
# Periodicity Rigidity on Ascending HNN-Extensions

This module formalizes the periodicity rigidity theory for configurations, subshifts, and subshifts
of finite type on ascending HNN-extensions $G *_\psi$ from Eduardo Silva, *Subshifts and colorings
on ascending HNN-extensions of finitely generated abelian groups* (`arXiv:2103.04414v3`):

1. **$H$-periodic and equal-same-level $G$-sections**: `IsGSectionPeriodic` and
   `HasEqualSameLevelGSections`, together with definitional, coordinatewise, monochromatic
   (`H = ⊤`), shift-transport, and `[Nontrivial]` positive and negative witness APIs.
2. **Level-threshold $H$-periodicity and shared-base rigidity**: for a commutative group `G` and a
   `ψ`-invariant subgroup `H ≤ G`, stabilizer inclusion `of (ψ^[ℓ] h) ∈ shiftStabilizer x` (`h ∈ H`)
   forces every $G$-section of level at least `ℓ` to be `H`-periodic
   (`isGSectionPeriodic_of_level_ge`), and when `H = ⊤` forces elements of the same level sharing a
   common base $G$-section of level at least `ℓ` to carry the same symbol
   (`eq_of_shared_base_gSection_of_level_ge`, `eq_of_same_level_shared_base`,
   `eq_of_same_level_exists_common_base`).
3. **Strong periodicity consequences**: if `x` is strongly periodic and
   `of (ψ^[ℓ] h) ∈ shiftStabilizer x` for all `h ∈ H`, then every $G$-section of `x` is
   `H`-periodic (`isGSectionPeriodic_of_isStronglyPeriodic`), and when `H = ⊤` all same-level
   $G$-sections coincide (`hasEqualSameLevelGSections_of_isStronglyPeriodic`).
4. **Subshift and SFT rigidity**: every subshift `X` containing `x` contains a configuration
   `y ∈ X` with all $G$-sections `H`-periodic (`exists_mem_all_gSectionPeriodic`), and if moreover
   `X` is a subshift of finite type and `H = ⊤`, then `X` contains a strongly periodic
   configuration with monochromatic equal same-level $G$-sections
   (`exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType`, `weak_periodicity_rigidity`).

## Main declarations

* `Papers.arxiv_2103_04414.IsGSectionPeriodic`
* `Papers.arxiv_2103_04414.HasEqualSameLevelGSections`
* `Papers.arxiv_2103_04414.isGSectionPeriodic_of_level_ge`
* `Papers.arxiv_2103_04414.eq_of_shared_base_gSection_of_level_ge`
* `Papers.arxiv_2103_04414.eq_of_same_level_shared_base`
* `Papers.arxiv_2103_04414.eq_of_same_level_exists_common_base`
* `Papers.arxiv_2103_04414.isGSectionPeriodic_of_isStronglyPeriodic`
* `Papers.arxiv_2103_04414.hasEqualSameLevelGSections_of_isStronglyPeriodic`
* `Papers.arxiv_2103_04414.exists_mem_all_gSectionPeriodic`
* `Papers.arxiv_2103_04414.exists_mem_hasEqualSameLevelGSections`
* `Papers.arxiv_2103_04414.exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType`
* `Papers.arxiv_2103_04414.weak_periodicity_rigidity`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Section 2.3 (`$G$-section`): `IsGSectionPeriodic`, `HasEqualSameLevelGSections`.
  - Proposition 3.1: `isGSectionPeriodic_of_level_ge`, `eq_of_shared_base_gSection_of_level_ge`,
    `eq_of_same_level_shared_base`, `eq_of_same_level_exists_common_base`.
  - Corollary 3.2: `isGSectionPeriodic_of_isStronglyPeriodic`,
    `hasEqualSameLevelGSections_of_isStronglyPeriodic`.
  - Theorem 3.3 and Theorem 1.1: `exists_mem_all_gSectionPeriodic`,
    `exists_mem_hasEqualSameLevelGSections`,
    `exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType`, `weak_periodicity_rigidity`
    (generalized to arbitrary commutative base groups `G` and without requiring non-surjectivity
    of `ψ`).
-/

public section

namespace Papers.arxiv_2103_04414

open Filter HNNExtension HNNExtension.Ascending Set SymbolicDynamics.FullShift
open scoped Topology

/-! ### 1. $H$-Periodic and Equal Same-Level $G$-Sections -/

section PeriodicityDefs

variable {G A : Type*} [Group G] {ψ : G →* G} {hψ : Function.Injective ψ}

/-- A configuration `x : Ascending G ψ hψ → A` has an *$H$-periodic $G$-section* at `u` if right
multiplication by every element of `H` preserves the values of `x` on `gSection u`. -/
def IsGSectionPeriodic (H : Subgroup G) (x : Ascending G ψ hψ → A)
    (u : Ascending G ψ hψ) : Prop :=
  ∀ w ∈ gSection u, ∀ h ∈ H, x (w * HNNExtension.of h) = x w

/-- Definitional expansion of `IsGSectionPeriodic`. -/
theorem isGSectionPeriodic_def (H : Subgroup G) (x : Ascending G ψ hψ → A)
    (u : Ascending G ψ hψ) :
    IsGSectionPeriodic H x u =
      (∀ w ∈ gSection u, ∀ h ∈ H, x (w * HNNExtension.of h) = x w) := by rfl

@[simp, grind =]
theorem isGSectionPeriodic_iff {H : Subgroup G} {x : Ascending G ψ hψ → A}
    {u : Ascending G ψ hψ} :
    IsGSectionPeriodic H x u ↔
      ∀ w ∈ gSection u, ∀ h ∈ H, x (w * HNNExtension.of h) = x w := by rfl

/-- Explicit `G`-parametrized characterization of `IsGSectionPeriodic`. -/
theorem isGSectionPeriodic_iff_forall {H : Subgroup G} {x : Ascending G ψ hψ → A}
    {u : Ascending G ψ hψ} :
    IsGSectionPeriodic H x u ↔
      ∀ g : G, ∀ h ∈ H,
        x (u * HNNExtension.of g * HNNExtension.of h) = x (u * HNNExtension.of g) := by
  simp only [isGSectionPeriodic_iff, mem_gSection_iff, forall_exists_index, forall_apply_eq_imp_iff]

/-- $H$-periodicity of a $G$-section depends only on the $G$-section containing the basepoint. -/
theorem isGSectionPeriodic_of_mem_gSection {H : Subgroup G} {x : Ascending G ψ hψ → A}
    {u v : Ascending G ψ hψ} (hvu : v ∈ gSection u) :
    IsGSectionPeriodic H x v ↔ IsGSectionPeriodic H x u := by
  rw [isGSectionPeriodic_iff, isGSectionPeriodic_iff, gSection_eq_of_mem hvu]

/-- A $G$-section is `⊤`-periodic if and only if it is monochromatic (constant on `gSection u`). -/
theorem isGSectionPeriodic_top_iff {x : Ascending G ψ hψ → A} {u : Ascending G ψ hψ} :
    IsGSectionPeriodic ⊤ x u ↔ ∀ w ∈ gSection u, x w = x u := by
  constructor
  · intro h w hw
    rcases (mem_gSection_iff u w).mp hw with ⟨g, rfl⟩
    exact h u (self_mem_gSection u) g (Subgroup.mem_top g)
  · intro h w hw g _
    have hwg : w * HNNExtension.of g ∈ gSection u :=
      gSection_eq_of_mem hw ▸ mul_of_mem_gSection w g
    rw [h _ hwg, h _ hw]

/-- Monochromaticity of `gSection u` expressed via right multiplication by `HNNExtension.of g`. -/
theorem isGSectionPeriodic_top_iff_forall {x : Ascending G ψ hψ → A} {u : Ascending G ψ hψ} :
    IsGSectionPeriodic ⊤ x u ↔ ∀ g : G, x (u * HNNExtension.of g) = x u := by
  rw [isGSectionPeriodic_top_iff]
  simp only [mem_gSection_iff, forall_exists_index, forall_apply_eq_imp_iff]

/-- $H$-periodicity is antitone in the subgroup `H`. -/
theorem IsGSectionPeriodic.anti {H₁ H₂ : Subgroup G} {x : Ascending G ψ hψ → A}
    {u : Ascending G ψ hψ} (h : IsGSectionPeriodic H₂ x u) (hH : H₁ ≤ H₂) :
    IsGSectionPeriodic H₁ x u := by
  exact fun w hw k hk ↦ h w hw k (hH hk)

/-- Left shifting a configuration translates the $H$-periodicity of its $G$-sections. -/
theorem isGSectionPeriodic_leftShift_iff {H : Subgroup G} {x : Ascending G ψ hψ → A}
    {g u : Ascending G ψ hψ} :
    IsGSectionPeriodic H (leftShift g x) u ↔ IsGSectionPeriodic H x (g⁻¹ * u) := by
  simp only [isGSectionPeriodic_iff_forall, leftShift_apply, mul_assoc]

/-- A configuration `x : Ascending G ψ hψ → A` has *equal same-level $G$-sections* if it depends
only on the level of each group element: `level u = level v → x u = x v`. -/
def HasEqualSameLevelGSections (x : Ascending G ψ hψ → A) : Prop :=
  ∀ u v : Ascending G ψ hψ, level u = level v → x u = x v

/-- Definitional expansion of `HasEqualSameLevelGSections`. -/
theorem hasEqualSameLevelGSections_def (x : Ascending G ψ hψ → A) :
    HasEqualSameLevelGSections x =
      (∀ u v : Ascending G ψ hψ, level u = level v → x u = x v) := by rfl

@[simp, grind =]
theorem hasEqualSameLevelGSections_iff {x : Ascending G ψ hψ → A} :
    HasEqualSameLevelGSections x ↔
      ∀ u v : Ascending G ψ hψ, level u = level v → x u = x v := by rfl

/-- Every configuration with equal same-level $G$-sections has monochromatic $G$-sections
everywhere. -/
theorem HasEqualSameLevelGSections.isGSectionPeriodic_top {x : Ascending G ψ hψ → A}
    (hx : HasEqualSameLevelGSections x) (u : Ascending G ψ hψ) :
    IsGSectionPeriodic ⊤ x u := by
  exact isGSectionPeriodic_top_iff.mpr fun w hw ↦ hx w u (level_eq_of_mem_gSection hw)

/-- A configuration has equal same-level $G$-sections if and only if it factors through `level`. -/
theorem hasEqualSameLevelGSections_iff_exists_comp_level {x : Ascending G ψ hψ → A} :
    HasEqualSameLevelGSections x ↔ ∃ α : ℤ → A, ∀ u : Ascending G ψ hψ, x u = α (level u) := by
  constructor
  · intro hx
    refine ⟨fun k ↦ x (HNNExtension.t ^ k), fun u ↦ hx u (HNNExtension.t ^ level u) ?_⟩
    simp
  · rintro ⟨α, hα⟩ u v huv
    rw [hα u, hα v, huv]

/-- Having equal same-level $G$-sections is invariant under `leftShift`. -/
theorem hasEqualSameLevelGSections_leftShift_iff {x : Ascending G ψ hψ → A}
    {g : Ascending G ψ hψ} :
    HasEqualSameLevelGSections (leftShift g x) ↔ HasEqualSameLevelGSections x := by
  constructor
  · intro hx u v huv
    have h := hx (g * u) (g * v) (by simp [huv])
    simpa [leftShift_apply] using h
  · intro hx u v huv
    exact hx (g⁻¹ * u) (g⁻¹ * v) (by simp [huv])

/-- Equivalence between elementwise stabilizer membership of `ψ^[ℓ]` on `H` and subgroup-image
inclusion into `shiftStabilizer x`. -/
theorem subgroup_map_pow_le_shiftStabilizer_iff {H : Subgroup G} {ℓ : ℕ}
    {x : Ascending G ψ hψ → A} :
    H.map ((HNNExtension.of : G →* Ascending G ψ hψ).comp
        (Monoid.End.equiv G (((Monoid.End.equiv G).symm ψ) ^ ℓ))) ≤ shiftStabilizer x ↔
      ∀ h ∈ H, HNNExtension.of (ψ^[ℓ] h) ∈ shiftStabilizer x := by
  have hpow : ∀ (k : ℕ) (g : G),
      Monoid.End.equiv G (((Monoid.End.equiv G).symm ψ) ^ k) g = ψ^[k] g := fun k g ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change ψ (Monoid.End.equiv G (((Monoid.End.equiv G).symm ψ) ^ k) g) = ψ^[k + 1] g
      rw [ih, Function.iterate_succ_apply']
  refine ⟨fun hle h hh ↦ hle ⟨h, hh, by simp [hpow]⟩, ?_⟩
  rintro hstab _ ⟨h, hh, rfl⟩
  simpa [hpow] using hstab h hh

end PeriodicityDefs

/-! ### 2. Separation Witnesses for $G$-Section Periodicity Predicates -/

section Witnesses

variable {G A : Type*} [Group G] {ψ : G →* G} {hψ : Function.Injective ψ}

/-- Every constant configuration has equal same-level $G$-sections. -/
theorem hasEqualSameLevelGSections_const (a : A) :
    HasEqualSameLevelGSections (fun _ : Ascending G ψ hψ ↦ a) := by
  intro _ _ _
  rfl

/-- Over any nontrivial alphabet `A` and nontrivial subgroup `H ≠ ⊥`, at every basepoint `u` there
exist configurations whose $G$-section at `u` is `H`-periodic and configurations whose $G$-section
at `u` is not `H`-periodic. -/
theorem exists_isGSectionPeriodic_and_not [Nontrivial A] {H : Subgroup G} (hH : H ≠ ⊥)
    (u : Ascending G ψ hψ) :
    (∃ x : Ascending G ψ hψ → A, IsGSectionPeriodic H x u) ∧
      (∃ x : Ascending G ψ hψ → A, ¬ IsGSectionPeriodic H x u) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨⟨h, hhH⟩, hh1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have hh1' : h ≠ 1 := fun h1 ↦ hh1 (Subtype.ext h1)
  refine ⟨⟨fun _ ↦ a, fun _ _ _ _ ↦ rfl⟩, ⟨fun w ↦ if w = u then a else b, fun hper ↦ ?_⟩⟩
  have hne : u * HNNExtension.of h ≠ u := fun heq ↦ by
    have hof : (HNNExtension.of h : Ascending G ψ hψ) = HNNExtension.of 1 := by
      simpa using mul_left_cancel (a := u) (heq.trans (mul_one u).symm)
    exact hh1' (HNNExtension.of_injective (φ := HNNExtension.monoidHomEquivRange ψ hψ) hof)
  have heq := hper u (self_mem_gSection u) h hhH
  simp only [hne, ite_false, ite_true] at heq
  exact hab heq.symm

/-- Over any nontrivial base group `G` and nontrivial alphabet `A`, there exist configurations with
equal same-level $G$-sections and configurations without them. -/
theorem exists_hasEqualSameLevelGSections_and_not [Nontrivial G] [Nontrivial A] :
    (∃ x : Ascending G ψ hψ → A, HasEqualSameLevelGSections x) ∧
      (∃ x : Ascending G ψ hψ → A, ¬ HasEqualSameLevelGSections x) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  refine ⟨⟨fun _ ↦ a, hasEqualSameLevelGSections_const a⟩,
    ⟨fun w ↦ if w = 1 then a else b, fun heq ↦ ?_⟩⟩
  have hne : (HNNExtension.of g : Ascending G ψ hψ) ≠ 1 := fun h1 ↦
    hg1 (HNNExtension.of_injective (φ := HNNExtension.monoidHomEquivRange ψ hψ) (by simpa using h1))
  have hval := heq (HNNExtension.of g) 1 (by simp)
  simp only [hne, ite_false, ite_true] at hval
  exact hab hval.symm

end Witnesses

/-! ### 3. Level-Threshold Periodicity and Shared-Base Rigidity -/

section LevelThreshold

variable {G A : Type*} [CommGroup G] {ψ : G →* G} {hψ : Function.Injective ψ}

private lemma iterate_mem_of_map_le {H : Subgroup G} (hH : H.map ψ ≤ H) :
    ∀ (k : ℕ) {h : G}, h ∈ H → ψ^[k] h ∈ H
  | 0, _, hh => hh
  | k + 1, h, hh => by
    rw [Function.iterate_succ_apply']
    exact hH ⟨ψ^[k] h, iterate_mem_of_map_le hH k hh, rfl⟩

/-- In an ascending HNN-extension of a commutative group `G`, every element `u` with
`(ℓ : ℤ) ≤ level u` satisfies `u * of h = of (ψ^[ℓ] (ψ^[(level u - ℓ).toNat] h)) * u`. -/
theorem mul_of_eq_of_iterate_mul_of_level_ge {ℓ : ℕ} {u : Ascending G ψ hψ}
    (hu : (ℓ : ℤ) ≤ level u) (h : G) :
    u * HNNExtension.of h = HNNExtension.of (ψ^[ℓ] (ψ^[(level u - (ℓ : ℤ)).toNat] h)) * u := by
  rcases exists_t_inv_pow_mul_of_mul_t_pow u with ⟨j, g, i, rfl⟩
  simp only [level_mul, level_inv, level_pow, level_t, mul_one, level_of, add_zero] at hu ⊢
  set k : ℕ := (-(j : ℤ) + (i : ℤ) - (ℓ : ℤ)).toNat
  have hi : i = j + (ℓ + k) := by omega
  calc ((HNNExtension.t : Ascending G ψ hψ) ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i *
        HNNExtension.of h
      = (HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * (HNNExtension.t ^ i * HNNExtension.of h) := by
          group
    _ = (HNNExtension.t ^ j)⁻¹ * HNNExtension.of g *
          (HNNExtension.of (ψ^[i] h) * HNNExtension.t ^ i) := by
          rw [t_pow_mul_of]
    _ = (HNNExtension.t ^ j)⁻¹ * (HNNExtension.of g * HNNExtension.of (ψ^[i] h)) *
          HNNExtension.t ^ i := by
          group
    _ = (HNNExtension.t ^ j)⁻¹ * (HNNExtension.of (ψ^[i] h) * HNNExtension.of g) *
          HNNExtension.t ^ i := by
          rw [← map_mul, mul_comm g, map_mul]
    _ = ((HNNExtension.t ^ j)⁻¹ * HNNExtension.of (ψ^[j] (ψ^[ℓ + k] h))) *
          HNNExtension.of g * HNNExtension.t ^ i := by
          rw [hi, Function.iterate_add_apply]
          group
    _ = (HNNExtension.of (ψ^[ℓ + k] h) * (HNNExtension.t ^ j)⁻¹) *
          HNNExtension.of g * HNNExtension.t ^ i := by
          rw [t_inv_pow_mul_of_iterate]
    _ = HNNExtension.of (ψ^[ℓ] (ψ^[k] h)) *
          ((HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i) := by
          rw [Function.iterate_add_apply]
          group

/-- If `G` is commutative, `H ≤ G` satisfies `H.map ψ ≤ H`, and
`of (ψ^[ℓ] h) ∈ shiftStabilizer x` for every `h ∈ H`, then every $G$-section of level at least `ℓ`
is `H`-periodic in `x`. -/
theorem isGSectionPeriodic_of_level_ge {H : Subgroup G} (hH : H.map ψ ≤ H) {ℓ : ℕ}
    {x : Ascending G ψ hψ → A}
    (hstab : ∀ h ∈ H, HNNExtension.of (ψ^[ℓ] h) ∈ shiftStabilizer x)
    {u : Ascending G ψ hψ} (hu : (ℓ : ℤ) ≤ level u) :
    IsGSectionPeriodic H x u := by
  intro w hw h hh
  have hw_lev : (ℓ : ℤ) ≤ level w := (level_eq_of_mem_gSection hw).symm ▸ hu
  rw [mul_of_eq_of_iterate_mul_of_level_ge hw_lev h]
  have hk : ψ^[(level w - (ℓ : ℤ)).toNat] h ∈ H := iterate_mem_of_map_le hH _ hh
  exact mem_shiftStabilizer_iff_forall.mp (hstab _ hk) w

/-- If `G` is commutative and `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for every `g : G`, then for any
element `u` of level at least `ℓ`, any `g₁ g₂ : G`, and any `h : ℕ`, the elements
`u * of g₁ * t ^ h` and `u * of g₂ * t ^ h` carry the same symbol in `x`. -/
theorem eq_of_shared_base_gSection_of_level_ge {ℓ : ℕ} {x : Ascending G ψ hψ → A}
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x)
    {u : Ascending G ψ hψ} (hu : (ℓ : ℤ) ≤ level u) (g₁ g₂ : G) (h : ℕ) :
    x (u * HNNExtension.of g₁ * HNNExtension.t ^ h) =
      x (u * HNNExtension.of g₂ * HNNExtension.t ^ h) := by
  have hgen : ∀ g : G,
      x (u * HNNExtension.of g * HNNExtension.t ^ h) = x (u * HNNExtension.t ^ h) := fun g ↦ by
    rw [mul_of_eq_of_iterate_mul_of_level_ge hu g, mul_assoc]
    exact mem_shiftStabilizer_iff_forall.mp (hstab _) _
  rw [hgen g₁, hgen g₂]

/-- If `G` is commutative, `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for all `g : G`, and two elements
`w₁, w₂` descend by the same height `h : ℕ` to the same $G$-section of level at least `ℓ`, then
`x w₁ = x w₂`. -/
theorem eq_of_same_level_shared_base {ℓ : ℕ} {x : Ascending G ψ hψ → A}
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x)
    {w₁ w₂ : Ascending G ψ hψ}
    (hbase : ∃ h : ℕ, (ℓ : ℤ) ≤ level w₁ - (h : ℤ) ∧
      gSection (w₁ * (HNNExtension.t ^ h)⁻¹) = gSection (w₂ * (HNNExtension.t ^ h)⁻¹)) :
    x w₁ = x w₂ := by
  rcases hbase with ⟨h, hlev, hsec⟩
  let u : Ascending G ψ hψ := w₁ * (HNNExtension.t ^ h)⁻¹
  have hu : (ℓ : ℤ) ≤ level u := by simpa [u, sub_eq_add_neg] using hlev
  have hw₂_mem : w₂ * (HNNExtension.t ^ h)⁻¹ ∈ gSection u :=
    (gSection_eq_iff (w₂ * (HNNExtension.t ^ h)⁻¹) u).mp hsec.symm
  rcases (mem_gSection_iff u _).mp hw₂_mem with ⟨g₂, hg₂⟩
  have hw₁ : w₁ = u * HNNExtension.of 1 * HNNExtension.t ^ h := by simp [u]
  have hw₂ : w₂ = u * HNNExtension.of g₂ * HNNExtension.t ^ h := by rw [hg₂, inv_mul_cancel_right]
  rw [hw₁, hw₂]
  exact eq_of_shared_base_gSection_of_level_ge hstab hu 1 g₂ h

/-- If `G` is commutative, `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for all `g : G`, and `w₁, w₂` have
the same level and both descend to a common base $G$-section `gSection u` of level at least `ℓ`,
then `x w₁ = x w₂`. -/
theorem eq_of_same_level_exists_common_base {ℓ : ℕ} {x : Ascending G ψ hψ → A}
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x)
    {w₁ w₂ : Ascending G ψ hψ} (hlev : level w₁ = level w₂)
    (hbase : ∃ u : Ascending G ψ hψ, (ℓ : ℤ) ≤ level u ∧
      (∃ h₁ : ℕ, w₁ * (HNNExtension.t ^ h₁)⁻¹ ∈ gSection u) ∧
      (∃ h₂ : ℕ, w₂ * (HNNExtension.t ^ h₂)⁻¹ ∈ gSection u)) :
    x w₁ = x w₂ := by
  rcases hbase with ⟨u, hu, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
  have h1 := level_eq_of_mem_gSection hh₁
  have h2 := level_eq_of_mem_gSection hh₂
  simp only [level_mul, level_inv, level_pow, level_t, mul_one] at h1 h2
  have hh : h₁ = h₂ := by omega
  subst hh
  exact eq_of_same_level_shared_base hstab
    ⟨h₁, by omega, (gSection_eq_of_mem hh₁).trans (gSection_eq_of_mem hh₂).symm⟩

end LevelThreshold

/-! ### 4. Strong Periodicity Consequences -/

section StronglyPeriodicConsequences

private lemma exists_pos_t_pow_mem_shiftStabilizer {G A : Type*} [Group G] {ψ : G →* G}
    {hψ : Function.Injective ψ} {x : Ascending G ψ hψ → A}
    (hsp : IsStronglyPeriodic x) :
    ∃ p : ℕ, 0 < p ∧ (HNNExtension.t : Ascending G ψ hψ) ^ p ∈ shiftStabilizer x := by
  have hfin : Finite (shiftOrbit x) := (isStronglyPeriodic_iff.mp hsp).to_subtype
  let f : ℕ → shiftOrbit x := fun q ↦
    ⟨leftShift ((HNNExtension.t : Ascending G ψ hψ) ^ q)⁻¹ x,
      ((HNNExtension.t : Ascending G ψ hψ) ^ q)⁻¹, rfl⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpair : ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧
      leftShift ((HNNExtension.t : Ascending G ψ hψ) ^ q₁)⁻¹ x =
        leftShift ((HNNExtension.t : Ascending G ψ hψ) ^ q₂)⁻¹ x := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, congrArg Subtype.val hfab⟩
    · exact ⟨b, a, hgt, (congrArg Subtype.val hfab).symm⟩
  rcases hpair with ⟨q₁, q₂, hlt, heq⟩
  refine ⟨q₂ - q₁, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [← Subgroup.inv_mem_iff, mem_shiftStabilizer_iff]
  have hmul : (HNNExtension.t : Ascending G ψ hψ) ^ q₁ * (HNNExtension.t ^ q₂)⁻¹ =
      (HNNExtension.t ^ (q₂ - q₁))⁻¹ := by
    have hq₂ : q₂ = (q₂ - q₁) + q₁ := by omega
    conv_lhs => rw [hq₂, pow_add, mul_inv_rev]
    rw [mul_inv_cancel_left]
  calc leftShift ((HNNExtension.t : Ascending G ψ hψ) ^ (q₂ - q₁))⁻¹ x
      = leftShift ((HNNExtension.t ^ q₁) * (HNNExtension.t ^ q₂)⁻¹) x := by rw [hmul]
    _ = leftShift (HNNExtension.t ^ q₁) (leftShift (HNNExtension.t ^ q₂)⁻¹ x) :=
          leftShift_mul _ _ x
    _ = leftShift (HNNExtension.t ^ q₁) (leftShift (HNNExtension.t ^ q₁)⁻¹ x) := by rw [← heq]
    _ = x := leftShift_leftShift_inv _ x

private lemma exists_threshold_t_pow_mul_eq_of_iterate {G : Type*} [Group G] {ψ : G →* G}
    {hψ : Function.Injective ψ} (ℓ : ℕ) (u : Ascending G ψ hψ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ g' : G,
      HNNExtension.t ^ n * u =
        HNNExtension.of (ψ^[ℓ] g') * HNNExtension.t ^ ((n : ℤ) + level u) := by
  rcases exists_t_inv_pow_mul_of_mul_t_pow u with ⟨j, g, i, rfl⟩
  refine ⟨j + ℓ, fun n hn ↦ ⟨ψ^[n - j - ℓ] g, ?_⟩⟩
  have hn_split : n = (n - j) + j := by omega
  have hnj_split : n - j = ℓ + (n - j - ℓ) := by omega
  have hexp : ((n - j + i : ℕ) : ℤ) =
      (n : ℤ) + level (((HNNExtension.t : Ascending G ψ hψ) ^ j)⁻¹ *
        HNNExtension.of g * HNNExtension.t ^ i) := by
    simp only [level_mul, level_inv, level_pow, level_t, mul_one, level_of, add_zero]
    omega
  rw [← hexp, zpow_natCast]
  calc (HNNExtension.t : Ascending G ψ hψ) ^ n *
        ((HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i)
      = HNNExtension.t ^ (n - j) * HNNExtension.t ^ j *
          ((HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i) := by
          conv_lhs => rw [hn_split, pow_add]
    _ = (HNNExtension.t ^ (n - j) * HNNExtension.of g) * HNNExtension.t ^ i := by group
    _ = (HNNExtension.of (ψ^[n - j] g) * HNNExtension.t ^ (n - j)) * HNNExtension.t ^ i := by
          rw [t_pow_mul_of]
    _ = HNNExtension.of (ψ^[ℓ] (ψ^[n - j - ℓ] g)) * HNNExtension.t ^ (n - j + i) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          conv_lhs => rw [hnj_split, Function.iterate_add_apply]

/-- If `G` is commutative, `x` is strongly periodic, `H.map ψ ≤ H`, and
`of (ψ^[ℓ] h) ∈ shiftStabilizer x` for all `h ∈ H`, then every $G$-section of `x` is
`H`-periodic. -/
theorem isGSectionPeriodic_of_isStronglyPeriodic {G A : Type*} [CommGroup G] {ψ : G →* G}
    {hψ : Function.Injective ψ} {H : Subgroup G} (hH : H.map ψ ≤ H) {ℓ : ℕ}
    {x : Ascending G ψ hψ → A} (hsp : IsStronglyPeriodic x)
    (hstab : ∀ h ∈ H, HNNExtension.of (ψ^[ℓ] h) ∈ shiftStabilizer x)
    (u : Ascending G ψ hψ) :
    IsGSectionPeriodic H x u := by
  obtain ⟨p, hp, htp⟩ := exists_pos_t_pow_mem_shiftStabilizer hsp
  let m : ℕ := ((ℓ : ℤ) - level u).toNat
  have htmp : (HNNExtension.t : Ascending G ψ hψ) ^ (p * m) ∈ shiftStabilizer x := by
    rw [pow_mul]
    exact Subgroup.pow_mem _ htp m
  have hlev : (ℓ : ℤ) ≤ level (HNNExtension.t ^ (p * m) * u) := by
    simp only [level_mul, level_pow, level_t, mul_one, Nat.cast_mul]
    have hpm : (m : ℤ) ≤ (p : ℤ) * (m : ℤ) := by nlinarith
    omega
  have hper := isGSectionPeriodic_of_level_ge hH hstab hlev
  intro w hw h hh
  have hstab_eq := mem_shiftStabilizer_iff_forall.mp htmp
  calc x (w * HNNExtension.of h)
      = x (HNNExtension.t ^ (p * m) * (w * HNNExtension.of h)) := (hstab_eq _).symm
    _ = x ((HNNExtension.t ^ (p * m) * w) * HNNExtension.of h) := by rw [mul_assoc]
    _ = x (HNNExtension.t ^ (p * m) * w) := hper _ (mul_mem_gSection_of_mem hw) h hh
    _ = x w := hstab_eq w

/-- Over any group `G`, if `x` is strongly periodic and `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for all
`g : G`, then `x` has equal same-level (and hence monochromatic) $G$-sections everywhere. -/
theorem hasEqualSameLevelGSections_of_isStronglyPeriodic {G A : Type*} [Group G] {ψ : G →* G}
    {hψ : Function.Injective ψ} {ℓ : ℕ} {x : Ascending G ψ hψ → A}
    (hsp : IsStronglyPeriodic x)
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x) :
    HasEqualSameLevelGSections x := by
  obtain ⟨p, hp, htp⟩ := exists_pos_t_pow_mem_shiftStabilizer hsp
  intro u v huv
  obtain ⟨N₁, hN₁⟩ := exists_threshold_t_pow_mul_eq_of_iterate (hψ := hψ) ℓ u
  obtain ⟨N₂, hN₂⟩ := exists_threshold_t_pow_mul_eq_of_iterate (hψ := hψ) ℓ v
  let m : ℕ := max N₁ N₂
  have hpm_ge : max N₁ N₂ ≤ p * m := Nat.le_mul_of_pos_left m hp
  have htmp : (HNNExtension.t : Ascending G ψ hψ) ^ (p * m) ∈ shiftStabilizer x := by
    rw [pow_mul]
    exact Subgroup.pow_mem _ htp m
  have hstab_t := mem_shiftStabilizer_iff_forall.mp htmp
  obtain ⟨g₁, hg₁⟩ := hN₁ (p * m) (le_trans (le_max_left _ _) hpm_ge)
  obtain ⟨g₂, hg₂⟩ := hN₂ (p * m) (le_trans (le_max_right _ _) hpm_ge)
  calc x u = x (HNNExtension.t ^ (p * m) * u) := (hstab_t u).symm
    _ = x (HNNExtension.of (ψ^[ℓ] g₁) * HNNExtension.t ^ ((p * m : ℕ) + level u)) := by rw [hg₁]
    _ = x (HNNExtension.t ^ ((p * m : ℕ) + level u)) :=
          mem_shiftStabilizer_iff_forall.mp (hstab g₁) _
    _ = x (HNNExtension.t ^ ((p * m : ℕ) + level v)) := by rw [huv]
    _ = x (HNNExtension.of (ψ^[ℓ] g₂) * HNNExtension.t ^ ((p * m : ℕ) + level v)) :=
          (mem_shiftStabilizer_iff_forall.mp (hstab g₂) _).symm
    _ = x (HNNExtension.t ^ (p * m) * v) := by rw [← hg₂]
    _ = x v := hstab_t v

end StronglyPeriodicConsequences

/-! ### 5. Subshift and SFT Periodicity Rigidity -/

section SubshiftRigidity

private lemma exists_mem_frequently_mulShift_t_pow {G A : Type*} [Group G] {ψ : G →* G}
    {hψ : Function.Injective ψ} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A (Ascending G ψ hψ))
    {x : Ascending G ψ hψ → A} (hx : x ∈ X) :
    ∃ y ∈ X, ∀ (U : Finset (Ascending G ψ hψ)) (N : ℕ),
      ∃ n ≥ N, ∀ u ∈ U, x (HNNExtension.t ^ n * u) = y u := by
  let f : ℕ → Ascending G ψ hψ → A := fun n ↦ mulShift (HNNExtension.t ^ n) x
  have hf_le : Filter.map f Filter.atTop ≤
      Filter.principal (X : Set (Ascending G ψ hψ → A)) :=
    Filter.tendsto_principal.mpr
      (Filter.Eventually.of_forall fun n ↦ X.mapsTo (HNNExtension.t ^ n) hx)
  obtain ⟨y, hyX, hycl⟩ := X.isClosed.isCompact.exists_clusterPt hf_le
  refine ⟨y, hyX, fun U N ↦ ?_⟩
  have hcyl : cylinder U y ∈ 𝓝 y := (isOpen_cylinder U y).mem_nhds fun _ _ ↦ rfl
  have hfreq : ∃ᶠ z in Filter.map f Filter.atTop, z ∈ cylinder U y :=
    clusterPt_iff_frequently.mp hycl _ hcyl
  rw [Filter.frequently_map, Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnN, hncyl⟩ := hfreq N
  exact ⟨n, hnN, fun u hu ↦ by
    simpa [f, mulShift_apply] using mem_cylinder.mp hncyl u hu⟩

/-- If `G` is commutative, `A` is a finite discrete alphabet, `X` is a subshift containing `x`,
`H.map ψ ≤ H`, and `of (ψ^[ℓ] h) ∈ shiftStabilizer x` for all `h ∈ H`, then `X` contains a
configuration `y` whose $G$-sections are all `H`-periodic. -/
theorem exists_mem_all_gSectionPeriodic {G A : Type*} [CommGroup G] {ψ : G →* G}
    {hψ : Function.Injective ψ} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A (Ascending G ψ hψ)}
    {x : Ascending G ψ hψ → A} (hx : x ∈ X) {H : Subgroup G} (hH : H.map ψ ≤ H) {ℓ : ℕ}
    (hstab : ∀ h ∈ H, HNNExtension.of (ψ^[ℓ] h) ∈ shiftStabilizer x) :
    ∃ y ∈ X, ∀ u : Ascending G ψ hψ, IsGSectionPeriodic H y u := by
  classical
  obtain ⟨y, hyX, hyfreq⟩ := exists_mem_frequently_mulShift_t_pow X hx
  refine ⟨y, hyX, fun u w hw h hh ↦ ?_⟩
  obtain ⟨n, hn, hagree⟩ := hyfreq {w, w * HNNExtension.of h} ((ℓ : ℤ) - level w).toNat
  have hlev : (ℓ : ℤ) ≤ level (HNNExtension.t ^ n * w) := by
    simp only [level_mul, level_pow, level_t, mul_one]
    omega
  have hper := isGSectionPeriodic_of_level_ge hH hstab hlev
  have h1 : x (HNNExtension.t ^ n * (w * HNNExtension.of h)) = y (w * HNNExtension.of h) :=
    hagree _ (by simp)
  have h2 : x (HNNExtension.t ^ n * w) = y w := hagree _ (by simp)
  calc y (w * HNNExtension.of h)
      = x (HNNExtension.t ^ n * (w * HNNExtension.of h)) := h1.symm
    _ = x ((HNNExtension.t ^ n * w) * HNNExtension.of h) := by rw [mul_assoc]
    _ = x (HNNExtension.t ^ n * w) := hper _ (self_mem_gSection _) h hh
    _ = y w := h2

/-- Over any group `G`, if `A` is a finite discrete alphabet, `X` is a subshift containing `x`,
and `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for all `g : G`, then `X` contains a configuration `y` with
equal same-level (and hence monochromatic) $G$-sections. -/
theorem exists_mem_hasEqualSameLevelGSections {G A : Type*} [Group G] {ψ : G →* G}
    {hψ : Function.Injective ψ} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A (Ascending G ψ hψ)}
    {x : Ascending G ψ hψ → A} (hx : x ∈ X) {ℓ : ℕ}
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x) :
    ∃ y ∈ X, HasEqualSameLevelGSections y := by
  classical
  obtain ⟨y, hyX, hyfreq⟩ := exists_mem_frequently_mulShift_t_pow X hx
  refine ⟨y, hyX, fun u v huv ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_threshold_t_pow_mul_eq_of_iterate (hψ := hψ) ℓ u
  obtain ⟨N₂, hN₂⟩ := exists_threshold_t_pow_mul_eq_of_iterate (hψ := hψ) ℓ v
  obtain ⟨n, hn, hagree⟩ := hyfreq {u, v} (max N₁ N₂)
  obtain ⟨g₁, hg₁⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨g₂, hg₂⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
  have hu : x (HNNExtension.t ^ n * u) = y u := hagree _ (by simp)
  have hv : x (HNNExtension.t ^ n * v) = y v := hagree _ (by simp)
  calc y u = x (HNNExtension.t ^ n * u) := hu.symm
    _ = x (HNNExtension.of (ψ^[ℓ] g₁) * HNNExtension.t ^ ((n : ℤ) + level u)) := by rw [hg₁]
    _ = x (HNNExtension.t ^ ((n : ℤ) + level u)) :=
          mem_shiftStabilizer_iff_forall.mp (hstab g₁) _
    _ = x (HNNExtension.t ^ ((n : ℤ) + level v)) := by rw [huv]
    _ = x (HNNExtension.of (ψ^[ℓ] g₂) * HNNExtension.t ^ ((n : ℤ) + level v)) :=
          (mem_shiftStabilizer_iff_forall.mp (hstab g₂) _).symm
    _ = x (HNNExtension.t ^ n * v) := by rw [← hg₂]
    _ = y v := hv

private lemma periodic_mod_of_window_eq {A : Type*} (α : ℤ → A) (k₁ p M : ℕ) (hp : 0 < p)
    (hwin : ∀ r : ℕ, r < 2 * M + 1 →
      α ((k₁ : ℤ) + (r : ℤ)) = α ((k₁ : ℤ) + (p : ℤ) + (r : ℤ))) :
    ∀ u : ℕ, u ≤ p + 2 * M → α ((k₁ : ℤ) + (u : ℤ)) = α ((k₁ : ℤ) + ((u % p : ℕ) : ℤ)) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    by_cases hlt : u < p
    · rw [Nat.mod_eq_of_lt hlt]
    · let r : ℕ := u - p
      have hr_lt : r < u := by omega
      have hr_win : r < 2 * M + 1 := by omega
      have hu_eq : (u : ℤ) = (p : ℤ) + (r : ℤ) := by omega
      have hmod_eq : u % p = r % p := by
        have h1 : u = p + r := by omega
        rw [h1, Nat.add_mod_left]
      calc α ((k₁ : ℤ) + (u : ℤ))
          = α ((k₁ : ℤ) + (p : ℤ) + (r : ℤ)) := by rw [hu_eq, add_assoc]
        _ = α ((k₁ : ℤ) + (r : ℤ)) := (hwin r hr_win).symm
        _ = α ((k₁ : ℤ) + ((r % p : ℕ) : ℤ)) := ih r hr_lt (by omega)
        _ = α ((k₁ : ℤ) + ((u % p : ℕ) : ℤ)) := by rw [hmod_eq]

/-- Over any group `G`, if `A` is a finite discrete inhabited alphabet, `X` is a subshift of finite
type containing `x`, and `of (ψ^[ℓ] g) ∈ shiftStabilizer x` for all `g : G`, then `X` contains a
strongly periodic configuration `z` whose $G$-sections are all monochromatic and equal on each
level. -/
theorem exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType {G A : Type*} [Group G]
    {ψ : G →* G} {hψ : Function.Injective ψ} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [Inhabited A] {X : MulSubshift A (Ascending G ψ hψ)}
    {x : Ascending G ψ hψ → A} (hx : x ∈ X) (hSFT : X.IsOfFiniteType) {ℓ : ℕ}
    (hstab : ∀ g : G, HNNExtension.of (ψ^[ℓ] g) ∈ shiftStabilizer x) :
    ∃ z ∈ X, IsStronglyPeriodic z ∧
      (∀ u : Ascending G ψ hψ, IsGSectionPeriodic ⊤ z u) ∧
      HasEqualSameLevelGSections z := by
  obtain ⟨y, hyX, hy_eq⟩ := exists_mem_hasEqualSameLevelGSections hx hstab
  let α : ℤ → A := fun k ↦ y (HNNExtension.t ^ k)
  have hy_alpha : ∀ u : Ascending G ψ hψ, y u = α (level u) := fun u ↦
    hy_eq u (HNNExtension.t ^ level u) (by simp)
  obtain ⟨W, F, hFW, hXF⟩ := hSFT.exists_hasWindow
  let M : ℕ := W.sup fun w ↦ (level w).natAbs
  have hW_bound : ∀ w ∈ W, -(M : ℤ) ≤ level w ∧ level w ≤ (M : ℤ) := fun w hw ↦ by
    have hle : (level w).natAbs ≤ M := Finset.le_sup (f := fun w ↦ (level w).natAbs) hw
    omega
  let Φ : ℕ → Fin (2 * M + 1) → A := fun k r ↦ α ((k : ℤ) + (r.1 : ℤ))
  obtain ⟨a, b, hab, hΦab⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  have hpair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧
      ∀ r : ℕ, r < 2 * M + 1 → α ((k₁ : ℤ) + (r : ℤ)) = α ((k₂ : ℤ) + (r : ℤ)) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, fun r hr ↦ congrFun hΦab ⟨r, hr⟩⟩
    · exact ⟨b, a, hgt, fun r hr ↦ (congrFun hΦab ⟨r, hr⟩).symm⟩
  rcases hpair with ⟨k₁, k₂, hlt, hwin⟩
  let p : ℕ := k₂ - k₁
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hwin' : ∀ r : ℕ, r < 2 * M + 1 →
      α ((k₁ : ℤ) + (r : ℤ)) = α ((k₁ : ℤ) + (p : ℤ) + (r : ℤ)) := fun r hr ↦ by
    have hk₂ : (k₂ : ℤ) = (k₁ : ℤ) + (p : ℤ) := by omega
    simpa only [hk₂] using hwin r hr
  have hper_mod := periodic_mod_of_window_eq α k₁ p M hp hwin'
  let β : ℤ → A := fun m ↦ α ((k₁ : ℤ) + (m - (k₁ : ℤ)) % (p : ℤ))
  let z : Ascending G ψ hψ → A := fun u ↦ β (level u)
  have hz_eq : HasEqualSameLevelGSections z := fun u v huv ↦ by
    dsimp only [z]
    rw [huv]
  have hzX : z ∈ X := by
    rw [hXF, MulSubshift.mem_ofForbidden_iff]
    intro q hqF u hocc
    let m : ℤ := level u
    let t₀ : ℕ := ((m - (M : ℤ) - (k₁ : ℤ)) % (p : ℤ)).toNat
    have ht₀_eq : (t₀ : ℤ) = (m - (M : ℤ) - (k₁ : ℤ)) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have ht₀_lt : t₀ < p := by
      have hltZ : (m - (M : ℤ) - (k₁ : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
      omega
    let j : ℤ := (k₁ : ℤ) + (t₀ : ℤ) + (M : ℤ)
    have hlocal : ∀ w ∈ W, z (u * w) = y (HNNExtension.t ^ j * w) := fun w hw ↦ by
      have ⟨hwlo, hwhi⟩ := hW_bound w hw
      let s : ℕ := (level w + (M : ℤ)).toNat
      have hs_eq : (s : ℤ) = level w + (M : ℤ) := Int.toNat_of_nonneg (by omega)
      have hs_le : s ≤ 2 * M := by omega
      have hts_le : t₀ + s ≤ p + 2 * M := by omega
      have hmod_eq : (m + level w - (k₁ : ℤ)) % (p : ℤ) = (((t₀ + s) % p : ℕ) : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_add, ht₀_eq, hs_eq, Int.emod_add_emod]
        congr 1
        ring
      have hrhs_lev : level (HNNExtension.t ^ j * w) = (k₁ : ℤ) + ((t₀ + s : ℕ) : ℤ) := by
        simp only [level_mul, level_zpow, level_t, mul_one, j, Nat.cast_add]
        linarith [hs_eq]
      calc z (u * w) = β (m + level w) := by simp only [z, level_mul, m]
        _ = α ((k₁ : ℤ) + (((t₀ + s) % p : ℕ) : ℤ)) := by simp only [β, hmod_eq]
        _ = α ((k₁ : ℤ) + ((t₀ + s : ℕ) : ℤ)) := (hper_mod (t₀ + s) hts_le).symm
        _ = y (HNNExtension.t ^ j * w) := by rw [hy_alpha, hrhs_lev]
    have hy_forb : y ∈ MulSubshift.ofForbidden F := hXF ▸ hyX
    refine MulSubshift.mem_ofForbidden_iff.mp hy_forb q hqF (HNNExtension.t ^ j) ?_
    rw [Pattern.mulOccursInAt_iff] at hocc ⊢
    intro w hw
    rw [← hlocal w (hFW q hqF hw)]
    exact hocc w hw
  have hz_sp : IsStronglyPeriodic z := by
    rw [isStronglyPeriodic_iff]
    let φ : Fin p → Ascending G ψ hψ → A :=
      fun r u ↦ α ((k₁ : ℤ) + ((r.1 : ℤ) + (level u - (k₁ : ℤ))) % (p : ℤ))
    refine (Set.finite_range φ).subset ?_
    rintro _ ⟨g, rfl⟩
    let rNat : ℕ := ((-level g) % (p : ℤ)).toNat
    have hr_eq : (rNat : ℤ) = (-level g) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hr_lt : rNat < p := by
      have hltZ : (-level g) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
      omega
    refine ⟨⟨rNat, hr_lt⟩, funext fun u ↦ ?_⟩
    simp only [φ, leftShift_apply, z, β, level_mul, level_inv, hr_eq, Int.emod_add_emod,
      add_sub_assoc]
  exact ⟨z, hzX, hz_sp, fun u ↦ hz_eq.isGSectionPeriodic_top u, hz_eq⟩

/-- Weak periodicity rigidity on ascending HNN-extensions: if `G` is commutative, `A` is a finite
discrete inhabited alphabet, `H ≤ G` satisfies `H.map ψ ≤ H`, and
`of (ψ^[ℓ] h) ∈ shiftStabilizer x` for all `h ∈ H`, then:
1. every $G$-section of `x` of level at least `ℓ` is `H`-periodic;
2. every subshift `X` containing `x` contains a configuration `y ∈ X` whose $G$-sections are all
   `H`-periodic;
3. if moreover `X` is a subshift of finite type and `H = ⊤`, then `X` contains a strongly periodic
   configuration `z ∈ X` whose $G$-sections are all monochromatic and equal on each level. -/
theorem weak_periodicity_rigidity {G A : Type*} [CommGroup G] {ψ : G →* G}
    {hψ : Function.Injective ψ} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {x : Ascending G ψ hψ → A} {H : Subgroup G} (hH : H.map ψ ≤ H) {ℓ : ℕ}
    (hstab : ∀ h ∈ H, HNNExtension.of (ψ^[ℓ] h) ∈ shiftStabilizer x) :
    (∀ u : Ascending G ψ hψ, (ℓ : ℤ) ≤ level u → IsGSectionPeriodic H x u) ∧
      (∀ X : MulSubshift A (Ascending G ψ hψ), x ∈ X →
        ∃ y ∈ X, ∀ u : Ascending G ψ hψ, IsGSectionPeriodic H y u) ∧
      (∀ X : MulSubshift A (Ascending G ψ hψ),
        x ∈ X → X.IsOfFiniteType → H = ⊤ →
          ∃ z ∈ X, IsStronglyPeriodic z ∧
            (∀ u : Ascending G ψ hψ, IsGSectionPeriodic ⊤ z u) ∧
            HasEqualSameLevelGSections z) :=
  ⟨fun _ hu ↦ isGSectionPeriodic_of_level_ge hH hstab hu,
    fun _ hx ↦ exists_mem_all_gSectionPeriodic hx hH hstab,
    fun _ hx hSFT hHtop ↦ exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType hx hSFT
      fun g ↦ hstab g (hHtop ▸ Subgroup.mem_top g)⟩

end SubshiftRigidity

end Papers.arxiv_2103_04414
