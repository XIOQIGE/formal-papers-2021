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

public import Papers.arxiv_2103_04414.PeriodicityRigidity

/-!
# Periodicity Specialization to $\mathrm{BS}(1, N)$ and Monochromatic Non-Periodic Counterexamples

This module specializes the ascending HNN periodicity rigidity theorems to the Baumslag–Solitar
groups $\mathrm{BS}(1, N)$ (`BaumslagSolitar 1 N`), formalizes the remark and tree counterexample
showing that monochromatic equal-same-level sections do not imply strong periodicity, and provides
an explicit non-vacuity witness on $\mathrm{BS}(1, 2)$ satisfying all hypotheses of the SFT
periodicity rigidity theorem jointly.

## Main declarations

* `Papers.arxiv_2103_04414.eq_mul_a_zpow_of_level_ge`
* `Papers.arxiv_2103_04414.exists_mem_all_zSection_periodic`
* `Papers.arxiv_2103_04414.weak_periodicity_bs`
* `Papers.arxiv_2103_04414.ascendingMonochromaticNotStronglyPeriodic`
* `Papers.arxiv_2103_04414.not_isStronglyPeriodic_ascendingMonochromaticNotStronglyPeriodic`
* `Papers.arxiv_2103_04414.bsLiftLevel`,
  `Papers.arxiv_2103_04414.isStronglyPeriodic_bsLiftLevel_iff`
* `Papers.arxiv_2103_04414.bsMonochromaticNotStronglyPeriodic`
* `Papers.arxiv_2103_04414.not_isStronglyPeriodic_bsMonochromaticNotStronglyPeriodic`
* `Papers.arxiv_2103_04414.exists_sft_joint_witness_bs_one_two`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Section 1 specialization to $\mathrm{BS}(1, N)$:
    `eq_mul_a_zpow_of_level_ge`, `exists_mem_all_zSection_periodic`, `weak_periodicity_bs`.
  - Section 3, Remark 1:
    `ascendingMonochromaticNotStronglyPeriodic`,
    `not_isStronglyPeriodic_ascendingMonochromaticNotStronglyPeriodic`, `bsLiftLevel`,
    `isStronglyPeriodic_bsLiftLevel_iff`, `bsMonochromaticNotStronglyPeriodic`,
    `not_isStronglyPeriodic_bsMonochromaticNotStronglyPeriodic`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar HNNExtension HNNExtension.Ascending Set SymbolicDynamics.FullShift

/-! ### 1. Specialization of Weak Periodicity Rigidity to $\mathrm{BS}(1, N)$ -/

section PeriodicitySpecialization

private lemma iterate_zpowMonoidHom_ofAdd (N k : ℤ) :
    ∀ n : ℕ, (zpowMonoidHom N)^[n] (Multiplicative.ofAdd k) = Multiplicative.ofAdd (k * N ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_zpowMonoidHom_ofAdd N k n]
    apply Multiplicative.toAdd.injective
    simp only [zpowMonoidHom_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
    ring

private lemma zpowMonoidHom_map_zpowers_le (N p : ℤ) :
    (Subgroup.zpowers (Multiplicative.ofAdd p)).map (zpowMonoidHom N) ≤
      Subgroup.zpowers (Multiplicative.ofAdd p) := by
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact ⟨m * N, by rw [zpowMonoidHom_apply, ← zpow_mul]⟩

private lemma mem_shiftStabilizer_comp_symm_iff {G₁ G₂ A : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {x : G₁ → A} {g : G₁} :
    e g ∈ shiftStabilizer (x ∘ e.symm) ↔ g ∈ shiftStabilizer x := by
  simp only [mem_shiftStabilizer_iff_forall, Function.comp_apply]
  constructor
  · intro h u
    simpa [← map_mul] using h (e u)
  · intro h v
    simpa [map_mul] using h (e.symm v)

private lemma zpow_mem_shiftStabilizer_comp_symm {A : Type*} {N : ℤ} (hN : N ≠ 0) {p : ℤ} {ℓ : ℕ}
    {x : BaumslagSolitar 1 N → A}
    (hstab : (a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x) :
    ∀ h ∈ Subgroup.zpowers (Multiplicative.ofAdd p),
      (HNNExtension.of ((zpowMonoidHom N)^[ℓ] h) :
        Ascending (Multiplicative ℤ) (zpowMonoidHom N) (zpowMonoidHom_injective hN)) ∈
        shiftStabilizer (x ∘ (oneMulEquivAscendingHNN hN).symm) := by
  rintro _ ⟨m, rfl⟩
  have hm : (zpowMonoidHom N)^[ℓ] ((Multiplicative.ofAdd p) ^ m) =
      (Multiplicative.ofAdd (p * N ^ ℓ)) ^ m := by
    apply Multiplicative.toAdd.injective
    have h1 : (Multiplicative.ofAdd p) ^ m = Multiplicative.ofAdd (m * p) :=
      Multiplicative.toAdd.injective (by simp)
    rw [h1, iterate_zpowMonoidHom_ofAdd]
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
    ring
  rw [hm, map_zpow, ← oneMulEquivAscendingHNN_a_zpow hN]
  exact Subgroup.zpow_mem _
    ((mem_shiftStabilizer_comp_symm_iff (oneMulEquivAscendingHNN hN)).mpr hstab) m

private def mapMulSubshift {G₁ G₂ A : Type*} [Group G₁] [Group G₂] [TopologicalSpace A]
    (e : G₁ ≃* G₂) (X : MulSubshift A G₁) : MulSubshift A G₂ where
  carrier := {y : G₂ → A | y ∘ e ∈ X}
  isClosed := X.isClosed.preimage (continuous_pi fun g ↦ continuous_apply (e g))
  mapsTo g₂ y hy := by
    have hcomp : mulShift g₂ y ∘ e = mulShift (e.symm g₂) (y ∘ e) := by
      ext g₁
      simp [mulShift_apply, map_mul]
    change mulShift g₂ y ∘ e ∈ X
    rw [hcomp]
    exact X.mapsTo (e.symm g₂) hy

private def mapPattern {G₁ G₂ A : Type*} [Inhabited A] (e : G₁ ≃ G₂) (q : Pattern A G₁) :
    Pattern A G₂ where
  config g₂ := q.config (e.symm g₂)
  support := q.support.map e.toEmbedding
  condition g₂ hg₂ := q.condition (e.symm g₂) fun hmem ↦
    hg₂ (Finset.mem_map.mpr ⟨e.symm g₂, hmem, e.apply_symm_apply g₂⟩)

private lemma isOfFiniteType_mapMulSubshift {G₁ G₂ A : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace A] [DiscreteTopology A] [Inhabited A] (e : G₁ ≃* G₂)
    {X : MulSubshift A G₁} (hSFT : X.IsOfFiniteType) :
    (mapMulSubshift e X).IsOfFiniteType := by
  classical
  rcases MulSubshift.isOfFiniteType_iff.mp hSFT with ⟨F, hXF⟩
  refine MulSubshift.isOfFiniteType_iff.mpr ⟨F.image (mapPattern e.toEquiv), ?_⟩
  ext y
  change y ∘ e ∈ X ↔ _
  rw [hXF, MulSubshift.mem_ofForbidden_iff, MulSubshift.mem_ofForbidden_iff]
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h q hqF g₂ hocc
    refine h q hqF (e.symm g₂) (Pattern.mulOccursInAt_iff.mpr ?_)
    intro h₁ hh₁
    have hh₂ : e h₁ ∈ (mapPattern e.toEquiv q).support := Finset.mem_map.mpr ⟨h₁, hh₁, rfl⟩
    have hocc' := Pattern.mulOccursInAt_iff.mp hocc (e h₁) hh₂
    simpa [mapPattern, map_mul] using hocc'
  · intro h q hqF g₁ hocc
    refine h q hqF (e g₁) (Pattern.mulOccursInAt_iff.mpr ?_)
    intro h₂ hh₂
    rcases Finset.mem_map.mp hh₂ with ⟨h₁, hh₁, rfl⟩
    have hocc' := Pattern.mulOccursInAt_iff.mp hocc h₁ hh₁
    simpa [mapPattern, map_mul] using hocc'

private lemma isStronglyPeriodic_comp_mulEquiv {G₁ G₂ A : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {y : G₂ → A} (hy : IsStronglyPeriodic y) :
    IsStronglyPeriodic (y ∘ e) := by
  rw [isStronglyPeriodic_iff] at hy ⊢
  refine (hy.image (fun z : G₂ → A ↦ z ∘ e)).subset ?_
  rintro _ ⟨g₁, rfl⟩
  refine ⟨leftShift (e g₁) y, ⟨e g₁, rfl⟩, funext fun h₁ ↦ ?_⟩
  simp [leftShift_apply, map_mul, map_inv]

/-- Level-threshold $p$-periodicity in `BaumslagSolitar 1 N` (`N ≠ 0`): if
`(a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x`, then every element `u` of level at least `ℓ` satisfies
`x (u * (a 1 N) ^ p) = x u`. -/
theorem eq_mul_a_zpow_of_level_ge {A : Type*} {N : ℤ} (hN : N ≠ 0) {p : ℤ} {ℓ : ℕ}
    {x : BaumslagSolitar 1 N → A} (hstab : (a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x)
    {u : BaumslagSolitar 1 N} (hu : (ℓ : ℤ) ≤ Multiplicative.toAdd (exponentHom 1 N u)) :
    x (u * (a 1 N) ^ p) = x u := by
  let e := oneMulEquivAscendingHNN hN
  have hu' : (ℓ : ℤ) ≤ level (e u) := by simpa [e] using hu
  have hper := isGSectionPeriodic_of_level_ge
    (zpowMonoidHom_map_zpowers_le N p) (zpow_mem_shiftStabilizer_comp_symm hN hstab) hu'
  have heq := isGSectionPeriodic_iff.mp hper (e u) (self_mem_gSection (e u))
    (Multiplicative.ofAdd p) (Subgroup.mem_zpowers _)
  have hmul : e u * HNNExtension.of (Multiplicative.ofAdd p) = e (u * (a 1 N) ^ p) := by
    rw [map_mul, oneMulEquivAscendingHNN_a_zpow]
  rw [hmul] at heq
  simpa [e, Function.comp_apply] using heq

/-- Subshift $p$-periodicity in `BaumslagSolitar 1 N` (`N ≠ 0`): if `A` is a finite discrete
alphabet and `X` is a subshift containing `x` with `(a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x`,
then `X` contains a configuration `y` in which every $\mathbb{Z}$-section is $p$-periodic. -/
theorem exists_mem_all_zSection_periodic {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {N : ℤ} (hN : N ≠ 0) {p : ℤ} {ℓ : ℕ}
    {X : MulSubshift A (BaumslagSolitar 1 N)} {x : BaumslagSolitar 1 N → A} (hx : x ∈ X)
    (hstab : (a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x) :
    ∃ y ∈ X, ∀ u : BaumslagSolitar 1 N, y (u * (a 1 N) ^ p) = y u := by
  let e := oneMulEquivAscendingHNN hN
  have hx' : x ∘ e.symm ∈ mapMulSubshift e X := by
    change (x ∘ e.symm) ∘ e ∈ X
    simpa [Function.comp_def] using hx
  obtain ⟨y', hy'X, hy'per⟩ := exists_mem_all_gSectionPeriodic hx'
    (zpowMonoidHom_map_zpowers_le N p) (zpow_mem_shiftStabilizer_comp_symm hN hstab)
  refine ⟨y' ∘ e, hy'X, fun u ↦ ?_⟩
  have heq := isGSectionPeriodic_iff.mp (hy'per (e u)) (e u) (self_mem_gSection (e u))
    (Multiplicative.ofAdd p) (Subgroup.mem_zpowers _)
  have hmul : e u * HNNExtension.of (Multiplicative.ofAdd p) = e (u * (a 1 N) ^ p) := by
    rw [map_mul, oneMulEquivAscendingHNN_a_zpow]
  rw [hmul] at heq
  exact heq

/-- Weak periodicity rigidity in `BaumslagSolitar 1 N` (`N ≠ 0`): if `A` is a finite discrete
inhabited alphabet and `x : BaumslagSolitar 1 N → A` satisfies
`(a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x`, then:
1. every $\mathbb{Z}$-section of `x` of level at least `ℓ` is $p$-periodic;
2. every subshift `X` containing `x` contains a configuration `y ∈ X` in which all
   $\mathbb{Z}$-sections are $p$-periodic;
3. if moreover `p = 1` and `X` is a subshift of finite type, then `X` contains a strongly periodic
   configuration `z ∈ X` with monochromatic equal same-level $\mathbb{Z}$-sections. -/
theorem weak_periodicity_bs {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [Inhabited A] {N : ℤ} (hN : N ≠ 0) {p : ℤ} {ℓ : ℕ} {x : BaumslagSolitar 1 N → A}
    (hstab : (a 1 N) ^ (p * N ^ ℓ) ∈ shiftStabilizer x) :
    (∀ u : BaumslagSolitar 1 N,
        (ℓ : ℤ) ≤ Multiplicative.toAdd (exponentHom 1 N u) → x (u * (a 1 N) ^ p) = x u) ∧
      (∀ X : MulSubshift A (BaumslagSolitar 1 N), x ∈ X →
        ∃ y ∈ X, ∀ u : BaumslagSolitar 1 N, y (u * (a 1 N) ^ p) = y u) ∧
      (∀ X : MulSubshift A (BaumslagSolitar 1 N),
        x ∈ X → X.IsOfFiniteType → p = 1 →
          ∃ z ∈ X, IsStronglyPeriodic z ∧
            (∀ u : BaumslagSolitar 1 N, ∀ k : ℤ, z (u * (a 1 N) ^ k) = z u) ∧
            (∀ u v : BaumslagSolitar 1 N,
              Multiplicative.toAdd (exponentHom 1 N u) =
                Multiplicative.toAdd (exponentHom 1 N v) → z u = z v)) := by
  refine ⟨fun _ hu ↦ eq_mul_a_zpow_of_level_ge hN hstab hu,
    fun _ hx ↦ exists_mem_all_zSection_periodic hN hx hstab, ?_⟩
  intro X hx hSFT hp1
  subst hp1
  let e := oneMulEquivAscendingHNN hN
  have hx' : x ∘ e.symm ∈ mapMulSubshift e X := by
    change (x ∘ e.symm) ∘ e ∈ X
    simpa [Function.comp_def] using hx
  have hSFT' : (mapMulSubshift e X).IsOfFiniteType := isOfFiniteType_mapMulSubshift e hSFT
  have hstab' : ∀ g : Multiplicative ℤ,
      (HNNExtension.of ((zpowMonoidHom N)^[ℓ] g) :
        Ascending (Multiplicative ℤ) (zpowMonoidHom N) (zpowMonoidHom_injective hN)) ∈
        shiftStabilizer (x ∘ e.symm) := fun g ↦ by
    have hg : g ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) :=
      ⟨Multiplicative.toAdd g, Multiplicative.toAdd.injective (by simp)⟩
    exact zpow_mem_shiftStabilizer_comp_symm hN hstab g hg
  obtain ⟨z', hz'X, hz'sp, _, hz'eq⟩ :=
    exists_mem_isStronglyPeriodic_monochromatic_of_isOfFiniteType hx' hSFT' hstab'
  refine ⟨z' ∘ e, hz'X, isStronglyPeriodic_comp_mulEquiv e hz'sp, fun u k ↦ ?_, fun u v huv ↦ ?_⟩
  · exact hasEqualSameLevelGSections_iff.mp hz'eq (e (u * (a 1 N) ^ k)) (e u) (by simp [e])
  · exact hasEqualSameLevelGSections_iff.mp hz'eq (e u) (e v) (by simp [e, huv])

end PeriodicitySpecialization

/-! ### 2. Monochromatic Non-Strongly-Periodic Counterexamples -/

section Counterexamples

/-- Indicator configuration on `HNNExtension.Ascending G ψ hψ` taking value `1` on level `0` and `0`
on all other levels: every $G$-section is monochromatic and same-level $G$-sections coincide, yet
the configuration is not strongly periodic. -/
noncomputable def ascendingMonochromaticNotStronglyPeriodic {G : Type*} [Group G] {ψ : G →* G}
    (hψ : Function.Injective ψ) : Ascending G ψ hψ → Fin 2 :=
  fun u ↦ if level u = 0 then 1 else 0

/-- Definitional expansion of `ascendingMonochromaticNotStronglyPeriodic`. -/
theorem ascendingMonochromaticNotStronglyPeriodic_def {G : Type*} [Group G] {ψ : G →* G}
    (hψ : Function.Injective ψ) (u : Ascending G ψ hψ) :
    ascendingMonochromaticNotStronglyPeriodic hψ u = if level u = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem ascendingMonochromaticNotStronglyPeriodic_apply {G : Type*} [Group G] {ψ : G →* G}
    (hψ : Function.Injective ψ) (u : Ascending G ψ hψ) :
    ascendingMonochromaticNotStronglyPeriodic hψ u = if level u = 0 then 1 else 0 := by rfl

/-- `ascendingMonochromaticNotStronglyPeriodic` has equal same-level $G$-sections. -/
theorem hasEqualSameLevelGSections_ascendingMonochromaticNotStronglyPeriodic {G : Type*} [Group G]
    {ψ : G →* G} (hψ : Function.Injective ψ) :
    HasEqualSameLevelGSections (ascendingMonochromaticNotStronglyPeriodic hψ) := by
  rw [hasEqualSameLevelGSections_iff]
  intro u v huv
  simp [huv]

/-- Every $G$-section of `ascendingMonochromaticNotStronglyPeriodic` is monochromatic. -/
theorem isGSectionPeriodic_top_ascendingMonochromaticNotStronglyPeriodic {G : Type*} [Group G]
    {ψ : G →* G} (hψ : Function.Injective ψ) (u : Ascending G ψ hψ) :
    IsGSectionPeriodic ⊤ (ascendingMonochromaticNotStronglyPeriodic hψ) u :=
  (hasEqualSameLevelGSections_ascendingMonochromaticNotStronglyPeriodic hψ).isGSectionPeriodic_top u

/-- Having monochromatic equal same-level $G$-sections does not imply strong periodicity on
`HNNExtension.Ascending G ψ hψ`. -/
theorem not_isStronglyPeriodic_ascendingMonochromaticNotStronglyPeriodic {G : Type*} [Group G]
    {ψ : G →* G} (hψ : Function.Injective ψ) :
    ¬ IsStronglyPeriodic (ascendingMonochromaticNotStronglyPeriodic hψ) := by
  rw [isStronglyPeriodic_iff]
  let f : ℤ → Ascending G ψ hψ → Fin 2 := fun k ↦
    leftShift ((HNNExtension.t : Ascending G ψ hψ) ^ k)
      (ascendingMonochromaticNotStronglyPeriodic hψ)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have heval := congrFun hk ((HNNExtension.t : Ascending G ψ hψ) ^ k₁)
    simp only [f, leftShift_apply, ascendingMonochromaticNotStronglyPeriodic_apply, level_mul,
      level_inv, level_zpow, level_t, mul_one, neg_add_cancel, ↓reduceIte] at heval
    by_contra hne
    have hneq : -k₂ + k₁ ≠ 0 := by omega
    simp only [hneq, ↓reduceIte] at heval
    exact absurd heval (by decide)
  have hsub : Set.range f ⊆ shiftOrbit (ascendingMonochromaticNotStronglyPeriodic hψ) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨HNNExtension.t ^ k, rfl⟩
  exact fun hfin ↦ (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

/-- Lift a sequence `z : Multiplicative ℤ → A` along the level homomorphism `exponentHom 1 N` to a
configuration on `BaumslagSolitar 1 N` with monochromatic equal-same-level $\mathbb{Z}$-sections. -/
def bsLiftLevel {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A) : BaumslagSolitar 1 N → A :=
  fun u ↦ z (exponentHom 1 N u)

/-- Definitional expansion of `bsLiftLevel`. -/
theorem bsLiftLevel_def {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A)
    (u : BaumslagSolitar 1 N) :
    bsLiftLevel N z u = z (exponentHom 1 N u) := by rfl

@[simp, grind =]
theorem bsLiftLevel_apply {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A)
    (u : BaumslagSolitar 1 N) :
    bsLiftLevel N z u = z (exponentHom 1 N u) := by rfl

/-- Every $\mathbb{Z}$-section of `bsLiftLevel N z` is monochromatic. -/
theorem bsLiftLevel_mul_a_zpow {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A)
    (u : BaumslagSolitar 1 N) (k : ℤ) :
    bsLiftLevel N z (u * (a 1 N) ^ k) = bsLiftLevel N z u := by
  simp

/-- Same-level elements of `BaumslagSolitar 1 N` carry the same symbol in `bsLiftLevel N z`. -/
theorem bsLiftLevel_eq_of_level_eq {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A)
    {u v : BaumslagSolitar 1 N}
    (huv : Multiplicative.toAdd (exponentHom 1 N u) =
      Multiplicative.toAdd (exponentHom 1 N v)) :
    bsLiftLevel N z u = bsLiftLevel N z v := by
  rw [bsLiftLevel_apply, bsLiftLevel_apply, Multiplicative.toAdd.injective huv]

/-- `bsLiftLevel N z` is strongly periodic on `BaumslagSolitar 1 N` if and only if `z` is strongly
periodic on `Multiplicative ℤ`; in particular, lifting any non-strongly-periodic sequence `z` yields
a configuration with monochromatic $\mathbb{Z}$-sections that is not strongly periodic. -/
theorem isStronglyPeriodic_bsLiftLevel_iff {A : Type*} (N : ℤ) (z : Multiplicative ℤ → A) :
    IsStronglyPeriodic (bsLiftLevel N z) ↔ IsStronglyPeriodic z := by
  rw [isStronglyPeriodic_iff, isStronglyPeriodic_iff]
  constructor
  · intro hfin
    let proj : (BaumslagSolitar 1 N → A) → Multiplicative ℤ → A :=
      fun y m ↦ y ((t 1 N) ^ Multiplicative.toAdd m)
    refine (hfin.image proj).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨leftShift ((t 1 N) ^ Multiplicative.toAdd m) (bsLiftLevel N z),
      ⟨(t 1 N) ^ Multiplicative.toAdd m, rfl⟩, funext fun r ↦ ?_⟩
    have hexp : exponentHom 1 N (((t 1 N) ^ Multiplicative.toAdd m)⁻¹ *
        (t 1 N) ^ Multiplicative.toAdd r) = m⁻¹ * r := by
      apply Multiplicative.toAdd.injective
      simp
    simp [proj, leftShift_apply, bsLiftLevel_apply, hexp]
  · intro hfin
    refine (hfin.image (fun w : Multiplicative ℤ → A ↦ fun u ↦ w (exponentHom 1 N u))).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨leftShift (exponentHom 1 N g) z, ⟨exponentHom 1 N g, rfl⟩, funext fun u ↦ ?_⟩
    simp [leftShift_apply, bsLiftLevel_apply, map_mul, map_inv]

/-- Explicit level-0 indicator configuration on `BaumslagSolitar 1 N`. -/
def bsMonochromaticNotStronglyPeriodic (N : ℤ) : BaumslagSolitar 1 N → Fin 2 :=
  bsLiftLevel N (fun m ↦ if Multiplicative.toAdd m = 0 then 1 else 0)

@[simp, grind =]
theorem bsMonochromaticNotStronglyPeriodic_apply (N : ℤ) (u : BaumslagSolitar 1 N) :
    bsMonochromaticNotStronglyPeriodic N u =
      if Multiplicative.toAdd (exponentHom 1 N u) = 0 then 1 else 0 := by rfl

/-- `bsMonochromaticNotStronglyPeriodic N` has monochromatic $\mathbb{Z}$-sections, equal same-level
$\mathbb{Z}$-sections, and is not strongly periodic. -/
theorem not_isStronglyPeriodic_bsMonochromaticNotStronglyPeriodic (N : ℤ) :
    (∀ u : BaumslagSolitar 1 N, ∀ k : ℤ,
        bsMonochromaticNotStronglyPeriodic N (u * (a 1 N) ^ k) =
          bsMonochromaticNotStronglyPeriodic N u) ∧
      (∀ u v : BaumslagSolitar 1 N,
        Multiplicative.toAdd (exponentHom 1 N u) =
          Multiplicative.toAdd (exponentHom 1 N v) →
          bsMonochromaticNotStronglyPeriodic N u = bsMonochromaticNotStronglyPeriodic N v) ∧
      ¬ IsStronglyPeriodic (bsMonochromaticNotStronglyPeriodic N) := by
  refine ⟨fun u k ↦ bsLiftLevel_mul_a_zpow N _ u k,
    fun u v huv ↦ bsLiftLevel_eq_of_level_eq N _ huv, ?_⟩
  rw [bsMonochromaticNotStronglyPeriodic, isStronglyPeriodic_bsLiftLevel_iff,
    isStronglyPeriodic_iff]
  let z₀ : Multiplicative ℤ → Fin 2 := fun m ↦ if Multiplicative.toAdd m = 0 then 1 else 0
  let f : ℤ → Multiplicative ℤ → Fin 2 := fun k ↦ leftShift (Multiplicative.ofAdd k) z₀
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have heval := congrFun hk (Multiplicative.ofAdd k₁)
    simp only [f, z₀, leftShift_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_add_cancel,
      ↓reduceIte] at heval
    by_contra hne
    have hneq : -k₂ + k₁ ≠ 0 := by omega
    simp only [hneq, ↓reduceIte] at heval
    exact absurd heval (by decide)
  have hsub : Set.range f ⊆ shiftOrbit z₀ := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩
  exact fun hfin ↦ (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

end Counterexamples

/-! ### 3. Joint Non-Vacuity Witness on $\mathrm{BS}(1, 2)$ -/

section NonVacuityWitness

/-- Explicit non-vacuity witness on `BaumslagSolitar 1 2` jointly satisfying all hypotheses of
`weak_periodicity_bs` (including the SFT hypothesis at `p = 1, ℓ = 1` with nontrivial alphabet
`Fin 2`). -/
theorem exists_sft_joint_witness_bs_one_two :
    ∃ (X : MulSubshift (Fin 2) (BaumslagSolitar 1 2)) (x : BaumslagSolitar 1 2 → Fin 2),
      X.IsOfFiniteType ∧ x ∈ X ∧
        (a 1 2) ^ ((1 : ℤ) * (2 : ℤ) ^ (1 : ℕ)) ∈ shiftStabilizer x ∧
        x 1 ≠ x (t 1 2) := by
  classical
  let X : MulSubshift (Fin 2) (BaumslagSolitar 1 2) :=
    { carrier := {y | ∀ g : BaumslagSolitar 1 2, y g ≠ y (g * t 1 2)}
      isClosed := by
        have heq : {y : BaumslagSolitar 1 2 → Fin 2 | ∀ g, y g ≠ y (g * t 1 2)} =
            ⋂ g : BaumslagSolitar 1 2,
              (fun y : BaumslagSolitar 1 2 → Fin 2 ↦ (y g, y (g * t 1 2))) ⁻¹'
                {p : Fin 2 × Fin 2 | p.1 ≠ p.2} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
        rw [heq]
        exact isClosed_iInter fun g ↦ (isClosed_discrete _).preimage
          ((continuous_apply g).prodMk (continuous_apply (g * t 1 2)))
      mapsTo := fun g y hy h ↦ by
        simp only [mulShift_apply, ← mul_assoc]
        exact hy (g * h) }
  let edgePat (c : Fin 2) : Pattern (Fin 2) (BaumslagSolitar 1 2) :=
    { config := fun h ↦ if h = 1 ∨ h = t 1 2 then c else default
      support := {1, t 1 2}
      condition := fun h hh ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        simp [hh.1, hh.2] }
  have hSFT : X.IsOfFiniteType := by
    have hwin : X.HasWindow ({1, t 1 2} : Finset (BaumslagSolitar 1 2)) := by
      refine ⟨{p | ∃ c : Fin 2, p = edgePat c}, fun p ⟨_, hp⟩ h hh ↦ ?_, ?_⟩
      · rw [hp] at hh
        simpa [edgePat] using hh
      · ext y
        rw [MulSubshift.mem_ofForbidden_iff]
        change (∀ g, y g ≠ y (g * t 1 2)) ↔ _
        constructor
        · rintro hy _ ⟨c, rfl⟩ g hocc
          have h1 : y (g * 1) = c := by simpa [edgePat] using hocc 1 (by simp [edgePat])
          have ht : y (g * t 1 2) = c := by simpa [edgePat] using hocc (t 1 2) (by simp [edgePat])
          rw [mul_one] at h1
          exact hy g (h1.trans ht.symm)
        · intro hy g heq
          refine hy (edgePat (y g)) ⟨y g, rfl⟩ g fun h hh ↦ ?_
          simp only [edgePat, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          rcases hh with rfl | rfl <;> simp [heq]
    exact hwin.isOfFiniteType
  let x : BaumslagSolitar 1 2 → Fin 2 :=
    fun u ↦ if Multiplicative.toAdd (exponentHom 1 2 u) % 2 = 0 then 0 else 1
  have hxX : x ∈ X := fun g ↦ by
    simp only [x, map_mul, exponentHom_t, toAdd_mul, toAdd_ofAdd]
    split_ifs with h1 h2
    · omega
    · decide
    · decide
    · omega
  have hstab : (a 1 2) ^ ((1 : ℤ) * (2 : ℤ) ^ (1 : ℕ)) ∈ shiftStabilizer x := by
    rw [mem_shiftStabilizer_iff_forall]
    intro u
    simp [x]
  have hne : x 1 ≠ x (t 1 2) := by simp [x]
  exact ⟨X, x, hSFT, hxX, hstab, hne⟩

end NonVacuityWitness

end Papers.arxiv_2103_04414
