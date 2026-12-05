module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149 (v1), https://arxiv.org/abs/2106.05149. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05149.CycleGroupsLinear

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Indecomposable Cycle Sets and Cyclic Prime-Power Lemmas

Formalization of Sections 5.1 ("Indecomposable Cycle Sets") and 5.2 (Lemmas 5.2.1–5.2.4) of
Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary construction of cycle sets
by Wolfgang Rump* (`arXiv:2106.05149v1`, `main.tex`, lines
1429–1557), on canonical `Mathlib` and `PaperLib` carriers inside
`namespace Papers.arxiv_2106_05149` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.IsPermGroupInvariant`, `Papers.arxiv_2106_05149.IsDecomposable`,
  `Papers.arxiv_2106_05149.not_isDecomposable_iff_isIndecomposable`: $G(X)$-invariant subsets,
  decomposability, and transitivity characterization of indecomposability.
- `Papers.arxiv_2106_05149.natCard_permGroup_eq_of_isIndecomposable_comm`,
  `Papers.arxiv_2106_05149.isRetractable_of_isIndecomposable_comm`,
  `Papers.arxiv_2106_05149.isFullyRetractable_of_isIndecomposable_comm`,
  `Papers.arxiv_2106_05149.exists_multipermutationalOfLevel_of_isIndecomposable_comm`,
  `Papers.arxiv_2106_05149.isIndecomposable_ret_and_multipermutational_of_comm`:
  multipermutationality of finite indecomposable cycle sets with abelian permutation group.
- `Papers.arxiv_2106_05149.natCard_ret_eq_sInf_sigma_pow_smul_eq`,
  `Papers.arxiv_2106_05149.natCard_ret_dvd_natCard`,
  `Papers.arxiv_2106_05149.exists_zpowers_sigma_eq_top`,
  `Papers.arxiv_2106_05149.zpowers_sigma_pow_modEq_iterRet`: periodic retraction, divisibility,
  cyclic generator of $G(X)$, and congruence relations for prime-power order.

## Source correspondence (`main.tex`, lines 1429–1557)

- Lines 1437–1448: `ybeLeft_toYBE_eq`, `ybeRight_toYBE_eq`, `involutiveYBE_toCycleSet_sigma_apply`,
  `natCard_iterRet_succ_eq_sigmaImage`.
- Def 5.1.1–5.1.4 & Prop 5.1.5 (lines 1439–1470): `IsPermGroupInvariant`,
  `isPermGroupInvariant_iff_forall_mem_permGroup_smul`, `isPermGroupInvariant_iff_union_orbits`,
  `IsDecomposable`, `not_isDecomposable_iff_isIndecomposable`.
- Prop 5.1.6 (lines 1474–1490): `natCard_permGroup_eq_of_isIndecomposable_comm`,
  `isRetractable_of_isIndecomposable_comm`, `isIndecomposable_ret_of_comm`,
  `permGroup_ret_comm_of_comm`, `isFullyRetractable_of_isIndecomposable_comm`,
  `exists_multipermutationalOfLevel_of_isIndecomposable_comm`,
  `isIndecomposable_ret_and_multipermutational_of_comm`.
- Lem 5.2.1 & Cor 5.2.2 (lines 1496–1528): `sigma_pow_add_smul_eq_of_sigma_pow_smul_eq`,
  `natCard_ret_eq_sInf_sigma_pow_smul_eq_at`, `natCard_ret_eq_sInf_sigma_pow_smul_eq`,
  `sigma_pow_natCard_ret_smul_eq`, `natCard_ret_dvd_natCard`, `natCard_sigmaImage_dvd_natCard`,
  `natCard_iterRet_dvd_natCard`.
- Lem 5.2.3 & Lem 5.2.4 (lines 1533–1557): `exists_zpowers_sigma_eq_top`,
  `zpowers_sigma_pow_modEq_iterRet`, `zpowers_sigma_pow_modEq_iterRet_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter

section IndecomposableCycleSets

/-- Left component of `CycleSet.toYBE` is $\lambda_x(y) = \sigma_x^{-1}(y)$. -/
theorem ybeLeft_toYBE_eq {X : Type*} [CycleSet X] (x y : X) :
    ybeLeft (CycleSet.toYBE X) x y = (CycleSet.sigma x).symm y := by rfl

/-- Right component of `CycleSet.toYBE` is $\tau_y(x) = \lambda_x(y) \cdot x$. -/
theorem ybeRight_toYBE_eq {X : Type*} [CycleSet X] (x y : X) :
    ybeRight (CycleSet.toYBE X) y x = CycleSet.sigma (ybeLeft (CycleSet.toYBE X) x y) x := by rfl

/-- Left multiplication in `r.toNondegenerateCycleSet` is $\lambda_x^{-1}(y)$. -/
theorem involutiveYBE_toCycleSet_sigma_apply {X : Type*}
    (r : InvolutiveNondegenerateYBESolution X) (x y : X) :
    @CycleSet.sigma X r.toNondegenerateCycleSet.toCycleSet x y = (r.leftPerm x).symm y := by
  simp [InvolutiveNondegenerateYBESolution.toNondegenerateCycleSet_sigma,
    InvolutiveNondegenerateYBESolution.sigmaPerm_def]

/-- Cardinality of `IterRet X (n + 1)` coincides with `Nat.card (SigmaImage (IterRet X n))`. -/
theorem natCard_iterRet_succ_eq_sigmaImage (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    (n : ℕ) : Nat.card (IterRet X (n + 1)) = Nat.card (SigmaImage (IterRet X n)) :=
  Nat.card_congr ((iterRetSuccEquiv X n).toEquiv.trans (retEquivSigmaImageType (IterRet X n)))

/-- A subset $Y \subseteq X$ of a cycle set $X$ is **$G(X)$-invariant** if $\sigma_x(Y) \subseteq Y$
for all $x \in X$. -/
def IsPermGroupInvariant (X : Type*) [CycleSet X] (Y : Set X) : Prop :=
  ∀ x : X, CycleSet.sigma x '' Y ⊆ Y

theorem isPermGroupInvariant_def (X : Type*) [CycleSet X] (Y : Set X) :
    IsPermGroupInvariant X Y = (∀ x : X, CycleSet.sigma x '' Y ⊆ Y) := by rfl

@[simp, grind =] theorem isPermGroupInvariant_iff (X : Type*) [CycleSet X] (Y : Set X) :
    IsPermGroupInvariant X Y ↔ ∀ x : X, ∀ y ∈ Y, CycleSet.sigma x y ∈ Y := by
  simp only [isPermGroupInvariant_def, Set.image_subset_iff]
  rfl

/-- On a finite cycle set $X$, $Y \subseteq X$ is $G(X)$-invariant iff closed under $G(X)$. -/
theorem isPermGroupInvariant_iff_forall_mem_permGroup_smul (X : Type*) [CycleSet X] [Finite X]
    (Y : Set X) :
    IsPermGroupInvariant X Y ↔ ∀ g : CycleSet.permGroup X, ∀ y ∈ Y, g • y ∈ Y := by
  constructor
  · intro h ⟨g, hg⟩
    have hboth : ∀ p ∈ CycleSet.permGroup X, (∀ y ∈ Y, p y ∈ Y) ∧ (∀ y ∈ Y, p⁻¹ y ∈ Y) := by
      intro p hp
      refine Subgroup.closure_induction ?_ ⟨fun _ hy ↦ hy, fun _ hy ↦ hy⟩ ?_ ?_ hp
      · rintro _ ⟨x, rfl⟩
        have hfwd : ∀ y ∈ Y, CycleSet.sigma x y ∈ Y := (isPermGroupInvariant_iff X Y).mp h x
        have himg : CycleSet.sigma x '' Y = Y := by
          apply Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _)
          · rintro _ ⟨y, hy, rfl⟩; exact hfwd y hy
          · rw [(CycleSet.sigma x).injective.encard_image]
        refine ⟨hfwd, fun y hy ↦ ?_⟩
        rcases (himg.symm ▸ hy : y ∈ CycleSet.sigma x '' Y) with ⟨w, hw, hwx⟩
        have heq : (CycleSet.sigma x)⁻¹ y = w := (CycleSet.sigma x).injective (by
          change CycleSet.sigma x ((CycleSet.sigma x).symm y) = CycleSet.sigma x w
          rw [Equiv.apply_symm_apply, hwx])
        rwa [heq]
      · rintro p₁ p₂ _ _ ⟨hf₁, hb₁⟩ ⟨hf₂, hb₂⟩
        exact ⟨fun y hy ↦ hf₁ _ (hf₂ y hy), fun y hy ↦ by rw [mul_inv_rev]; exact hb₂ _ (hb₁ y hy)⟩
      · rintro p₁ _ ⟨hf₁, hb₁⟩; exact ⟨hb₁, fun y hy ↦ by simpa using hf₁ y hy⟩
    exact (hboth g hg).1
  · rw [isPermGroupInvariant_iff]
    intro h x y hy; exact h ⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ y hy

/-- On a finite cycle set $X$, $Y \subseteq X$ is $G(X)$-invariant iff it is a union of orbits. -/
theorem isPermGroupInvariant_iff_union_orbits (X : Type*) [CycleSet X] [Finite X] (Y : Set X) :
    IsPermGroupInvariant X Y ↔ Y = ⋃ y ∈ Y, MulAction.orbit (CycleSet.permGroup X) y := by
  rw [isPermGroupInvariant_iff_forall_mem_permGroup_smul]; constructor
  · intro h; ext x; constructor
    · intro hx; exact Set.mem_biUnion hx (MulAction.mem_orbit_self x)
    · intro hx; simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨y, hy, g, rfl⟩; exact h g y hy
  · intro h g y hy; rw [h]; exact Set.mem_biUnion hy (MulAction.mem_orbit y g)

/-- A cycle set $X$ is **decomposable** if there exist disjoint non-empty $G(X)$-invariant subsets
$Y, Z \subseteq X$ partitioning $X$. -/
def IsDecomposable (X : Type*) [CycleSet X] : Prop :=
  ∃ Y Z : Set X, Y.Nonempty ∧ Z.Nonempty ∧ Y ∪ Z = Set.univ ∧ Disjoint Y Z ∧
    IsPermGroupInvariant X Y ∧ IsPermGroupInvariant X Z

theorem isDecomposable_def (X : Type*) [CycleSet X] :
    IsDecomposable X = (∃ Y Z : Set X, Y.Nonempty ∧ Z.Nonempty ∧ Y ∪ Z = Set.univ ∧
      Disjoint Y Z ∧ IsPermGroupInvariant X Y ∧ IsPermGroupInvariant X Z) := by rfl

@[simp, grind =] theorem isDecomposable_iff (X : Type*) [CycleSet X] :
    IsDecomposable X ↔ ∃ Y Z : Set X, Y.Nonempty ∧ Z.Nonempty ∧ Y ∪ Z = Set.univ ∧
      Disjoint Y Z ∧ IsPermGroupInvariant X Y ∧ IsPermGroupInvariant X Z := Iff.rfl

/-- A non-empty cycle set $X$ is indecomposable (`¬ IsDecomposable X`) iff $G(X)$ acts
transitively on $X$ (`CycleSet.IsIndecomposable X`). -/
theorem not_isDecomposable_iff_isIndecomposable (X : Type*) [CycleSet X] [Nonempty X] :
    ¬ IsDecomposable X ↔ CycleSet.IsIndecomposable X := by
  rw [CycleSet.isIndecomposable_iff]; constructor
  · intro hnd; refine ⟨‹Nonempty X›, ⟨fun x z ↦ ?_⟩⟩; by_contra hnot
    let O : Set X := MulAction.orbit (CycleSet.permGroup X) x
    have hinvO : IsPermGroupInvariant X O := (isPermGroupInvariant_iff X O).mpr fun a _ hy ↦
      MulAction.mem_orbit_of_mem_orbit ⟨CycleSet.sigma a, CycleSet.sigma_mem_permGroup a⟩ hy
    have hinvOc : IsPermGroupInvariant X Oᶜ := (isPermGroupInvariant_iff X Oᶜ).mpr fun a y hy hmem ↦
      hy <| by
        let ga : CycleSet.permGroup X := ⟨CycleSet.sigma a, CycleSet.sigma_mem_permGroup a⟩
        have hmem' : ga⁻¹ • (ga • y) ∈ O := MulAction.mem_orbit_of_mem_orbit ga⁻¹ hmem
        simpa only [inv_smul_smul] using hmem'
    exact hnd ⟨O, Oᶜ, ⟨x, MulAction.mem_orbit_self x⟩, ⟨z, fun hz ↦ hnot hz⟩,
      Set.union_compl_self O, disjoint_compl_right, hinvO, hinvOc⟩
  · rintro ⟨_, htrans⟩ ⟨Y, Z, ⟨y, hy⟩, ⟨z, hz⟩, huniv, hdisj, hinvY, hinvZ⟩
    have hinvY_symm : ∀ a : X, ∀ w ∈ Y, (CycleSet.sigma a)⁻¹ w ∈ Y := by
      intro a w hw
      by_contra hnot
      have hwZ : (CycleSet.sigma a)⁻¹ w ∈ Z :=
        (huniv ▸ Set.mem_univ ((CycleSet.sigma a)⁻¹ w)).resolve_left hnot
      have hwZ' : w ∈ Z := by
        have hstep := (isPermGroupInvariant_iff X Z).mp hinvZ a _ hwZ
        simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hstep
      exact Set.disjoint_left.mp hdisj hw hwZ'
    have hclosed : ∀ g : CycleSet.permGroup X, ∀ w ∈ Y, g • w ∈ Y := by
      intro ⟨g, hg⟩
      have hboth : ∀ p ∈ CycleSet.permGroup X, (∀ w ∈ Y, p w ∈ Y) ∧ (∀ w ∈ Y, p⁻¹ w ∈ Y) := by
        intro p hp
        refine Subgroup.closure_induction ?_ ⟨fun _ hw ↦ hw, fun _ hw ↦ hw⟩ ?_ ?_ hp
        · rintro _ ⟨a, rfl⟩
          exact ⟨(isPermGroupInvariant_iff X Y).mp hinvY a, fun w hw ↦ hinvY_symm a w hw⟩
        · rintro p₁ p₂ _ _ ⟨hf₁, hb₁⟩ ⟨hf₂, hb₂⟩
          exact ⟨fun w hw ↦ hf₁ _ (hf₂ w hw),
            fun w hw ↦ by rw [mul_inv_rev]; exact hb₂ _ (hb₁ w hw)⟩
        · rintro p₁ _ ⟨hf₁, hb₁⟩
          exact ⟨hb₁, fun w hw ↦ by simpa using hf₁ w hw⟩
      exact (hboth g hg).1
    obtain ⟨g, hgy⟩ := htrans.exists_smul_eq y z
    exact Set.disjoint_left.mp hdisj (hgy ▸ hclosed g y hy) hz

theorem isDecomposable_iff_not_isIndecomposable (X : Type*) [CycleSet X] [Nonempty X] :
    IsDecomposable X ↔ ¬ CycleSet.IsIndecomposable X := by
  rw [← not_isDecomposable_iff_isIndecomposable X, not_not]

/-- If `G(X)` is commutative and acts transitively on a cycle set `X`, then `|G(X)| = |X|`. -/
theorem natCard_permGroup_eq_of_isIndecomposable_comm (X : Type*) [CycleSet X]
    (hX : CycleSet.IsIndecomposable X) (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) :
    Nat.card (CycleSet.permGroup X) = Nat.card X := by
  obtain ⟨x₀⟩ := hX.1
  have hstab : MulAction.stabilizer (CycleSet.permGroup X) x₀ = ⊥ := by
    rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; ext y
    obtain ⟨k, rfl⟩ := hX.2.exists_smul_eq x₀ y
    change (g : Equiv.Perm X) (k • x₀) = k • x₀
    have hact : (g : Equiv.Perm X) (k • x₀) = (g * k) • x₀ := by rw [mul_smul]; rfl
    rw [hact, hcomm g k, mul_smul, MulAction.mem_stabilizer_iff.mp hg]
  have e1 : CycleSet.permGroup X ≃
      CycleSet.permGroup X ⧸ MulAction.stabilizer (CycleSet.permGroup X) x₀ :=
    QuotientGroup.quotientBot.symm.toEquiv.trans (Subgroup.quotientEquivOfEq hstab.symm)
  have e2 : CycleSet.permGroup X ⧸ MulAction.stabilizer (CycleSet.permGroup X) x₀ ≃
      MulAction.orbit (CycleSet.permGroup X) x₀ :=
    (MulAction.orbitEquivQuotientStabilizer (CycleSet.permGroup X) x₀).symm
  have _ : MulAction.IsPretransitive (CycleSet.permGroup X) X := hX.2
  exact Nat.card_congr (e1.trans (e2.trans ⟨Subtype.val,
    fun y ↦ ⟨y, (MulAction.orbit_eq_univ (CycleSet.permGroup X) x₀).symm ▸ Set.mem_univ y⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩))

/-- Variant of `natCard_permGroup_eq_of_isIndecomposable_comm` using `IsMulCommutative`. -/
theorem natCard_permGroup_eq_of_isIndecomposable_isMulCommutative (X : Type*) [CycleSet X]
    (hX : CycleSet.IsIndecomposable X) [IsMulCommutative (CycleSet.permGroup X)] :
    Nat.card (CycleSet.permGroup X) = Nat.card X :=
  natCard_permGroup_eq_of_isIndecomposable_comm X hX fun g h ↦ IsMulCommutative.is_comm.comm g h

private theorem sigma_comm_of_permGroup_comm {X : Type*} [CycleSet X]
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) (x y z : X) :
    CycleSet.sigma x (CycleSet.sigma y z) = CycleSet.sigma y (CycleSet.sigma x z) :=
  Equiv.Perm.ext_iff.mp (congrArg Subtype.val (hcomm ⟨CycleSet.sigma x,
    CycleSet.sigma_mem_permGroup x⟩ ⟨CycleSet.sigma y, CycleSet.sigma_mem_permGroup y⟩)) z

/-- Any finite indecomposable cycle set with $|X| > 1$ and commutative permutation group $G(X)$
is retractable. -/
theorem isRetractable_of_isIndecomposable_comm (X : Type*) [CycleSet X] [Finite X]
    [Nontrivial X] (hX : CycleSet.IsIndecomposable X)
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) : IsRetractable X := by
  by_contra hnot
  have hirr : Function.Injective (CycleSet.sigma : X → Equiv.Perm X) :=
    ((isIrretractable_iff X).mp (not_not.mp
      ((not_congr (isRetractable_iff_not_isIrretractable X)).mp hnot))).2
  have hcard : Nat.card (CycleSet.permGroup X) ≤ Nat.card X :=
    (natCard_permGroup_eq_of_isIndecomposable_comm X hX hcomm).le
  let f : X → CycleSet.permGroup X := fun x ↦ ⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩
  have hfinj : Function.Injective f := fun x y hxy ↦ hirr (congrArg Subtype.val hxy)
  have hbij : Function.Bijective f := hfinj.bijective_of_nat_card_le hcard
  obtain ⟨x, hx⟩ := hbij.2 1
  have hx1 : CycleSet.sigma x = 1 := congrArg Subtype.val hx
  have hyx : ∀ y : X, CycleSet.sigma y x = x := fun y ↦ hirr ((by
    ext w; obtain ⟨z, rfl⟩ := (CycleSet.sigma y).surjective w
    have hcyc := CycleSet.cycle_eq x y z
    rw [hx1, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at hcyc
    rw [← hcyc, Equiv.Perm.one_apply] :
      CycleSet.sigma (CycleSet.sigma y x) = 1).trans hx1.symm)
  have hfix : ∀ g ∈ CycleSet.permGroup X, g x = x := by
    intro g hg; refine Subgroup.closure_induction ?_ rfl ?_ ?_ hg
    · rintro _ ⟨y, rfl⟩; exact hyx y
    · intro g₁ g₂ _ _ ih₁ ih₂; change g₁ (g₂ x) = x; rw [ih₂, ih₁]
    · intro g₁ _ ih; change g₁⁻¹ x = x; exact g₁.injective (by simp [ih])
  obtain ⟨y, hyne⟩ := exists_ne x
  obtain ⟨⟨g, hg⟩, hgy⟩ := hX.2.exists_smul_eq x y
  exact hyne (hgy.symm.trans (hfix g hg))

/-- The retraction `CycleSet.Ret X` is indecomposable whenever `X` is indecomposable. -/
theorem isIndecomposable_ret_of_comm (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    (hX : CycleSet.IsIndecomposable X) : CycleSet.IsIndecomposable (CycleSet.Ret X) := hX.ret

/-- If `CycleSet.permGroup X` is commutative, so is `CycleSet.permGroup (CycleSet.Ret X)`. -/
theorem permGroup_ret_comm_of_comm (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) :
    ∀ g h : CycleSet.permGroup (CycleSet.Ret X), g * h = h * g := by
  have hsig : ∀ u v : CycleSet.Ret X,
      CycleSet.sigma u * CycleSet.sigma v = CycleSet.sigma v * CycleSet.sigma u := by
    refine Quotient.ind₂ fun x y ↦ Equiv.ext (Quotient.ind fun z ↦ ?_)
    change CycleSet.retMk (CycleSet.sigma x (CycleSet.sigma y z)) =
      CycleSet.retMk (CycleSet.sigma y (CycleSet.sigma x z))
    rw [sigma_comm_of_permGroup_comm hcomm x y z]
  have h1 : ∀ a ∈ CycleSet.permGroup (CycleSet.Ret X), ∀ u : CycleSet.Ret X,
      a * CycleSet.sigma u = CycleSet.sigma u * a := by
    intro a ha u; refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ ha
    · rintro _ ⟨v, rfl⟩; exact hsig v u
    · intro a₁ a₂ _ _ ih₁ ih₂; rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    · intro a₁ _ ih; simpa [mul_assoc] using congrArg (fun p ↦ a₁⁻¹ * p * a₁⁻¹) ih.symm
  have h2 : ∀ a ∈ CycleSet.permGroup (CycleSet.Ret X),
      ∀ b ∈ CycleSet.permGroup (CycleSet.Ret X), a * b = b * a := by
    intro a ha b hb; refine Subgroup.closure_induction ?_ (by simp) ?_ ?_ hb
    · rintro _ ⟨u, rfl⟩; exact h1 a ha u
    · intro b₁ b₂ _ _ ih₁ ih₂; rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    · intro b₁ _ ih; simpa [mul_assoc] using congrArg (fun p ↦ b₁⁻¹ * p * b₁⁻¹) ih.symm
  intro ⟨g, hg⟩ ⟨h, hh⟩; ext w; exact Equiv.Perm.ext_iff.mp (h2 g hg h hh) w

theorem isIndecomposable_sigmaImage_of_comm (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    (hX : CycleSet.IsIndecomposable X) : CycleSet.IsIndecomposable (SigmaImage X) :=
  (CycleSet.isIndecomposable_congr (retEquivSigmaImage X)).mp hX.ret

private theorem natCard_quotient_lt_of_ne_rel {Y : Type*} [Finite Y] (s : Setoid Y)
    {x y : Y} (hne : x ≠ y) (hrel : s x y) : Nat.card (Quotient s) < Nat.card Y := by
  have hninj : ¬ Function.Injective (Quotient.mk s) := fun hinj ↦ hne (hinj (Quotient.sound hrel))
  by_contra hnot
  have hle : Nat.card Y ≤ Nat.card (Quotient s) := Nat.le_of_not_lt hnot
  have hsurj : Function.Surjective (Quotient.mk s) := Quotient.exists_rep
  exact hninj (hsurj.bijective_of_nat_card_le hle).1

/-- Every finite indecomposable cycle set with commutative permutation group $G(X)$ is fully
retractable. -/
theorem isFullyRetractable_of_isIndecomposable_comm (X : Type*) [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X)
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    IsFullyRetractable X := by
  let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
  suffices h : ∀ n : ℕ, ∀ (Y : Type _) [CycleSet Y] [Finite Y], Nat.card Y = n →
      CycleSet.IsIndecomposable Y → (∀ g h : CycleSet.permGroup Y, g * h = h * g) →
      let _ : CycleSet.IsNondegenerate Y := CycleSet.isNondegenerate_of_finite Y
      IsFullyRetractable Y from h (Nat.card X) X rfl hX hcomm
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ hYn hY hYc _
    let _ : CycleSet.IsNondegenerate Y := CycleSet.isNondegenerate_of_finite Y
    by_cases hsub : Subsingleton Y
    · exact (isFullyRetractable_iff Y).mpr ⟨0, hsub⟩
    · have _ : Nontrivial Y := not_subsingleton_iff_nontrivial.mp hsub
      have hret := isRetractable_of_isIndecomposable_comm Y hY hYc
      rw [isRetractable_iff] at hret
      rcases hret with hsub' | ⟨x, y, hne, hsig⟩
      · exact False.elim (hsub hsub')
      · have hlt : Nat.card (CycleSet.Ret Y) < Nat.card Y :=
          natCard_quotient_lt_of_ne_rel (CycleSet.retractSetoid Y) hne
            ((CycleSet.retractSetoid_rel x y).mpr hsig)
        rw [hYn] at hlt
        obtain ⟨m, hm⟩ := (isFullyRetractable_iff (CycleSet.Ret Y)).mp
          (ih (Nat.card (CycleSet.Ret Y)) hlt (CycleSet.Ret Y) rfl
            hY.ret (permGroup_ret_comm_of_comm Y hYc))
        exact (isFullyRetractable_iff Y).mpr
          ⟨m + 1, (iterRetRetEquiv Y m).toEquiv.subsingleton_congr.mp hm⟩

/-- Every finite indecomposable cycle set with commutative permutation group $G(X)$ is
multipermutational of some level `m`. -/
theorem exists_multipermutationalOfLevel_of_isIndecomposable_comm (X : Type*) [CycleSet X]
    [Finite X] (hX : CycleSet.IsIndecomposable X)
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    ∃ m : ℕ, IsMultipermutationalOfLevel X m := by
  let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
  have _ : Nonempty X := hX.1
  exact (isFullyRetractable_iff_exists_multipermutationalOfLevel X).mp
    (isFullyRetractable_of_isIndecomposable_comm X hX hcomm)

/-- Combined conclusion: for a finite indecomposable cycle set $X$ with commutative permutation
group $G(X)$, the retraction `CycleSet.Ret X` is indecomposable and $X$ is multipermutational. -/
theorem isIndecomposable_ret_and_multipermutational_of_comm (X : Type*) [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X)
    (hcomm : ∀ g h : CycleSet.permGroup X, g * h = h * g) :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    CycleSet.IsIndecomposable (CycleSet.Ret X) ∧ ∃ m : ℕ, IsMultipermutationalOfLevel X m := by
  let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
  exact ⟨isIndecomposable_ret_of_comm X hX,
    exists_multipermutationalOfLevel_of_isIndecomposable_comm X hX hcomm⟩

theorem isFullyRetractable_of_isIndecomposable_isMulCommutative (X : Type*) [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) [IsMulCommutative (CycleSet.permGroup X)] :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    IsFullyRetractable X :=
  isFullyRetractable_of_isIndecomposable_comm X hX fun g h ↦ IsMulCommutative.is_comm.comm g h

theorem exists_multipermutationalOfLevel_of_isIndecomposable_isMulCommutative (X : Type*)
    [CycleSet X] [Finite X] (hX : CycleSet.IsIndecomposable X)
    [IsMulCommutative (CycleSet.permGroup X)] :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    ∃ m : ℕ, IsMultipermutationalOfLevel X m :=
  exists_multipermutationalOfLevel_of_isIndecomposable_comm X hX
    fun g h ↦ IsMulCommutative.is_comm.comm g h

end IndecomposableCycleSets

section CycleSetsOfOrderPrimePower

private theorem sigma_smul_eq_of_sigma_eq {X : Type*} [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)]
    (g : CycleSet.permGroup X) {u v : X} (h : CycleSet.sigma u = CycleSet.sigma v) :
    CycleSet.sigma (g • u) = CycleSet.sigma (g • v) := by
  rcases g with ⟨g, hg⟩
  have hboth : ∀ p ∈ CycleSet.permGroup X,
      (∀ a b : X, CycleSet.sigma a = CycleSet.sigma b →
        CycleSet.sigma (p a) = CycleSet.sigma (p b)) ∧
      (∀ a b : X, CycleSet.sigma a = CycleSet.sigma b →
        CycleSet.sigma (p⁻¹ a) = CycleSet.sigma (p⁻¹ b)) := by
    intro p hp; refine Subgroup.closure_induction ?_ ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩ ?_ ?_ hp
    · rintro _ ⟨y, rfl⟩
      refine ⟨fun a b hab ↦ (CycleSet.retractSetoid_rel _ _).mp
          (CycleSet.IsCongruence.sigma_rel ((CycleSet.retractSetoid_rel y y).mpr rfl)
            ((CycleSet.retractSetoid_rel a b).mpr hab)),
        fun a b hab ↦ (CycleSet.retractSetoid_rel _ _).mp
          (CycleSet.IsCongruence.sigma_symm_rel ((CycleSet.retractSetoid_rel y y).mpr rfl)
            ((CycleSet.retractSetoid_rel a b).mpr hab))⟩
    · rintro p₁ p₂ _ _ ⟨hf₁, hb₁⟩ ⟨hf₂, hb₂⟩
      exact ⟨fun a b hab ↦ hf₁ _ _ (hf₂ a b hab),
        fun a b hab ↦ by rw [mul_inv_rev]; exact hb₂ _ _ (hb₁ a b hab)⟩
    · rintro p₁ _ ⟨hf₁, hb₁⟩; exact ⟨hb₁, fun a b hab ↦ by simpa using hf₁ a b hab⟩
  exact (hboth g hg).1 u v h

/-- If $\sigma_{\varphi^n(x)} = \sigma_x$, then $\sigma_{\varphi^{n + k}(x)} =
\sigma_{\varphi^k(x)}$ for all $k \in \mathbb{N}$. -/
theorem sigma_pow_add_smul_eq_of_sigma_pow_smul_eq {X : Type*} [CycleSet X] [Finite X]
    (φ : CycleSet.permGroup X) {x : X} {n : ℕ}
    (h : CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x) (k : ℕ) :
    CycleSet.sigma ((φ ^ (n + k)) • x) = CycleSet.sigma ((φ ^ k) • x) := by
  rw [add_comm n k, pow_add, mul_smul]; exact sigma_smul_eq_of_sigma_eq (φ ^ k) h

private theorem smul_eq_of_zpowers_eq_top {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) {φ : CycleSet.permGroup X}
    (hgen : Subgroup.zpowers φ = ⊤) (x y : X) : ∃ k : ℕ, (φ ^ k) • x = y := by
  obtain ⟨g, hgx⟩ := hX.2.exists_smul_eq x y
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top g)
  have hord : 0 < orderOf φ := (isOfFinOrder_of_finite φ).orderOf_pos
  have hnonneg : 0 ≤ m % (orderOf φ : ℤ) := Int.emod_nonneg m (by exact_mod_cast hord.ne')
  refine ⟨(m % (orderOf φ : ℤ)).toNat, ?_⟩
  have hk : φ ^ (m % (orderOf φ : ℤ)).toNat = g := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, ← hm, zpow_eq_zpow_iff_modEq]
    exact Int.mod_modEq m (orderOf φ)
  exact hk ▸ hgx

/-- If `Subgroup.zpowers φ = ⊤`, then `CycleSet.permGroup X` is commutative. -/
theorem permGroup_comm_of_zpowers_eq_top {X : Type*} [CycleSet X]
    {φ : CycleSet.permGroup X} (hgen : Subgroup.zpowers φ = ⊤) :
    ∀ g h : CycleSet.permGroup X, g * h = h * g := by
  have hcyc : IsCyclic (CycleSet.permGroup X) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨φ, hgen⟩
  let _ : CommGroup (CycleSet.permGroup X) := IsCyclic.commGroup
  exact fun g h ↦ mul_comm g h

/-- `Nat.card (CycleSet.Ret X)` equals the least positive integer `n` such that
`CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x` at a fixed basepoint `x`. -/
theorem natCard_ret_eq_sInf_sigma_pow_smul_eq_at {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) {φ : CycleSet.permGroup X}
    (hgen : Subgroup.zpowers φ = ⊤) (x : X) :
    Nat.card (CycleSet.Ret X) =
      sInf {n : ℕ | 0 < n ∧ CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x} := by
  let S : Set ℕ := {n : ℕ | 0 < n ∧ CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x}
  have hS_ne : S.Nonempty := ⟨orderOf φ, (isOfFinOrder_of_finite φ).orderOf_pos, by
    rw [pow_orderOf_eq_one, one_smul]⟩
  let m : ℕ := sInf S
  have hm_mem : m ∈ S := Nat.sInf_mem hS_ne
  let f : Fin m → CycleSet.Ret X := fun k ↦ CycleSet.retMk ((φ ^ k.val) • x)
  have hfinj : Function.Injective f := by
    intro a b hab
    wlog hle : a.val ≤ b.val generalizing a b with hsymm
    · exact (hsymm hab.symm (le_of_not_ge hle)).symm
    by_cases heq : a.val = b.val
    · exact Fin.ext heq
    · have hsig_diff : CycleSet.sigma ((φ ^ (b.val - a.val)) • x) = CycleSet.sigma x := by
        have hact := sigma_smul_eq_of_sigma_eq (φ ^ a.val)⁻¹ (CycleSet.retMk_eq_iff.mp hab).symm
        have heq1 : (φ ^ a.val)⁻¹ • ((φ ^ b.val) • x) = (φ ^ (b.val - a.val)) • x := by
          rw [← mul_smul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
            neg_add_eq_sub, ← Int.ofNat_sub hle]
        rwa [heq1, inv_smul_smul (φ ^ a.val) x] at hact
      have hblt : b.val - a.val < m := by
        have hpos : 0 < a.val ∨ a.val = 0 := Nat.eq_zero_or_pos a.val |>.symm
        have hbm : b.val < m := b.isLt
        omega
      exact False.elim ((Nat.not_le_of_gt hblt)
        (Nat.sInf_le ⟨Nat.sub_pos_of_lt (lt_of_le_of_ne hle heq), hsig_diff⟩))
  have hfsurj : Function.Surjective f := by
    refine Quotient.ind fun y ↦ ?_
    obtain ⟨k, rfl⟩ := smul_eq_of_zpowers_eq_top hX hgen x y
    let r : ℕ := k % m
    have hpow_period : ∀ t : ℕ, CycleSet.sigma ((φ ^ (m * t + r)) • x) =
        CycleSet.sigma ((φ ^ r) • x) := by
      intro t; induction t with
      | zero => simp
      | succ t iht =>
        rw [(by ring : m * (t + 1) + r = m + (m * t + r))]
        exact (sigma_pow_add_smul_eq_of_sigma_pow_smul_eq φ hm_mem.2 (m * t + r)).trans iht
    refine ⟨⟨r, Nat.mod_lt k hm_mem.1⟩, CycleSet.retMk_eq_iff.mpr ?_⟩
    have h' := hpow_period (k / m); rw [Nat.div_add_mod k m] at h'; exact h'.symm
  have hcard : Nat.card (Fin m) = Nat.card (CycleSet.Ret X) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)
  rw [Nat.card_fin] at hcard; exact hcard.symm

/-- `Nat.card (CycleSet.Ret X)` is the least positive integer `n` such that
`CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x` for all `x : X`. -/
theorem natCard_ret_eq_sInf_sigma_pow_smul_eq {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) {φ : CycleSet.permGroup X}
    (hgen : Subgroup.zpowers φ = ⊤) :
    Nat.card (CycleSet.Ret X) =
      sInf {n : ℕ | 0 < n ∧ ∀ x : X, CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x} := by
  obtain ⟨x₀⟩ := hX.1
  have hset : {n : ℕ | 0 < n ∧ ∀ x : X, CycleSet.sigma ((φ ^ n) • x) = CycleSet.sigma x} =
      {n : ℕ | 0 < n ∧ CycleSet.sigma ((φ ^ n) • x₀) = CycleSet.sigma x₀} := by
    ext n; refine and_congr_right fun _ ↦ ⟨fun h ↦ h x₀, fun h x ↦ ?_⟩
    obtain ⟨k, rfl⟩ := smul_eq_of_zpowers_eq_top hX hgen x₀ x
    have hcomm : φ ^ n * φ ^ k = φ ^ k * φ ^ n := by rw [← pow_add, ← pow_add, add_comm]
    rw [← mul_smul, hcomm, mul_smul]; exact sigma_smul_eq_of_sigma_eq (φ ^ k) h
  rw [hset]; exact natCard_ret_eq_sInf_sigma_pow_smul_eq_at hX hgen x₀

theorem sigma_pow_natCard_ret_smul_eq {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) {φ : CycleSet.permGroup X}
    (hgen : Subgroup.zpowers φ = ⊤) (x : X) :
    CycleSet.sigma ((φ ^ Nat.card (CycleSet.Ret X)) • x) = CycleSet.sigma x := by
  have hS_ne : {n : ℕ | 0 < n ∧
      ∀ y : X, CycleSet.sigma ((φ ^ n) • y) = CycleSet.sigma y}.Nonempty :=
    ⟨orderOf φ, (isOfFinOrder_of_finite φ).orderOf_pos, fun y ↦ by
      rw [pow_orderOf_eq_one, one_smul]⟩
  rw [natCard_ret_eq_sInf_sigma_pow_smul_eq hX hgen]; exact (Nat.sInf_mem hS_ne).2 x

private def retLiftPerm {X : Type*} [CycleSet X] (p : Equiv.Perm X)
    (hp : ∀ a b : X, CycleSet.sigma a = CycleSet.sigma b →
      CycleSet.sigma (p a) = CycleSet.sigma (p b))
    (hpinv : ∀ a b : X, CycleSet.sigma a = CycleSet.sigma b →
      CycleSet.sigma (p.symm a) = CycleSet.sigma (p.symm b)) : Equiv.Perm (CycleSet.Ret X) where
  toFun := Quotient.map p fun a b hab ↦
    (CycleSet.retractSetoid_rel _ _).mpr (hp a b ((CycleSet.retractSetoid_rel a b).mp hab))
  invFun := Quotient.map p.symm fun a b hab ↦
    (CycleSet.retractSetoid_rel _ _).mpr (hpinv a b ((CycleSet.retractSetoid_rel a b).mp hab))
  left_inv := Quotient.ind fun a ↦ congrArg CycleSet.retMk (p.symm_apply_apply a)
  right_inv := Quotient.ind fun a ↦ congrArg CycleSet.retMk (p.apply_symm_apply a)

private theorem permGroup_ret_lift_mem {X : Type*} [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] (g : CycleSet.permGroup X) :
    retLiftPerm (g : Equiv.Perm X) (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq g h)
      (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq g⁻¹ h) ∈ CycleSet.permGroup (CycleSet.Ret X) := by
  rcases g with ⟨g, hg⟩
  have hmem : ∀ p (hp : p ∈ CycleSet.permGroup X),
      retLiftPerm p (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq ⟨p, hp⟩ h)
        (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq ⟨p, hp⟩⁻¹ h) ∈
        CycleSet.permGroup (CycleSet.Ret X) := by
    intro p hp; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, rfl⟩
      convert CycleSet.sigma_mem_permGroup (CycleSet.retMk x) using 1
      ext q; refine Quotient.inductionOn q fun _ ↦ rfl
    · convert (CycleSet.permGroup (CycleSet.Ret X)).one_mem
      ext q; refine Quotient.inductionOn q fun _ ↦ rfl
    · rintro _ _ _ _ ih₁ ih₂
      convert (CycleSet.permGroup (CycleSet.Ret X)).mul_mem ih₁ ih₂ using 1
      ext q; refine Quotient.inductionOn q fun _ ↦ rfl
    · rintro p₁ hp₁ ih
      convert (CycleSet.permGroup (CycleSet.Ret X)).inv_mem ih using 1
      ext q; refine Quotient.inductionOn q fun z ↦ ?_; rfl
  exact hmem g hg

private def retPermGroupHom (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] :
    CycleSet.permGroup X →* CycleSet.permGroup (CycleSet.Ret X) where
  toFun g := ⟨retLiftPerm (g : Equiv.Perm X) (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq g h)
    (fun _ _ h ↦ sigma_smul_eq_of_sigma_eq g⁻¹ h), permGroup_ret_lift_mem g⟩
  map_one' := by ext q; refine Quotient.inductionOn q fun _ ↦ rfl
  map_mul' _ _ := by ext q; refine Quotient.inductionOn q fun _ ↦ rfl

private theorem retPermGroupHom_sigma (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] (x : X) :
    retPermGroupHom X ⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ =
      ⟨CycleSet.sigma (CycleSet.retMk x), CycleSet.sigma_mem_permGroup (CycleSet.retMk x)⟩ := by
  ext q; refine Quotient.inductionOn q fun _ ↦ rfl

private theorem retPermGroupHom_surjective (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] :
    Function.Surjective (retPermGroupHom X) := by
  rintro ⟨h, hh⟩
  have hmem : ∀ q ∈ CycleSet.permGroup (CycleSet.Ret X),
      ∃ g : CycleSet.permGroup X, (retPermGroupHom X g : Equiv.Perm (CycleSet.Ret X)) = q := by
    intro q hq; refine Subgroup.closure_induction ?_ ⟨1, by rw [map_one]; rfl⟩ ?_ ?_ hq
    · rintro _ ⟨u, rfl⟩; refine Quotient.inductionOn u fun x ↦ ?_
      exact ⟨⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩,
        congrArg Subtype.val (retPermGroupHom_sigma X x)⟩
    · rintro _ _ _ _ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
      exact ⟨g₁ * g₂, by rw [map_mul, Subgroup.coe_mul, hg₁, hg₂]⟩
    · rintro _ _ ⟨g₁, hg₁⟩; exact ⟨g₁⁻¹, by rw [map_inv, Subgroup.coe_inv, hg₁]⟩
  obtain ⟨g, hg⟩ := hmem h hh; exact ⟨g, Subtype.ext hg⟩

private theorem retPermGroupHom_smul (X : Type*) [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] (g : CycleSet.permGroup X) (x : X) :
    (retPermGroupHom X g) • CycleSet.retMk x = CycleSet.retMk (g • x) := by rfl

/-- For a finite indecomposable cycle set `X` with cyclic permutation group,
`Nat.card (CycleSet.Ret X) ∣ Nat.card X`. -/
theorem natCard_ret_dvd_natCard {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) [hcyc : IsCyclic (CycleSet.permGroup X)] :
    Nat.card (CycleSet.Ret X) ∣ Nat.card X := by
  obtain ⟨φ, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord_eq : orderOf φ = Nat.card X := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen]
    exact natCard_permGroup_eq_of_isIndecomposable_comm X hX
      (permGroup_comm_of_zpowers_eq_top hgen)
  rw [← hord_eq]; obtain ⟨x₀⟩ := hX.1
  let n : ℕ := Nat.card (CycleSet.Ret X)
  let m : ℕ := Nat.gcd n (orderOf φ)
  have hnd : n = sInf {k : ℕ | 0 < k ∧ CycleSet.sigma ((φ ^ k) • x₀) = CycleSet.sigma x₀} :=
    natCard_ret_eq_sInf_sigma_pow_smul_eq_at hX hgen x₀
  have hm_pos : 0 < m := Nat.gcd_pos_of_pos_right n (isOfFinOrder_of_finite φ).orderOf_pos
  have hbez : (m : ℤ) = (n : ℤ) * Nat.gcdA n (orderOf φ) +
      (orderOf φ : ℤ) * Nat.gcdB n (orderOf φ) := Nat.gcd_eq_gcd_ab n (orderOf φ)
  have hpow_m : (φ ^ m : CycleSet.permGroup X) = φ ^ ((n : ℤ) * Nat.gcdA n (orderOf φ)) := by
    calc (φ ^ m : CycleSet.permGroup X)
        = φ ^ (m : ℤ) := (zpow_natCast φ m).symm
      _ = φ ^ ((n : ℤ) * Nat.gcdA n (orderOf φ) + (orderOf φ : ℤ) * Nat.gcdB n (orderOf φ)) := by
          rw [hbez]
      _ = φ ^ ((n : ℤ) * Nat.gcdA n (orderOf φ)) *
            φ ^ ((orderOf φ : ℤ) * Nat.gcdB n (orderOf φ)) := zpow_add _ _ _
      _ = φ ^ ((n : ℤ) * Nat.gcdA n (orderOf φ)) *
            (φ ^ (orderOf φ : ℤ)) ^ Nat.gcdB n (orderOf φ) := by
          rw [zpow_mul φ (orderOf φ : ℤ) (Nat.gcdB n (orderOf φ))]
      _ = φ ^ ((n : ℤ) * Nat.gcdA n (orderOf φ)) := by
          rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  let a : ℤ := Nat.gcdA n (orderOf φ); let t : ℕ := (a % (orderOf φ : ℤ)).toNat
  have ht_nn : 0 ≤ a % (orderOf φ : ℤ) :=
    Int.emod_nonneg a (by exact_mod_cast (isOfFinOrder_of_finite φ).orderOf_pos.ne')
  have hpow_nt : (φ ^ (n * t) : CycleSet.permGroup X) = φ ^ m := by
    rw [hpow_m, ← zpow_natCast, Nat.cast_mul, zpow_eq_zpow_iff_modEq, Int.toNat_of_nonneg ht_nn]
    exact (Int.mod_modEq a (orderOf φ)).mul_left (n : ℤ)
  have hsig_nt : ∀ u : ℕ, CycleSet.sigma ((φ ^ (n * u)) • x₀) = CycleSet.sigma x₀ := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ihu =>
      rw [(by ring : n * (u + 1) = n + n * u)]
      exact (sigma_pow_add_smul_eq_of_sigma_pow_smul_eq φ
        (sigma_pow_natCard_ret_smul_eq hX hgen x₀) (n * u)).trans ihu
  have hn_pos : 0 < n := by
    have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧
      CycleSet.sigma ((φ ^ k) • x₀) = CycleSet.sigma x₀})
      ⟨orderOf φ, (isOfFinOrder_of_finite φ).orderOf_pos, by rw [pow_orderOf_eq_one, one_smul]⟩
    rw [hnd]; exact hmem.1
  have hm_eq : m = n := le_antisymm (Nat.gcd_le_left (orderOf φ) hn_pos)
    (by rw [hnd]; exact Nat.sInf_le ⟨hm_pos, hpow_nt ▸ hsig_nt t⟩)
  change n ∣ orderOf φ
  rw [← hm_eq]; exact Nat.gcd_dvd_right n (orderOf φ)

theorem natCard_sigmaImage_dvd_natCard {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) [IsCyclic (CycleSet.permGroup X)] :
    Nat.card (SigmaImage X) ∣ Nat.card X := by
  let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
  rw [← Nat.card_congr (retEquivSigmaImageType X)]; exact natCard_ret_dvd_natCard hX

private theorem isCyclic_permGroup_ret {X : Type*} [CycleSet X]
    [CycleSet.IsCongruence X (CycleSet.retractSetoid X)] [IsCyclic (CycleSet.permGroup X)] :
    IsCyclic (CycleSet.permGroup (CycleSet.Ret X)) :=
  isCyclic_of_surjective (retPermGroupHom X) (retPermGroupHom_surjective X)

private theorem isCyclic_permGroup_iterRet {X : Type*} [CycleSet X]
    [CycleSet.IsNondegenerate X] [IsCyclic (CycleSet.permGroup X)] :
    ∀ n : ℕ, IsCyclic (CycleSet.permGroup (IterRet X n))
  | 0 => inferInstanceAs (IsCyclic (CycleSet.permGroup X))
  | n + 1 => by
    let _ : IsCyclic (CycleSet.permGroup (IterRet X n)) := isCyclic_permGroup_iterRet n
    exact @isCyclic_permGroup_ret (IterRet X n) _
      (@CycleSet.instIsCongruenceRetractOfNondegenerate _ _ (instIsNondegenerateIterRet X n)) _

private theorem isIndecomposable_iterRet {X : Type*} [CycleSet X]
    [CycleSet.IsNondegenerate X] (hX : CycleSet.IsIndecomposable X) :
    ∀ n : ℕ, CycleSet.IsIndecomposable (IterRet X n)
  | 0 => hX
  | n + 1 => (isIndecomposable_iterRet hX n).ret

private theorem natCard_iterRet_dvd_natCard_aux {X : Type*} [CycleSet X] [Finite X]
    [CycleSet.IsNondegenerate X] (hX : CycleSet.IsIndecomposable X)
    [IsCyclic (CycleSet.permGroup X)] : ∀ n : ℕ, Nat.card (IterRet X n) ∣ Nat.card X
  | 0 => dvd_refl _
  | n + 1 => by
    let _ : CycleSet (IterRet X n) := instCycleSetIterRet X n
    let _ : Finite (IterRet X n) := instFiniteIterRet X n
    let _ : IsCyclic (CycleSet.permGroup (IterRet X n)) := isCyclic_permGroup_iterRet n
    have hstep : Nat.card (CycleSet.Ret (IterRet X n)) ∣ Nat.card (IterRet X n) :=
      @natCard_ret_dvd_natCard (IterRet X n) (instCycleSetIterRet X n) (instFiniteIterRet X n)
        (isIndecomposable_iterRet hX n) (isCyclic_permGroup_iterRet n)
    have heq : Nat.card (IterRet X (n + 1)) = Nat.card (CycleSet.Ret (IterRet X n)) :=
      Nat.card_congr (iterRetSuccEquiv X n).toEquiv
    rw [heq]
    exact dvd_trans hstep (natCard_iterRet_dvd_natCard_aux hX n)

theorem natCard_iterRet_dvd_natCard {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) [IsCyclic (CycleSet.permGroup X)] :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    ∀ n : ℕ, Nat.card (IterRet X n) ∣ Nat.card X := by
  let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
  exact natCard_iterRet_dvd_natCard_aux hX

/-- For a finite indecomposable cycle set `X` of cardinality `p ^ k` with cyclic permutation group
`G(X)`, there exists `x : X` such that `σ_x` generates `G(X)`. -/
theorem exists_zpowers_sigma_eq_top {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) [hcyc : IsCyclic (CycleSet.permGroup X)]
    {p k : ℕ} (hp : Nat.Prime p) (hcard : Nat.card X = p ^ k) :
    ∃ x : X, Subgroup.zpowers
      (⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ : CycleSet.permGroup X) = ⊤ := by
  obtain ⟨φ, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hGcard : Nat.card (CycleSet.permGroup X) = p ^ k := by
    rw [natCard_permGroup_eq_of_isIndecomposable_comm X hX
      (permGroup_comm_of_zpowers_eq_top hgen), hcard]
  have hord : orderOf φ = p ^ k := by rw [orderOf_eq_card_of_zpowers_eq_top hgen, hGcard]
  by_cases hk0 : k = 0
  · subst hk0
    have _ : Subsingleton (CycleSet.permGroup X) :=
      (Nat.card_eq_one_iff_unique.mp (by simpa using hGcard)).1
    obtain ⟨x⟩ := hX.1; refine ⟨x, eq_top_iff.mpr fun g _ ↦ ?_⟩
    rw [Subsingleton.elim g 1]; exact (Subgroup.zpowers _).one_mem
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hnx : ∀ x : X, ∃ n : ℕ,
        (⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ : CycleSet.permGroup X) = φ ^ n := by
      intro x
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top
        (⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ : CycleSet.permGroup X))
      have hord_pos : 0 < orderOf φ := (isOfFinOrder_of_finite φ).orderOf_pos
      have hn_nn : 0 ≤ m % (orderOf φ : ℤ) := Int.emod_nonneg m (by exact_mod_cast hord_pos.ne')
      refine ⟨(m % (orderOf φ : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hn_nn, ← hm, zpow_eq_zpow_iff_modEq]
      exact (Int.mod_modEq m (orderOf φ)).symm
    have hnot_all : ∃ x : X, ∃ n : ℕ, ¬ p ∣ n ∧
        (⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ : CycleSet.permGroup X) = φ ^ n := by
      by_contra hcon; push Not at hcon
      have htop : Subgroup.zpowers (φ ^ p) = ⊤ := by
        rw [eq_top_iff]; intro g _
        have hmem_p : ∀ h ∈ CycleSet.permGroup X,
            ∃ u ∈ Subgroup.zpowers (φ ^ p), (u : Equiv.Perm X) = h := by
          intro h hh; refine Subgroup.closure_induction ?_ ⟨1, (Subgroup.zpowers _).one_mem, rfl⟩
            ?_ ?_ hh
          · rintro _ ⟨x, rfl⟩
            obtain ⟨n, hn⟩ := hnx x
            have hpn : p ∣ n := by
              by_contra hnp
              exact hcon x n hnp hn
            obtain ⟨m, rfl⟩ := hpn
            refine ⟨(φ ^ p) ^ m, Subgroup.npow_mem_zpowers (φ ^ p) m, ?_⟩
            rw [← pow_mul, ← hn]
          · rintro _ _ _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
            exact ⟨u₁ * u₂, (Subgroup.zpowers _).mul_mem hu₁ hu₂, rfl⟩
          · rintro _ _ ⟨u, hu, rfl⟩
            exact ⟨u⁻¹, (Subgroup.zpowers _).inv_mem hu, rfl⟩
        obtain ⟨u, hu, hueq⟩ := hmem_p g.1 g.2
        rwa [Subtype.ext hueq] at hu
      have hcard_eq : Nat.card (Subgroup.zpowers (φ ^ p)) = p ^ k := by
        rw [htop, Subgroup.card_top, hGcard]
      rw [Nat.card_zpowers, orderOf_pow, hord, Nat.gcd_eq_right (dvd_pow_self p hk0)] at hcard_eq
      have hdiv : p ^ k / p = p ^ (k - 1) := by
        calc p ^ k / p = (p ^ (k - 1) * p) / p := by rw [← pow_succ, Nat.sub_add_cancel hkpos]
          _ = p ^ (k - 1) := Nat.mul_div_cancel _ hp.pos
      rw [hdiv] at hcard_eq
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hkpos one_pos)).ne hcard_eq
    obtain ⟨x, n, hndvd, hsig⟩ := hnot_all; refine ⟨x, Subgroup.eq_top_of_card_eq _ ?_⟩
    rw [Nat.card_zpowers, hsig, orderOf_pow, hord,
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k |>.gcd_eq_one, Nat.div_one, hGcard]

/-- For an indecomposable cycle set `X` of prime-power order `p ^ k` with `φ = σ_{x₀}` generating
`G(X)` and `σ_{φ^i(x₀)} = φ^{j i}`, we have
`j i ≡ j (i + Nat.card (IterRet X s)) [MOD Nat.card (IterRet X (s - 1))]` for `1 ≤ s`. -/
theorem zpowers_sigma_pow_modEq_iterRet {X : Type*} [CycleSet X] [Finite X]
    (hX : CycleSet.IsIndecomposable X) {p k : ℕ} (hp : Nat.Prime p) (hcard : Nat.card X = p ^ k)
    (x₀ : X) (hgen : Subgroup.zpowers
      (⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) = ⊤)
    (j : ℕ → ℕ) (hj : ∀ i : ℕ, (⟨CycleSet.sigma (((⟨CycleSet.sigma x₀,
        CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) ^ i) • x₀),
      CycleSet.sigma_mem_permGroup _⟩ : CycleSet.permGroup X) =
      (⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) ^ (j i)) :
    let _ : CycleSet.IsNondegenerate X := CycleSet.isNondegenerate_of_finite X
    ∀ i s : ℕ, 1 ≤ s →
      j i ≡ j (i + Nat.card (IterRet X s)) [MOD Nat.card (IterRet X (s - 1))] := by
  intro _
  let φ : CycleSet.permGroup X := ⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩
  obtain ⟨m, hm⟩ := exists_multipermutationalOfLevel_of_isIndecomposable_comm X hX
    (permGroup_comm_of_zpowers_eq_top hgen)
  suffices hmain : ∀ m : ℕ, ∀ (Y : Type _) [CycleSet Y] [Finite Y],
      let _ : CycleSet.IsNondegenerate Y := CycleSet.isNondegenerate_of_finite Y
      ∀ (hY : CycleSet.IsIndecomposable Y) {k' : ℕ} (hcard' : Nat.card Y = p ^ k') (y₀ : Y)
      (hgen' : Subgroup.zpowers
        (⟨CycleSet.sigma y₀, CycleSet.sigma_mem_permGroup y₀⟩ : CycleSet.permGroup Y) = ⊤)
      (j' : ℕ → ℕ) (hj' : ∀ i : ℕ, (⟨CycleSet.sigma (((⟨CycleSet.sigma y₀,
          CycleSet.sigma_mem_permGroup y₀⟩ : CycleSet.permGroup Y) ^ i) • y₀),
        CycleSet.sigma_mem_permGroup _⟩ : CycleSet.permGroup Y) =
        (⟨CycleSet.sigma y₀, CycleSet.sigma_mem_permGroup y₀⟩ : CycleSet.permGroup Y) ^ (j' i)),
      IsMultipermutationalOfLevel Y m → ∀ i s : ℕ, 1 ≤ s →
        j' i ≡ j' (i + Nat.card (IterRet Y s)) [MOD Nat.card (IterRet Y (s - 1))] from
    hmain m X hX hcard x₀ hgen j hj hm
  intro m; induction m with
  | zero =>
    intro Y _ _ _ hY k' hcard' y₀ hgen' j' hj' hm0 i s _
    have h1 : Nat.card (IterRet Y 0) = 1 := ((isMultipermutationalOfLevel_iff Y 0).mp hm0).1
    have hY1 : Nat.card Y = 1 := by rwa [← Nat.card_congr (iterRetZeroEquiv Y).toEquiv]
    have hdvd : Nat.card (IterRet Y (s - 1)) ∣ 1 := by
      let _ : IsCyclic (CycleSet.permGroup Y) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen'⟩
      simpa [hY1] using natCard_iterRet_dvd_natCard hY (s - 1)
    rw [Nat.dvd_one.mp hdvd]; exact Nat.modEq_one
  | succ N ih =>
    intro Y _ _ _ hY k' hcard' y₀ hgen' j' hj' hmS i s hs
    let ψ : CycleSet.permGroup Y := ⟨CycleSet.sigma y₀, CycleSet.sigma_mem_permGroup y₀⟩
    have hord_eq : orderOf ψ = Nat.card Y := by
      rw [orderOf_eq_card_of_zpowers_eq_top hgen']
      exact natCard_permGroup_eq_of_isIndecomposable_comm Y hY
        (permGroup_comm_of_zpowers_eq_top hgen')
    rcases eq_or_lt_of_le hs with rfl | hgt
    · simp only [Nat.sub_self]
      have hsig_period := sigma_pow_add_smul_eq_of_sigma_pow_smul_eq ψ
        (sigma_pow_natCard_ret_smul_eq hY hgen' y₀) i
      rw [add_comm (Nat.card (CycleSet.Ret Y)) i] at hsig_period
      have hpow_eq : ψ ^ (j' (i + Nat.card (CycleSet.Ret Y))) = ψ ^ (j' i) := by
        rw [← hj' (i + Nat.card (CycleSet.Ret Y)), ← hj' i]; exact Subtype.ext hsig_period
      have hmod : j' (i + Nat.card (CycleSet.Ret Y)) ≡ j' i [MOD orderOf ψ] :=
        pow_eq_pow_iff_modEq.mp hpow_eq
      rw [hord_eq, ← Nat.card_congr (iterRetZeroEquiv Y).toEquiv] at hmod
      have hret1 : Nat.card (CycleSet.Ret Y) = Nat.card (IterRet Y 1) :=
        (Nat.card_congr (iterRetSuccEquiv Y 0).toEquiv).symm
      rw [← hret1]; exact hmod.symm
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hr : 1 ≤ r := by omega
      let Y' := CycleSet.Ret Y
      let _ : CycleSet.IsNondegenerate Y' := CycleSet.instIsNondegenerateRet_of_isNondegenerate Y
      let y₀' : Y' := CycleSet.retMk y₀
      let ψ' : CycleSet.permGroup Y' := retPermGroupHom Y ψ
      have hψ'_eq : ψ' = ⟨CycleSet.sigma y₀', CycleSet.sigma_mem_permGroup y₀'⟩ :=
        retPermGroupHom_sigma Y y₀
      have hgen_ret : Subgroup.zpowers
          (⟨CycleSet.sigma y₀', CycleSet.sigma_mem_permGroup y₀'⟩ : CycleSet.permGroup Y') = ⊤ := by
        rw [← hψ'_eq, eq_top_iff]; intro g _
        obtain ⟨h, rfl⟩ := retPermGroupHom_surjective Y g
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen' ▸ Subgroup.mem_top h)
        exact Subgroup.mem_zpowers_iff.mpr ⟨z, (map_zpow (retPermGroupHom Y) ψ z).symm⟩
      have hY'_card_dvd : Nat.card Y' ∣ p ^ k' := by
        let _ : IsCyclic (CycleSet.permGroup Y) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨ψ, hgen'⟩
        simpa [hcard'] using natCard_ret_dvd_natCard hY
      obtain ⟨k'', _, hk''⟩ := (Nat.dvd_prime_pow hp).mp hY'_card_dvd
      have hlevel' : IsMultipermutationalOfLevel Y' N :=
        (isMultipermutationalOfLevel_iff Y' N).mpr ⟨by
          have h0 := ((isMultipermutationalOfLevel_iff Y (N + 1)).mp hmS).1
          rwa [← Nat.card_congr (iterRetRetEquiv Y N).toEquiv] at h0, fun t ht ↦ by
          have h1 := ((isMultipermutationalOfLevel_iff Y (N + 1)).mp hmS).2 (t + 1)
            (Nat.succ_lt_succ ht)
          rwa [← Nat.card_congr (iterRetRetEquiv Y t).toEquiv] at h1⟩
      have hj'_ret : ∀ t : ℕ, (⟨CycleSet.sigma (((⟨CycleSet.sigma y₀',
            CycleSet.sigma_mem_permGroup y₀'⟩ : CycleSet.permGroup Y') ^ t) • y₀'),
          CycleSet.sigma_mem_permGroup _⟩ : CycleSet.permGroup Y') =
          (⟨CycleSet.sigma y₀', CycleSet.sigma_mem_permGroup y₀'⟩ :
            CycleSet.permGroup Y') ^ (j' t) := by
        intro t
        have hsmul : ((⟨CycleSet.sigma y₀', CycleSet.sigma_mem_permGroup y₀'⟩ :
            CycleSet.permGroup Y') ^ t) • y₀' = CycleSet.retMk ((ψ ^ t) • y₀) := by
          rw [← hψ'_eq, ← map_pow (retPermGroupHom Y) ψ t, retPermGroupHom_smul]
        rw [hsmul, ← retPermGroupHom_sigma, ← hψ'_eq, ← map_pow (retPermGroupHom Y) ψ (j' t)]
        exact congrArg (retPermGroupHom Y) (hj' t)
      have hih := ih Y' hY.ret hk'' y₀' hgen_ret j' hj'_ret hlevel' i r hr
      have hcard_r1 : Nat.card (IterRet Y' r) = Nat.card (IterRet Y (r + 1)) :=
        Nat.card_congr (iterRetRetEquiv Y r).toEquiv
      have hcard_r0 : Nat.card (IterRet Y' (r - 1)) = Nat.card (IterRet Y r) := by
        rw [Nat.card_congr (iterRetRetEquiv Y (r - 1)).toEquiv, Nat.sub_add_cancel hr]
      simpa only [hcard_r1, hcard_r0, Nat.succ_sub_one] using hih

/-- Base-case congruence (`s = 0`): `j i ≡ j (i + Nat.card X) [MOD Nat.card X]`. -/
theorem zpowers_sigma_pow_modEq_iterRet_zero {X : Type*} [CycleSet X]
    (hX : CycleSet.IsIndecomposable X) (x₀ : X) (hgen : Subgroup.zpowers
      (⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) = ⊤)
    (j : ℕ → ℕ) (hj : ∀ i : ℕ, (⟨CycleSet.sigma (((⟨CycleSet.sigma x₀,
        CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) ^ i) • x₀),
      CycleSet.sigma_mem_permGroup _⟩ : CycleSet.permGroup X) =
      (⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩ : CycleSet.permGroup X) ^ (j i))
    (i : ℕ) : j i ≡ j (i + Nat.card X) [MOD Nat.card X] := by
  let φ : CycleSet.permGroup X := ⟨CycleSet.sigma x₀, CycleSet.sigma_mem_permGroup x₀⟩
  have hord : orderOf φ = Nat.card X := by
    rw [orderOf_eq_card_of_zpowers_eq_top hgen]
    exact natCard_permGroup_eq_of_isIndecomposable_comm X hX
      (permGroup_comm_of_zpowers_eq_top hgen)
  have hpowj : φ ^ j (i + Nat.card X) = φ ^ j i := by
    rw [← hj (i + Nat.card X), ← hj i, pow_add, ← hord, pow_orderOf_eq_one, mul_one]
  rw [← hord] at hpowj ⊢
  exact (pow_eq_pow_iff_modEq.mp hpowj).symm
end CycleSetsOfOrderPrimePower
end Papers.arxiv_2106_05149
