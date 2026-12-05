module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.CubeSubgroups
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Orbit Counting and Order of the Rubik's Cube Group

This module formalizes Section 3.3 (`main.tex:1002-1025`) of Daniel
Salkinder, *"$n \times n \times n$ Rubik's Cubes and God's Number"* (`arXiv:2112.08602`):

- Free left action of `CubeGroup n` on `ConfigGroup n`, trivial stabilizers, orbit-to-group
  bijection, and exact orbit counts $|\mathcal{S}_{\mathrm{conf}} \backslash \mathbf{G}|$ for
  odd and even cubes (`main.tex:1004-1014`).
- **Corollary 3** (`card_cubeGroup_odd`) and **Corollary 4** (`card_cubeGroup_even`): exact group
  orders $|\mathbf{G}|_{\mathrm{odd}}$ and $|\mathbf{G}|_{\mathrm{even}}$, exact power-of-two
  divisibility, and worked examples for $n = 2, 3, 5$ (`main.tex:1016-1024`).
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Section 3.3: Free Action of `CubeGroup n` on `ConfigGroup n` -/

/-- Copy of `CubeGroup n` viewed as a subgroup of `ConfigGroup n`. -/
noncomputable def CubeGroupInConfig (n : ℕ) : Subgroup (ConfigGroup n) :=
  (CubeGroup n).comap (ConfigGroup n).subtype

/-- Canonical group isomorphism between `CubeGroupInConfig n` and `CubeGroup n`. -/
noncomputable def cubeGroupInConfig_mulEquiv (n : ℕ) :
    CubeGroupInConfig n ≃* CubeGroup n where
  toFun g := ⟨g.1.1, g.2⟩
  invFun g := ⟨⟨g.1, cubeGroup_le_configGroup n g.2⟩, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Left multiplication action of `CubeGroup n` on `ConfigGroup n` (`main.tex:1004`). -/
noncomputable scoped instance instMulActionCubeGroupConfigGroup (n : ℕ) :
    MulAction (CubeGroup n) (ConfigGroup n) where
  smul g s := ⟨g.1 * s.1, (ConfigGroup n).mul_mem (cubeGroup_le_configGroup n g.2) s.2⟩
  one_smul s := Subtype.ext (one_mul s.1)
  mul_smul g₁ g₂ s := Subtype.ext (mul_assoc g₁.1 g₂.1 s.1)

@[simp]
theorem cubeGroup_smul_configGroup_val {n : ℕ} (g : CubeGroup n) (s : ConfigGroup n) :
    (g • s).1 = g.1 * s.1 :=
  rfl

/-- The action of `CubeGroup n` on `ConfigGroup n` is free (`main.tex:1004`). -/
theorem cubeGroup_smul_configGroup_eq_iff {n : ℕ} (g : CubeGroup n) (s : ConfigGroup n) :
    g • s = s ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  have hval : g.1 * s.1 = 1 * s.1 := by
    rw [one_mul]
    exact congrArg Subtype.val h
  exact Subtype.ext (mul_right_cancel hval)

/-- Every stabilizer of the `CubeGroup n` action on `ConfigGroup n` is trivial (`main.tex:1004`). -/
theorem stabilizer_configGroup_eq_bot (n : ℕ) (s : ConfigGroup n) :
    MulAction.stabilizer (CubeGroup n) s = ⊥ := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact cubeGroup_smul_configGroup_eq_iff g s

/-- Bijection between any `CubeGroup n`-orbit in `ConfigGroup n` and `CubeGroup n`
(`main.tex:1004`). -/
noncomputable def orbit_configGroup_equiv_cubeGroup (n : ℕ) (s : ConfigGroup n) :
    MulAction.orbit (CubeGroup n) s ≃ CubeGroup n :=
  (Equiv.ofBijective (fun g : CubeGroup n ↦ (⟨g • s, ⟨g, rfl⟩⟩ : MulAction.orbit (CubeGroup n) s))
    ⟨fun g₁ g₂ h ↦ by
      have hs : g₁ • s = g₂ • s := congrArg Subtype.val h
      have h1 : (g₂⁻¹ * g₁) • s = s := by
        rw [mul_smul, hs, inv_smul_smul]
      exact (inv_mul_eq_one.mp ((cubeGroup_smul_configGroup_eq_iff (g₂⁻¹ * g₁) s).mp h1)).symm,
      fun ⟨x, g, hx⟩ ↦ ⟨g, Subtype.ext hx⟩⟩).symm

/-- Orbit quotient $\mathcal{S}_{\mathrm{conf}}(n) \backslash \mathbf{G}_n$ of `ConfigGroup n`
under the left multiplication action of `CubeGroup n`. -/
abbrev ConfigOrbitQuotient (n : ℕ) : Type :=
  Quotient (MulAction.orbitRel (CubeGroup n) (ConfigGroup n))

/-- Scoped typeclass instance `instFintypeConfigOrbitQuotient`. -/
noncomputable scoped instance instFintypeConfigOrbitQuotient (n : ℕ) :
    Fintype (ConfigOrbitQuotient n) :=
  Fintype.ofFinite (Quotient (MulAction.orbitRel (CubeGroup n) (ConfigGroup n)))

/-- Orbit-counting identity $|\mathcal{S}_{\mathrm{conf}} \backslash \mathbf{G}| \cdot |\mathbf{G}|
= |\mathcal{S}_{\mathrm{conf}}|$ (`main.tex:1006-1008`). -/
theorem card_orbits_configGroup_mul_card_cubeGroup (n : ℕ) :
    Fintype.card (ConfigOrbitQuotient n) *
      Fintype.card (CubeGroup n) = Fintype.card (ConfigGroup n) := by
  have e : ConfigGroup n ≃ ConfigOrbitQuotient n × CubeGroup n :=
    MulAction.selfEquivOrbitsQuotientProd (stabilizer_configGroup_eq_bot n)
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- Quotient formula $|\mathcal{S}_{\mathrm{conf}} \backslash \mathbf{G}| =
|\mathcal{S}_{\mathrm{conf}}| / |\mathbf{G}|$ (`main.tex:1007`). -/
theorem card_orbits_configGroup_eq_div (n : ℕ) :
    Fintype.card (ConfigOrbitQuotient n) =
      Fintype.card (ConfigGroup n) / Fintype.card (CubeGroup n) := by
  rw [← card_orbits_configGroup_mul_card_cubeGroup n, Nat.mul_div_cancel _ Fintype.card_pos]

/-! ### Fixed-Sign Permutation Bijections and Alternating Group Index -/

/-- Given any odd permutation `τ₀` (`sign τ₀ = -1`) on a finite type `α` and any target sign
`s₀ : ℤˣ`, permutations of `α` with sign `s₀` biject with `alternatingGroup α`. -/
def permOfSignEquiv {α : Type*} [Fintype α] [DecidableEq α] {τ₀ : Equiv.Perm α}
    (hτ₀ : Equiv.Perm.sign τ₀ = -1) (s₀ : ℤˣ) :
    { ρ : Equiv.Perm α // Equiv.Perm.sign ρ = s₀ } ≃ alternatingGroup α where
  toFun ρ := ⟨if s₀ = 1 then ρ.1 else ρ.1 * τ₀, by
    rw [Equiv.Perm.mem_alternatingGroup]
    by_cases hs : s₀ = 1
    · simp only [hs, ↓reduceIte]
      exact ρ.2.trans hs
    · have hs' : s₀ = -1 := (Int.units_eq_one_or s₀).resolve_left hs
      have hite : (if s₀ = 1 then ρ.1 else ρ.1 * τ₀) = ρ.1 * τ₀ := by
        simp only [hs, ↓reduceIte]
      rw [hite, map_mul, ρ.2, hs', hτ₀]
      decide⟩
  invFun σ := ⟨if s₀ = 1 then σ.1 else σ.1 * τ₀⁻¹, by
    have hσ : Equiv.Perm.sign σ.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
    by_cases hs : s₀ = 1
    · simp only [hs, ↓reduceIte, hσ]
    · have hs' : s₀ = -1 := (Int.units_eq_one_or s₀).resolve_left hs
      have hite : (if s₀ = 1 then σ.1 else σ.1 * τ₀⁻¹) = σ.1 * τ₀⁻¹ := by
        simp only [hs, ↓reduceIte]
      rw [hite, map_mul, map_inv, hσ, hτ₀, hs']
      decide⟩
  left_inv ρ := by
    apply Subtype.ext
    by_cases hs : s₀ = 1
    · simp [hs]
    · simp [hs]
  right_inv σ := by
    apply Subtype.ext
    by_cases hs : s₀ = 1
    · simp [hs]
    · simp [hs]

/-- Given an odd permutation `τ₀` on `α`, `2 * |alternatingGroup α| = |Perm α|`. -/
theorem two_mul_card_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] {τ₀ : Equiv.Perm α}
    (hτ₀ : Equiv.Perm.sign τ₀ = -1) :
    2 * Fintype.card (alternatingGroup α) = Fintype.card (Equiv.Perm α) := by
  let e : Bool × alternatingGroup α ≃ Equiv.Perm α :=
    { toFun := fun ⟨b, σ⟩ ↦ if b then σ.1 else σ.1 * τ₀
      invFun := fun ρ ↦
        if h : Equiv.Perm.sign ρ = 1 then
          (true, ⟨ρ, Equiv.Perm.mem_alternatingGroup.mpr h⟩)
        else
          (false, ⟨ρ * τ₀⁻¹, by
            have h' : Equiv.Perm.sign ρ = -1 := (Int.units_eq_one_or _).resolve_left h
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, h', hτ₀]
            decide⟩)
      left_inv := fun ⟨b, σ⟩ ↦ by
        have hσ : Equiv.Perm.sign σ.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
        cases b
        · have hneg : ¬ Equiv.Perm.sign (σ.1 * τ₀) = 1 := by
            rw [map_mul, hσ, hτ₀]
            decide
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hneg, ↓reduceDIte, mul_inv_cancel_right]
        · simp [hσ]
      right_inv := fun ρ ↦ by
        by_cases h : Equiv.Perm.sign ρ = 1
        · simp [h]
        · simp [h] }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]

private def swapSingleEdge : Equiv.Perm SingleEdgePos :=
  Equiv.swap (.x, true, true) (.x, true, false)

private lemma sign_swapSingleEdge : Equiv.Perm.sign swapSingleEdge = -1 :=
  Equiv.Perm.sign_swap (by decide)

/-- Reference odd transposition swapping `(.F, 0)` and `(.F, 1)` on a 24-sticker center orbit. -/
def swapCenter24 : Equiv.Perm (Face × Fin 4) :=
  Equiv.swap (.F, 0) (.F, 1)

theorem sign_swapCenter24 : Equiv.Perm.sign swapCenter24 = -1 :=
  Equiv.Perm.sign_swap (by decide)

/-- Scoped typeclass instance `instFintypeZeroSumSubgroup`. -/
noncomputable scoped instance instFintypeZeroSumSubgroup {α :
    Type*} [Fintype α] (m : ℕ) [NeZero m] :
    Fintype (zeroSumSubgroup (α := α) m) :=
  Fintype.ofFinite _

private lemma card_zeroSumSubgroup_corner :
    Fintype.card (zeroSumSubgroup (α := CornerPos) 3) = 3 ^ 7 := by
  rw [Fintype.card_congr (zeroSumMulEquiv 7 3 card_cornerPos).toEquiv]
  simp

private lemma card_zeroSumSubgroup_singleEdge :
    Fintype.card (zeroSumSubgroup (α := SingleEdgePos) 2) = 2 ^ 11 := by
  rw [Fintype.card_congr (zeroSumMulEquiv 11 2 card_singleEdgePos).toEquiv]
  simp

/-! ### Section 3.3: Order of `CubeGroup n` (Corollaries 3 and 4) -/

private def oddTargetCenterEdgeSign {n : ℕ} (σ : Equiv.Perm CornerPos)
    (τc : CoupledSliceIdx n → Equiv.Perm CoupledEdgePos) (p : CenterEdgeOrbitIdx n) : ℤˣ :=
  Equiv.Perm.sign σ * Equiv.Perm.sign (τc p.1.1) *
    if hj : p.1.2.1.1 < n / 2 then
      Equiv.Perm.sign (τc ⟨⟨p.1.2.1.1, hj⟩, p.1.2.2⟩)
    else 1

theorem coupledSliceSignHom_orbitTuple {n : ℕ} (hn : 2 ≤ n) (t : OrbitConfigTuple n)
    (j : CenterSliceIdx n) :
    coupledSliceSignHom hn j (orbitConfigTupleMulEquiv hn t) =
      if hj : j.1.1 < n / 2 then
        Equiv.Perm.sign ((t.2.2.1 ⟨⟨j.1.1, hj⟩, j.2⟩).right)
      else 1 := by
  let g := orbitConfigTupleMulEquiv hn t
  have hcfg : configTupleOf hn g = t := configTupleOf_orbitConfigTuple hn t
  by_cases hj : j.1.1 < n / 2
  · let ic : CoupledSliceIdx n := ⟨⟨j.1.1, hj⟩, j.2⟩
    simp only [hj, ↓reduceDIte]
    rw [coupledSliceSignHom_apply_lt hn j hj g, coupledEdgePermHom_apply hn ic g, hcfg]
  · simp only [hj, ↓reduceDIte]
    exact coupledSliceSignHom_apply_not_lt hn j hj g

/-- Parameterization of `CubeGroup n` for odd $n \ge 3$ by unconstrained corner/coupled-edge
permutations, zero-sum corner/single-edge orientations, and alternating single-edge/center
permutations. -/
noncomputable def cubeGroupOddParamEquiv {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    CubeGroup n ≃
      (Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ×
        zeroSumSubgroup (α := CornerPos) 3 ×
        zeroSumSubgroup (α := SingleEdgePos) 2 ×
        alternatingGroup SingleEdgePos ×
        (CoupledSliceIdx n → alternatingGroup CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → alternatingGroup CenterEdgePos) := by
  have h2n : 2 ≤ n := by omega
  let step1 : CubeGroup n ≃ { g : ConfigGroup n // FirstLawOdd hn hodd g } :=
    (cubeGroupInConfig_mulEquiv n).toEquiv.symm.trans
      (Equiv.subtypeEquivRight fun g ↦ mem_cubeGroup_iff_firstLawOdd hn hodd g)
  let step2 : { g : ConfigGroup n // FirstLawOdd hn hodd g } ≃
      { t : OrbitConfigTuple n //
        FirstLawOdd hn hodd (orbitConfigTupleMulEquiv h2n t) } :=
    Equiv.subtypeEquiv (orbitConfigTupleMulEquiv h2n).toEquiv.symm fun g ↦ by
      change FirstLawOdd hn hodd g ↔
        FirstLawOdd hn hodd (orbitConfigTupleMulEquiv h2n ((orbitConfigTupleMulEquiv h2n).symm g))
      rw [MulEquiv.apply_symm_apply]
  let fiber (base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) :=
    zeroSumSubgroup (α := CornerPos) 3 ×
      zeroSumSubgroup (α := SingleEdgePos) 2 ×
      { τs : Equiv.Perm SingleEdgePos // Equiv.Perm.sign τs = Equiv.Perm.sign base.1 } ×
      (∀ i : CoupledSliceIdx n,
        { ρ : Equiv.Perm CenterCornerPos // Equiv.Perm.sign ρ = Equiv.Perm.sign base.1 }) ×
      (∀ p : CenterEdgeOrbitIdx n,
        { ρ : Equiv.Perm CenterEdgePos //
          Equiv.Perm.sign ρ = oddTargetCenterEdgeSign base.1 base.2 p })
  let step3 : { t : OrbitConfigTuple n //
        FirstLawOdd hn hodd (orbitConfigTupleMulEquiv h2n t) } ≃
      Σ base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos),
        fiber base :=
    { toFun := fun ⟨t, hfl⟩ ↦
        let g := orbitConfigTupleMulEquiv h2n t
        have hcfg : configTupleOf h2n g = t := configTupleOf_orbitConfigTuple h2n t
        ⟨(t.1.right, fun i ↦ (t.2.2.1 i).right),
          ⟨t.1.left, by
            have h3 := hfl.2.2.2.1
            rw [cornerOrient_def, hcfg] at h3
            exact h3⟩,
          ⟨(t.2.1 ⟨0, hodd⟩).left, by
            have h4 := hfl.2.2.2.2.1
            rw [singleEdgeOrient_def, hcfg] at h4
            exact h4⟩,
          ⟨(t.2.1 ⟨0, hodd⟩).right, by
            have h0 := hfl.1
            rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg] at h0
            exact h0.symm⟩,
          fun i ↦ ⟨t.2.2.2.1 i, by
            have h1 := hfl.2.1 i
            rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg] at h1
            exact h1.symm⟩,
          fun p ↦ ⟨t.2.2.2.2 p, by
            have h2 := hfl.2.2.1 p
            rw [coupledSliceSignHom_orbitTuple h2n t p.1.2, centerEdgePermHom_apply,
              cornerPermHom_apply, coupledEdgePermHom_apply, hcfg] at h2
            exact h2⟩⟩
      invFun := fun ⟨base, x, z, τs, ρc, ρe⟩ ↦
        let t : OrbitConfigTuple n :=
          (⟨x.1, base.1⟩,
            fun _ ↦ ⟨z.1, τs.1⟩,
            fun i ↦ ⟨1, base.2 i⟩,
            fun i ↦ (ρc i).1,
            fun p ↦ (ρe p).1)
        ⟨t, by
          let g := orbitConfigTupleMulEquiv h2n t
          have hcfg : configTupleOf h2n g = t := configTupleOf_orbitConfigTuple h2n t
          refine ⟨?_, fun i ↦ ?_, fun p ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
          · rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg]
            exact τs.2.symm
          · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
            exact (ρc i).2.symm
          · rw [coupledSliceSignHom_orbitTuple h2n t p.1.2, centerEdgePermHom_apply,
              cornerPermHom_apply, coupledEdgePermHom_apply, hcfg]
            exact (ρe p).2
          · rw [cornerOrient_def, hcfg]
            exact x.2
          · rw [singleEdgeOrient_def, hcfg]
            exact z.2
          · rw [coupledEdgeOrient_eq_zero_iff, hcfg]⟩
      left_inv := fun ⟨t, hfl⟩ ↦ by
        apply Subtype.ext
        have hcfg : configTupleOf h2n (orbitConfigTupleMulEquiv h2n t) = t :=
          configTupleOf_orbitConfigTuple h2n t
        refine Prod.ext (SemidirectProduct.ext rfl rfl)
          (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))
        · funext ⟨u, hu⟩
          fin_cases u
          rfl
        · funext i
          have hyi : (t.2.2.1 i).left = 1 := by
            have h5 := (coupledEdgeOrient_eq_zero_iff h2n i _).mp (hfl.2.2.2.2.2 i)
            rw [hcfg] at h5
            exact h5
          exact SemidirectProduct.ext hyi.symm rfl
      right_inv := fun ⟨base, x, z, τs, ρc, ρe⟩ ↦ rfl }
  let step4 : (Σ base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos),
        fiber base) ≃
      (Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ×
        zeroSumSubgroup (α := CornerPos) 3 ×
        zeroSumSubgroup (α := SingleEdgePos) 2 ×
        alternatingGroup SingleEdgePos ×
        (CoupledSliceIdx n → alternatingGroup CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → alternatingGroup CenterEdgePos) :=
    (Equiv.sigmaCongrRight fun (base : Equiv.Perm CornerPos ×
        (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ↦
      Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.prodCongr (permOfSignEquiv sign_swapSingleEdge (Equiv.Perm.sign base.1))
            (Equiv.prodCongr
              (Equiv.piCongrRight fun _ ↦
                permOfSignEquiv sign_swapCenter24 (Equiv.Perm.sign base.1))
              (Equiv.piCongrRight fun p ↦
                permOfSignEquiv sign_swapCenter24
                  (oddTargetCenterEdgeSign base.1 base.2 p)))))).trans
      (Equiv.sigmaEquivProd _ _)
  exact step1.trans (step2.trans (step3.trans step4))

/-- Exact multiplicative form of **Corollary 3** (`main.tex:1016-1018`) certifying exact
power-of-two divisibility for odd $n \ge 3$. -/
theorem card_cubeGroup_odd_mul_pow {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (CubeGroup n) * 2 ^ (((n - 3) / 2) ^ 2 + (n - 3) / 2 + 1) =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) := by
  let _ : Fintype (Equiv.Perm CornerPos) := inferInstance
  let _ : Fintype (Equiv.Perm CoupledEdgePos) := inferInstance
  let _ : Fintype (alternatingGroup SingleEdgePos) := inferInstance
  let _ : Fintype (alternatingGroup (Face × Fin 4)) := inferInstance
  rw [Fintype.card_congr (cubeGroupOddParamEquiv hn hodd)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    card_zeroSumSubgroup_corner, card_zeroSumSubgroup_singleEdge,
    card_coupledSliceIdx_odd hodd hn, card_centerEdgeOrbitIdx_odd hodd hn]
  have ha12 : 2 * Fintype.card (alternatingGroup SingleEdgePos) = Nat.factorial 12 := by
    rw [two_mul_card_alternatingGroup sign_swapSingleEdge, Fintype.card_perm, card_singleEdgePos]
  have ha24 : 2 * Fintype.card (alternatingGroup (Face × Fin 4)) = Nat.factorial 24 := by
    rw [two_mul_card_alternatingGroup sign_swapCenter24, Fintype.card_perm, card_centerCornerPos]
  obtain ⟨m, rfl⟩ := hodd
  have hm_ge : 1 ≤ m := by omega
  have hm1 : (2 * m + 1 - 3) / 2 = m - 1 := by omega
  have hm2 : (2 * m + 1 - 3) ^ 2 / 4 = (m - 1) ^ 2 := by
    have hsub : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
    rw [hsub, show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hm3 : (2 * m + 1 - 3) * (2 * m + 1 + 1) / 4 = (m - 1) + (m - 1) + (m - 1) ^ 2 := by
    rcases Nat.exists_eq_add_of_le hm_ge with ⟨k, rfl⟩
    have hs1 : 2 * (1 + k) + 1 - 3 = 2 * k := by omega
    have hs2 : 2 * (1 + k) + 1 + 1 = 2 * (k + 2) := by omega
    have hs3 : 1 + k - 1 = k := by omega
    rw [hs1, hs2, hs3, show 2 * k * (2 * (k + 2)) = 4 * (k + k + k ^ 2) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hm1, hm2, hm3]
  calc
    (Nat.factorial 8 * Nat.factorial 24 ^ (m - 1)) *
        (3 ^ 7 * (2 ^ 11 * (Fintype.card (alternatingGroup SingleEdgePos) *
          (Fintype.card (alternatingGroup (Face × Fin 4)) ^ (m - 1) *
            Fintype.card (alternatingGroup (Face × Fin 4)) ^ ((m - 1) ^ 2))))) *
        2 ^ ((m - 1) ^ 2 + (m - 1) + 1)
      = Nat.factorial 8 * 3 ^ 7 * (2 * Fintype.card (alternatingGroup SingleEdgePos)) * 2 ^ 11 *
          (Nat.factorial 24 ^ (m - 1) *
            (2 * Fintype.card (alternatingGroup (Face × Fin 4))) ^ (m - 1) *
            (2 * Fintype.card (alternatingGroup (Face × Fin 4))) ^ ((m - 1) ^ 2)) := by
        rw [pow_add, pow_add, pow_one, mul_pow, mul_pow]
        ring
    _ = Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 *
          Nat.factorial 24 ^ (m - 1 + (m - 1) + (m - 1) ^ 2) := by
        rw [ha12, ha24, pow_add, pow_add]

/-- **Corollary 3** (`main.tex:1016-1018`): exact order of the Rubik's Cube group $\mathbf{G}_n$
for odd $n \ge 3$:
$|\mathbf{G}|_{\mathrm{odd}} = 8! \cdot 3^7 \cdot 12! \cdot 2^{11} \cdot
(24!)^{(n-3)(n+1)/4} / 2^{((n-3)/2)^2 + (n-3)/2 + 1}$. -/
theorem card_cubeGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (CubeGroup n) =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 *
        (Nat.factorial 24) ^ ((n - 3) * (n + 1) / 4) /
        2 ^ (((n - 3) / 2) ^ 2 + (n - 3) / 2 + 1) := by
  rw [← card_cubeGroup_odd_mul_pow hn hodd, Nat.mul_div_cancel _ (by positivity)]

/-- Exact number of $\mathbf{G}_n$-orbits in $\mathcal{S}_{\mathrm{conf}}$ for odd $n \ge 3$
(`main.tex:1012`):
$|\mathcal{S}_{\mathrm{conf}} \backslash \mathbf{G}|_{\mathrm{odd}} =
2^{(n-3)^2/4 + (n+1)/2} \cdot 3 \cdot 2^{12(n-3)}$. -/
theorem card_orbits_configGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Fintype.card (ConfigOrbitQuotient n) =
      2 ^ ((n - 3) ^ 2 / 4 + (n + 1) / 2) * 3 * 2 ^ (12 * (n - 3)) := by
  have hmul := card_orbits_configGroup_mul_card_cubeGroup n
  have hcfg := card_configGroup_odd hn hodd
  have hcg := card_cubeGroup_odd_mul_pow hn hodd
  obtain ⟨m, rfl⟩ := hodd
  have hm_ge : 1 ≤ m := by omega
  have he1 : (2 * m + 1 - 3) / 2 = m - 1 := by omega
  have he2 : (2 * m + 1 - 3) ^ 2 / 4 = (m - 1) ^ 2 := by
    have hsub : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
    rw [hsub, show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have he3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have he4 : 12 * (2 * m + 1 - 2) = 11 + 1 + 12 * (2 * m + 1 - 3) := by omega
  have hrhs : Fintype.card (ConfigGroup (2 * m + 1)) * 2 ^ (((2 * m + 1 - 3) / 2) ^ 2 +
        (2 * m + 1 - 3) / 2 + 1) =
      (2 ^ ((2 * m + 1 - 3) ^ 2 / 4 + (2 * m + 1 + 1) / 2) * 3 *
        2 ^ (12 * (2 * m + 1 - 3))) *
        (Fintype.card (CubeGroup (2 * m + 1)) *
          2 ^ (((2 * m + 1 - 3) / 2) ^ 2 + (2 * m + 1 - 3) / 2 + 1)) := by
    rw [hcfg, hcg, he1, he2, he3, he4]
    have hm_add : m + 1 = (m - 1) + 2 := by omega
    rw [hm_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  rw [← hmul, mul_assoc] at hrhs
  have hpos : 0 < Fintype.card (CubeGroup (2 * m + 1)) *
      2 ^ (((2 * m + 1 - 3) / 2) ^ 2 + (2 * m + 1 - 3) / 2 + 1) :=
    Nat.mul_pos Fintype.card_pos (by positivity)
  exact Nat.eq_of_mul_eq_mul_right hpos hrhs

private def evenTargetCenterEdgeSign {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (σ : Equiv.Perm CornerPos) (τc : CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)
    (p : CenterEdgeOrbitIdx n) : ℤˣ :=
  Equiv.Perm.sign σ * Equiv.Perm.sign (τc p.1.1) *
    Equiv.Perm.sign (τc ⟨⟨p.1.2.1.1, by
      obtain ⟨m, rfl⟩ := heven
      have := p.1.2.1.2
      have := hn
      omega⟩, p.1.2.2⟩)

/-- Parameterization of `CubeGroup n` for even $n \ge 2$ by unconstrained corner/coupled-edge
permutations, zero-sum corner orientations, and alternating center permutations. -/
noncomputable def cubeGroupEvenParamEquiv {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    CubeGroup n ≃
      (Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ×
        zeroSumSubgroup (α := CornerPos) 3 ×
        (CoupledSliceIdx n → alternatingGroup CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → alternatingGroup CenterEdgePos) := by
  have hempty : IsEmpty { _u : Fin 1 // Odd n } :=
    ⟨fun u ↦ Nat.not_odd_iff_even.mpr heven u.2⟩
  let step1 : CubeGroup n ≃ { g : ConfigGroup n // FirstLawEven hn heven g } :=
    (cubeGroupInConfig_mulEquiv n).toEquiv.symm.trans
      (Equiv.subtypeEquivRight fun g ↦ mem_cubeGroup_iff_firstLawEven hn heven g)
  let step2 : { g : ConfigGroup n // FirstLawEven hn heven g } ≃
      { t : OrbitConfigTuple n //
        FirstLawEven hn heven (orbitConfigTupleMulEquiv hn t) } :=
    Equiv.subtypeEquiv (orbitConfigTupleMulEquiv hn).toEquiv.symm fun g ↦ by
      change FirstLawEven hn heven g ↔
        FirstLawEven hn heven (orbitConfigTupleMulEquiv hn ((orbitConfigTupleMulEquiv hn).symm g))
      rw [MulEquiv.apply_symm_apply]
  let fiber (base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) :=
    zeroSumSubgroup (α := CornerPos) 3 ×
      (∀ i : CoupledSliceIdx n,
        { ρ : Equiv.Perm CenterCornerPos // Equiv.Perm.sign ρ = Equiv.Perm.sign base.1 }) ×
      (∀ p : CenterEdgeOrbitIdx n,
        { ρ : Equiv.Perm CenterEdgePos //
          Equiv.Perm.sign ρ = evenTargetCenterEdgeSign hn heven base.1 base.2 p })
  let step3 : { t : OrbitConfigTuple n //
        FirstLawEven hn heven (orbitConfigTupleMulEquiv hn t) } ≃
      Σ base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos),
        fiber base :=
    { toFun := fun ⟨t, hfl⟩ ↦
        let g := orbitConfigTupleMulEquiv hn t
        have hcfg : configTupleOf hn g = t := configTupleOf_orbitConfigTuple hn t
        ⟨(t.1.right, fun i ↦ (t.2.2.1 i).right),
          ⟨t.1.left, by
            have h3 := hfl.2.2.1
            rw [cornerOrient_def, hcfg] at h3
            exact h3⟩,
          fun i ↦ ⟨t.2.2.2.1 i, by
            have h1 := hfl.1 i
            rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg] at h1
            exact h1.symm⟩,
          fun p ↦ ⟨t.2.2.2.2 p, by
            have h2 := hfl.2.1 p
            have hce : ∀ ic : CoupledSliceIdx n,
                Equiv.Perm.sign (coupledEdgePermHom hn ic g) =
                  Equiv.Perm.sign ((t.2.2.1 ic).right) := fun ic ↦ by
              rw [coupledEdgePermHom_apply hn ic g, hcfg]
            have hced : Equiv.Perm.sign (centerEdgePermHom hn p g) =
                Equiv.Perm.sign (t.2.2.2.2 p) := by
              rw [centerEdgePermHom_apply hn p g, hcfg]
            have hcrn : Equiv.Perm.sign (cornerPermHom hn g) = Equiv.Perm.sign t.1.right := by
              rw [cornerPermHom_apply hn g, hcfg]
            exact hced.symm.trans (h2.trans
              (congrArg₂ (· * ·) (congrArg₂ (· * ·) hcrn (hce _)) (hce _)))⟩⟩
      invFun := fun ⟨base, x, ρc, ρe⟩ ↦
        let t : OrbitConfigTuple n :=
          (⟨x.1, base.1⟩, 1, fun i ↦ ⟨1, base.2 i⟩, fun i ↦ (ρc i).1, fun p ↦ (ρe p).1)
        ⟨t, by
          let g := orbitConfigTupleMulEquiv hn t
          have hcfg : configTupleOf hn g = t := configTupleOf_orbitConfigTuple hn t
          refine ⟨fun i ↦ ?_, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
          · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
            exact (ρc i).2.symm
          · have hce : ∀ ic : CoupledSliceIdx n,
                Equiv.Perm.sign (coupledEdgePermHom hn ic g) =
                  Equiv.Perm.sign (base.2 ic) := fun ic ↦ by
              rw [coupledEdgePermHom_apply hn ic g, hcfg]
            have hced : Equiv.Perm.sign (centerEdgePermHom hn p g) =
                Equiv.Perm.sign ((ρe p).1) := by
              rw [centerEdgePermHom_apply hn p g, hcfg]
            have hcrn : Equiv.Perm.sign (cornerPermHom hn g) = Equiv.Perm.sign base.1 := by
              rw [cornerPermHom_apply hn g, hcfg]
            exact (hced.trans (ρe p).2).trans
              (congrArg₂ (· * ·) (congrArg₂ (· * ·) hcrn (hce _)) (hce _)).symm
          · rw [cornerOrient_def, hcfg]
            exact x.2
          · rw [coupledEdgeOrient_eq_zero_iff, hcfg]⟩
      left_inv := fun ⟨t, hfl⟩ ↦ by
        apply Subtype.ext
        have hcfg : configTupleOf hn (orbitConfigTupleMulEquiv hn t) = t :=
          configTupleOf_orbitConfigTuple hn t
        refine Prod.ext (SemidirectProduct.ext rfl rfl)
          (Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Prod.ext rfl rfl)))
        funext i
        have hyi : (t.2.2.1 i).left = 1 := by
          have h4 := (coupledEdgeOrient_eq_zero_iff hn i _).mp (hfl.2.2.2 i)
          rw [hcfg] at h4
          exact h4
        exact SemidirectProduct.ext hyi.symm rfl
      right_inv := fun ⟨base, x, ρc, ρe⟩ ↦ rfl }
  let step4 : (Σ base : Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos),
        fiber base) ≃
      (Equiv.Perm CornerPos × (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ×
        zeroSumSubgroup (α := CornerPos) 3 ×
        (CoupledSliceIdx n → alternatingGroup CenterCornerPos) ×
        (CenterEdgeOrbitIdx n → alternatingGroup CenterEdgePos) :=
    (Equiv.sigmaCongrRight fun (base : Equiv.Perm CornerPos ×
        (CoupledSliceIdx n → Equiv.Perm CoupledEdgePos)) ↦
      Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr
          (Equiv.piCongrRight fun _ ↦
            permOfSignEquiv sign_swapCenter24 (Equiv.Perm.sign base.1))
          (Equiv.piCongrRight fun p ↦
            permOfSignEquiv sign_swapCenter24
              (evenTargetCenterEdgeSign hn heven base.1 base.2 p)))).trans
      (Equiv.sigmaEquivProd _ _)
  exact step1.trans (step2.trans (step3.trans step4))

theorem even_center_orbit_sum {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (n - 2) / 2 + (n - 2) * (n - 4) / 4 = ((n - 2) / 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := heven
  rcases eq_or_ne m 1 with rfl | hm2
  · decide
  · have hm_ge2 : 2 ≤ m := by omega
    rcases Nat.exists_eq_add_of_le hm_ge2 with ⟨k, rfl⟩
    have h1 : (2 + k + (2 + k) - 2) / 2 = k + 1 := by omega
    have h2 : (2 + k + (2 + k) - 2) * (2 + k + (2 + k) - 4) / 4 = (k + 1) * k := by
      have ha : 2 + k + (2 + k) - 2 = 2 * (k + 1) := by omega
      have hb : 2 + k + (2 + k) - 4 = 2 * k := by omega
      rw [ha, hb, show 2 * (k + 1) * (2 * k) = 4 * ((k + 1) * k) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, h2]
    ring

/-- Exact multiplicative form of **Corollary 4** (`main.tex:1020-1022`) certifying exact
power-of-two divisibility for even $n \ge 2$. -/
theorem card_cubeGroup_even_mul_pow {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (CubeGroup n) * 2 ^ (((n - 2) / 2) ^ 2) =
      Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n * (n - 2) / 4) := by
  let _ : Fintype (Equiv.Perm CornerPos) := inferInstance
  let _ : Fintype (Equiv.Perm CoupledEdgePos) := inferInstance
  let _ : Fintype (alternatingGroup (Face × Fin 4)) := inferInstance
  rw [Fintype.card_congr (cubeGroupEvenParamEquiv hn heven)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    card_zeroSumSubgroup_corner, card_coupledSliceIdx_even heven hn,
    card_centerEdgeOrbitIdx_even heven hn]
  have ha24 : 2 * Fintype.card (alternatingGroup (Face × Fin 4)) = Nat.factorial 24 := by
    rw [two_mul_card_alternatingGroup sign_swapCenter24, Fintype.card_perm, card_centerCornerPos]
  rw [← even_center_orbit_sum hn heven]
  have hexp : (n - 2) / 2 + ((n - 2) / 2 + (n - 2) * (n - 4) / 4) = n * (n - 2) / 4 := by
    rw [even_center_orbit_sum hn heven]
    obtain ⟨m, rfl⟩ := heven
    rcases eq_or_ne m 1 with rfl | hm2
    · decide
    · have hm_ge2 : 2 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm_ge2 with ⟨k, rfl⟩
      have h1 : (2 + k + (2 + k) - 2) / 2 = k + 1 := by omega
      have h2 : (2 + k + (2 + k)) * (2 + k + (2 + k) - 2) / 4 = (k + 1) + (k + 1) ^ 2 := by
        have ha : 2 + k + (2 + k) = 2 * (k + 2) := by omega
        have hb : 2 + k + (2 + k) - 2 = 2 * (k + 1) := by omega
        rw [hb, ha, show 2 * (k + 2) * (2 * (k + 1)) = 4 * ((k + 1) + (k + 1) ^ 2) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, h2]
  rw [← hexp]
  calc
    (Nat.factorial 8 * Nat.factorial 24 ^ ((n - 2) / 2)) *
        (3 ^ 7 * (Fintype.card (alternatingGroup (Face × Fin 4)) ^ ((n - 2) / 2) *
          Fintype.card (alternatingGroup (Face × Fin 4)) ^ ((n - 2) * (n - 4) / 4))) *
        2 ^ ((n - 2) / 2 + (n - 2) * (n - 4) / 4)
      = Nat.factorial 8 * 3 ^ 7 *
          (Nat.factorial 24 ^ ((n - 2) / 2) *
            ((2 * Fintype.card (alternatingGroup (Face × Fin 4))) ^ ((n - 2) / 2) *
              (2 * Fintype.card (alternatingGroup (Face × Fin 4))) ^
                ((n - 2) * (n - 4) / 4))) := by
        rw [pow_add, mul_pow, mul_pow]
        ring
    _ = Nat.factorial 8 * 3 ^ 7 *
          Nat.factorial 24 ^ ((n - 2) / 2 + ((n - 2) / 2 + (n - 2) * (n - 4) / 4)) := by
        rw [ha24, pow_add, pow_add]

/-- **Corollary 4** (`main.tex:1020-1022`): exact order of the Rubik's Cube group $\mathbf{G}_n$
for even $n \ge 2$:
$|\mathbf{G}|_{\mathrm{even}} = 8! \cdot 3^7 \cdot (24!)^{n(n-2)/4} / 2^{((n-2)/2)^2}$. -/
theorem card_cubeGroup_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (CubeGroup n) =
      Nat.factorial 8 * 3 ^ 7 * (Nat.factorial 24) ^ (n * (n - 2) / 4) /
        2 ^ (((n - 2) / 2) ^ 2) := by
  rw [← card_cubeGroup_even_mul_pow hn heven, Nat.mul_div_cancel _ (by positivity)]

/-- Exact number of $\mathbf{G}_n$-orbits in $\mathcal{S}_{\mathrm{conf}}$ for even $n \ge 2$
(`main.tex:1014`):
$|\mathcal{S}_{\mathrm{conf}} \backslash \mathbf{G}|_{\mathrm{even}} =
2^{(n-2)^2/4} \cdot 3 \cdot 2^{12(n-2)}$. -/
theorem card_orbits_configGroup_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Fintype.card (ConfigOrbitQuotient n) =
      2 ^ ((n - 2) ^ 2 / 4) * 3 * 2 ^ (12 * (n - 2)) := by
  have hmul := card_orbits_configGroup_mul_card_cubeGroup n
  have hcfg := card_configGroup_even hn heven
  have hcg := card_cubeGroup_even_mul_pow hn heven
  have hsq : (n - 2) ^ 2 / 4 = ((n - 2) / 2) ^ 2 := by
    obtain ⟨m, rfl⟩ := heven
    have hs : m + m - 2 = 2 * (m - 1) := by omega
    rw [hs, show 2 * (m - 1) / 2 = m - 1 by omega,
      show (2 * (m - 1)) ^ 2 = 4 * (m - 1) ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hsq]
  have hrhs : Fintype.card (ConfigGroup n) * 2 ^ (((n - 2) / 2) ^ 2) =
      (2 ^ (((n - 2) / 2) ^ 2) * 3 * 2 ^ (12 * (n - 2))) *
        (Fintype.card (CubeGroup n) * 2 ^ (((n - 2) / 2) ^ 2)) := by
    rw [hcfg, hcg]
    ring
  rw [← hmul, mul_assoc] at hrhs
  have hpos : 0 < Fintype.card (CubeGroup n) * 2 ^ (((n - 2) / 2) ^ 2) :=
    Nat.mul_pos Fintype.card_pos (by positivity)
  exact Nat.eq_of_mul_eq_mul_right hpos hrhs

/-- Worked example $n = 2$ (`main.tex:1024`): $|\mathbf{G}_2| = 8! \cdot 3^7 = |\mathbf{C}_2|
\cdot |\mathbf{O}_{C,2}|$. -/
theorem card_cubeGroup_two :
    Fintype.card (CubeGroup 2) = Nat.factorial 8 * 3 ^ 7 ∧
      Fintype.card (CubeGroup 2) =
        Fintype.card (CornerOnlySubgroup (by decide : 2 ≤ 2)) *
          Fintype.card (CornerOrientSubgroup (by decide : 2 ≤ 2)) := by
  have h := card_cubeGroup_even (by decide : 2 ≤ 2) (by decide : Even 2)
  have e1 : (Nat.factorial 24) ^ (2 * (2 - 2) / 4) = 1 := rfl
  have e2 : 2 ^ (((2 - 2) / 2) ^ 2) = 1 := rfl
  rw [e1, e2, mul_one, Nat.div_one] at h
  refine ⟨h, ?_⟩
  rw [h, Fintype.card_congr cornerOnlySubgroup_two_mulEquiv_symm.toEquiv, Fintype.card_perm,
    Fintype.card_fin, card_cornerOrientSubgroup (by decide : 2 ≤ 2)]

/-- Worked example $n = 3$ (`main.tex:1024`, repaired from the `2^{11}` clerical omission of `/ 2`
in Corollary 3): $|\mathbf{G}_3| = 8! \cdot 3^7 \cdot 12! \cdot 2^{10} =
43{,}252{,}003{,}274{,}489{,}856{,}000$. -/
theorem card_cubeGroup_three :
    Fintype.card (CubeGroup 3) = Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 ∧
      Fintype.card (CubeGroup 3) = 43252003274489856000 := by
  have h := card_cubeGroup_odd (by decide : 3 ≤ 3) (by decide : Odd 3)
  have e1 : (Nat.factorial 24) ^ ((3 - 3) * (3 + 1) / 4) = 1 := rfl
  have e2 : 2 ^ (((3 - 3) / 2) ^ 2 + (3 - 3) / 2 + 1) = 2 := rfl
  rw [e1, e2, mul_one] at h
  have h10 : Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 / 2 =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 10 := by
    have hp : (2 : ℕ) ^ 11 = 2 ^ 10 * 2 := rfl
    rw [hp, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
  rw [h10] at h
  refine ⟨h, h.trans ?_⟩
  iterate 8 rw [Nat.factorial_succ]
  rw [Nat.factorial_zero]
  iterate 12 rw [Nat.factorial_succ]
  rw [Nat.factorial_zero]
  decide

/-- Worked example $n = 5$ (`main.tex:1024`):
$|\mathbf{G}_5| = 8! \cdot 3^7 \cdot 12! \cdot 2^8 \cdot (24!)^3$. -/
theorem card_cubeGroup_five :
    Fintype.card (CubeGroup 5) =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 8 * (Nat.factorial 24) ^ 3 := by
  have h := card_cubeGroup_odd (by decide : 3 ≤ 5) (by decide : Odd 5)
  have e1 : (5 - 3) * (5 + 1) / 4 = 3 := rfl
  have e2 : ((5 - 3) / 2) ^ 2 + (5 - 3) / 2 + 1 = 3 := rfl
  rw [e1, e2] at h
  have hdiv : Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 * (Nat.factorial 24) ^ 3 /
      2 ^ 3 =
      Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 8 * (Nat.factorial 24) ^ 3 := by
    have hp : Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 11 * (Nat.factorial 24) ^ 3 =
        (Nat.factorial 8 * 3 ^ 7 * Nat.factorial 12 * 2 ^ 8 * (Nat.factorial 24) ^ 3) *
          2 ^ 3 := by ring
    rw [hp, Nat.mul_div_cancel _ (by decide)]
  exact h.trans hdiv

end RubiksCube

end Papers.arxiv_2112_08602
