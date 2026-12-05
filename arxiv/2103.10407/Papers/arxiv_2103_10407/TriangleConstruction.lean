/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ra-Zakee Muhammad, Javier Santiago, Eyob
   Tsegaye, "Explicit Constructions of Finite Groups as Monodromy Groups", arXiv:2103.10407,
   https://arxiv.org/abs/2103.10407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10407.Defs
public import Papers.arxiv_2103_10407.FuchsianMonodromy
public import Papers.arxiv_2103_10407.FiniteSubgroupsPSL2R

import PaperLib.GroupTheory.TriangleGroup.Symmetry
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.TriangleGroup.Dihedral
import TauCeti.GroupTheory.TriangleGroup.Hyperbolic
import TauCeti.GroupTheory.TriangleGroup.Polyhedral

/-!
# Triangle group construction for `arxiv-2103.10407`

Formalizes the triangle-group construction (`main.tex:84-103, 192-215`):
- `mainResultTriangle_i_surjective`, `mainResultTriangle_i_bijective_two`,
  `mainResultTriangle_i_bijective_three`, `mainResultTriangle_i_bijective_four`,
  `mainResultTriangle_i_bijective_of_lt_five`, `infinite_triangleGroup_two_sub_one_of_five_le`,
  `mainResultTriangle_i_not_injective_of_five_le`, and `mainResultTriangle_i` (`main.tex:93, 201`).
- Case-1 counterexamples `mainResultTriangle_ii_counterexample_three`,
  `mainResultTriangle_ii_counterexample_four`, and `mainResultTriangle_ii_literal_false` showing
  that literal `mainResultTriangle` (ii) fails at `n = 3, 4` because `S_3` and `S_4` cannot embed
  into `PSL(2, ℝ)` (`main.tex:96, 202`).
- General monodromy realization `monodromy_of_triangleGroup_hom` for Fuchsian realizations of
  `Δ(2, n, n - 1)` and sharp repairs `mainResultTriangle_repaired_of_five_le`,
  `mainResultTriangle_repaired_two`, and `mainResultTriangle_repaired` for `n = 2 ∨ 5 ≤ n`
  (`main.tex:96-99, 202-211`).
- Cayley-embedding realization `greenberg_via_triangleGroup` of every finite group as the monodromy
  group of an unbranched covering from a hyperbolic triangle group `Δ(2, n, n - 1)`
  (`main.tex:103`).
- Presentation-quotient remark `triangleToPerm_quotient_factor` and `ker_triangleToPerm_equiv`
  factoring `triangleToPerm` through `F₂ / N →* F₂ / K` (`main.tex:213-215`).
-/

public section

namespace Papers.arxiv_2103_10407

open Matrix.SpecialLinearGroup MulAction UpperHalfPlane
open scoped MatrixGroups

/-! ### Part (i) of `mainResultTriangle` (`main.tex:93, 201`) -/

private lemma finRotate_pow_val_aux (n t : ℕ) (i : Fin n) :
    ((finRotate n ^ t) i).1 = (i.1 + t) % n := by
  have : NeZero n := i.neZero
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    simp [add_assoc]

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (a b : α) :
    τ * Equiv.swap a b * τ⁻¹ = Equiv.swap (τ a) (τ b) := by
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  by_cases ha : x = τ a
  · subst ha; simp [Equiv.swap_apply_left]
  · by_cases hb : x = τ b
    · subst hb; simp [Equiv.swap_apply_right]
    · have ha' : τ.symm x ≠ a := fun h ↦ ha ((τ.apply_symm_apply x).symm.trans (congrArg τ h))
      have hb' : τ.symm x ≠ b := fun h ↦ hb ((τ.apply_symm_apply x).symm.trans (congrArg τ h))
      rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.swap_apply_of_ne_of_ne ha hb,
        τ.apply_symm_apply]

/-- Part (i) of Theorem `mainResultTriangle` (`main.tex:93, 201`): for every `n ≥ 2`, the
homomorphism `triangleToPerm n hn : Δ(2, n, n - 1) →* Equiv.Perm (Fin n)` is surjective. -/
theorem mainResultTriangle_i_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (triangleToPerm n hn) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let φ := triangleToPerm (m + 1) hn
  have htransp : permTransp (m + 1) hn ∈ φ.range :=
    ⟨triGen0 2 (m + 1) m, triangleToPerm_triGen0 (m + 1) hn⟩
  have hrot : finRotate (m + 1) ∈ φ.range := by
    rw [← permCycle_def]
    exact ⟨triGen1 2 (m + 1) m, triangleToPerm_triGen1 (m + 1) hn⟩
  have hadj : ∀ i : Fin m, Equiv.swap i.castSucc i.succ ∈ φ.range := by
    intro i
    let τ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ i.1
    have h0 : τ ⟨0, by omega⟩ = i.castSucc := by
      ext
      dsimp [τ]
      rw [finRotate_pow_val_aux]
      simp [Nat.mod_eq_of_lt (by omega : i.1 < m + 1)]
    have h1 : τ ⟨1, by omega⟩ = i.succ := by
      ext
      dsimp [τ]
      rw [finRotate_pow_val_aux, Nat.mod_eq_of_lt (by change 1 + i.1 < m + 1; omega)]
      simp [add_comm]
    have hconj : Equiv.swap i.castSucc i.succ = τ * permTransp (m + 1) hn * τ⁻¹ := by
      rw [← h0, ← h1, permTransp_def, perm_conj_swap]
    rw [hconj]
    exact φ.range.mul_mem (φ.range.mul_mem (φ.range.pow_mem hrot i.1) htransp)
      (φ.range.inv_mem (φ.range.pow_mem hrot i.1))
  have htop : (⊤ : Submonoid (Equiv.Perm (Fin (m + 1)))) ≤ φ.range.toSubmonoid := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hadj i
  intro σ
  exact htop (Submonoid.mem_top σ)

/-- At `n = 2`, `triangleToPerm 2 _` is an isomorphism `Δ(2, 2, 1) ≃* S_2` (`main.tex:93, 201`). -/
theorem mainResultTriangle_i_bijective_two :
    Function.Bijective (triangleToPerm 2 (by decide)) := by
  have : Finite (TauCeti.TriangleGroup 2 2 1) := TauCeti.TriangleGroup.finite_two_two 1 (by decide)
  refine (mainResultTriangle_i_surjective 2 (by decide)).bijective_of_nat_card_le ?_
  rw [TauCeti.TriangleGroup.natCard_two_two 1, Nat.card_perm, Nat.card_fin]
  decide

/-- At `n = 3`, `triangleToPerm 3 _` is an isomorphism `Δ(2, 3, 2) ≃* S_3` (`main.tex:93, 201`). -/
theorem mainResultTriangle_i_bijective_three :
    Function.Bijective (triangleToPerm 3 (by decide)) := by
  let e3 : TauCeti.TriangleGroup 2 3 2 ≃* TauCeti.TriangleGroup 2 2 3 :=
    TauCeti.TriangleGroup.swapYZ 2 3 2
  have : Finite (TauCeti.TriangleGroup 2 2 3) := TauCeti.TriangleGroup.finite_two_two 3 (by decide)
  have : Finite (TauCeti.TriangleGroup 2 3 2) := Finite.of_equiv _ e3.symm.toEquiv
  refine (mainResultTriangle_i_surjective 3 (by decide)).bijective_of_nat_card_le ?_
  rw [Nat.card_congr e3.toEquiv, TauCeti.TriangleGroup.natCard_two_two 3, Nat.card_perm,
    Nat.card_fin]
  decide

/-- At `n = 4`, `triangleToPerm 4 _` is an isomorphism `Δ(2, 4, 3) ≃* S_4` (`main.tex:93, 201`). -/
theorem mainResultTriangle_i_bijective_four :
    Function.Bijective (triangleToPerm 4 (by decide)) := by
  let e4 : TauCeti.TriangleGroup 2 4 3 ≃* TauCeti.TriangleGroup 2 3 4 :=
    TauCeti.TriangleGroup.swapYZ 2 4 3
  have : Finite (TauCeti.TriangleGroup 2 3 4) := TauCeti.TriangleGroup.finite_two_three_four
  have : Finite (TauCeti.TriangleGroup 2 4 3) := Finite.of_equiv _ e4.symm.toEquiv
  refine (mainResultTriangle_i_surjective 4 (by decide)).bijective_of_nat_card_le ?_
  rw [Nat.card_congr e4.toEquiv, TauCeti.TriangleGroup.natCard_two_three_four, Nat.card_perm,
    Nat.card_fin]
  decide

/-- For all `2 ≤ n < 5`, `triangleToPerm n hn2` is bijective (`main.tex:93, 201`). -/
theorem mainResultTriangle_i_bijective_of_lt_five {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n < 5) :
    Function.Bijective (triangleToPerm n hn2) := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · exact mainResultTriangle_i_bijective_two
  · exact mainResultTriangle_i_bijective_three
  · exact mainResultTriangle_i_bijective_four

/-- Explicit group isomorphism `Δ(2, n, n - 1) ≃* Equiv.Perm (Fin n)` induced by
`triangleToPerm n hn2` whenever `2 ≤ n < 5`. -/
noncomputable def triangleToPermEquivOfLtFive {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n < 5) :
    TauCeti.TriangleGroup 2 n (n - 1) ≃* Equiv.Perm (Fin n) :=
  MulEquiv.ofBijective (triangleToPerm n hn2) (mainResultTriangle_i_bijective_of_lt_five hn2 hn5)

theorem triangleToPermEquivOfLtFive_def {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n < 5) :
    triangleToPermEquivOfLtFive hn2 hn5 =
      MulEquiv.ofBijective (triangleToPerm n hn2)
        (mainResultTriangle_i_bijective_of_lt_five hn2 hn5) := by
  rfl

@[simp]
theorem triangleToPermEquivOfLtFive_apply {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n < 5)
    (g : TauCeti.TriangleGroup 2 n (n - 1)) :
    triangleToPermEquivOfLtFive hn2 hn5 g = triangleToPerm n hn2 g := by
  rfl

/-- Whenever `5 ≤ n`, the hyperbolic signature `(2, n, n - 1)` satisfies `1/2 + 1/n + 1/(n-1) < 1`,
so `Δ(2, n, n - 1)` is infinite (`main.tex:201`). -/
theorem infinite_triangleGroup_two_sub_one_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    Infinite (TauCeti.TriangleGroup 2 n (n - 1)) := by
  refine TauCeti.TriangleGroup.infinite_of_inv_add_inv_add_inv_lt_one
    (by omega) (by omega) (by omega) ?_
  have hn5 : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hm4 : (4 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 4 ≤ n - 1)
  have h1 : (n : ℚ)⁻¹ ≤ (5 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hn5
  have h2 : ((n - 1 : ℕ) : ℚ)⁻¹ ≤ (4 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hm4
  linarith

/-- Whenever `5 ≤ n`, `triangleToPerm n _` is not injective because its domain is infinite while
`Equiv.Perm (Fin n)` is finite (`main.tex:201`). -/
theorem mainResultTriangle_i_not_injective_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ Function.Injective (triangleToPerm n (by omega)) := by
  have hinf := infinite_triangleGroup_two_sub_one_of_five_le hn
  intro hinj
  have hfin : Finite (TauCeti.TriangleGroup 2 n (n - 1)) := Finite.of_injective _ hinj
  exact (not_finite_iff_infinite.mpr hinf) hfin

/-- Unified statement of Theorem `mainResultTriangle` (i) (`main.tex:93, 201`): `triangleToPerm`
is surjective for every `n ≥ 2`, an isomorphism when `n < 5`, and non-injective with infinite domain
when `n ≥ 5`. -/
theorem mainResultTriangle_i (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (triangleToPerm n hn) ∧
      (n < 5 → Function.Bijective (triangleToPerm n hn) ∧
        Nonempty (TauCeti.TriangleGroup 2 n (n - 1) ≃* Equiv.Perm (Fin n))) ∧
      (5 ≤ n → Infinite (TauCeti.TriangleGroup 2 n (n - 1)) ∧
        ¬ Function.Injective (triangleToPerm n hn)) :=
  ⟨mainResultTriangle_i_surjective n hn,
    fun hn5 ↦ ⟨mainResultTriangle_i_bijective_of_lt_five hn hn5,
      ⟨triangleToPermEquivOfLtFive hn hn5⟩⟩,
    fun hn5 ↦ ⟨infinite_triangleGroup_two_sub_one_of_five_le hn5,
      mainResultTriangle_i_not_injective_of_five_le hn5⟩⟩

/-! ### Case-1 counterexamples to literal `mainResultTriangle` (ii) (`main.tex:96, 202`) -/

private lemma not_isCyclic_perm_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCyclic (Equiv.Perm (Fin n)) := by
  intro _
  have hcomm : IsMulCommutative (Equiv.Perm (Fin n)) := inferInstance
  let a : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let b : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have h := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p ⟨0, by omega⟩).1) (hcomm.is_comm.comm a b)
  have hl : ((a * b) ⟨0, by omega⟩).1 = 1 := by
    have hb0 : b ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      dsimp [b]
      apply Equiv.swap_apply_of_ne_of_ne <;> intro heq <;>
        have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega
    rw [Equiv.Perm.mul_apply, hb0]
    simp [a, Equiv.swap_apply_left]
  have hr : ((b * a) ⟨0, by omega⟩).1 = 2 := by
    rw [Equiv.Perm.mul_apply]
    have ha0 : a ⟨0, by omega⟩ = ⟨1, by omega⟩ := by simp [a, Equiv.swap_apply_left]
    rw [ha0]
    simp [b, Equiv.swap_apply_left]
  omega

private lemma counterexample_top_of_three_le_lt_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n < 5) :
    let G : Subgroup (Equiv.Perm (Fin n)) := ⊤
    let Γ₀ := G.comap (triangleToPerm n (by omega))
    (∀ f : Γ₀ →* PSL(2, ℝ), ¬ Function.Injective f) ∧
      ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (Γ₀ ≃* Γ) := by
  dsimp only
  let Γ₀ := (⊤ : Subgroup (Equiv.Perm (Fin n))).comap (triangleToPerm n (by omega))
  have hcomap : Γ₀ = ⊤ := Subgroup.comap_top _
  let e : Γ₀ ≃* Equiv.Perm (Fin n) :=
    (MulEquiv.subgroupCongr hcomap).trans
      (Subgroup.topEquiv.trans (triangleToPermEquivOfLtFive (by omega) hn5))
  have : Finite Γ₀ := Finite.of_equiv _ e.symm.toEquiv
  have hnc : ¬ IsCyclic Γ₀ := fun _ ↦
    not_isCyclic_perm_of_three_le hn3 (isCyclic_of_surjective _ e.surjective)
  refine ⟨fun f ↦ no_injHom_to_psl2R_of_finite_not_isCyclic hnc f, ?_⟩
  rintro ⟨Γ, _, ⟨eΓ⟩⟩
  exact no_injHom_to_psl2R_of_finite_not_isCyclic hnc (Γ.subtype.comp eΓ.toMonoidHom)
    (Γ.subtype_injective.comp eΓ.injective)

/-- Case-1 counterexample to literal `mainResultTriangle` (ii) at `n = 3` (`main.tex:96, 202`):
for `G = ⊤ : Subgroup (Equiv.Perm (Fin 3))`, the preimage `G.comap (triangleToPerm 3 _) ≃* S_3`
is finite and non-cyclic, hence admits no injective homomorphism into `PSL(2, ℝ)` and cannot be
realized as a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem mainResultTriangle_ii_counterexample_three :
    let G : Subgroup (Equiv.Perm (Fin 3)) := ⊤
    let Γ₀ := G.comap (triangleToPerm 3 (by decide))
    (∀ f : Γ₀ →* PSL(2, ℝ), ¬ Function.Injective f) ∧
      ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (Γ₀ ≃* Γ) :=
  counterexample_top_of_three_le_lt_five (n := 3) (by decide) (by decide)

/-- Case-1 counterexample to literal `mainResultTriangle` (ii) at `n = 4` (`main.tex:96, 202`):
for `G = ⊤ : Subgroup (Equiv.Perm (Fin 4))`, the preimage `G.comap (triangleToPerm 4 _) ≃* S_4`
is finite and non-cyclic, hence admits no injective homomorphism into `PSL(2, ℝ)` and cannot be
realized as a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem mainResultTriangle_ii_counterexample_four :
    let G : Subgroup (Equiv.Perm (Fin 4)) := ⊤
    let Γ₀ := G.comap (triangleToPerm 4 (by decide))
    (∀ f : Γ₀ →* PSL(2, ℝ), ¬ Function.Injective f) ∧
      ¬ ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (Γ₀ ≃* Γ) :=
  counterexample_top_of_three_le_lt_five (n := 4) (by decide) (by decide)

/-- Literal refutation of `mainResultTriangle` (ii) (`main.tex:96, 202`): it does not hold
universally for all `n ≥ 2` and `G ≤ S_n` that `G.comap (triangleToPerm n hn)` is isomorphic to
a Fuchsian subgroup of `PSL(2, ℝ)`. -/
theorem mainResultTriangle_ii_literal_false :
    ¬ (∀ (n : ℕ) (hn : 2 ≤ n) (G : Subgroup (Equiv.Perm (Fin n))),
      ∃ Γ : Subgroup PSL(2, ℝ), IsFuchsian Γ ∧ Nonempty (G.comap (triangleToPerm n hn) ≃* Γ)) :=
  fun h ↦ mainResultTriangle_ii_counterexample_three.2 (h 3 (by decide) ⊤)

/-! ### Sharp repaired `mainResultTriangle` (ii)–(iii) (`main.tex:96-99, 202-211`) -/

theorem triangle_comap_map_le {n : ℕ} (hn : 2 ≤ n) {Δ_PSL : Subgroup PSL(2, ℝ)}
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL) (G : Subgroup (Equiv.Perm (Fin n))) :
    (G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom) ≤ Δ_PSL := by
  rintro _ ⟨t, _, rfl⟩
  exact (e t).2

theorem triangle_ker_map_le {n : ℕ} (hn : 2 ≤ n) {Δ_PSL : Subgroup PSL(2, ℝ)}
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL) (G : Subgroup (Equiv.Perm (Fin n))) :
    (triangleToPerm n hn).ker.map (Δ_PSL.subtype.comp e.toMonoidHom) ≤
      (G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom) :=
  Subgroup.map_mono fun t ht ↦ by
    simpa only [Subgroup.mem_comap, MonoidHom.mem_ker.mp ht] using G.one_mem

/-- Restriction `φ|_Γ : Γ →* G` of `triangleToPerm n hn` along `e : Δ(2, n, n - 1) ≃* Δ_PSL`
(`main.tex:203`). -/
noncomputable def triangleRestrictedHom {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom) →* G where
  toFun γ :=
    ⟨triangleToPerm n hn (e.symm ⟨γ.1, triangle_comap_map_le hn e G γ.2⟩), by
      obtain ⟨t, ht, hteq⟩ := γ.2
      have heq : (⟨γ.1, triangle_comap_map_le hn e G γ.2⟩ : Δ_PSL) = e t := Subtype.ext hteq.symm
      rw [heq, e.symm_apply_apply]
      exact ht⟩
  map_one' := by
    apply Subtype.ext
    have h1 : (⟨((1 : (G.comap (triangleToPerm n hn)).map
        (Δ_PSL.subtype.comp e.toMonoidHom)) : PSL(2, ℝ)),
        triangle_comap_map_le hn e G (OneMemClass.one_mem _)⟩ : Δ_PSL) = 1 :=
      Subtype.ext rfl
    change triangleToPerm n hn (e.symm _) = (1 : Equiv.Perm (Fin n))
    rw [h1, map_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    have hmul : (⟨((a * b : (G.comap (triangleToPerm n hn)).map
        (Δ_PSL.subtype.comp e.toMonoidHom)) : PSL(2, ℝ)),
        triangle_comap_map_le hn e G (a * b).2⟩ : Δ_PSL) =
        ⟨a.1, triangle_comap_map_le hn e G a.2⟩ *
          ⟨b.1, triangle_comap_map_le hn e G b.2⟩ :=
      Subtype.ext rfl
    change triangleToPerm n hn (e.symm _) =
      triangleToPerm n hn (e.symm ⟨a.1, triangle_comap_map_le hn e G a.2⟩) *
        triangleToPerm n hn (e.symm ⟨b.1, triangle_comap_map_le hn e G b.2⟩)
    rw [hmul, map_mul, map_mul]

theorem coe_triangleRestrictedHom_apply {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (γ : (G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom)) :
    (triangleRestrictedHom hn e G γ : Equiv.Perm (Fin n)) =
      triangleToPerm n hn (e.symm ⟨γ.1, triangle_comap_map_le hn e G γ.2⟩) := by
  rfl

theorem triangleRestrictedHom_surjective {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    Function.Surjective (triangleRestrictedHom hn e G) := by
  intro g
  obtain ⟨t, ht⟩ := mainResultTriangle_i_surjective n hn g.1
  have htG : t ∈ G.comap (triangleToPerm n hn) := by
    rw [Subgroup.mem_comap, ht]
    exact g.2
  let ι := Δ_PSL.subtype.comp e.toMonoidHom
  refine ⟨⟨ι t, Subgroup.mem_map_of_mem ι htG⟩, ?_⟩
  apply Subtype.ext
  rw [coe_triangleRestrictedHom_apply]
  have heq : (⟨ι t, triangle_comap_map_le hn e G (Subgroup.mem_map_of_mem ι htG)⟩ : Δ_PSL) =
      e t := Subtype.ext rfl
  rw [heq, e.symm_apply_apply, ht]

theorem triangleRestrictedHom_ker {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    ((triangleToPerm n hn).ker.map (Δ_PSL.subtype.comp e.toMonoidHom)).subgroupOf
        ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom)) =
      (triangleRestrictedHom hn e G).ker := by
  ext γ
  constructor
  · rintro ⟨t, ht, hteq⟩
    have heq : (⟨γ.1, triangle_comap_map_le hn e G γ.2⟩ : Δ_PSL) = e t := Subtype.ext hteq.symm
    rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_triangleRestrictedHom_apply, OneMemClass.coe_one,
      heq, e.symm_apply_apply]
    exact MonoidHom.mem_ker.mp ht
  · intro hker
    have h1 : triangleToPerm n hn (e.symm ⟨γ.1, triangle_comap_map_le hn e G γ.2⟩) = 1 := by
      have hval := congrArg Subtype.val (MonoidHom.mem_ker.mp hker)
      rw [coe_triangleRestrictedHom_apply, OneMemClass.coe_one] at hval
      exact hval
    refine ⟨e.symm ⟨γ.1, triangle_comap_map_le hn e G γ.2⟩, MonoidHom.mem_ker.mpr h1, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ.1, triangle_comap_map_le hn e G γ.2⟩)

theorem normal_triangleSubgroupOf {n : ℕ} (hn : 2 ≤ n) {Δ_PSL : Subgroup PSL(2, ℝ)}
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (((triangleToPerm n hn).ker.map (Δ_PSL.subtype.comp e.toMonoidHom)).subgroupOf
      ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom))).Normal := by
  rw [triangleRestrictedHom_ker hn e G]
  infer_instance

scoped instance instNormal_triangleSubgroupOf {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (((triangleToPerm n hn).ker.map (Δ_PSL.subtype.comp e.toMonoidHom)).subgroupOf
      ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom))).Normal :=
  normal_triangleSubgroupOf hn e G

/-- Quotient isomorphism `G ≃* Γ ⧸ Γ'.subgroupOf Γ` obtained via the First Isomorphism Theorem on
the restriction `φ|_Γ : Γ →* G` (`main.tex:203-205`). -/
noncomputable def triangleMonodromyQuotientEquiv {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    let ι : TauCeti.TriangleGroup 2 n (n - 1) →* PSL(2, ℝ) := Δ_PSL.subtype.comp e.toMonoidHom
    let Γ : Subgroup PSL(2, ℝ) := (G.comap (triangleToPerm n hn)).map ι
    let Γ' : Subgroup PSL(2, ℝ) := (triangleToPerm n hn).ker.map ι
    G ≃* Γ ⧸ Γ'.subgroupOf Γ :=
  (QuotientGroup.quotientKerEquivOfSurjective (triangleRestrictedHom hn e G)
    (triangleRestrictedHom_surjective hn e G)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (triangleRestrictedHom_ker hn e G).symm)

theorem triangleMonodromyQuotientEquiv_def {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    triangleMonodromyQuotientEquiv hn e G =
      (QuotientGroup.quotientKerEquivOfSurjective (triangleRestrictedHom hn e G)
        (triangleRestrictedHom_surjective hn e G)).symm.trans
        (QuotientGroup.quotientMulEquivOfEq (triangleRestrictedHom_ker hn e G).symm) := by
  rfl

/-- Explicit monodromy isomorphism `G ≃* Mon(π)` for a Fuchsian realization
`e : Δ(2, n, n - 1) ≃* Δ_PSL`, combining `triangleMonodromyQuotientEquiv` with Corollary
`normalIntersection` (`main.tex:98, 203-210`). -/
noncomputable def triangleMonodromyEquiv {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (hΔ : IsFuchsian Δ_PSL)
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (x₀ : orbitRel.Quotient
      ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom))
      (TauCeti.freeLocus
        ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom)) ℍ)) :
    G ≃* ((isCoveringMap_freeQuotientProj (IsFuchsian.mono (triangle_comap_map_le hn e G) hΔ)
      (triangle_ker_map_le hn e G)).monodromyPerm x₀).range :=
  (triangleMonodromyQuotientEquiv hn e G).trans
    (normalIntersection (IsFuchsian.mono (triangle_comap_map_le hn e G) hΔ)
      (triangle_ker_map_le hn e G) x₀)

theorem triangleMonodromyEquiv_def {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (hΔ : IsFuchsian Δ_PSL)
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n)))
    (x₀ : orbitRel.Quotient
      ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom))
      (TauCeti.freeLocus
        ((G.comap (triangleToPerm n hn)).map (Δ_PSL.subtype.comp e.toMonoidHom)) ℍ)) :
    triangleMonodromyEquiv hn hΔ e G x₀ =
      (triangleMonodromyQuotientEquiv hn e G).trans
        (normalIntersection (IsFuchsian.mono (triangle_comap_map_le hn e G) hΔ)
          (triangle_ker_map_le hn e G) x₀) := by
  rfl

/-- General monodromy realization from any Fuchsian realization `e : Δ(2, n, n - 1) ≃* Δ_PSL`
and any subgroup `G ≤ S_n` (`main.tex:96-99, 202-211`). -/
theorem monodromy_of_triangleGroup_hom {n : ℕ} (hn : 2 ≤ n)
    {Δ_PSL : Subgroup PSL(2, ℝ)} (hΔ : IsFuchsian Δ_PSL)
    (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    let ι : TauCeti.TriangleGroup 2 n (n - 1) →* PSL(2, ℝ) := Δ_PSL.subtype.comp e.toMonoidHom
    let Γ : Subgroup PSL(2, ℝ) := (G.comap (triangleToPerm n hn)).map ι
    let Γ' : Subgroup PSL(2, ℝ) := (triangleToPerm n hn).ker.map ι
    Γ ≤ Δ_PSL ∧ Γ' ≤ Γ ∧ IsFuchsian Γ ∧ IsFuchsian Γ' ∧
      (Γ'.subgroupOf Γ).Normal ∧ Nonempty (G ≃* Γ ⧸ Γ'.subgroupOf Γ) ∧
      ∀ (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ)
        (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)),
        Nonempty (G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range) :=
  ⟨triangle_comap_map_le hn e G, triangle_ker_map_le hn e G,
    IsFuchsian.mono (triangle_comap_map_le hn e G) hΔ,
    IsFuchsian.mono (triangle_ker_map_le hn e G)
      (IsFuchsian.mono (triangle_comap_map_le hn e G) hΔ),
    normal_triangleSubgroupOf hn e G, ⟨triangleMonodromyQuotientEquiv hn e G⟩,
    fun _ _ x₀ ↦ ⟨triangleMonodromyEquiv hn hΔ e G x₀⟩⟩

/-- Sharp repaired `mainResultTriangle` (ii)–(iii) for `n ≥ 5`: realized inside the hyperbolic
Fuchsian triangle group `Δ(2, n, n - 1) ≤ PSL(2, ℝ)` (`main.tex:96-99, 202-211`). -/
theorem mainResultTriangle_repaired_of_five_le {n : ℕ} (hn : 5 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ (Δ_PSL : Subgroup PSL(2, ℝ)) (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL),
      let ι : TauCeti.TriangleGroup 2 n (n - 1) →* PSL(2, ℝ) := Δ_PSL.subtype.comp e.toMonoidHom
      let Γ : Subgroup PSL(2, ℝ) := (G.comap (triangleToPerm n (by omega))).map ι
      let Γ' : Subgroup PSL(2, ℝ) := (triangleToPerm n (by omega)).ker.map ι
      IsFuchsian Δ_PSL ∧ Infinite Δ_PSL ∧ Γ ≤ Δ_PSL ∧ Γ' ≤ Γ ∧ IsFuchsian Γ ∧
        IsFuchsian Γ' ∧ (Γ'.subgroupOf Γ).Normal ∧ Nonempty (G ≃* Γ ⧸ Γ'.subgroupOf Γ) ∧
        ∀ (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ)
          (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)),
          Nonempty (G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range) := by
  have hhyp : (2 : ℝ)⁻¹ + (n : ℝ)⁻¹ + ((n - 1 : ℕ) : ℝ)⁻¹ < 1 := by
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hm4 : (4 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n - 1)
    have h1 : (n : ℝ)⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn5
    have h2 : ((n - 1 : ℕ) : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm4
    linarith
  obtain ⟨Δ_PSL, e, hΔ⟩ := exists_fuchsian_triangleGroup_of_hyperbolic_params
    (m := 2) (n := n) (k := n - 1) (by omega) (by omega) (by omega) hhyp
  have hinf : Infinite Δ_PSL :=
    Equiv.infinite_iff e.toEquiv |>.mp (infinite_triangleGroup_two_sub_one_of_five_le hn)
  exact ⟨Δ_PSL, e, hΔ, hinf, monodromy_of_triangleGroup_hom (by omega) hΔ e G⟩

/-- Sharp repaired `mainResultTriangle` (ii)–(iii) for `n = 2`: realized inside a cyclic order-2
Fuchsian realization of `Δ(2, 2, 1) ≤ PSL(2, ℝ)` (`main.tex:96-99, 202-211`). -/
theorem mainResultTriangle_repaired_two (G : Subgroup (Equiv.Perm (Fin 2))) :
    ∃ (Δ_PSL : Subgroup PSL(2, ℝ)) (e : TauCeti.TriangleGroup 2 2 (2 - 1) ≃* Δ_PSL),
      let ι : TauCeti.TriangleGroup 2 2 (2 - 1) →* PSL(2, ℝ) := Δ_PSL.subtype.comp e.toMonoidHom
      let Γ : Subgroup PSL(2, ℝ) := (G.comap (triangleToPerm 2 (by decide))).map ι
      let Γ' : Subgroup PSL(2, ℝ) := (triangleToPerm 2 (by decide)).ker.map ι
      IsFuchsian Δ_PSL ∧ Finite Δ_PSL ∧ IsCyclic Δ_PSL ∧ Γ ≤ Δ_PSL ∧ Γ' ≤ Γ ∧ IsFuchsian Γ ∧
        IsFuchsian Γ' ∧ (Γ'.subgroupOf Γ).Normal ∧ Nonempty (G ≃* Γ ⧸ Γ'.subgroupOf Γ) ∧
        ∀ (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ)
          (x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ)),
          Nonempty (G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range) := by
  obtain ⟨Δ_PSL, hΔ, ⟨e⟩⟩ := triangleFuchsian_of_eq_one (m := 2) (n := 2) (k := 1)
    (Or.inr (Or.inr rfl))
  have : Finite (TauCeti.TriangleGroup 2 2 1) := TauCeti.TriangleGroup.finite_two_two 1 (by decide)
  have hfin : Finite Δ_PSL := Finite.of_equiv _ e.toEquiv
  exact ⟨Δ_PSL, e, hΔ, hfin, finite_subgroup_psl2R_isCyclic Δ_PSL,
    monodromy_of_triangleGroup_hom (n := 2) (by decide) hΔ e G⟩

/-- Unified sharp repair of `mainResultTriangle` (ii)–(iii) across all Fuchsian degrees
`n = 2 ∨ 5 ≤ n` (`main.tex:96-99, 202-211`). -/
theorem mainResultTriangle_repaired {n : ℕ} (hn : n = 2 ∨ 5 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ (Δ_PSL : Subgroup PSL(2, ℝ)) (e : TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL),
      let ι : TauCeti.TriangleGroup 2 n (n - 1) →* PSL(2, ℝ) := Δ_PSL.subtype.comp e.toMonoidHom
      let Γ : Subgroup PSL(2, ℝ) := (G.comap (triangleToPerm n (by omega))).map ι
      let Γ' : Subgroup PSL(2, ℝ) := (triangleToPerm n (by omega)).ker.map ι
      ∃ (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ),
        IsFuchsian Δ_PSL ∧ Γ ≤ Δ_PSL ∧ IsFuchsian Γ' ∧ (Γ'.subgroupOf Γ).Normal ∧
          Nonempty (G ≃* Γ ⧸ Γ'.subgroupOf Γ) ∧
          ∀ x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ),
            Nonempty (G ≃* ((isCoveringMap_freeQuotientProj hΓ hle).monodromyPerm x₀).range) := by
  rcases hn with rfl | hn5
  · obtain ⟨Δ_PSL, e, hΔ, _, _, hle_Δ, hle, hΓ, hΓ', hnorm, hQ, hmon⟩ :=
      mainResultTriangle_repaired_two G
    exact ⟨Δ_PSL, e, hle, hΓ, hΔ, hle_Δ, hΓ', hnorm, hQ, hmon hle hΓ⟩
  · obtain ⟨Δ_PSL, e, hΔ, _, hle_Δ, hle, hΓ, hΓ', hnorm, hQ, hmon⟩ :=
      mainResultTriangle_repaired_of_five_le hn5 G
    exact ⟨Δ_PSL, e, hle, hΓ, hΔ, hle_Δ, hΓ', hnorm, hQ, hmon hle hΓ⟩

/-! ### Cayley realization of all finite groups (`main.tex:103`) -/

/-- Explicit Cayley embedding of any finite group `G` into `Equiv.Perm (Fin (max (Nat.card G) 5))`
via the left-regular action, `Finite.equivFin G`, and `Equiv.Perm.viaEmbeddingHom` along
`Fin.castLEEmb` (`main.tex:103`). -/
noncomputable def cayleyPermFinHom (G : Type*) [Group G] [Finite G] :
    G →* Equiv.Perm (Fin (max (Nat.card G) 5)) :=
  (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (le_max_left (Nat.card G) 5))).comp
    ((Finite.equivFin G).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G))

theorem cayleyPermFinHom_def (G : Type*) [Group G] [Finite G] :
    cayleyPermFinHom G =
      (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (le_max_left (Nat.card G) 5))).comp
        ((Finite.equivFin G).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)) := by
  rfl

theorem cayleyPermFinHom_injective (G : Type*) [Group G] [Finite G] :
    Function.Injective (cayleyPermFinHom G) := by
  rw [cayleyPermFinHom_def]
  exact (Equiv.Perm.viaEmbeddingHom_injective _).comp
    ((Finite.equivFin G).permCongrHom.injective.comp MulAction.toPerm_injective)

/-- **Greenberg's monodromy realization theorem via triangle groups** (`main.tex:103, 192-211`):
for every finite group `G`, setting `n = max (Nat.card G) 5` (`5 ≤ n`), `G` embeds by Cayley's
theorem into `Equiv.Perm (Fin n)` and is realized as the monodromy group of the unbranched
covering `freeQuotientProj : Γ' \ freeLocus Γ ℍ → Γ \ freeLocus Γ ℍ` for Fuchsian subgroups
`Γ' ≤ Γ ≤ Δ_PSL` inside a hyperbolic Fuchsian realization `Δ_PSL` of `Δ(2, n, n - 1)`. -/
theorem greenberg_via_triangleGroup (G : Type*) [Group G] [Finite G] :
    let n : ℕ := max (Nat.card G) 5
    ∃ (Δ_PSL : Subgroup PSL(2, ℝ)) (Γ' Γ : Subgroup PSL(2, ℝ))
      (hle : Γ' ≤ Γ) (hΓ : IsFuchsian Γ),
      IsFuchsian Δ_PSL ∧ Nonempty (TauCeti.TriangleGroup 2 n (n - 1) ≃* Δ_PSL) ∧
        Γ ≤ Δ_PSL ∧ (Γ'.subgroupOf Γ).Normal ∧ IsFuchsian Γ' ∧
        (∀ [(Γ'.subgroupOf Γ).Normal], Nonempty (G ≃* Γ ⧸ Γ'.subgroupOf Γ)) ∧
        ∀ x₀ : orbitRel.Quotient Γ (TauCeti.freeLocus Γ ℍ),
          let hcov := isCoveringMap_freeQuotientProj hΓ hle
          Nonempty (G ≃* (hcov.monodromyPerm x₀).range) := by
  let n : ℕ := max (Nat.card G) 5
  have hn5 : 5 ≤ n := le_max_right (Nat.card G) 5
  let φ_G : G →* Equiv.Perm (Fin n) := cayleyPermFinHom G
  have eG : G ≃* φ_G.range := MonoidHom.ofInjective (cayleyPermFinHom_injective G)
  obtain ⟨Δ_PSL, e, hΔ, _, hle_Δ, hle, hΓ, hΓ', hnorm, ⟨eQ⟩, hmon⟩ :=
    mainResultTriangle_repaired_of_five_le hn5 φ_G.range
  refine ⟨Δ_PSL, _, _, hle, hΓ, hΔ, ⟨e⟩, hle_Δ, hnorm, hΓ', ?_, fun x₀ ↦ ?_⟩
  · intro _; exact ⟨eG.trans (eQ.trans (QuotientGroup.quotientMulEquivOfEq rfl))⟩
  · obtain ⟨eM⟩ := hmon hle hΓ x₀; exact ⟨eG.trans eM⟩

/-! ### Presentation Remark (`main.tex:213-215`) -/

/-- Free-group homomorphism `F₂ →* S_n` matching `triangleToPerm n hn` along
`TauCeti.TriangleGroup.equivTwoGenerator` (sending `of 0 ↦ (1 2)` and `of 1 ↦ (1 2 ... n)⁻¹`,
corresponding to `x = γ₀⁻¹ = γ₀` and `y = γ₁⁻¹`). -/
def triangleFreeLift (n : ℕ) (hn : 2 ≤ n) : FreeGroup (Fin 2) →* Equiv.Perm (Fin n) :=
  FreeGroup.lift ![permTransp n hn, (permCycle n)⁻¹]

theorem triangleFreeLift_def (n : ℕ) (hn : 2 ≤ n) :
    triangleFreeLift n hn = FreeGroup.lift ![permTransp n hn, (permCycle n)⁻¹] := by
  rfl

private lemma triangleFreeLift_eq_comp_mk (n : ℕ) (hn : 2 ≤ n) :
    triangleFreeLift n hn =
      ((triangleToPerm n hn).comp
        TauCeti.TriangleGroup.equivTwoGenerator.symm.toMonoidHom).comp
        (PresentedGroup.mk (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))) := by
  apply FreeGroup.ext_hom
  intro j
  fin_cases j
  · simp only [triangleFreeLift_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      FreeGroup.lift_apply_of]
    change permTransp n hn =
      triangleToPerm n hn (TauCeti.TriangleGroup.equivTwoGenerator.symm (PresentedGroup.of 0))
    rw [TauCeti.TriangleGroup.equivTwoGenerator_symm_of_zero]
    have h : (triGen0 2 n (n - 1))⁻¹ = TauCeti.TriangleGroup.x 2 n (n - 1) := by
      rw [triGen0_def, inv_inv]
    rw [← h, map_inv, triangleToPerm_triGen0, permTransp_def, Equiv.swap_inv]
  · simp only [triangleFreeLift_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      FreeGroup.lift_apply_of]
    change (permCycle n)⁻¹ =
      triangleToPerm n hn (TauCeti.TriangleGroup.equivTwoGenerator.symm (PresentedGroup.of 1))
    rw [TauCeti.TriangleGroup.equivTwoGenerator_symm_of_one]
    have h : (triGen1 2 n (n - 1))⁻¹ = TauCeti.TriangleGroup.y 2 n (n - 1) := by
      rw [triGen1_def, inv_inv]
    rw [← h, map_inv, triangleToPerm_triGen1]

/-- The two-generator triangle relators `N = ⟨⟨of 0 ^ 2, of 1 ^ n, (of 1 * of 0) ^ (n - 1)⟩⟩` lie
in `K = (triangleFreeLift n hn).ker` (`main.tex:213-215`). -/
theorem normalClosure_twoGeneratorTriangleRelators_le_ker_triangleFreeLift
    (n : ℕ) (hn : 2 ≤ n) :
    Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1)) ≤
      (triangleFreeLift n hn).ker := by
  intro r hr
  rw [MonoidHom.mem_ker, triangleFreeLift_eq_comp_mk, MonoidHom.comp_apply,
    PresentedGroup.mk_eq_one_iff.mpr hr, map_one]

/-- Surjectivity of `triangleFreeLift n hn : FreeGroup (Fin 2) →* Equiv.Perm (Fin n)`. -/
theorem triangleFreeLift_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (triangleFreeLift n hn) := by
  intro σ
  obtain ⟨g, hg⟩ := mainResultTriangle_i_surjective n hn σ
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective
    (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
    (TauCeti.TriangleGroup.equivTwoGenerator g)
  refine ⟨w, ?_⟩
  rw [triangleFreeLift_eq_comp_mk, MonoidHom.comp_apply, hw, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hg]

private lemma triangleToPerm_eq_comp_proj_equivTwoGen (n : ℕ) (hn : 2 ≤ n) :
    let N : Subgroup (FreeGroup (Fin 2)) :=
      Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
    let K : Subgroup (FreeGroup (Fin 2)) := (triangleFreeLift n hn).ker
    let hNK := normalClosure_twoGeneratorTriangleRelators_le_ker_triangleFreeLift n hn
    let proj : FreeGroup (Fin 2) ⧸ N →* FreeGroup (Fin 2) ⧸ K :=
      QuotientGroup.map N K (MonoidHom.id _) (by simpa [Subgroup.comap_id] using hNK)
    let eK : FreeGroup (Fin 2) ⧸ K ≃* Equiv.Perm (Fin n) :=
      QuotientGroup.quotientKerEquivOfSurjective (triangleFreeLift n hn)
        (triangleFreeLift_surjective n hn)
    let e2 : TauCeti.TriangleGroup 2 n (n - 1) ≃* FreeGroup (Fin 2) ⧸ N :=
      TauCeti.TriangleGroup.equivTwoGenerator
    triangleToPerm n hn = (eK.toMonoidHom.comp proj).comp e2.toMonoidHom := by
  intro N K hNK proj eK e2
  apply MonoidHom.ext
  intro g
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective
    (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
    (TauCeti.TriangleGroup.equivTwoGenerator g)
  have he2 : e2.toMonoidHom g = QuotientGroup.mk w := hw.symm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he2]
  have hright : eK.toMonoidHom (proj (QuotientGroup.mk w)) = triangleFreeLift n hn w := rfl
  rw [hright, triangleFreeLift_eq_comp_mk, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hw, MulEquiv.symm_apply_apply]

/-- **Presentation Remark (`main.tex:213-215`)**: `triangleToPerm n hn` factors along
`TauCeti.TriangleGroup.equivTwoGenerator` through the canonical quotient projection
`F₂ / N →* F₂ / K`, where `N` is the normal closure of `twoGeneratorTriangleRelators 2 n (n - 1)`
and `K = (triangleFreeLift n hn).ker`, with `N ≤ K` and `F₂ / K ≃* Equiv.Perm (Fin n)`. -/
theorem triangleToPerm_quotient_factor (n : ℕ) (hn : 2 ≤ n) :
    let N : Subgroup (FreeGroup (Fin 2)) :=
      Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
    let K : Subgroup (FreeGroup (Fin 2)) := (triangleFreeLift n hn).ker
    let e2 : TauCeti.TriangleGroup 2 n (n - 1) ≃* FreeGroup (Fin 2) ⧸ N :=
      TauCeti.TriangleGroup.equivTwoGenerator
    N ≤ K ∧ Nonempty (FreeGroup (Fin 2) ⧸ K ≃* Equiv.Perm (Fin n)) ∧
      ∃ (proj : FreeGroup (Fin 2) ⧸ N →* FreeGroup (Fin 2) ⧸ K)
        (eK : FreeGroup (Fin 2) ⧸ K ≃* Equiv.Perm (Fin n)),
        proj = QuotientGroup.map N K (MonoidHom.id _)
          (by simpa [Subgroup.comap_id] using
            normalClosure_twoGeneratorTriangleRelators_le_ker_triangleFreeLift n hn) ∧
          triangleToPerm n hn = (eK.toMonoidHom.comp proj).comp e2.toMonoidHom := by
  let N : Subgroup (FreeGroup (Fin 2)) :=
    Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
  let K : Subgroup (FreeGroup (Fin 2)) := (triangleFreeLift n hn).ker
  have hNK := normalClosure_twoGeneratorTriangleRelators_le_ker_triangleFreeLift n hn
  let proj : FreeGroup (Fin 2) ⧸ N →* FreeGroup (Fin 2) ⧸ K :=
    QuotientGroup.map N K (MonoidHom.id _) (by simpa [Subgroup.comap_id] using hNK)
  let eK : FreeGroup (Fin 2) ⧸ K ≃* Equiv.Perm (Fin n) :=
    QuotientGroup.quotientKerEquivOfSurjective (triangleFreeLift n hn)
      (triangleFreeLift_surjective n hn)
  exact ⟨hNK, ⟨eK⟩, proj, eK, rfl, triangleToPerm_eq_comp_proj_equivTwoGen n hn⟩

/-- Explicit kernel isomorphism `(triangleToPerm n hn).ker ≃* K ⧸ N.subgroupOf K`
(`main.tex:214-215`), where `N` is the normal closure of `twoGeneratorTriangleRelators 2 n (n - 1)`
and `K = (triangleFreeLift n hn).ker`. -/
noncomputable def ker_triangleToPerm_equiv (n : ℕ) (hn : 2 ≤ n) :
    let N : Subgroup (FreeGroup (Fin 2)) :=
      Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
    let K : Subgroup (FreeGroup (Fin 2)) := (triangleFreeLift n hn).ker
    (triangleToPerm n hn).ker ≃* K ⧸ N.subgroupOf K :=
  let N : Subgroup (FreeGroup (Fin 2)) :=
    Subgroup.normalClosure (TauCeti.twoGeneratorTriangleRelators 2 n (n - 1))
  let K : Subgroup (FreeGroup (Fin 2)) := (triangleFreeLift n hn).ker
  let hNK := normalClosure_twoGeneratorTriangleRelators_le_ker_triangleFreeLift n hn
  let proj : FreeGroup (Fin 2) ⧸ N →* FreeGroup (Fin 2) ⧸ K :=
    QuotientGroup.map N K (MonoidHom.id _) (by simpa [Subgroup.comap_id] using hNK)
  let eK : FreeGroup (Fin 2) ⧸ K ≃* Equiv.Perm (Fin n) :=
    QuotientGroup.quotientKerEquivOfSurjective (triangleFreeLift n hn)
      (triangleFreeLift_surjective n hn)
  let e2 : TauCeti.TriangleGroup 2 n (n - 1) ≃* FreeGroup (Fin 2) ⧸ N :=
    TauCeti.TriangleGroup.equivTwoGenerator
  have hfac : triangleToPerm n hn = (eK.toMonoidHom.comp proj).comp e2.toMonoidHom :=
    triangleToPerm_eq_comp_proj_equivTwoGen n hn
  have hker_map : proj.ker = K.map (QuotientGroup.mk' N) := by
    simpa [Subgroup.comap_id] using QuotientGroup.ker_map N K (MonoidHom.id _)
      (by simpa [Subgroup.comap_id] using hNK)
  have hker_e2 : (triangleToPerm n hn).ker.map e2.toMonoidHom = proj.ker := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      have h0 := DFunLike.congr_fun hfac g
      rw [MonoidHom.mem_ker.mp hg, MonoidHom.comp_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom] at h0
      exact MonoidHom.mem_ker.mpr (eK.injective (by simpa using h0.symm))
    · intro hy
      refine ⟨e2.symm y, ?_, by simp⟩
      change triangleToPerm n hn (e2.symm y) = 1
      have h0 := DFunLike.congr_fun hfac (e2.symm y)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        MonoidHom.mem_ker.mp hy, map_one] at h0
      exact h0
  let qK : K →* FreeGroup (Fin 2) ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hrange : qK.range = proj.ker := by
    rw [hker_map, MonoidHom.range_comp, Subgroup.range_subtype]
  have hker_res : qK.ker = N.subgroupOf K := by
    ext w
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← MonoidHom.mem_ker, QuotientGroup.ker_mk', Subgroup.mem_subgroupOf]
  let e1 : (triangleToPerm n hn).ker ≃* proj.ker :=
    (Subgroup.equivMapOfInjective (triangleToPerm n hn).ker e2.toMonoidHom e2.injective).trans
      (MulEquiv.subgroupCongr hker_e2)
  let eQ : K ⧸ N.subgroupOf K ≃* proj.ker :=
    (QuotientGroup.quotientMulEquivOfEq hker_res.symm).trans
      ((QuotientGroup.quotientKerEquivRange qK).trans (MulEquiv.subgroupCongr hrange))
  e1.trans eQ.symm

end Papers.arxiv_2103_10407
