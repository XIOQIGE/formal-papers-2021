module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Papers.arxiv_2101_03333.NormalHomSubgroup

/-!
# Normal Hom-Subgroup Counterexamples, Kernels, and Functoriality

Formalization of the remaining portions of Section 3.1 of Basdouri, Chouaibi, Makhlouf, and
Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 1897–2058), including explicit counterexamples
for regularity and twist-surjectivity hypotheses alongside abelian, product, kernel, twist-kernel,
direct-image, and inverse-image normality results.

## Main declarations

- `ShiftPermHomGroup`, `ab2CounterSubgroup_conj_mem_not_isNormal`,
  `centralizerCounter_not_homSubgroup`, `normalizerCounter_not_homSubgroup`,
  `infinitePermNormalizerSet_not_inv_closed`: counterexamples showing why `α(H) = H` and two-sided
  inversion symmetry are necessary for `\label{AB2}`, centralizers, and normalizers.
- `HomSubgroup.isNormal_of_isCommHomGroup`, `HomSubgroup.fstFactor`,
  `HomSubgroup.fstFactor_isNormal`, `HomGroupHom.toCompatMonoidHom`, `HomGroupHom.ker`,
  `HomGroupHom.ker_isNormal`: normality in abelian Hom-groups, direct products, and kernels.
- `HomGroup.twistHom`, `HomGroup.kerTwist`, `TwistHomGroup.kerTwist_isNormal`,
  `nonNormalKerTwist_not_isNormal`: `Ker(α)` (`\label{simplealpha}`) and a non-regular
  counterexample.
- `HomSubgroup.map`, `HomGroupHom.range`, `HomSubgroup.mapRange_isNormal`,
  `HomSubgroup.comap_isNormal`, `HomSubgroup.comapRange_isNormal` (`\label{salpha}`).

## Source correspondence

- Section 3.1 (lines 1897–2058): `\label{AB2}` counterexample, `C_G(H)` / `N_G(H)` counterexamples,
  `HomSubgroup.isNormal_of_isCommHomGroup`, `HomSubgroup.fstFactor_isNormal`,
  `HomGroupHom.ker_isNormal`, `HomGroup.kerTwist` (`\label{simplealpha}`),
  `HomSubgroup.mapRange_isNormal`, and `HomSubgroup.comapRange_isNormal` (`\label{salpha}`).

## Formalization notes

- Lemma `\label{AB2}` (lines 1897–1902): `ab2CounterSubgroup_conj_mem_not_isNormal` refutes the
  converse when `α(H) ⊊ H`.
- Lemma (lines 1937–1939): `centralizerCounter_not_homSubgroup`,
  `normalizerCounter_not_homSubgroup`, and `infinitePermNormalizerSet_not_inv_closed` show why
  `α(H) = H` and two-sided normalizers are required.
- Corollary `\label{simplealpha}` (lines 2040–2042): `nonNormalKerTwist_not_isNormal` refutes
  `g · Ker(α) = Ker(α) · g` in a non-regular 3-element Hom-group with `1⁻¹ = 1`.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v

section ShiftPermCounterexamples

/-- Right-shift group automorphism `s ↦ (n ↦ s (n - 1))` on `ℤ → Equiv.Perm (Fin 3)`. -/
@[expose] def shiftPermAut : (ℤ → Equiv.Perm (Fin 3)) ≃* (ℤ → Equiv.Perm (Fin 3)) where
  toFun s n := s (n - 1)
  invFun s n := s (n + 1)
  left_inv s := funext fun n => by simp
  right_inv s := funext fun n => by simp
  map_mul' _ _ := rfl

/-- Regular Hom-group on `ℤ → Equiv.Perm (Fin 3)` twisted by `shiftPermAut`. -/
abbrev ShiftPermHomGroup : Type :=
  TwistHomGroup shiftPermAut.toMonoidHom

instance : IsRegularHomGroup ShiftPermHomGroup :=
  TwistHomGroup.isRegular_iff.mpr shiftPermAut.bijective

private lemma shiftPerm_mul_val (x y : ShiftPermHomGroup) (n : ℤ) :
    (x * y).val n = x.val (n - 1) * y.val (n - 1) := rfl

private lemma shiftPerm_twist_val (x : ShiftPermHomGroup) (n : ℤ) :
    (HomGroup.twist x).val n = x.val (n - 1) := rfl

private lemma shiftPerm_inv_val (x : ShiftPermHomGroup) (n : ℤ) :
    x⁻¹.val n = (x.val n)⁻¹ := rfl

/-- Hom-subgroup of `ShiftPermHomGroup` with `α(H) ⊊ H`, supported on `n ≥ 0` with coordinate `0`
in `{1, swap 0 1}`. -/
@[expose] def ab2CounterSubgroup : HomSubgroup ShiftPermHomGroup where
  carrier := {x | (∀ n < 0, x.val n = 1) ∧ (x.val 0 = 1 ∨ x.val 0 = Equiv.swap 0 1)}
  one_mem' := ⟨fun _ _ => rfl, Or.inl rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun n hn => ?_, Or.inl ?_⟩
    · rw [shiftPerm_mul_val, ha.1 (n - 1) (by omega), hb.1 (n - 1) (by omega), mul_one]
    · rw [shiftPerm_mul_val, show (0 : ℤ) - 1 = -1 by omega, ha.1 (-1) (by omega),
        hb.1 (-1) (by omega), mul_one]
  inv_mem' {a} ha := ⟨fun n hn => by rw [shiftPerm_inv_val, ha.1 n hn, inv_one], by
    rcases ha.2 with h0 | h0
    · left; rw [shiftPerm_inv_val, h0, inv_one]
    · right; rw [shiftPerm_inv_val, h0, Equiv.swap_inv]⟩

/-- Counterexample showing that without `α(H) = H`, `(g * h) * twist g⁻¹ ∈ H` for all `g, h`
does not imply `H.IsNormal` in a regular Hom-group. -/
theorem ab2CounterSubgroup_conj_mem_not_isNormal :
    (∀ g : ShiftPermHomGroup, ∀ h ∈ ab2CounterSubgroup,
      (g * h) * HomGroup.twist g⁻¹ ∈ ab2CounterSubgroup) ∧
      ¬ ab2CounterSubgroup.IsNormal := by
  refine ⟨fun g h hh => ⟨fun n hn => ?_, Or.inl ?_⟩, fun hN => ?_⟩
  · rw [shiftPerm_mul_val, shiftPerm_mul_val, shiftPerm_twist_val, shiftPerm_inv_val,
      hh.1 (n - 1 - 1) (by omega), mul_one, mul_inv_cancel]
  · rw [shiftPerm_mul_val, shiftPerm_mul_val, shiftPerm_twist_val, shiftPerm_inv_val,
      show (0 : ℤ) - 1 - 1 = -2 by omega, hh.1 (-2) (by omega), mul_one, mul_inv_cancel]
  · let g : ShiftPermHomGroup := ⟨fun _ => Equiv.swap 0 2⟩
    let h : ShiftPermHomGroup := ⟨fun n => if n = 0 then Equiv.swap 0 1 else 1⟩
    have hh : h ∈ ab2CounterSubgroup :=
      ⟨fun n hn => by simp [h, show n ≠ 0 by omega], Or.inr (by simp [h])⟩
    obtain ⟨h', hh', heq⟩ := hN g ▸ ab2CounterSubgroup.mul_mem_leftCoset g hh
    have hval1 : h'.val 0 * Equiv.swap 0 2 = Equiv.swap 0 2 * Equiv.swap 0 1 := by
      have hv := congrFun (congrArg TwistHomGroup.val heq) 1
      change h'.val (1 - 1) * g.val (1 - 1) = g.val (1 - 1) * h.val (1 - 1) at hv
      simpa [g, h] using hv
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hval1
    rcases hh'.2 with h01 | h01 <;> · rw [h01] at h0; revert h0; decide

/-- Hom-subgroup `{x | ∀ n ≤ 0, x.val n = 1}` of `ShiftPermHomGroup` witnessing failure of
`centralizerSet` to be a Hom-subgroup without `α(H) = H`. -/
@[expose] def centralizerCounterSubgroup : HomSubgroup ShiftPermHomGroup where
  carrier := {x | ∀ n ≤ 0, x.val n = 1}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb n hn := by
    rw [shiftPerm_mul_val, ha (n - 1) (by omega), hb (n - 1) (by omega), mul_one]
  inv_mem' {a} ha n hn := by
    rw [shiftPerm_inv_val, ha n hn, inv_one]

/-- Counterexample showing that without `α(H) = H`, `H.centralizerSet` need not be closed under
`1 * g = twist g`, hence is not a Hom-subgroup. -/
theorem centralizerCounter_not_homSubgroup :
    (∃ g ∈ centralizerCounterSubgroup.centralizerSet,
      (1 : ShiftPermHomGroup) * g ∉ centralizerCounterSubgroup.centralizerSet) ∧
    ¬ ∃ K : HomSubgroup ShiftPermHomGroup,
      (K : Set ShiftPermHomGroup) = centralizerCounterSubgroup.centralizerSet := by
  let g : ShiftPermHomGroup := ⟨fun n => if n = 0 then Equiv.swap 0 1 else 1⟩
  have hg : g ∈ centralizerCounterSubgroup.centralizerSet := by
    intro h hh
    ext n
    rw [shiftPerm_mul_val, shiftPerm_mul_val, shiftPerm_twist_val, shiftPerm_inv_val,
      Function.iterate_succ_apply', Function.iterate_one, shiftPerm_twist_val, shiftPerm_twist_val]
    by_cases hm : n - 1 - 1 = 0
    · rw [hm, hh 0 (by omega), mul_one, mul_inv_cancel]
    · simp [g, hm]
  have h1g : (1 : ShiftPermHomGroup) * g ∉ centralizerCounterSubgroup.centralizerSet := by
    intro hbad
    let h : ShiftPermHomGroup := ⟨fun n => if n = 1 then Equiv.swap 0 2 else 1⟩
    have hh : h ∈ centralizerCounterSubgroup := fun n hn => by simp [h, show n ≠ 1 by omega]
    have hv := congrFun (congrArg TwistHomGroup.val (hbad h hh)) 3
    simp only [TwistHomGroup.val_mul, TwistHomGroup.val_twist, TwistHomGroup.val_inv,
      TwistHomGroup.val_one, Function.iterate_succ_apply', Function.iterate_zero_apply,
      shiftPermAut] at hv
    have h0 : (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) * (Equiv.swap 0 1)⁻¹ :
        Equiv.Perm (Fin 3)) 0) = Equiv.swap (0 : Fin 3) 2 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) (by simpa [g, h] using hv)
    revert h0; decide
  refine ⟨⟨g, hg, h1g⟩, ?_⟩
  rintro ⟨K, hK⟩
  have hgK : g ∈ K := by rw [← SetLike.mem_coe, hK]; exact hg
  have hmem : (1 : ShiftPermHomGroup) * g ∈ (K : Set ShiftPermHomGroup) :=
    K.mul_mem K.one_mem hgK
  rw [hK] at hmem
  exact h1g hmem

/-- Hom-subgroup of `ShiftPermHomGroup` witnessing failure of `normalizerSet` to be a
Hom-subgroup without `α(H) = H`. -/
@[expose] def normalizerCounterSubgroup : HomSubgroup ShiftPermHomGroup where
  carrier := {x | (∀ n < 0, x.val n = 1) ∧ (∀ n ≥ 0, x.val n = 1 ∨ x.val n = Equiv.swap 0 1)}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => Or.inl rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [shiftPerm_mul_val, ha.1 (n - 1) (by omega), hb.1 (n - 1) (by omega), mul_one]
    · rw [shiftPerm_mul_val]
      by_cases h0 : n = 0
      · subst h0; left
        rw [show (0 : ℤ) - 1 = -1 by omega, ha.1 (-1) (by omega), hb.1 (-1) (by omega), mul_one]
      · rcases ha.2 (n - 1) (by omega) with ha1 | ha1 <;>
          rcases hb.2 (n - 1) (by omega) with hb1 | hb1
        · left; rw [ha1, hb1, mul_one]
        · right; rw [ha1, hb1, one_mul]
        · right; rw [ha1, hb1, mul_one]
        · left; rw [ha1, hb1, Equiv.swap_mul_self]
  inv_mem' {a} ha := ⟨fun n hn => by rw [shiftPerm_inv_val, ha.1 n hn, inv_one], fun n hn => by
    rcases ha.2 n hn with h0 | h0
    · left; rw [shiftPerm_inv_val, h0, inv_one]
    · right; rw [shiftPerm_inv_val, h0, Equiv.swap_inv]⟩

/-- Counterexample showing that without `α(H) = H`, `H.normalizerSet` need not be closed under
`1 * g = twist g`, hence is not a Hom-subgroup. -/
theorem normalizerCounter_not_homSubgroup :
    (∃ g ∈ normalizerCounterSubgroup.normalizerSet,
      (1 : ShiftPermHomGroup) * g ∉ normalizerCounterSubgroup.normalizerSet) ∧
    ¬ ∃ K : HomSubgroup ShiftPermHomGroup,
      (K : Set ShiftPermHomGroup) = normalizerCounterSubgroup.normalizerSet := by
  let g : ShiftPermHomGroup := ⟨fun n => if n = -1 then Equiv.swap 0 2 else 1⟩
  have hg : g ∈ normalizerCounterSubgroup.normalizerSet := by
    intro h hh
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [shiftPerm_mul_val, shiftPerm_mul_val, shiftPerm_twist_val, shiftPerm_inv_val,
        hh.1 (n - 1 - 1) (by omega), mul_one, mul_inv_cancel]
    · rw [shiftPerm_mul_val, shiftPerm_mul_val, shiftPerm_twist_val, shiftPerm_inv_val]
      by_cases hm : n - 1 - 1 < 0
      · left; rw [hh.1 (n - 1 - 1) hm, mul_one, mul_inv_cancel]
      · have hne : n - 1 - 1 ≠ -1 := by omega
        simpa [g, hne] using hh.2 (n - 1 - 1) (by omega)
  have h1g : (1 : ShiftPermHomGroup) * g ∉ normalizerCounterSubgroup.normalizerSet := by
    intro hbad
    let h : ShiftPermHomGroup := ⟨fun n => if n = 0 then Equiv.swap 0 1 else 1⟩
    have hh : h ∈ normalizerCounterSubgroup :=
      ⟨fun n hn => by simp [h, show n ≠ 0 by omega], fun n _ => by
        by_cases h0 : n = 0
        · right; simp [h, h0]
        · left; simp [h, h0]⟩
    have hmem := (hbad h hh).2 2 (by omega)
    simp only [TwistHomGroup.val_mul, TwistHomGroup.val_twist, TwistHomGroup.val_inv,
      TwistHomGroup.val_one, shiftPermAut] at hmem
    have hmem' : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) * (Equiv.swap 0 2)⁻¹ = 1 ∨
        (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1) * (Equiv.swap 0 2)⁻¹ = Equiv.swap 0 1 := by
      simpa [g, h] using hmem
    rcases hmem' with h1 | hswap
    · have h_at1 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 1) h1
      revert h_at1; decide
    · have h_at0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hswap
      revert h_at0; decide
  refine ⟨⟨g, hg, h1g⟩, ?_⟩
  rintro ⟨K, hK⟩
  have hgK : g ∈ K := by rw [← SetLike.mem_coe, hK]; exact hg
  have hmem : (1 : ShiftPermHomGroup) * g ∈ (K : Set ShiftPermHomGroup) :=
    K.mul_mem K.one_mem hgK
  rw [hK] at hmem
  exact h1g hmem

/-- Infinite twist-surjective Hom-subgroup of `TwistHomGroup (MonoidHom.id (Equiv.Perm ℤ))`
fixing all negative integers. -/
@[expose] def infinitePermSubgroup : HomSubgroup (TwistHomGroup (MonoidHom.id (Equiv.Perm ℤ))) where
  carrier := {σ | ∀ n < 0, σ.val n = n}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb n hn := by change a.val (b.val n) = n; rw [hb n hn, ha n hn]
  inv_mem' {a} ha n hn := by
    change (a.val)⁻¹ n = n
    simpa using (congrArg (fun m => (a.val)⁻¹ m) (ha n hn)).symm

/-- Even when `α = id` (so `α(H) = H`), for infinite `H` the one-sided set `H.normalizerSet` need
not be closed under inversion, justifying the two-sided definition of `HomSubgroup.normalizer`. -/
theorem infinitePermNormalizerSet_not_inv_closed :
    infinitePermSubgroup.IsTwistSurjective ∧
      ∃ g ∈ infinitePermSubgroup.normalizerSet, g⁻¹ ∉ infinitePermSubgroup.normalizerSet := by
  refine ⟨fun h hh => ⟨h, hh, rfl⟩, ?_⟩
  let shiftZ : Equiv.Perm ℤ :=
    ⟨fun n => n + 1, fun n => n - 1, fun n => by dsimp; omega, fun n => by dsimp; omega⟩
  refine ⟨⟨shiftZ⟩, fun h hh n hn => ?_, fun hbad => ?_⟩
  · change shiftZ (h.val (shiftZ⁻¹ n)) = n
    have hinv : shiftZ⁻¹ n = n - 1 := rfl
    rw [hinv, hh (n - 1) (by omega)]
    change (n - 1) + 1 = n
    omega
  · let h : TwistHomGroup (MonoidHom.id (Equiv.Perm ℤ)) := ⟨Equiv.swap 0 1⟩
    have hh : h ∈ infinitePermSubgroup := fun n hn =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have hneg1 := hbad h hh (-1) (by omega)
    have hcalc : ((({ val := shiftZ } :
        TwistHomGroup (MonoidHom.id (Equiv.Perm ℤ)))⁻¹ * h) *
        HomGroup.twist ({ val := shiftZ } :
          TwistHomGroup (MonoidHom.id (Equiv.Perm ℤ)))⁻¹⁻¹).val (-1) = 0 := by
      change shiftZ⁻¹ (Equiv.swap (0 : ℤ) 1 (shiftZ (-1))) = 0
      have hs : shiftZ (-1) = 0 := by decide
      rw [hs, Equiv.swap_apply_left]
      rfl
    omega

end ShiftPermCounterexamples

section ExamplesAndHomomorphisms

/-- Every Hom-subgroup of an abelian Hom-group is normal. -/
theorem HomSubgroup.isNormal_of_isCommHomGroup {G : Type u} [HomGroup G] [IsCommHomGroup G]
    (H : HomSubgroup G) : H.IsNormal := fun g => by
  ext x
  simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff]
  exact ⟨fun ⟨h, hh, heq⟩ => ⟨h, hh, (HomGroup.mul_comm_eq h g).trans heq⟩,
    fun ⟨h, hh, heq⟩ => ⟨h, hh, (HomGroup.mul_comm_eq g h).trans heq⟩⟩

instance {G : Type u} [HomGroup G] [IsCommHomGroup G] (H : HomSubgroup G) :
    IsNormalHomSubgroup H :=
  ⟨H.isNormal_of_isCommHomGroup⟩

/-- The first factor `G × {1}` as a Hom-subgroup of `G × H` when `H` is regular. -/
@[expose] def HomSubgroup.fstFactor (G : Type u) (H : Type v) [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] : HomSubgroup (G × H) where
  carrier := {p : G × H | p.2 = 1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.2 * b.2 = 1
    rw [ha, hb, HomGroup.mul_one_eq, HomGroup.map_one_twist]
  inv_mem' {a} ha := by change a.2⁻¹ = 1; rw [ha, HomGroup.inv_one]

@[simp]
theorem HomSubgroup.mem_fstFactor {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (p : G × H) :
    p ∈ HomSubgroup.fstFactor G H ↔ p.2 = 1 := Iff.rfl

/-- `G × {1}` is twist-surjective in `G × H` when `G` and `H` are regular Hom-groups. -/
theorem HomSubgroup.fstFactor_isTwistSurjective (G : Type u) (H : Type v)
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H] :
    (HomSubgroup.fstFactor G H).IsTwistSurjective := by
  rintro ⟨g, h⟩ hp
  rw [HomSubgroup.mem_fstFactor] at hp
  subst hp
  exact ⟨((HomGroup.twistEquiv G).symm g, 1), rfl,
    Prod.ext (HomGroup.twist_twistEquiv_symm g) HomGroup.map_one_twist⟩

/-- `G × {1}` is a normal Hom-subgroup of `G × H` for regular Hom-groups `G`, `H`. -/
theorem HomSubgroup.fstFactor_isNormal (G : Type u) (H : Type v)
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H] :
    (HomSubgroup.fstFactor G H).IsNormal := by
  rw [(HomSubgroup.fstFactor G H).isNormal_iff_conj_mem
    (HomSubgroup.fstFactor_isTwistSurjective G H)]
  rintro ⟨g₁, h⟩ ⟨g₂, h₂⟩ hp
  rw [HomSubgroup.mem_fstFactor] at hp ⊢
  subst hp
  change ((g₁ * g₂, h * 1) * HomGroup.twist (g₁⁻¹, h⁻¹)).2 = 1
  simp [HomGroup.mul_one_eq, HomGroup.twist_inv]

instance (G : Type u) (H : Type v) [HomGroup G] [IsRegularHomGroup G]
    [HomGroup H] [IsRegularHomGroup H] :
    IsTwistSurjectiveHomSubgroup (HomSubgroup.fstFactor G H) :=
  ⟨HomSubgroup.fstFactor_isTwistSurjective G H⟩

instance (G : Type u) (H : Type v) [HomGroup G] [IsRegularHomGroup G]
    [HomGroup H] [IsRegularHomGroup H] :
    IsNormalHomSubgroup (HomSubgroup.fstFactor G H) :=
  ⟨HomSubgroup.fstFactor_isNormal G H⟩

/-- Every Hom-group homomorphism between regular Hom-groups induces an ordinary group homomorphism
between their compatible groups. -/
@[expose] noncomputable def HomGroupHom.toCompatMonoidHom {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : RegularCompatGroup G →* RegularCompatGroup H where
  toFun x := ⟨f x.val⟩
  map_one' := by ext; exact f.map_one
  map_mul' x y := by
    ext
    apply HomGroup.twist_injective
    calc
      HomGroup.twist (f ((HomGroup.twistEquiv G).symm (x.val * y.val)))
          = f (HomGroup.twist ((HomGroup.twistEquiv G).symm (x.val * y.val))) :=
              (f.map_twist _).symm
      _ = f x.val * f y.val := by simp
      _ = HomGroup.twist ((⟨f x.val⟩ : RegularCompatGroup H) * ⟨f y.val⟩).val :=
            RegularCompatGroup.hom_mul_eq ⟨f x.val⟩ ⟨f y.val⟩

@[simp]
theorem HomGroupHom.val_toCompatMonoidHom {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (x : RegularCompatGroup G) :
    (f.toCompatMonoidHom x).val = f x.val := rfl

/-- Kernel `Ker(f) = {g ∈ G | f g = 1}` of a Hom-group homomorphism into a regular Hom-group. -/
@[expose] def HomGroupHom.ker {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H] (f : G →ₕ H) : HomSubgroup G :=
  (⊥ : HomSubgroup H).comap f

theorem HomGroupHom.ker_def {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) :
    f.ker = (⊥ : HomSubgroup H).comap f := rfl

@[simp]
theorem HomGroupHom.mem_ker {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (g : G) :
    g ∈ f.ker ↔ f g = 1 := Iff.rfl

/-- Conjugation closure `(g * h) * twist g⁻¹ ∈ f.ker` holds for any `f : G →ₕ H` into a regular
Hom-group `H`, even without regularity of `G`. -/
theorem HomGroupHom.ker_conj_mem {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (g : G) {h : G} (hh : h ∈ f.ker) :
    (g * h) * HomGroup.twist g⁻¹ ∈ f.ker := by
  rw [HomGroupHom.mem_ker] at hh ⊢
  rw [f.map_mul, f.map_mul, hh, f.map_twist, f.map_inv, HomGroup.mul_one_eq,
    ← HomGroup.map_mul_twist, HomGroup.mul_inv_self, HomGroup.map_one_twist]

/-- When `G` and `H` are regular Hom-groups, `f.ker` automatically satisfies `α(f.ker) = f.ker`. -/
theorem HomGroupHom.ker_isTwistSurjective {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : f.ker.IsTwistSurjective := by
  rw [HomSubgroup.isTwistSurjective_iff_twistEquiv_symm_mem]
  intro h hh
  rw [HomGroupHom.mem_ker] at hh ⊢
  apply HomGroup.twist_injective
  rw [← f.map_twist, HomGroup.twist_twistEquiv_symm, hh, HomGroup.map_one_twist]

/-- For any Hom-group homomorphism `f : G →ₕ H` between regular Hom-groups, `f.ker` is a normal
Hom-subgroup of `G`. -/
theorem HomGroupHom.ker_isNormal {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : f.ker.IsNormal :=
  (f.ker.isNormal_iff_conj_mem f.ker_isTwistSurjective).mpr fun g _ hh => f.ker_conj_mem g hh

instance {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : IsTwistSurjectiveHomSubgroup f.ker :=
  ⟨f.ker_isTwistSurjective⟩

instance {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : IsNormalHomSubgroup f.ker :=
  ⟨f.ker_isNormal⟩

/-- A Hom-group homomorphism between regular Hom-groups is injective iff its kernel is `⊥`. -/
theorem HomGroupHom.injective_iff_ker_eq_bot {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : Injective f ↔ f.ker = ⊥ := by
  constructor
  · intro hinj; ext g
    simp only [HomGroupHom.mem_ker, HomSubgroup.mem_bot]
    exact ⟨fun hg => hinj (hg.trans f.map_one.symm), fun hg => by rw [hg, f.map_one]⟩
  · intro hker x y hxy
    have hmem : x * y⁻¹ ∈ f.ker := by
      rw [HomGroupHom.mem_ker, f.map_mul, f.map_inv, hxy, HomGroup.mul_inv_self]
    rw [hker, HomSubgroup.mem_bot] at hmem
    exact HomGroup.inv_injective (HomGroup.eq_inv_of_mul_eq_one hmem).symm

/-- The twist map `x ↦ twist x` of any Hom-group `G` as a Hom-group endomorphism `G →ₕ G`. -/
@[expose] def HomGroup.twistHom (G : Type u) [HomGroup G] : G →ₕ G where
  toFun := HomGroup.twist
  map_mul' := HomGroup.map_mul_twist
  map_twist' _ := rfl

@[simp]
theorem HomGroup.twistHom_apply (G : Type u) [HomGroup G] (g : G) :
    HomGroup.twistHom G g = HomGroup.twist g := rfl

/-- Underlying kernel set `Ker(α) = {g ∈ G | twist g = 1}` of the twist map. -/
@[expose] def HomGroup.kerTwistSet (G : Type u) [HomGroup G] : Set G :=
  {g : G | HomGroup.twist g = 1}

theorem HomGroup.kerTwistSet_def (G : Type u) [HomGroup G] :
    HomGroup.kerTwistSet G = {g : G | HomGroup.twist g = 1} := rfl

@[simp]
theorem HomGroup.mem_kerTwistSet {G : Type u} [HomGroup G] (g : G) :
    g ∈ HomGroup.kerTwistSet G ↔ HomGroup.twist g = 1 := Iff.rfl

/-- Whenever `(1 : G)⁻¹ = 1`, `Ker(α) = {g ∈ G | twist g = 1}` is a Hom-subgroup of `G`. -/
@[expose] def HomGroup.kerTwist (G : Type u) [HomGroup G] (h1 : (1 : G)⁻¹ = 1) :
    HomSubgroup G where
  carrier := HomGroup.kerTwistSet G
  one_mem' := HomGroup.map_one_twist
  mul_mem' {a b} ha hb := by
    change HomGroup.twist (a * b) = 1
    rw [HomGroup.map_mul_twist, ha, hb, HomGroup.mul_one_eq, HomGroup.map_one_twist]
  inv_mem' {a} ha := by
    change HomGroup.twist a⁻¹ = 1
    rw [HomGroup.twist_inv_of_inv_one h1, ha, h1]

@[simp]
theorem HomGroup.mem_kerTwist {G : Type u} [HomGroup G] (h1 : (1 : G)⁻¹ = 1) (g : G) :
    g ∈ HomGroup.kerTwist G h1 ↔ HomGroup.twist g = 1 := Iff.rfl

/-- In a regular Hom-group `G`, `kerTwist G = (twistHom G).ker = ⊥`, hence is normal. -/
theorem HomGroup.kerTwist_eq_bot (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    HomGroup.kerTwist G HomGroup.inv_one = ⊥ := by
  ext g
  simp only [HomGroup.mem_kerTwist, HomSubgroup.mem_bot]
  exact ⟨fun hg => HomGroup.twist_injective (hg.trans HomGroup.map_one_twist.symm),
    fun hg => by rw [hg, HomGroup.map_one_twist]⟩

/-- In any twisted Hom-group `TwistHomGroup φ` (even for non-bijective `φ`), `Ker(α)` is a normal
Hom-subgroup because `g · Ker(α) = {twist g} = Ker(α) · g`. -/
theorem TwistHomGroup.kerTwist_isNormal {A : Type u} [Group A] (φ : A →* A) :
    (HomGroup.kerTwist (TwistHomGroup φ)
      (by ext; simp : (1 : TwistHomGroup φ)⁻¹ = 1)).IsNormal := fun g => by
  ext x
  simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff,
    HomGroup.mem_kerTwist]
  refine ⟨fun ⟨h, hh, hx⟩ => ⟨1, HomGroup.map_one_twist, ?_⟩,
    fun ⟨h, hh, hx⟩ => ⟨1, HomGroup.map_one_twist, ?_⟩⟩
  · subst hx; ext; have hh' : φ h.val = 1 := congrArg TwistHomGroup.val hh; simp [map_mul, hh']
  · subst hx; ext; have hh' : φ h.val = 1 := congrArg TwistHomGroup.val hh; simp [map_mul, hh']

/-- A 3-element non-regular Hom-group on `Fin 3` with `1 = ⟨0⟩`, `inv _ = ⟨0⟩` (so `1⁻¹ = 1`),
`twist _ = ⟨0⟩`, and asymmetric multiplication, witnessing that `Ker(α)` need not be coset-normal
in an arbitrary non-regular Hom-group. -/
@[ext]
structure NonNormalKerTwistHomGroup where
  /-- Underlying `Fin 3` value. -/
  val : Fin 3
  deriving DecidableEq

instance : HomGroup NonNormalKerTwistHomGroup where
  mul x y := ⟨if x.val = 1 ∧ y.val ≠ 0 then 1 else 0⟩
  one := ⟨0⟩
  inv _ := ⟨0⟩
  twist _ := ⟨0⟩
  mul_hom_assoc g h k := by
    cases g with | mk g => cases h with | mk h => cases k with | mk k =>
    exact (by decide : ∀ a b c : Fin 3,
      (⟨if (0 : Fin 3) = 1 ∧ (if b = 1 ∧ c ≠ 0 then (1 : Fin 3) else 0) ≠ 0 then 1 else 0⟩ :
        NonNormalKerTwistHomGroup) =
      ⟨if (if a = 1 ∧ b ≠ 0 then (1 : Fin 3) else 0) = 1 ∧ (0 : Fin 3) ≠ 0 then 1 else 0⟩) g h k
  map_mul _ _ := by
    exact (by decide : (⟨0⟩ : NonNormalKerTwistHomGroup) =
      ⟨if (0 : Fin 3) = 1 ∧ (0 : Fin 3) ≠ 0 then 1 else 0⟩)
  mul_one g := by
    cases g with | mk g =>
    exact (by decide : ∀ a : Fin 3,
      (⟨if a = 1 ∧ (0 : Fin 3) ≠ 0 then 1 else 0⟩ : NonNormalKerTwistHomGroup) = ⟨0⟩) g
  one_mul g := by
    cases g with | mk g =>
    exact (by decide : ∀ a : Fin 3,
      (⟨if (0 : Fin 3) = 1 ∧ a ≠ 0 then 1 else 0⟩ : NonNormalKerTwistHomGroup) = ⟨0⟩) g
  map_one := rfl
  mul_inv_rev _ _ := rfl
  exists_inv_index _ := ⟨1, rfl, rfl⟩

/-- Counterexample showing that in a non-regular Hom-group even with `1⁻¹ = 1`, `Ker(α)` need not
satisfy `g · Ker(α) = Ker(α) · g`. -/
theorem nonNormalKerTwist_not_isNormal :
    ¬ (HomGroup.kerTwist NonNormalKerTwistHomGroup rfl).IsNormal := by
  intro hN
  have hmem : (⟨1⟩ : NonNormalKerTwistHomGroup) * ⟨2⟩ ∈
      (HomGroup.kerTwist NonNormalKerTwistHomGroup rfl).leftCoset ⟨2⟩ := by
    rw [hN ⟨2⟩]
    exact (HomGroup.kerTwist NonNormalKerTwistHomGroup rfl).mul_mem_rightCoset ⟨2⟩ rfl
  obtain ⟨⟨h⟩, -, heq⟩ := hmem
  have hdec : ∀ a : Fin 3,
      (⟨if (2 : Fin 3) = 1 ∧ a ≠ 0 then 1 else 0⟩ : NonNormalKerTwistHomGroup) ≠
        ⟨if (1 : Fin 3) = 1 ∧ (2 : Fin 3) ≠ 0 then 1 else 0⟩ := by
    decide
  exact hdec h heq

/-- Direct image `f(N)` of a Hom-subgroup `N ≤ G` under `f : G →ₕ H` into a regular Hom-group `H`.
-/
@[expose] def HomSubgroup.map {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (N : HomSubgroup G) : HomSubgroup H where
  carrier := f '' (N : Set G)
  one_mem' := ⟨1, N.one_mem, f.map_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, N.mul_mem ha hb, f.map_mul a b⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, N.inv_mem ha, f.map_inv a⟩

@[simp]
theorem HomSubgroup.mem_map {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (N : HomSubgroup G) (y : H) :
    y ∈ N.map f ↔ ∃ x ∈ N, f x = y := Iff.rfl

/-- Image of a twist-surjective Hom-subgroup under `f : G →ₕ H` is twist-surjective. -/
theorem HomSubgroup.map_isTwistSurjective {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) {N : HomSubgroup G} (hN : N.IsTwistSurjective) :
    (N.map f).IsTwistSurjective := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x', hx', rfl⟩ := hN x hx
  exact ⟨f x', ⟨x', hx', rfl⟩, (f.map_twist x').symm⟩

/-- Range `f(G)` of a Hom-group homomorphism `f : G →ₕ H` into a regular Hom-group `H`. -/
@[expose] def HomGroupHom.range {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) : HomSubgroup H :=
  (⊤ : HomSubgroup G).map f

theorem HomGroupHom.range_def {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) :
    f.range = (⊤ : HomSubgroup G).map f := rfl

@[simp]
theorem HomGroupHom.mem_range {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (y : H) :
    y ∈ f.range ↔ ∃ x : G, f x = y := by
  simp [HomGroupHom.range_def]

/-- When `G` and `H` are regular, `f.range` is twist-surjective (hence a regular Hom-group). -/
theorem HomGroupHom.range_isTwistSurjective {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : f.range.IsTwistSurjective :=
  HomSubgroup.map_isTwistSurjective f HomSubgroup.top_isTwistSurjective

instance {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) : IsTwistSurjectiveHomSubgroup f.range :=
  ⟨f.range_isTwistSurjective⟩

/-- Corestriction of `f : G →ₕ H` onto its range `f.range`. -/
@[expose] def HomGroupHom.rangeRestrict {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) : G →ₕ f.range where
  toFun g := ⟨f g, (HomGroupHom.mem_range f (f g)).mpr ⟨g, rfl⟩⟩
  map_mul' g h := Subtype.ext (f.map_mul g h)
  map_twist' g := Subtype.ext (f.map_twist g)

@[simp]
theorem HomGroupHom.coe_rangeRestrict {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (g : G) :
    ((f.rangeRestrict g : f.range) : H) = f g := rfl

theorem HomGroupHom.rangeRestrict_surjective {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) :
    Surjective f.rangeRestrict := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := (HomGroupHom.mem_range f y).mp hy
  exact ⟨x, rfl⟩

/-- Image of a normal Hom-subgroup `N ≤ G` under a surjective homomorphism `f : G →ₕ H` is normal
in `H`. -/
theorem HomSubgroup.map_isNormal_of_surjective {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H]
    {f : G →ₕ H} (hf : Surjective f) {N : HomSubgroup G} (hN : N.IsNormal) :
    (N.map f).IsNormal := by
  intro y
  obtain ⟨g, rfl⟩ := hf y
  ext z
  simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff, HomSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    have hmem : g * n ∈ N.rightCoset g := by
      rw [← hN g]
      exact N.mul_mem_leftCoset g hn
    obtain ⟨n', hn', heq⟩ := hmem
    exact ⟨f n', ⟨n', hn', rfl⟩, by rw [← f.map_mul, heq, f.map_mul]⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    have hmem : n * g ∈ N.leftCoset g := by
      rw [hN g]
      exact N.mul_mem_rightCoset g hn
    obtain ⟨n', hn', heq⟩ := hmem
    exact ⟨f n', ⟨n', hn', rfl⟩, by rw [← f.map_mul, heq, f.map_mul]⟩

/-- Image `f(N)` viewed as a Hom-subgroup of `f(G)`. -/
@[expose] def HomSubgroup.mapRange {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (N : HomSubgroup G) : HomSubgroup f.range where
  carrier := {y : f.range | y.1 ∈ N.map f}
  one_mem' := (N.map f).one_mem
  mul_mem' ha hb := (N.map f).mul_mem ha hb
  inv_mem' ha := (N.map f).inv_mem ha

@[simp]
theorem HomSubgroup.mem_mapRange {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    [IsRegularHomGroup H] (f : G →ₕ H) (N : HomSubgroup G) (y : f.range) :
    y ∈ N.mapRange f ↔ ∃ x ∈ N, f x = y.1 := Iff.rfl

/-- If `N ⊴ G`, then `f(N) ⊴ f(G)` unconditionally for every `f : G →ₕ H` into a regular
Hom-group `H`. -/
theorem HomSubgroup.mapRange_isNormal {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) {N : HomSubgroup G} (hN : N.IsNormal) :
    (N.mapRange f).IsNormal := by
  intro y
  obtain ⟨g, hg⟩ := (HomGroupHom.mem_range f y.1).mp y.2
  ext z
  simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff,
    HomSubgroup.mem_mapRange]
  constructor
  · rintro ⟨w, ⟨n, hn, hfn⟩, rfl⟩
    have hmem : g * n ∈ N.rightCoset g := by
      rw [← hN g]
      exact N.mul_mem_leftCoset g hn
    obtain ⟨n', hn', heq⟩ := hmem
    refine ⟨f.rangeRestrict n', ⟨n', hn', rfl⟩, Subtype.ext ?_⟩
    change f n' * y.1 = y.1 * w.1
    rw [← hg, ← hfn, ← f.map_mul, heq, f.map_mul]
  · rintro ⟨w, ⟨n, hn, hfn⟩, rfl⟩
    have hmem : n * g ∈ N.leftCoset g := by
      rw [hN g]
      exact N.mul_mem_rightCoset g hn
    obtain ⟨n', hn', heq⟩ := hmem
    refine ⟨f.rangeRestrict n', ⟨n', hn', rfl⟩, Subtype.ext ?_⟩
    change y.1 * f n' = w.1 * y.1
    rw [← hg, ← hfn, ← f.map_mul, heq, f.map_mul]

/-- Preimage of any normal Hom-subgroup `K ⊴ H` along a homomorphism `f : G →ₕ H` between regular
Hom-groups is normal in `G` (`f⁻¹(K) ⊴ G`). -/
theorem HomSubgroup.comap_isNormal {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) {K : HomSubgroup H} (hK : K.IsNormal) :
    (K.comap f).IsNormal := by
  refine HomSubgroup.isNormal_of_leftCoset_subset_rightCoset fun g => ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [HomSubgroup.mem_comap] at hn
  have hmem : f g * f n ∈ K.rightCoset (f g) := by
    rw [← hK (f g)]
    exact K.mul_mem_leftCoset (f g) hn
  obtain ⟨k', hk', heq⟩ := hmem
  rw [RegularCompatGroup.hom_mul_eq ⟨k'⟩ ⟨f g⟩,
    RegularCompatGroup.hom_mul_eq ⟨f g⟩ ⟨f n⟩] at heq
  have heq' : (⟨k'⟩ : RegularCompatGroup H) * ⟨f g⟩ = ⟨f g⟩ * ⟨f n⟩ :=
    RegularCompatGroup.ext (HomGroup.twist_injective heq)
  have hconj : (⟨f g⟩ : RegularCompatGroup H) * ⟨f n⟩ * (⟨f g⟩)⁻¹ = ⟨k'⟩ :=
    mul_inv_eq_iff_eq_mul.mpr heq'.symm
  let u : RegularCompatGroup G := ⟨g⟩ * ⟨n⟩ * (⟨g⟩)⁻¹
  refine ⟨u.val, ?_, ?_⟩
  · rw [HomSubgroup.mem_comap]
    have hfu : f.toCompatMonoidHom u = ⟨k'⟩ := by
      change f.toCompatMonoidHom (⟨g⟩ * ⟨n⟩ * (⟨g⟩)⁻¹) = ⟨k'⟩
      rw [map_mul, map_mul, map_inv]
      exact hconj
    change (f.toCompatMonoidHom u).val ∈ K
    rw [hfu]
    exact hk'
  · rw [RegularCompatGroup.hom_mul_eq u ⟨g⟩, RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨n⟩]
    simp [u, mul_assoc]

/-- Preimage `f⁻¹(M)` of a Hom-subgroup `M ≤ f.range` when `G` and `H` are regular. -/
@[expose] def HomSubgroup.comapRange {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (M : HomSubgroup f.range) : HomSubgroup G :=
  M.comap f.rangeRestrict

@[simp]
theorem HomSubgroup.mem_comapRange {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (M : HomSubgroup f.range) (g : G) :
    g ∈ M.comapRange f ↔ f.rangeRestrict g ∈ M := Iff.rfl

/-- If `M ⊴ f(G)` for a homomorphism `f : G →ₕ H` between regular Hom-groups, then `f⁻¹(M) ⊴ G`.
-/
theorem HomSubgroup.comapRange_isNormal {G : Type u} {H : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) {M : HomSubgroup f.range} (hM : M.IsNormal) :
    (M.comapRange f).IsNormal :=
  HomSubgroup.comap_isNormal f.rangeRestrict hM

end ExamplesAndHomomorphisms

end Papers.arxiv_2101_03333

end
