module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848 (v1), https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Papers.arxiv_2109_09848.ImaginaryAsymptotics
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.NumberTheory.LSeries.Linearity
import Papers.arxiv_2109_09848.ConductorsDiscriminant
import Papers.arxiv_2109_09848.OddPrimeCharacters
import Papers.arxiv_2109_09848.UnramifiedTwoCharacters
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Counting Quadratic Extensions of Real Quadratic Fields

This module formalizes Section 10 ("The case of real number fields", `thesis.tex`, lines 671–710)
of Alexandr Beneš, *Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Real infinite-place sign characters and integral-idèle character decomposition**: at each real
  infinite place $w$, `realSignChar` is the unique nontrivial continuous quadratic character
  $K_w^\times \to \mathbb{Z}/2\mathbb{Z}$, and on any totally real field $K$,
  `integralIdeleDualEquivTotallyReal` identifies $\mathrm{Hom}_c(\mathbb{I}_K^\infty,
  \mathbb{Z}/2\mathbb{Z}) \simeq (\mathrm{InfinitePlace}(K) \to \mathbb{Z}/2\mathbb{Z}) \times
  \mathrm{LocalCharFamily}(K)$.
* **Section 10 Counting Function Theorem** (`thesis.tex`, lines 674–688): for a real quadratic
  field $K$ with a unit of norm $-1$, evaluation on $\mathcal{O}_K^\times$ matches finite local
  character families bijectively with unit-vanishing integral-idèle characters
  (`unitVanishingToLocalChars`, `bijective_unitVanishingToLocalChars`), so the unit-vanishing
  counting series satisfies
  $$f_0^{\mathrm{unit}}(s) = \prod_{\mathfrak{p}} g_{\mathfrak{p}}(s) =
  \frac{\zeta_K(s)}{\zeta_K(2s)} \prod_{\mathfrak{p} \mid 2}
  \frac{g_{\mathfrak{p}}(s)}{1 + N(\mathfrak{p})^{-s}}$$
  (`unitVanishingCountingFunction_eq_eulerProduct`,
  `unitVanishingCountingFunction_eq_dedekindZeta_div`, `countingFunction_real_quadratic_eq`),
  while the unconditioned series $f_0(s)$ from Section 7 equals $4 f_0^{\mathrm{unit}}(s)$
  (`simplifiedCountingFunction_real_quadratic_eq_four_mul` and the concrete $\mathbb{Q}(\sqrt{5})$
  erratum witness `real_quadratic_unconditioned_f0_counterexample`).
* **Theorem `\label{mainreal}`** (`thesis.tex`, lines 697–707): for $K = \mathbb{Q}(\sqrt{p})$ with
  $p \equiv 1 \pmod 4$ prime, $a_K(n) = C n + o(n)$ with both formulas for $C$
  (`quadExtCountLE_asymptotic_mainreal`, `quadExtCountLE_asymptotic_mainreal_quadraticAlgebra`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.Multiquadratic
open scoped nonZeroDivisors Topology

/-! ### Real infinite-place sign characters and totally real character decomposition -/

section RealInfinitePlaces

theorem realPlaceChar_apply_of_pos {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsReal)
    (φ : w.Completionˣ →* Multiplicative (ZMod 2)) {u : w.Completionˣ}
    (hu : 0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)) :
    φ u = 1 := by
  let x : ℝ := Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)
  let r : ℝ := Real.sqrt x
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu
  have hr_sq : r ^ 2 = x := Real.sq_sqrt hu.le
  let e := Completion.ringEquivRealOfIsReal hw
  have hz_ne : e.symm r ≠ 0 := fun h0 ↦ hr_pos.ne' (by
    have := congrArg e h0
    simpa [e] using this)
  let v : w.Completionˣ := Units.mk0 (e.symm r) hz_ne
  have hv2 : v ^ 2 = u := by
    apply Units.ext
    apply e.injective
    rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mk0, e.apply_symm_apply, hr_sq]
    rfl
  rw [← hv2, map_pow]
  obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (φ v)
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [← ha, sq, ← ofAdd_add, h2 a, ofAdd_zero]

theorem realPlaceChar_apply {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsReal)
    (φ : w.Completionˣ →* Multiplicative (ZMod 2)) (u : w.Completionˣ) :
    φ u = if 0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) then 1 else φ (-1) :=
  by
  by_cases hpos : 0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)
  · rw [ite_eq_left hpos]
    exact realPlaceChar_apply_of_pos hw φ hpos
  · rw [ite_eq_right hpos]
    have hne : Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) ≠ 0 :=
      (u.isUnit.map (Completion.extensionEmbeddingOfIsReal hw)).ne_zero
    have hneg : Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) hne
    have hpos_neg : 0 < Completion.extensionEmbeddingOfIsReal hw ((-u : w.Completionˣ) :
        w.Completion) := by
      rw [Units.val_neg, map_neg]
      linarith
    have h1 := realPlaceChar_apply_of_pos hw φ hpos_neg
    have hu_eq : u = (-1 : w.Completionˣ) * (-u) := by simp
    conv_lhs => rw [hu_eq]
    rw [map_mul, h1, mul_one]

/-- The unique nontrivial continuous sign character $K_w^\times \to \mathbb{Z}/2\mathbb{Z}$ at a
real infinite place $w$ (`thesis.tex`, lines 672–673). -/
def realSignChar {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsReal) :
    w.Completionˣ →ₜ* Multiplicative (ZMod 2) :=
  let ψ : w.Completionˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun u ↦
        if 0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) then 1
        else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun u₁ u₂ ↦ by
        have h1_ne : Completion.extensionEmbeddingOfIsReal hw (u₁ : w.Completion) ≠ 0 :=
          (u₁.isUnit.map (Completion.extensionEmbeddingOfIsReal hw)).ne_zero
        have h2_ne : Completion.extensionEmbeddingOfIsReal hw (u₂ : w.Completion) ≠ 0 :=
          (u₂.isUnit.map (Completion.extensionEmbeddingOfIsReal hw)).ne_zero
        rw [Units.val_mul, map_mul]
        rcases lt_or_gt_of_ne h1_ne with h1 | h1 <;>
          rcases lt_or_gt_of_ne h2_ne with h2 | h2
        · have hp : 0 < Completion.extensionEmbeddingOfIsReal hw (u₁ : w.Completion) *
              Completion.extensionEmbeddingOfIsReal hw (u₂ : w.Completion) :=
            mul_pos_of_neg_of_neg h1 h2
          rw [ite_eq_left hp, ite_eq_right h1.not_gt, ite_eq_right h2.not_gt, ← ofAdd_add,
            show (1 + 1 : ZMod 2) = 0 by decide, ofAdd_zero]
        · have hn : ¬ 0 < Completion.extensionEmbeddingOfIsReal hw (u₁ : w.Completion) *
              Completion.extensionEmbeddingOfIsReal hw (u₂ : w.Completion) :=
            (mul_neg_of_neg_of_pos h1 h2).not_gt
          rw [ite_eq_right hn, ite_eq_right h1.not_gt, ite_eq_left h2, mul_one]
        · have hn : ¬ 0 < Completion.extensionEmbeddingOfIsReal hw (u₁ : w.Completion) *
              Completion.extensionEmbeddingOfIsReal hw (u₂ : w.Completion) :=
            (mul_neg_of_pos_of_neg h1 h2).not_gt
          rw [ite_eq_right hn, ite_eq_left h1, ite_eq_right h2.not_gt, one_mul]
        · have hp : 0 < Completion.extensionEmbeddingOfIsReal hw (u₁ : w.Completion) *
              Completion.extensionEmbeddingOfIsReal hw (u₂ : w.Completion) :=
            mul_pos h1 h2
          rw [ite_eq_left hp, ite_eq_left h1, ite_eq_left h2, mul_one] }
  have hopen_ker : IsOpen (ψ.ker : Set w.Completionˣ) := by
    have hcont : Continuous (fun u : w.Completionˣ ↦
        Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)) :=
      (Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.comp Units.continuous_val
    have hset : (ψ.ker : Set w.Completionˣ) =
        (fun u : w.Completionˣ ↦ Completion.extensionEmbeddingOfIsReal hw (u : w.Completion)) ⁻¹'
          Set.Ioi 0 := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_Ioi, ψ,
        MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs with hp
      · simp [hp]
      · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h hp⟩
        exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
    rw [hset]
    exact isOpen_Ioi.preimage hcont
  ⟨ψ, MonoidHom.continuous_of_isOpen_ker ψ hopen_ker⟩

theorem realSignChar_apply {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsReal)
    (u : w.Completionˣ) :
    realSignChar hw u =
      if 0 < Completion.extensionEmbeddingOfIsReal hw (u : w.Completion) then 1
      else Multiplicative.ofAdd 1 := by
  rfl

@[simp]
theorem realSignChar_neg_one {K : Type*} [Field K] {w : InfinitePlace K} (hw : w.IsReal) :
    realSignChar hw (-1 : w.Completionˣ) = Multiplicative.ofAdd 1 := by
  rw [realSignChar_apply, Units.val_neg, Units.val_one, map_neg, map_one]
  norm_num

/-- Continuous projection $\mathbb{I}_K^\infty \to K_w^\times$ at an infinite place $w$. -/
def integralIdeleInfCoord (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    integralIdeles K →ₜ* w.Completionˣ where
  toFun x := w.ideleInfiniteCoord x.1
  map_one' := map_one _
  map_mul' x y := map_mul _ x.1 y.1
  continuous_toFun := by
    have hfst : Continuous fun x : integralIdeles K ↦
        (IdeleGroup.localUnitsEquiv (𝓞 K) K x.1).1 w :=
      (continuous_apply w).comp
        (continuous_fst.comp ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp
          continuous_subtype_val))
    exact hfst.congr fun x ↦ IdeleGroup.localUnitsEquiv_apply_fst x.1 w

theorem integralIdeleInfCoord_apply {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (x : integralIdeles K) :
    integralIdeleInfCoord K w x = w.ideleInfiniteCoord x.1 := by
  rfl

@[simp]
theorem integralIdeleInfCoord_ofInfiniteUnit_self {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (u : w.Completionˣ) :
    integralIdeleInfCoord K w (ofInfiniteUnit K w u) = u := by
  rw [integralIdeleInfCoord_apply, coe_ofInfiniteUnit_apply,
    InfinitePlace.ideleInfiniteCoord_ofCompletion_self]

theorem integralIdeleInfCoord_ofInfiniteUnit_of_ne {K : Type*} [Field K] [NumberField K]
    {w₁ w₂ : InfinitePlace K} (hne : w₁ ≠ w₂) (u : w₂.Completionˣ) :
    integralIdeleInfCoord K w₁ (ofInfiniteUnit K w₂ u) = 1 := by
  rw [integralIdeleInfCoord_apply, coe_ofInfiniteUnit_apply,
    InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne w₁ hne]

@[simp]
theorem integralIdeleInfCoord_ofLocalUnit {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (v : HeightOneSpectrum (𝓞 K))
    (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    integralIdeleInfCoord K w (ofLocalUnit K v u) = 1 := by
  rw [integralIdeleInfCoord_apply, coe_ofLocalUnit_apply,
    InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]

private lemma continuous_finset_prod' {ι X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x ↦
        (Finset.prod_insert (f := fun i ↦ f i x) ha).symm

/-- Decomposition of continuous characters $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$
on a totally real number field $K$ into infinite-place signs and finite local characters
(`thesis.tex`, lines 672–687). -/
def integralIdeleDualEquivTotallyReal (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    TauCeti.continuousZModDual 2 (integralIdeles K) ≃
      (InfinitePlace K → ZMod 2) × LocalCharFamily K where
  toFun χ :=
    (fun w ↦ Multiplicative.toAdd (χ.toMul (ofInfiniteUnit K w (-1))),
      ⟨fun v ↦ localComponent K v χ, finite_support_localComponent χ⟩)
  invFun cf :=
    let S : Finset (HeightOneSpectrum (𝓞 K)) := cf.2.2.toFinset
    let ψ : integralIdeles K →* Multiplicative (ZMod 2) :=
      { toFun := fun x ↦
          (∏ w : InfinitePlace K,
            (realSignChar (IsTotallyReal.isReal w) (integralIdeleInfCoord K w x)) ^
              (cf.1 w).val) *
            ∏ v ∈ S, cf.2.1 v (integralIdeleUnitCoord K v x)
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [map_mul, mul_pow, Finset.prod_mul_distrib]
          exact mul_mul_mul_comm _ _ _ _ }
    have hcont_inf : Continuous (fun x : integralIdeles K ↦
        ∏ w : InfinitePlace K,
          (realSignChar (IsTotallyReal.isReal w) (integralIdeleInfCoord K w x)) ^
            (cf.1 w).val) :=
      continuous_finset_prod' Finset.univ fun w _ ↦
        ((realSignChar (IsTotallyReal.isReal w)).continuous_toFun.comp
          (integralIdeleInfCoord K w).continuous_toFun).pow _
    have hcont_fin : Continuous (fun x : integralIdeles K ↦
        ∏ v ∈ S, cf.2.1 v (integralIdeleUnitCoord K v x)) :=
      continuous_finset_prod' S fun v _ ↦
        (localUnitChar_continuous (cf.2.1 v)).comp (integralIdeleUnitCoord K v).continuous_toFun
    Additive.ofMul ⟨ψ, hcont_inf.mul hcont_fin⟩
  left_inv χ := by
    classical
    apply Additive.toMul.injective
    ext x
    have hker_open : IsOpen (χ.toMul.toMonoidHom.ker : Set (integralIdeles K)) :=
      χ.toMul.continuous_toFun.isOpen_preimage {1} (isOpen_discrete _)
    have hV_open : IsOpen ((χ.toMul.toMonoidHom.ker.map (integralIdeles K).subtype :
        Subgroup (IdeleGroup (𝓞 K) K)) : Set (IdeleGroup (𝓞 K) K)) :=
      (isOpen_integralIdeles K).isOpenMap_subtype_val _ hker_open
    obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_le_of_isOpen _ hV_open
    have hloc_out : ∀ v ∉ 𝔪.support, localComponent K v χ = 1 := fun v hv ↦ by
      ext u
      have hexp : 𝔪.exponent v = 0 := by
        by_contra hne
        exact hv ((𝔪.mem_support_iff_exponent_ne_zero v).mpr hne)
      have hmem_c : (ofLocalUnit K v u : IdeleGroup (𝓞 K) K) ∈ ideleCongruenceSubgroup 𝔪 := by
        rw [coe_ofLocalUnit_apply, ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hexp]
        exact u.2
      obtain ⟨y, hy_ker, hy_eq⟩ := h𝔪 hmem_c
      rw [localComponent_apply, ← Subtype.ext hy_eq]
      exact MonoidHom.mem_ker.mp hy_ker
    let p_inf : integralIdeles K :=
      ∏ w : InfinitePlace K, ofInfiniteUnit K w (integralIdeleInfCoord K w x)
    let p_fin : integralIdeles K :=
      ∏ v ∈ 𝔪.support, ofLocalUnit K v (integralIdeleUnitCoord K v x)
    let y : integralIdeles K := (p_inf * p_fin)⁻¹ * x
    have hp_inf_fin : ∀ v : HeightOneSpectrum (𝓞 K), integralIdeleUnitCoord K v p_inf = 1 :=
      fun v ↦ by simp [p_inf, map_prod]
    have hp_fin_inf : ∀ w : InfinitePlace K, integralIdeleInfCoord K w p_fin = 1 :=
      fun w ↦ by simp [p_fin, map_prod]
    have hp_inf_inf : ∀ w : InfinitePlace K,
        integralIdeleInfCoord K w p_inf = integralIdeleInfCoord K w x := fun w ↦ by
      simp only [p_inf, map_prod]
      rw [Finset.prod_eq_single w]
      · exact integralIdeleInfCoord_ofInfiniteUnit_self w _
      · intro w' _ hne; exact integralIdeleInfCoord_ofInfiniteUnit_of_ne hne.symm _
      · intro h; exact absurd (Finset.mem_univ w) h
    have hp_fin_fin : ∀ v : HeightOneSpectrum (𝓞 K),
        integralIdeleUnitCoord K v p_fin =
          if v ∈ 𝔪.support then integralIdeleUnitCoord K v x else 1 := fun v ↦ by
      simp only [p_fin, map_prod]
      by_cases hv : v ∈ 𝔪.support
      · rw [ite_eq_left hv, Finset.prod_eq_single v]
        · exact integralIdeleUnitCoord_ofLocalUnit_self v _
        · intro v' _ hne; exact integralIdeleUnitCoord_ofLocalUnit_of_ne hne.symm _
        · intro h; exact absurd hv h
      · rw [ite_eq_right hv, Finset.prod_eq_one]
        intro v' hv'
        exact integralIdeleUnitCoord_ofLocalUnit_of_ne (fun h : v = v' ↦ hv (by rwa [h])) _
    have hy_fin : ∀ v : HeightOneSpectrum (𝓞 K),
        v.ideleFiniteCoord y.1 = if v ∈ 𝔪.support then 1 else v.ideleFiniteCoord x.1 := fun v ↦ by
      rw [← coe_integralIdeleUnitCoord_apply, map_mul, map_inv, map_mul, hp_inf_fin, one_mul,
        hp_fin_fin]
      split_ifs <;> simp
    have hy_inf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord y.1 = 1 := fun w ↦ by
      rw [← integralIdeleInfCoord_apply, map_mul, map_inv, map_mul, hp_inf_inf, hp_fin_inf,
        mul_one, inv_mul_cancel]
    have hy_mem : y.1 ∈ ideleCongruenceSubgroup 𝔪 := by
      refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun w _ ↦ ?_⟩
      · rw [hy_fin]; split_ifs
        · simp
        · exact mem_integralIdeles_iff.mp x.2 v
      · have hvs : v ∈ 𝔪.support := (𝔪.mem_support_iff v).mpr hv
        rw [hy_fin, ite_eq_left hvs, Units.val_one, sub_self, map_zero]
        exact zero_le
      · rw [hy_inf w.1, Units.val_one, map_one]; exact zero_lt_one
    obtain ⟨z, hz_ker, hzy⟩ := h𝔪 hy_mem
    have hy_ker : χ.toMul y = 1 := (Subtype.ext hzy) ▸ MonoidHom.mem_ker.mp hz_ker
    have hx_eq : χ.toMul x = χ.toMul p_inf * χ.toMul p_fin := by
      have hm : χ.toMul (p_inf * p_fin)⁻¹ * χ.toMul x = 1 := by rw [← map_mul]; exact hy_ker
      rw [map_inv, inv_mul_eq_one] at hm
      rw [← hm, map_mul]
    have hinf_part : χ.toMul p_inf =
        ∏ w : InfinitePlace K,
          (realSignChar (IsTotallyReal.isReal w) (integralIdeleInfCoord K w x)) ^
            (Multiplicative.toAdd (χ.toMul (ofInfiniteUnit K w (-1)))).val := by
      simp only [p_inf, map_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      let φw : w.Completionˣ →* Multiplicative (ZMod 2) :=
        χ.toMul.toMonoidHom.comp (ofInfiniteUnit K w).toMonoidHom
      have hφ := realPlaceChar_apply (IsTotallyReal.isReal w) φw (integralIdeleInfCoord K w x)
      change φw (integralIdeleInfCoord K w x) = _
      rw [hφ]
      change (if 0 < Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal w)
          (integralIdeleInfCoord K w x : w.Completion) then 1
        else χ.toMul (ofInfiniteUnit K w (-1))) =
        (if 0 < Completion.extensionEmbeddingOfIsReal (IsTotallyReal.isReal w)
          (integralIdeleInfCoord K w x : w.Completion) then 1
        else Multiplicative.ofAdd (1 : ZMod 2)) ^
          (Multiplicative.toAdd (χ.toMul (ofInfiniteUnit K w (-1)))).val
      split_ifs
      · simp
      · obtain ⟨a, ha⟩ := Multiplicative.ofAdd.surjective (χ.toMul (ofInfiniteUnit K w (-1)))
        rw [← ha, toAdd_ofAdd, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have hfin_part : χ.toMul p_fin =
        ∏ v ∈ (finite_support_localComponent χ).toFinset,
          localComponent K v χ (integralIdeleUnitCoord K v x) := by
      simp only [p_fin, map_prod, ← localComponent_apply]
      have hsub1 : Function.mulSupport
          (fun v : HeightOneSpectrum (𝓞 K) ↦
            localComponent K v χ (integralIdeleUnitCoord K v x)) ⊆ 𝔪.support := fun v hv ↦ by
        rw [Finset.mem_coe]
        by_contra hvn
        exact hv (by dsimp only; rw [hloc_out v hvn, MonoidHom.one_apply])
      have hsub2 : Function.mulSupport
          (fun v : HeightOneSpectrum (𝓞 K) ↦
            localComponent K v χ (integralIdeleUnitCoord K v x)) ⊆
          (finite_support_localComponent χ).toFinset := fun v hv ↦ by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro h1; exact hv (by dsimp only; rw [h1, MonoidHom.one_apply])
      rw [← finprod_eq_prod_of_mulSupport_subset _ hsub1,
        ← finprod_eq_prod_of_mulSupport_subset _ hsub2]
    exact (hx_eq.trans (congrArg₂ (· * ·) hinf_part hfin_part)).symm
  right_inv := fun ⟨c, f⟩ ↦ by
    classical
    refine Prod.ext (funext fun w ↦ ?_) (Subtype.ext (funext fun v ↦ ?_))
    · dsimp only
      have hprod_w : (∏ w' : InfinitePlace K,
            (realSignChar (IsTotallyReal.isReal w')
              (integralIdeleInfCoord K w' (ofInfiniteUnit K w (-1)))) ^ (c w').val) =
          Multiplicative.ofAdd (c w) := by
        rw [Finset.prod_eq_single w]
        · rw [integralIdeleInfCoord_ofInfiniteUnit_self, realSignChar_neg_one, ← ofAdd_nsmul,
            nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · intro w' _ hne
          rw [integralIdeleInfCoord_ofInfiniteUnit_of_ne hne, map_one, one_pow]
        · intro h; exact absurd (Finset.mem_univ w) h
      have hprod_v : (∏ v ∈ f.2.toFinset,
          f.1 v (integralIdeleUnitCoord K v (ofInfiniteUnit K w (-1)))) = 1 := by
        refine Finset.prod_eq_one fun v _ ↦ ?_
        rw [integralIdeleUnitCoord_ofInfiniteUnit, map_one]
      change Multiplicative.toAdd
        ((∏ w' : InfinitePlace K,
            (realSignChar (IsTotallyReal.isReal w')
              (integralIdeleInfCoord K w' (ofInfiniteUnit K w (-1)))) ^ (c w').val) *
          ∏ v ∈ f.2.toFinset,
            f.1 v (integralIdeleUnitCoord K v (ofInfiniteUnit K w (-1)))) = c w
      rw [hprod_w, hprod_v, mul_one, toAdd_ofAdd]
    · refine MonoidHom.ext fun u ↦ ?_
      dsimp only
      rw [localComponent_apply]
      have hprod_w : (∏ w : InfinitePlace K,
          (realSignChar (IsTotallyReal.isReal w)
            (integralIdeleInfCoord K w (ofLocalUnit K v u))) ^ (c w).val) = 1 := by
        refine Finset.prod_eq_one fun w _ ↦ ?_
        rw [integralIdeleInfCoord_ofLocalUnit, map_one, one_pow]
      change (∏ w : InfinitePlace K,
          (realSignChar (IsTotallyReal.isReal w)
            (integralIdeleInfCoord K w (ofLocalUnit K v u))) ^ (c w).val) *
          (∏ v' ∈ f.2.toFinset, f.1 v' (integralIdeleUnitCoord K v' (ofLocalUnit K v u))) =
        f.1 v u
      rw [hprod_w, one_mul]
      by_cases hv : v ∈ f.2.toFinset
      · rw [Finset.prod_eq_single v]
        · rw [integralIdeleUnitCoord_ofLocalUnit_self]
        · intro v' _ hne
          rw [integralIdeleUnitCoord_ofLocalUnit_of_ne hne, map_one]
        · intro h; exact absurd hv h
      · rw [Finset.prod_eq_one]
        · have hf1 : f.1 v = 1 := by
            by_contra hne
            exact hv (f.2.mem_toFinset.mpr hne)
          rw [hf1, MonoidHom.one_apply]
        · intro v' hv'
          rw [integralIdeleUnitCoord_ofLocalUnit_of_ne (fun h : v' = v ↦ hv (by rwa [← h])),
            map_one]

theorem integralIdeleConductor_totallyReal {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    integralIdeleConductor χ =
      localCharFamilyConductor (integralIdeleDualEquivTotallyReal K χ).2 := by
  rw [integralIdeleConductor_def, localCharFamilyConductor_def]
  rfl

theorem absIntegralIdeleConductor_totallyReal {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    absIntegralIdeleConductor χ =
      absLocalCharFamilyConductor (integralIdeleDualEquivTotallyReal K χ).2 := by
  rw [absIntegralIdeleConductor_def, absLocalCharFamilyConductor_def,
    integralIdeleConductor_totallyReal]

/-- On a real quadratic field $K$, there are $4$ infinite-place sign choices for every finite
local character family, so `charCountExact K n = 4 * localCharFamilyCountExact K n`. -/
theorem charCountExact_real_quadratic_eq_four_mul (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) (n : ℕ) :
    charCountExact K n = 4 * localCharFamilyCountExact K n := by
  classical
  have hcard_inf : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    exact (IsTotallyReal.finrank K).symm.trans hK
  have hcard_signs : Nat.card (InfinitePlace K → ZMod 2) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, hcard_inf]
    norm_num
  rw [charCountExact_def, localCharFamilyCountExact_def]
  let E := integralIdeleDualEquivTotallyReal K
  let eqv : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n} ≃
      (InfinitePlace K → ZMod 2) ×
        {f : LocalCharFamily K // absLocalCharFamilyConductor f = n} :=
    { toFun := fun ⟨χ, hχ⟩ ↦
        ((E χ).1, ⟨(E χ).2, (absIntegralIdeleConductor_totallyReal χ).symm.trans hχ⟩)
      invFun := fun ⟨c, ⟨f, hf⟩⟩ ↦
        ⟨E.symm (c, f), by
          rw [absIntegralIdeleConductor_totallyReal, E.apply_symm_apply, hf]⟩
      left_inv := fun ⟨χ, _⟩ ↦ Subtype.ext (E.symm_apply_apply χ)
      right_inv := fun ⟨c, ⟨f, _⟩⟩ ↦ by
        dsimp only
        have h := E.apply_symm_apply (c, f)
        exact Prod.ext (congrArg (fun p ↦ p.1) h) (Subtype.ext (congrArg (fun p ↦ p.2) h)) }
  rw [Nat.card_congr eqv, Nat.card_prod, hcard_signs]

/-- On any real quadratic field $K$, Section 7's unconditioned series `simplifiedCountingFunction`
equals $4$ times the finite-place Euler product $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$. -/
theorem simplifiedCountingFunction_real_quadratic_eq_four_mul (K : Type*) [Field K]
    [NumberField K] [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) {s : ℂ} (hs : 1 < s.re) :
    simplifiedCountingFunction K s = 4 * ∏' v : HeightOneSpectrum (𝓞 K), localFactor v s := by
  have hhp := localCharFamilyCountingFunction_hasProd K hs
  rw [hhp.2.tprod_eq, localCharFamilyCountingFunction_def, simplifiedCountingFunction_def]
  have hfn : (fun n ↦ (charCountExact K n : ℂ)) =
      (4 : ℂ) • fun n ↦ (localCharFamilyCountExact K n : ℂ) := by
    ext n
    simp [charCountExact_real_quadratic_eq_four_mul K hK n, Pi.smul_apply, smul_eq_mul]
  rw [hfn, LSeries_smul]

end RealInfinitePlaces

/-! ### Section 10 Unit-Vanishing Counting Function and Erratum Counterexample -/

section RealUnitVanishingCounting

/-- Number of continuous characters $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ of
absolute conductor $n$ vanishing on all global units $\mathcal{O}_K^\times$ (`thesis.tex`,
lines 673–688). -/
def unitVanishingCharCountExact (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
    absIntegralIdeleConductor χ = n ∧ ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1}

/-- Section 10's unit-vanishing character counting series (`thesis.tex`, lines 675–683). -/
def unitVanishingCountingFunction (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (unitVanishingCharCountExact K n : ℂ)) s

private lemma realSignChar_unitToIntegralIdele {K : Type*} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) (u : (𝓞 K)ˣ) :
    realSignChar hw (integralIdeleInfCoord K w (unitToIntegralIdele K u)) =
      if 0 < w.embedding_of_isReal hw ((u : 𝓞 K) : K) then 1 else Multiplicative.ofAdd 1 := by
  rw [realSignChar_apply, integralIdeleInfCoord_apply, coe_unitToIntegralIdele_apply,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding]
  have hcoe : ((Units.map (algebraMap K w.Completion).toMonoidHom
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) : w.Completion) =
      algebraMap K w.Completion ((u : 𝓞 K) : K) := by
    simp [RingOfIntegers.coe_eq_algebraMap]
  have hemb : Completion.extensionEmbeddingOfIsReal hw
      (algebraMap K w.Completion ((u : 𝓞 K) : K)) =
      w.embedding_of_isReal hw ((u : 𝓞 K) : K) := by
    rw [AbsoluteValue.Completion.algebraMap_def (v := w.1)]
    change Completion.extensionEmbeddingOfIsReal hw
        (((WithAbs.equiv w.1).symm ((u : 𝓞 K) : K) : WithAbs w.1) : w.Completion) =
      w.embedding_of_isReal hw ((u : 𝓞 K) : K)
    rw [Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
  rw [hcoe, hemb]

/-- In any real quadratic field $K$ possessing a unit of norm $-1$, every fundamental unit has norm
$-1$ and takes opposite signs at the two real infinite places of $K$. -/
private lemma exists_fundamental_unit_opposite_signs (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) :
    ∃ (ε₀ : (𝓞 K)ˣ) (w_pos w_neg : InfinitePlace K),
      w_pos ≠ w_neg ∧
      (∀ w : InfinitePlace K, w = w_pos ∨ w = w_neg) ∧
      (∀ u : (𝓞 K)ˣ, ∃ (b : Bool) (k : ℤ), u = (if b then (-1 : (𝓞 K)ˣ) else 1) * ε₀ ^ k) ∧
      0 < w_pos.embedding_of_isReal (IsTotallyReal.isReal w_pos) ((ε₀ : 𝓞 K) : K) ∧
      w_neg.embedding_of_isReal (IsTotallyReal.isReal w_neg) ((ε₀ : 𝓞 K) : K) < 0 := by
  classical
  have hcard_inf : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    exact (IsTotallyReal.finrank K).symm.trans hK
  have huniv_card : (Finset.univ : Finset (InfinitePlace K)).card = 2 := by
    rw [Finset.card_univ]; exact hcard_inf
  obtain ⟨w₁, w₂, hne12, huniv12⟩ := Finset.card_eq_two.mp huniv_card
  have hall_w : ∀ w : InfinitePlace K, w = w₁ ∨ w = w₂ := fun w ↦ by
    have hm : w ∈ ({w₁, w₂} : Finset (InfinitePlace K)) := huniv12 ▸ Finset.mem_univ w
    simpa using hm
  have hrank : rank K = 1 :=
    Units.rank_eq_one_of_finrank_eq_two_of_isReal hK (IsTotallyReal.isReal w₁)
  let i₀ : Fin (rank K) := Fin.cast hrank.symm 0
  let ε₀ : (𝓞 K)ˣ := fundSystem K i₀
  have hdecomp : ∀ u : (𝓞 K)ˣ,
      ∃ (b : Bool) (k : ℤ), u = (if b then (-1 : (𝓞 K)ˣ) else 1) * ε₀ ^ k := by
    intro u
    let p := unitsMulEquivTorsionProdMultiplicative K u
    have hu_eq : u = (p.1 : (𝓞 K)ˣ) * ∏ i : Fin (rank K),
        fundSystem K i ^ (Multiplicative.toAdd p.2 i) := by
      conv_lhs => rw [← (unitsMulEquivTorsionProdMultiplicative K).symm_apply_apply u]
      exact unitsMulEquivTorsionProdMultiplicative_symm_apply K p.1 p.2
    let hfin1 : Unique (Fin (rank K)) :=
      { default := i₀
        uniq := fun j ↦ by
          apply Fin.ext
          have hj := j.isLt
          have hi := i₀.isLt
          omega }
    have hprod_eq : (∏ i : Fin (rank K), fundSystem K i ^ (Multiplicative.toAdd p.2 i)) =
        ε₀ ^ (Multiplicative.toAdd p.2 i₀) := by
      rw [Finset.univ_unique, Finset.prod_singleton]
      rfl
    rw [hprod_eq] at hu_eq
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
      (IsTotallyReal.isReal w₁) p.1 with h1 | hm1
    · exact ⟨false, Multiplicative.toAdd p.2 i₀, by simpa [h1] using hu_eq⟩
    · exact ⟨true, Multiplicative.toAdd p.2 i₀, by simpa [hm1] using hu_eq⟩
  have hnorm_neg1 : Algebra.norm ℚ (-1 : K) = 1 := by
    rw [show (-1 : K) = algebraMap ℚ K (-1 : ℚ) by simp, Algebra.norm_algebraMap, hK]
    norm_num
  have hnorm_ε₀ : Algebra.norm ℚ ((ε₀ : 𝓞 K) : K) = -1 := by
    obtain ⟨u, hu_n⟩ := hu_neg1
    obtain ⟨b, k, rfl⟩ := hdecomp u
    let N_unit : (𝓞 K)ˣ →* ℤˣ := Units.map (Algebra.norm ℤ)
    have hN_neg1 : N_unit (-1) = 1 := by
      apply Units.ext
      rw [Units.val_one]
      have hq : ((N_unit (-1) : ℤ) : ℚ) = 1 := by
        change (Algebra.norm ℤ ((-1 : (𝓞 K)ˣ) : 𝓞 K) : ℚ) = 1
        rw [Algebra.coe_norm_int]
        simpa only [Units.val_neg, Units.val_one, map_neg, map_one] using hnorm_neg1
      exact_mod_cast hq
    have hN_pm : N_unit (if b then (-1 : (𝓞 K)ˣ) else 1) = 1 := by
      cases b
      · simp
      · simpa using hN_neg1
    have hu_z : (N_unit ((if b then (-1 : (𝓞 K)ˣ) else 1) * ε₀ ^ k) : ℤ) = -1 := by
      have hq : ((N_unit ((if b then (-1 : (𝓞 K)ˣ) else 1) * ε₀ ^ k) : ℤ) : ℚ) = -1 := by
        change (Algebra.norm ℤ (((if b then (-1 : (𝓞 K)ˣ) else 1) * ε₀ ^ k : (𝓞 K)ˣ) :
          𝓞 K) : ℚ) = -1
        rwa [Algebra.coe_norm_int]
      exact_mod_cast hq
    rw [map_mul, hN_pm, one_mul, map_zpow] at hu_z
    rcases Int.units_eq_one_or (N_unit ε₀) with h1 | hm1
    · rw [h1, one_zpow, Units.val_one] at hu_z
      norm_num at hu_z
    · rw [← Algebra.coe_norm_int]
      have hz : Algebra.norm ℤ (ε₀ : 𝓞 K) = -1 := congrArg Units.val hm1
      exact_mod_cast hz
  have hnot_tp : ¬ IsTotallyPositive ((ε₀ : 𝓞 K) : K) := fun htp ↦ by
    have hnn := norm_nonneg_of_isTotallyPositive htp
    linarith
  have hnot_tp_neg : ¬ IsTotallyPositive (-((ε₀ : 𝓞 K) : K)) := fun htp ↦ by
    have hnn := norm_nonneg_of_isTotallyPositive htp
    have hneg_eq : Algebra.norm ℚ (-((ε₀ : 𝓞 K) : K)) = -1 := by
      rw [show -((ε₀ : 𝓞 K) : K) = (-1 : K) * ((ε₀ : 𝓞 K) : K) by ring, map_mul,
        hnorm_neg1, one_mul, hnorm_ε₀]
    linarith
  have h1_ne0 : w₁.embedding_of_isReal (IsTotallyReal.isReal w₁) ((ε₀ : 𝓞 K) : K) ≠ 0 := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    exact ((ε₀.isUnit.map (algebraMap (𝓞 K) K)).map
      (w₁.embedding_of_isReal (IsTotallyReal.isReal w₁))).ne_zero
  have h2_ne0 : w₂.embedding_of_isReal (IsTotallyReal.isReal w₂) ((ε₀ : 𝓞 K) : K) ≠ 0 := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    exact ((ε₀.isUnit.map (algebraMap (𝓞 K) K)).map
      (w₂.embedding_of_isReal (IsTotallyReal.isReal w₂))).ne_zero
  rcases lt_or_gt_of_ne h1_ne0 with h1_neg | h1_pos
  · have h2_pos : 0 < w₂.embedding_of_isReal (IsTotallyReal.isReal w₂) ((ε₀ : 𝓞 K) : K) := by
      rcases lt_or_gt_of_ne h2_ne0 with h2_neg | h2_pos
      · exfalso; apply hnot_tp_neg
        refine isTotallyPositive_iff.mpr fun w _ ↦ ?_
        rw [map_neg, neg_pos]
        rcases hall_w w with rfl | rfl
        · exact h1_neg
        · exact h2_neg
      · exact h2_pos
    exact ⟨ε₀, w₂, w₁, hne12.symm, fun w ↦ (hall_w w).symm, hdecomp, h2_pos, h1_neg⟩
  · have h2_neg : w₂.embedding_of_isReal (IsTotallyReal.isReal w₂) ((ε₀ : 𝓞 K) : K) < 0 := by
      rcases lt_or_gt_of_ne h2_ne0 with h2_neg | h2_pos
      · exact h2_neg
      · exfalso; apply hnot_tp
        refine isTotallyPositive_iff.mpr fun w _ ↦ ?_
        rcases hall_w w with rfl | rfl
        · exact h1_pos
        · exact h2_pos
    exact ⟨ε₀, w₁, w₂, hne12, hall_w, hdecomp, h1_pos, h2_neg⟩

/-- Canonical restriction map projecting a unit-vanishing integral-idèle character
$\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ onto its finite-place local character
family (`thesis.tex`, lines 686–688). -/
def unitVanishingToLocalChars (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1}) :
    LocalCharFamily K :=
  (integralIdeleDualEquivTotallyReal K χ.1).2

/-- **Core bijection of Section 10 (`thesis.tex`, lines 686–688)**: on a real quadratic field $K$
possessing a unit of norm $-1$, `unitVanishingToLocalChars K` is a bijection between continuous
characters $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ vanishing on
$\mathcal{O}_K^\times$ and finite-place local character families `LocalCharFamily K`. -/
theorem bijective_unitVanishingToLocalChars (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) :
    Function.Bijective (unitVanishingToLocalChars K) := by
  classical
  let E := integralIdeleDualEquivTotallyReal K
  obtain ⟨ε₀, w_pos, w_neg, hne_pm, hall_w, hdecomp, hε_pos, hε_neg⟩ :=
    exists_fundamental_unit_opposite_signs K hK hu_neg1
  let finEval (f : LocalCharFamily K) (u : (𝓞 K)ˣ) : ZMod 2 :=
    Multiplicative.toAdd (∏ v ∈ f.2.toFinset,
      f.1 v (integralIdeleUnitCoord K v (unitToIntegralIdele K u)))
  let signChoice (f : LocalCharFamily K) : InfinitePlace K → ZMod 2 := fun w ↦
    if w = w_pos then finEval f (-1) + finEval f ε₀ else finEval f ε₀
  have huniv_w : (Finset.univ : Finset (InfinitePlace K)) = {w_pos, w_neg} := by
    ext w; simp [hall_w w]
  have hvanish_iff : ∀ (c : InfinitePlace K → ZMod 2) (f : LocalCharFamily K),
      (∀ u : (𝓞 K)ˣ, (E.symm (c, f)).toMul (unitToIntegralIdele K u) = 1) ↔
        c = signChoice f := by
    intro c f
    have heval_u : ∀ u : (𝓞 K)ˣ,
        Multiplicative.toAdd ((E.symm (c, f)).toMul (unitToIntegralIdele K u)) =
          (if 0 < w_pos.embedding_of_isReal (IsTotallyReal.isReal w_pos) ((u : 𝓞 K) : K)
            then (0 : ZMod 2) else c w_pos) +
          (if 0 < w_neg.embedding_of_isReal (IsTotallyReal.isReal w_neg) ((u : 𝓞 K) : K)
            then (0 : ZMod 2) else c w_neg) +
          finEval f u := by
      intro u
      change Multiplicative.toAdd
        ((∏ w : InfinitePlace K,
            (realSignChar (IsTotallyReal.isReal w)
              (integralIdeleInfCoord K w (unitToIntegralIdele K u))) ^ (c w).val) *
          ∏ v ∈ f.2.toFinset, f.1 v (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) = _
      rw [toAdd_mul, huniv_w, Finset.prod_pair hne_pm, toAdd_mul, realSignChar_unitToIntegralIdele,
        realSignChar_unitToIntegralIdele]
      congr 1; congr 1
      · split_ifs
        · simp
        · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, toAdd_ofAdd]
      · split_ifs
        · simp
        · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, toAdd_ofAdd]
    have hm1_p : ¬ 0 < w_pos.embedding_of_isReal (IsTotallyReal.isReal w_pos)
        (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) := by simp
    have hm1_m : ¬ 0 < w_neg.embedding_of_isReal (IsTotallyReal.isReal w_neg)
        (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) := by simp
    have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
    constructor
    · intro hall
      have h_eps : c w_neg + finEval f ε₀ = 0 := by
        have h := congrArg Multiplicative.toAdd (hall ε₀)
        rw [toAdd_one, heval_u ε₀, ite_eq_left hε_pos, ite_eq_right hε_neg.not_gt, zero_add] at h
        exact h
      have h_m1 : c w_pos + c w_neg + finEval f (-1) = 0 := by
        have h := congrArg Multiplicative.toAdd (hall (-1))
        rw [toAdd_one, heval_u (-1), ite_eq_right hm1_p, ite_eq_right hm1_m] at h
        exact h
      have hcw_m : c w_neg = finEval f ε₀ := by
        calc c w_neg = (c w_neg + finEval f ε₀) + finEval f ε₀ := by
              rw [add_assoc, h2z, add_zero]
          _ = finEval f ε₀ := by rw [h_eps, zero_add]
      have hcw_p : c w_pos = finEval f (-1) + finEval f ε₀ := by
        rw [hcw_m] at h_m1
        calc c w_pos = (c w_pos + finEval f ε₀ + finEval f (-1)) +
            (finEval f (-1) + finEval f ε₀) := by
              have : ∀ a x y : ZMod 2, (a + y + x) + (x + y) = a := by decide
              exact (this _ _ _).symm
          _ = finEval f (-1) + finEval f ε₀ := by rw [h_m1, zero_add]
      funext w
      rcases hall_w w with rfl | rfl
      · simp [signChoice, hcw_p]
      · simp [signChoice, hne_pm.symm, hcw_m]
    · rintro rfl u
      have h_eps : (E.symm (signChoice f, f)).toMul (unitToIntegralIdele K ε₀) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one, heval_u ε₀, ite_eq_left hε_pos, ite_eq_right hε_neg.not_gt]
        simp [signChoice, hne_pm.symm, h2z]
      have h_m1 : (E.symm (signChoice f, f)).toMul (unitToIntegralIdele K (-1)) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one, heval_u (-1), ite_eq_right hm1_p, ite_eq_right hm1_m]
        dsimp only [signChoice]
        rw [ite_eq_left rfl, ite_eq_right hne_pm.symm]
        have : ∀ x y : ZMod 2, (x + y) + y + x = 0 := by decide
        exact this _ _
      obtain ⟨b, k, rfl⟩ := hdecomp u
      rw [map_mul, map_mul, map_zpow, map_zpow, h_eps, one_zpow, mul_one]
      cases b
      · simp
      · exact h_m1
  let inv : LocalCharFamily K →
      {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
    fun f ↦ ⟨E.symm (signChoice f, f), (hvanish_iff (signChoice f) f).mpr rfl⟩
  have hleft : Function.LeftInverse inv (unitVanishingToLocalChars K) := fun χ ↦ by
    apply Subtype.ext
    dsimp only [inv, unitVanishingToLocalChars]
    have hc : (E χ.1).1 = signChoice (E χ.1).2 :=
      (hvanish_iff (E χ.1).1 (E χ.1).2).mp (by simpa [Prod.mk.eta] using χ.2)
    calc E.symm (signChoice (E χ.1).2, (E χ.1).2)
        = E.symm ((E χ.1).1, (E χ.1).2) := by rw [hc]
      _ = χ.1 := E.symm_apply_apply χ.1
  have hright : Function.RightInverse inv (unitVanishingToLocalChars K) := fun f ↦ by
    dsimp only [inv, unitVanishingToLocalChars]
    simp [E]
  exact ⟨hleft.injective, hright.surjective⟩

theorem unitVanishingToLocalChars_conductor {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K]
    (χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1}) :
    absIntegralIdeleConductor χ.1 =
      absLocalCharFamilyConductor (unitVanishingToLocalChars K χ) :=
  absIntegralIdeleConductor_totallyReal χ.1

theorem unitVanishingToLocalChars_zero_iff {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1)
    (χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1}) :
    χ.1 = 0 ↔ (unitVanishingToLocalChars K χ).1 = 1 := by
  let z₀ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} := ⟨0, fun _ ↦ rfl⟩
  have hz₀ : (unitVanishingToLocalChars K z₀).1 = 1 :=
    funext fun v ↦ localComponent_zero v
  constructor
  · intro h0
    have hsub : χ = z₀ := Subtype.ext h0
    rw [hsub, hz₀]
  · intro hf1
    have hE_eq : unitVanishingToLocalChars K χ = unitVanishingToLocalChars K z₀ :=
      Subtype.ext (hf1.trans hz₀.symm)
    have hsub := (bijective_unitVanishingToLocalChars K hK hu_neg1).1 hE_eq
    exact congrArg (fun z ↦ z.1) hsub

theorem unitVanishingCharCountExact_eq_localCharFamilyCountExact (K : Type*) [Field K]
    [NumberField K] [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) (n : ℕ) :
    unitVanishingCharCountExact K n = localCharFamilyCountExact K n := by
  rw [unitVanishingCharCountExact, localCharFamilyCountExact_def]
  let E := Equiv.ofBijective (unitVanishingToLocalChars K)
    (bijective_unitVanishingToLocalChars K hK hu_neg1)
  refine Nat.card_congr
    { toFun := fun ⟨χ, hn, hu⟩ ↦ ⟨E ⟨χ, hu⟩, by
        rw [Equiv.ofBijective_apply, ← unitVanishingToLocalChars_conductor ⟨χ, hu⟩]
        exact hn⟩
      invFun := fun ⟨f, hfn⟩ ↦
        let χ := E.symm f
        ⟨χ.1, by
          have hE : unitVanishingToLocalChars K χ = f := E.apply_symm_apply f
          rw [unitVanishingToLocalChars_conductor χ, hE, hfn], χ.2⟩
      left_inv := fun ⟨χ, _, hu⟩ ↦ by
        have h := E.symm_apply_apply ⟨χ, hu⟩
        exact Subtype.ext (congrArg (fun z ↦ z.1) h)
      right_inv := fun ⟨f, _⟩ ↦ by
        dsimp only
        exact Subtype.ext (E.apply_symm_apply f) }

/-- **Section 10 Counting Function Theorem (Euler-product part, `thesis.tex`, lines 674–679)**:
for a real quadratic field $K$ with a unit of norm $-1$, the unit-vanishing counting series
converges on $\mathrm{Re}(s) > 1$ and equals $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(s)$. -/
theorem unitVanishingCountingFunction_eq_eulerProduct (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (unitVanishingCharCountExact K n : ℂ)) s ∧
      unitVanishingCountingFunction K s = ∏' v : HeightOneSpectrum (𝓞 K), localFactor v s := by
  have hhp := localCharFamilyCountingFunction_hasProd K hs
  have hfn : (fun n ↦ (unitVanishingCharCountExact K n : ℂ)) =
      fun n ↦ (localCharFamilyCountExact K n : ℂ) :=
    funext fun n ↦ by rw [unitVanishingCharCountExact_eq_localCharFamilyCountExact K hK hu_neg1]
  refine ⟨hfn ▸ hhp.1, ?_⟩
  rw [unitVanishingCountingFunction, hfn, ← localCharFamilyCountingFunction_def, hhp.2.tprod_eq]

/-- **Section 10 Counting Function Theorem (Dedekind zeta part, `thesis.tex`, lines 680–684)**:
for a real quadratic field $K$ with a unit of norm $-1$ and $\mathrm{Re}(s) > 1$,
$$f_0^{\mathrm{unit}}(s) = \frac{\zeta_K(s)}{\zeta_K(2s)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(s)}{1 + N(\mathfrak{p})^{-s}}.$$ -/
theorem unitVanishingCountingFunction_eq_dedekindZeta_div (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2)
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) {s : ℂ} (hs : 1 < s.re) :
    unitVanishingCountingFunction K s =
      (NumberField.dedekindZeta K s / NumberField.dedekindZeta K (2 * s)) *
        ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
          localFactor v s / (1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  rw [(unitVanishingCountingFunction_eq_eulerProduct K hK hu_neg1 hs).2,
    localFactor_eulerProduct_eq_dedekindZeta_div K hs]

/-- **Section 10 quadratic-extension counting series identity (`thesis.tex`, line 709)**:
for a real quadratic field $K$ with odd class number and a unit of norm $-1$, on
$\mathrm{Re}(s) > 1$,
$$f_K(s) = \mathfrak{d}_K^{-2s} f_0^{\mathrm{unit}}(s) - \mathfrak{d}_K^{-2s}.$$ -/
theorem countingFunction_real_quadratic_eq (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (quadExtCountExact K n : ℂ)) s ∧
      countingFunction K s =
        ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * unitVanishingCountingFunction K s -
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) := by
  classical
  let d2 : ℕ := (NumberField.discr K).natAbs ^ 2
  have hd_pos : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hd2_pos : 0 < d2 := pow_pos hd_pos 2
  let E_quad := quadraticExtensionsEquivUnitVanishingDual K hodd
  let E_uv := unitVanishingToLocalChars K
  have hcond_one_iff : ∀ χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1},
      absIntegralIdeleConductor χ.1 = 1 ↔ χ.1 = 0 := by
    intro χ
    rw [unitVanishingToLocalChars_conductor χ,
      unitVanishingToLocalChars_zero_iff hK hu_neg1 χ, absLocalCharFamilyConductor_def]
    constructor
    · intro h1
      have htop : localCharFamilyConductor (E_uv χ) = ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
        rw [Submonoid.coe_one, Ideal.one_eq_top]
        exact Ideal.absNorm_eq_one_iff.mp h1
      have hmult := (localCharFamilyConductor_eq_iff (E_uv χ) 1).mp htop
      ext v u
      have _ : CharZero (v.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
      have hm0 : multiplicity v.asIdeal ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = 0 :=
        multiplicity_eq_zero_of_not_dvd fun h ↦
          v.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp (Ideal.one_eq_top (R := 𝓞 K) ▸ h)))
      rw [(localArtinConductor_eq_zero_iff_zmod _).mp ((hmult v).trans hm0), MonoidHom.one_apply,
        Pi.one_apply, MonoidHom.one_apply]
    · intro hf1
      have htop : localCharFamilyConductor (E_uv χ) = ⊤ := by
        rw [localCharFamilyConductor_def, hf1, ← Ideal.one_eq_top]
        exact finprod_eq_one_of_forall_eq_one fun v ↦ by simp [localArtinConductor_one]
      rw [htop, Ideal.absNorm_top]
  have hcount_k : ∀ k : ℕ, 1 ≤ k →
      (quadExtCountExact K (k * d2) : ℂ) =
        (unitVanishingCharCountExact K k : ℂ) - if k = 1 then 1 else 0 := by
    intro k _
    have hquad_eq : quadExtCountExact K (k * d2) =
        Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          χ ≠ 0 ∧ absIntegralIdeleConductor χ = k ∧
            ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} := by
      rw [quadExtCountExact_def]
      refine Nat.card_congr
        { toFun := fun ⟨L, hL⟩ ↦
            have hdisc_eq := (quadExtAbsDiscr_eq_of_unitVanishingDual hodd L).symm.trans hL
            ⟨(E_quad L).1, (E_quad L).2.1, Nat.mul_right_cancel hd2_pos hdisc_eq, (E_quad L).2.2⟩
          invFun := fun ⟨χ, hne, hcond, hu⟩ ↦
            ⟨E_quad.symm ⟨χ, hne, hu⟩, by
              rw [quadExtAbsDiscr_eq_of_unitVanishingDual hodd, E_quad.apply_symm_apply]
              exact congrArg (· * d2) hcond⟩
          left_inv := fun ⟨L, _⟩ ↦ by
            dsimp only
            exact Subtype.ext (E_quad.symm_apply_apply L)
          right_inv := fun ⟨χ, hne, _, hu⟩ ↦ by
            have h := E_quad.apply_symm_apply ⟨χ, hne, hu⟩
            exact Subtype.ext (congrArg (fun z ↦ z.1) h) }
    rw [hquad_eq, unitVanishingCharCountExact]
    by_cases hk_one : k = 1
    · subst hk_one
      simp only [↓reduceIte]
      have hempty : IsEmpty {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          χ ≠ 0 ∧ absIntegralIdeleConductor χ = 1 ∧
            ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
        ⟨fun ⟨χ, hne, h1, hu⟩ ↦ hne ((hcond_one_iff ⟨χ, hu⟩).mp h1)⟩
      let huniq : Unique {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = 1 ∧
            ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
        { default := ⟨0, (hcond_one_iff ⟨0, fun _ ↦ rfl⟩).mpr rfl, fun _ ↦ rfl⟩
          uniq := fun ⟨χ, h1, hu⟩ ↦ Subtype.ext ((hcond_one_iff ⟨χ, hu⟩).mp h1) }
      simp
    · simp only [hk_one, ↓reduceIte, sub_zero]
      congr 1
      exact Nat.card_congr
        { toFun := fun ⟨χ, _, h1, hu⟩ ↦ ⟨χ, h1, hu⟩
          invFun := fun ⟨χ, h1, hu⟩ ↦
            ⟨χ, fun h0 ↦ hk_one (h1.symm.trans ((hcond_one_iff ⟨χ, hu⟩).mpr h0)), h1, hu⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
  have hcount_not_dvd : ∀ n : ℕ, ¬ d2 ∣ n → quadExtCountExact K n = 0 := by
    intro n hndvd
    rw [quadExtCountExact_def]
    have hempty : IsEmpty {L : QuadraticExtensions K // quadExtAbsDiscr L = n} :=
      ⟨fun ⟨L, hL⟩ ↦ hndvd ⟨absIntegralIdeleConductor (quadExtIntegralIdeleZModChar K L),
        by rw [← hL, quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul, mul_comm]⟩⟩
    exact @Nat.card_of_isEmpty _ hempty
  let c_uv : ℕ → ℂ := fun k ↦
    if k = 0 then 0 else (unitVanishingCharCountExact K k : ℂ) - if k = 1 then 1 else 0
  have hsum_uv := (unitVanishingCountingFunction_eq_eulerProduct K hK hu_neg1 hs).1
  have hsum_delta : LSeriesSummable LSeries.delta s :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn
      simp [LSeries.term_delta, hn]
  have hsum_cuv : LSeriesSummable c_uv s := by
    refine (LSeriesSummable_congr s ?_).mp (hsum_uv.sub hsum_delta)
    intro k hk0; simp [c_uv, hk0, LSeries.delta]
  have hval_cuv : LSeries c_uv s = unitVanishingCountingFunction K s - 1 := by
    have hcongr : LSeries c_uv s =
        LSeries ((fun n ↦ (unitVanishingCharCountExact K n : ℂ)) - LSeries.delta) s := by
      refine LSeries_congr (fun {k} hk0 ↦ ?_) s
      simp [c_uv, hk0, LSeries.delta]
    rw [hcongr, LSeries_sub hsum_uv hsum_delta, LSeries_delta, Pi.one_apply,
      unitVanishingCountingFunction]
  have hinj_mul : Function.Injective (fun k : ℕ ↦ k * d2) :=
    fun a b hab ↦ Nat.mul_right_cancel hd2_pos hab
  have hterm_comp : ∀ k : ℕ,
      LSeries.term (fun n ↦ (quadExtCountExact K n : ℂ)) s (k * d2) =
        ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * LSeries.term c_uv s k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkd_ne : k * d2 ≠ 0 := Nat.mul_ne_zero hk0 hd2_pos.ne'
      rw [LSeries.term_of_ne_zero hkd_ne, LSeries.term_of_ne_zero hk0,
        hcount_k k (Nat.one_le_iff_ne_zero.mpr hk0)]
      dsimp only [c_uv, d2]
      rw [ite_eq_right hk0]
      let d : ℕ := (NumberField.discr K).natAbs
      let m : ℕ := d * d
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hm_pow : (m : ℂ) ^ s = (d : ℂ) ^ (2 * s) := by
        dsimp only [m]
        rw [Nat.cast_mul, ← Complex.ofReal_natCast d,
          Complex.mul_cpow_ofReal_nonneg hd_nn hd_nn, Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ hd_ne, two_mul]
      have hmul_cpow : (((k * m : ℕ) : ℂ)) ^ s = (k : ℂ) ^ s * (d : ℂ) ^ (2 * s) := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast k, ← Complex.ofReal_natCast m,
          Complex.mul_cpow_ofReal_nonneg hk_nn hm_nn, Complex.ofReal_natCast,
          Complex.ofReal_natCast, hm_pow]
      rw [show (NumberField.discr K).natAbs ^ 2 = m from sq d, div_eq_mul_inv, div_eq_mul_inv,
        hmul_cpow, mul_inv,
        show -2 * s = -(2 * s) by ring, Complex.cpow_neg]
      ring
  have hsupp_term : ∀ n ∉ Set.range (fun k : ℕ ↦ k * d2),
      LSeries.term (fun m ↦ (quadExtCountExact K m : ℂ)) s n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnd : ¬ d2 ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, by linarith⟩
      rw [LSeries.term_of_ne_zero hn0, hcount_not_dvd n hnd, Nat.cast_zero, zero_div]
  have hhas : LSeriesHasSum (fun n ↦ (quadExtCountExact K n : ℂ)) s
      (((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * LSeries c_uv s) := by
    rw [LSeriesHasSum, ← hinj_mul.hasSum_iff hsupp_term]
    have hsm := LSeriesHasSum.smul (((NumberField.discr K).natAbs : ℂ) ^ (-2 * s))
      hsum_cuv.LSeriesHasSum
    rw [LSeriesHasSum] at hsm
    refine hsm.congr_fun fun k ↦ ?_
    rw [LSeries.term_smul_apply, Function.comp_apply, hterm_comp k]
  refine ⟨hhas.LSeriesSummable, ?_⟩
  rw [countingFunction_def, hhas.LSeries_eq, hval_cuv]
  ring

/-- **Source erratum counterexample (`thesis.tex`, lines 675–683)**: Section 10 reuses the notation
$f_0(s)$ from Section 7 (`thesis.tex`, line 412, `simplifiedCountingFunction`) for the
unit-vanishing counting series (`unitVanishingCountingFunction`). On $K = \mathbb{Q}(\sqrt{5})$
($h_K = 1$, $\mathrm{disc}(K) = 5$, unit of norm $-1$, $2$ unramified), the unconditioned
`simplifiedCountingFunction K 2` is $4$ times $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(2)$ and hence
strictly differs from $\prod_{\mathfrak{p}} g_{\mathfrak{p}}(2)$. -/
theorem real_quadratic_unconditioned_f0_counterexample :
    let _ : Fact (¬ IsSquare (5 : ℤ)) :=
      ⟨by
        rintro ⟨r, hr⟩
        have hle : r ≤ 2 := by nlinarith
        have hge : -2 ≤ r := by nlinarith
        interval_cases r <;> omega⟩
    let K := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
    IsTotallyReal K ∧ Module.finrank ℚ K = 2 ∧ Odd (NumberField.classNumber K) ∧
      NumberField.discr K = 5 ∧
      (∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal →
        v.asIdeal.ramificationIdx ℤ = 1) ∧
      unitVanishingCountingFunction K 2 =
        (∏' v : HeightOneSpectrum (𝓞 K), localFactor v 2) ∧
      simplifiedCountingFunction K 2 =
        4 * (∏' v : HeightOneSpectrum (𝓞 K), localFactor v 2) ∧
      simplifiedCountingFunction K 2 ≠
        (∏' v : HeightOneSpectrum (𝓞 K), localFactor v 2) := by
  let _ : Fact (¬ IsSquare (5 : ℤ)) :=
    ⟨by
      rintro ⟨r, hr⟩
      have hle : r ≤ 2 := by nlinarith
      have hge : -2 ≤ r := by nlinarith
      interval_cases r <;> omega⟩
  let K := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
  let θ : 𝓞 K := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 5))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (5 : ℤ) :=
    QuadraticAlgebra.minpoly_integralSqrt_omega
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := QuadraticAlgebra.adjoin_integralSqrt_omega
  have hsf : Squarefree (5 : ℤ) := Int.squarefree_natAbs.mp (by decide : Nat.Prime 5).squarefree
  have htr : IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by decide)
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K = 5 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf (by decide)
  obtain ⟨hodd, hu, h2⟩ :=
    (real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff K hK).mpr
      ⟨5, by decide, by decide, hdisc⟩
  have huv := (unitVanishingCountingFunction_eq_eulerProduct K hK hu
    (by norm_num : 1 < (2 : ℂ).re)).2
  have hsimp := simplifiedCountingFunction_real_quadratic_eq_four_mul K hK
    (by norm_num : 1 < (2 : ℂ).re)
  have hne0 : (∏' v : HeightOneSpectrum (𝓞 K), localFactor v 2) ≠ 0 := by
    rw [localFactor_eulerProduct_eq_dedekindZeta_div K (by norm_num : 1 < (2 : ℂ).re)]
    have hζ2 : NumberField.dedekindZeta K 2 ≠ 0 :=
      TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num)
    have hζ4 : NumberField.dedekindZeta K (2 * 2) ≠ 0 :=
      TauCeti.dedekindZeta_ne_zero_of_one_lt_re (by norm_num)
    refine mul_ne_zero (div_ne_zero hζ2 hζ4) ?_
    classical
    rw [finprod_cond_eq_prod_of_cond_iff
      (p := fun v : HeightOneSpectrum (𝓞 K) ↦ (2 : 𝓞 K) ∈ v.asIdeal) _
      fun _ ↦ (finite_primes_above_two K).mem_toFinset.symm]
    refine Finset.prod_ne_zero_iff.mpr fun v hv ↦ div_ne_zero ?_
      (one_add_absNorm_cpow_neg_ne_zero v (by norm_num))
    have hv2 : (2 : 𝓞 K) ∈ v.asIdeal := (finite_primes_above_two K).mem_toFinset.mp hv
    have _ := liesOver_span_natCast_of_mem Nat.prime_two hv2
    have he1 := h2 v hv2
    rcases inertiaDeg_eq_one_or_two_of_finrank_eq_two hK Nat.prime_two (v := v) with hf1 | hf2
    · have hN : Ideal.absNorm v.asIdeal = 2 := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver Nat.prime_two v, hf1, pow_one]
      rw [localFactor_split_two hv2 he1 hf1 2, hN, Nat.cast_ofNat,
        show (-2 * (2 : ℂ)) = -((4 : ℕ) : ℂ) by norm_num,
        show (-3 * (2 : ℂ)) = -((6 : ℕ) : ℂ) by norm_num,
        Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast]
      norm_num
    · have hN : Ideal.absNorm v.asIdeal = 4 := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver Nat.prime_two v, hf2]; norm_num
      rw [localFactor_inert_two hv2 he1 hf2 2, hN, Nat.cast_ofNat,
        show (-2 * (2 : ℂ)) = -((4 : ℕ) : ℂ) by norm_num,
        show (-3 * (2 : ℂ)) = -((6 : ℕ) : ℂ) by norm_num,
        Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast]
      norm_num
  refine ⟨htr, hK, hodd, hdisc, hu, h2, huv, hsimp, ?_⟩
  rw [hsimp]
  intro heq
  exact hne0 (by linear_combination (1 / 3 : ℂ) * heq)

end RealUnitVanishingCounting

/-! ### Section 10, Theorem `\label{mainreal}` (`thesis.tex`, lines 697–710) -/

section MainRealTheorem

theorem finite_quadExtAbsDiscr_fiber_of_isTotallyReal {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) (hodd : Odd (NumberField.classNumber K))
    (hu_neg1 : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) (n : ℕ) (hn0 : n ≠ 0) :
    Finite {L : QuadraticExtensions K // quadExtAbsDiscr L = n} := by
  classical
  let d2 : ℕ := (NumberField.discr K).natAbs ^ 2
  have hd2_pos : 0 < d2 := pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) 2
  by_cases hdvd : d2 ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk0 : k ≠ 0 := fun h0 ↦ hn0 (by simp [h0])
    have _ : ∀ I : TauCeti.normFiber K k,
        Finite {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun I ↦ (weightedCharEulerData_eq_sum_localCharFamily
        (ω := fun _ _ ↦ (1 : ℂ)) (fun _ ↦ rfl) I.1).1
    let toSig : {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} →
        Σ I : TauCeti.normFiber K k,
          {f : LocalCharFamily K // localCharFamilyConductor f = (I.1 : Ideal (𝓞 K))} :=
      fun ⟨f, hfk⟩ ↦
        ⟨⟨⟨localCharFamilyConductor f, mem_nonZeroDivisors_of_ne_zero fun hb ↦
          hk0 (hfk.symm.trans
            (absLocalCharFamilyConductor_def f ▸ Ideal.absNorm_eq_zero_iff.mpr hb))⟩,
          (TauCeti.mem_normFiber K).mpr (absLocalCharFamilyConductor_def f ▸ hfk)⟩, ⟨f, rfl⟩⟩
    have hinj_sig : Function.Injective toSig := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (fun x ↦ x.2.1) h)
    have _ : Finite {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
      Finite.of_injective toSig hinj_sig
    let E_uv := Equiv.ofBijective (unitVanishingToLocalChars K)
      (bijective_unitVanishingToLocalChars K hK hu_neg1)
    let eqvUV : {χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} //
        absIntegralIdeleConductor χ.1 = k} ≃
        {f : LocalCharFamily K // absLocalCharFamilyConductor f = k} :=
      Equiv.subtypeEquiv E_uv fun χ ↦ by
        rw [unitVanishingToLocalChars_conductor χ]
        rfl
    have _ : Finite {χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} //
        absIntegralIdeleConductor χ.1 = k} :=
      Finite.of_equiv _ eqvUV.symm
    let E_quad := quadraticExtensionsEquivUnitVanishingDual K hodd
    let toUV : {L : QuadraticExtensions K // quadExtAbsDiscr L = d2 * k} →
        {χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} //
          absIntegralIdeleConductor χ.1 = k} :=
      fun ⟨L, hL⟩ ↦
        ⟨⟨(E_quad L).1, (E_quad L).2.2⟩, Nat.mul_right_cancel hd2_pos (by
          have h1 := quadExtAbsDiscr_eq_of_unitVanishingDual hodd L
          dsimp only [d2] at hL ⊢
          linarith)⟩
    refine Finite.of_injective toUV fun ⟨L₁, _⟩ ⟨L₂, _⟩ h ↦ ?_
    have hEq : E_quad L₁ = E_quad L₂ :=
      Subtype.ext (congrArg (fun z ↦ z.1.1) h)
    exact Subtype.ext (E_quad.injective hEq)
  · have hempty : IsEmpty {L : QuadraticExtensions K // quadExtAbsDiscr L = n} :=
      ⟨fun ⟨L, hL⟩ ↦ hdvd ⟨absIntegralIdeleConductor (quadExtIntegralIdeleZModChar K L), by
        rw [← hL, quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul, mul_comm]⟩⟩
    infer_instance

/-- Every real quadratic field possesses a fundamental unit $\varepsilon > 1$ at a real place
$w_0$. -/
theorem exists_fundamental_unit_gt_one_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) :
    ∃ (ε : (𝓞 K)ˣ) (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal),
      Subgroup.closure {ε} ⊔ torsion K = ⊤ ∧
      1 < w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K) := by
  classical
  obtain ⟨w₁⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw₁ : w₁.IsReal := IsTotallyReal.isReal w₁
  have hrank : rank K = 1 := Units.rank_eq_one_of_finrank_eq_two_of_isReal hK hw₁
  let i₀ : Fin (rank K) := Fin.cast hrank.symm 0
  let u₀ : (𝓞 K)ˣ := fundSystem K i₀
  have hrange : Set.range (fundSystem K) = {u₀} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ⟨i₀, hx.symm⟩⟩
    have hi_eq : i = i₀ := Fin.ext (by have := i.isLt; have := i₀.isLt; omega)
    rw [← hi, hi_eq]
  have hcl_u₀ : Subgroup.closure {u₀} ⊔ torsion K = ⊤ := by
    simpa only [hrange] using closure_fundSystem_sup_torsion_eq_top K
  have hnot_tors : u₀ ∉ torsion K := fundSystem_notMem_torsion i₀
  have hcard_inf : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    exact (IsTotallyReal.finrank K).symm.trans hK
  have huniv_ab_card : (Finset.univ : Finset (InfinitePlace K)).card = 2 := by
    rw [Finset.card_univ]; exact hcard_inf
  obtain ⟨w_a, w_b, hne_ab, huniv_ab⟩ := Finset.card_eq_two.mp huniv_ab_card
  have hnorm_prod : w_a ((u₀ : 𝓞 K) : K) * w_b ((u₀ : 𝓞 K) : K) = 1 := by
    have hp := InfinitePlace.prod_eq_abs_norm ((u₀ : 𝓞 K) : K)
    rw [huniv_ab, Finset.prod_pair hne_ab, (IsTotallyReal.isReal w_a).mult_eq_one,
      (IsTotallyReal.isReal w_b).mult_eq_one, pow_one, pow_one,
      ← Algebra.coe_norm_int] at hp
    rcases Int.isUnit_iff.mp (u₀.isUnit.map (Algebra.norm ℤ)) with h1 | hm1
    · rw [h1] at hp; simpa using hp
    · rw [hm1] at hp; simpa using hp
  have hwa_ne1 : w_a ((u₀ : 𝓞 K) : K) ≠ 1 := by
    intro h1
    apply hnot_tors
    rw [NumberField.Units.mem_torsion K]
    intro w
    have hw_mem : w ∈ ({w_a, w_b} : Finset (InfinitePlace K)) := huniv_ab ▸ Finset.mem_univ w
    rcases Finset.mem_insert.mp hw_mem with rfl | hwb
    · exact h1
    · rw [Finset.mem_singleton.mp hwb]
      change w_b ((u₀ : 𝓞 K) : K) = 1
      have hmul1 : 1 * w_b ((u₀ : 𝓞 K) : K) = 1 := by simpa only [h1] using hnorm_prod
      linarith
  let ε₁ : (𝓞 K)ˣ :=
    if 0 < w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((u₀ : 𝓞 K) : K) then u₀ else -u₀
  have hcl_ε₁ : Subgroup.closure {ε₁} ⊔ torsion K = ⊤ := by
    have hsup : Subgroup.closure {ε₁} ⊔ torsion K = Subgroup.closure {u₀} ⊔ torsion K := by
      dsimp only [ε₁]
      split_ifs
      · rfl
      · apply le_antisymm
        · refine sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
          have hm1 : (-1 : (𝓞 K)ˣ) ∈ (Subgroup.closure {u₀} ⊔ torsion K : Subgroup (𝓞 K)ˣ) :=
            Subgroup.mem_sup_right neg_one_mem_torsion
          have hu : u₀ ∈ (Subgroup.closure {u₀} ⊔ torsion K : Subgroup (𝓞 K)ˣ) :=
            Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
          simpa using mul_mem hm1 hu
        · refine sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ?_)) le_sup_right
          have hm1 : (-1 : (𝓞 K)ˣ) ∈ (Subgroup.closure {-u₀} ⊔ torsion K : Subgroup (𝓞 K)ˣ) :=
            Subgroup.mem_sup_right neg_one_mem_torsion
          have hu : -u₀ ∈ (Subgroup.closure {-u₀} ⊔ torsion K : Subgroup (𝓞 K)ˣ) :=
            Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
          simpa using mul_mem hm1 hu
    rw [hsup, hcl_u₀]
  have hε₁_pos : 0 < w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((ε₁ : 𝓞 K) : K) := by
    dsimp only [ε₁]
    split_ifs with hp
    · exact hp
    · have hne : w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((u₀ : 𝓞 K) : K) ≠ 0 := by
        rw [RingOfIntegers.coe_eq_algebraMap]
        exact ((u₀.isUnit.map (algebraMap (𝓞 K) K)).map
          (w_a.embedding_of_isReal (IsTotallyReal.isReal w_a))).ne_zero
      have hn : w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((u₀ : 𝓞 K) : K) < 0 :=
        lt_of_le_of_ne (not_lt.mp hp) hne
      rw [Units.val_neg, RingOfIntegers.coe_eq_algebraMap, map_neg, map_neg]
      linarith
  have hwa_ε₁ : w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((ε₁ : 𝓞 K) : K) =
      w_a ((u₀ : 𝓞 K) : K) := by
    have habs : w_a ((ε₁ : 𝓞 K) : K) =
        w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((ε₁ : 𝓞 K) : K) := by
      rw [← norm_embedding_of_isReal (IsTotallyReal.isReal w_a), Real.norm_eq_abs,
        abs_of_pos hε₁_pos]
    rw [← habs]
    dsimp only [ε₁]
    split_ifs
    · rfl
    · rw [Units.val_neg, RingOfIntegers.coe_eq_algebraMap, map_neg, InfinitePlace.coe_apply,
        AbsoluteValue.map_neg, ← InfinitePlace.coe_apply, ← RingOfIntegers.coe_eq_algebraMap]
  rcases lt_or_gt_of_ne hwa_ne1 with hlt1 | hgt1
  · refine ⟨ε₁⁻¹, w_a, IsTotallyReal.isReal w_a, ?_, ?_⟩
    · rw [Subgroup.closure_singleton_inv]; exact hcl_ε₁
    · have hinv_map : w_a.embedding_of_isReal (IsTotallyReal.isReal w_a)
          (((ε₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
          (w_a.embedding_of_isReal (IsTotallyReal.isReal w_a) ((ε₁ : 𝓞 K) : K))⁻¹ := by
        have hmul : (((ε₁ : 𝓞 K) : K)) * (((ε₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          change (((ε₁ * ε₁⁻¹ : (𝓞 K)ˣ) : K)) = 1
          rw [mul_inv_cancel, NumberField.Units.coe_one]
        exact eq_inv_of_mul_eq_one_right (by
          rw [← map_mul, hmul, map_one])
      rw [hinv_map]
      exact (one_lt_inv₀ hε₁_pos).mpr (hwa_ε₁ ▸ hlt1)
  · exact ⟨ε₁, w_a, IsTotallyReal.isReal w_a, hcl_ε₁, hwa_ε₁ ▸ hgt1⟩

/-- **Theorem `\label{mainreal}` (`thesis.tex`, lines 697–707)**: for a real quadratic number field
$K$ of discriminant $p$ where $p \equiv 1 \pmod 4$ is prime, and any fundamental unit $\varepsilon$
with $\varepsilon > 1$ at a real place $w_0$,
$$a_K(n) = C n + o(n)$$
where $C > 0$ satisfies both formulas of `thesis.tex`:
$$C = \frac{1}{\mathfrak{d}_K^2} \frac{\mathrm{Res}_{s=1} \zeta_K(s)}{\zeta_K(2)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}
= \frac{2 \mathfrak{d}_K^{-5/2} \log \varepsilon \cdot h_K}{\zeta_K(2)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}.$$ -/
theorem quadExtCountLE_asymptotic_mainreal (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hdisc : NumberField.discr K = (p : ℤ))
    (ε : (𝓞 K)ˣ) (hε : Subgroup.closure {ε} ⊔ torsion K = ⊤)
    (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal)
    (hε_gt : 1 < w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K)) :
    let C : ℝ :=
      (1 / (((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
        (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K
    0 < C ∧
      C = (2 * ((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) *
          Real.log (w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K)) *
          (NumberField.classNumber K : ℝ) /
          (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K ∧
      (fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  intro C
  obtain ⟨hodd, hu_neg1, _⟩ :=
    (real_quadratic_odd_classNumber_norm_neg_one_two_unramified_iff K hK).mpr
      ⟨p, hp, hp4, hdisc⟩
  have hd_pos_nat : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hd_pos : 0 < ((NumberField.discr K).natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_entire : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ -((NumberField.discr K).natAbs : ℂ) ^ (-2 * s)) {s : ℂ | 1 ≤ s.re} :=
    fun s _ ↦ ((Differentiable.differentiableOn fun z ↦
      ((((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hd_pos_nat.ne'))).neg
          : DifferentiableAt ℂ (fun w : ℂ ↦ -((NumberField.discr K).natAbs : ℂ) ^ (-2 * w)) z))
        |>.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  have hasymp := quadExtCountLE_asymptotic_of_countingFunction_eq
    (finite_quadExtAbsDiscr_fiber_of_isTotallyReal hK hodd hu_neg1)
    (κ := 1) zero_lt_one hd_entire fun s hs ↦ by
      obtain ⟨hsum, heq⟩ := countingFunction_real_quadratic_eq K hK hodd hu_neg1 hs
      refine ⟨hsum, ?_⟩
      rw [heq, (unitVanishingCountingFunction_eq_eulerProduct K hK hu_neg1 hs).2,
        ← simplifiedCountingCont_eq_eulerProduct K hs]
      push_cast; ring
  have hC_eq1 : C = (1 : ℝ) * ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ) *
      (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
      dyadicEulerFactorAtOne K := by
    dsimp only [C]
    rw [one_mul, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
      Real.rpow_natCast]
    ring
  have hC_eq2 : C = (2 * ((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) *
      Real.log (w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K)) *
      (NumberField.classNumber K : ℝ) /
      (NumberField.dedekindZeta K 2).re) * dyadicEulerFactorAtOne K := by
    rw [hC_eq1]
    have hres := (dedekindZeta_residue_real_quadratic K hK ε hε w₀ hw₀ hε_gt).2.2.2.2
    have habs_eq : |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsqrt : Real.sqrt ((NumberField.discr K).natAbs : ℝ) =
        ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
    have hrpow_comb : ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ) /
        ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) =
        ((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hd_pos]; norm_num
    have hζ2_ne : (NumberField.dedekindZeta K 2).re ≠ 0 := (dedekindZeta_two_re_pos K).ne'
    have hsq_ne : ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hd_pos _).ne'
    rw [hres, habs_eq, hsqrt, ← hrpow_comb]
    field_simp [hζ2_ne, hsq_ne]
  obtain ⟨hpos_a, ho_a⟩ := hasymp
  rw [← hC_eq1] at hpos_a ho_a
  exact ⟨hpos_a, hC_eq2, ho_a⟩

/-- Concrete `QuadraticAlgebra ℚ ((p : ℤ) : ℚ) 0` instantiation of **Theorem `\label{mainreal}`**
(`thesis.tex`, lines 697–707) for any prime $p \equiv 1 \pmod 4$. -/
theorem quadExtCountLE_asymptotic_mainreal_quadraticAlgebra {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) :
    let _ : Fact (¬ IsSquare (p : ℤ)) :=
      ⟨by
        rintro ⟨r, hr⟩
        have hpr : p = r.natAbs * r.natAbs := by
          have := congrArg Int.natAbs hr
          simpa [Int.natAbs_mul] using this
        rcases hp.eq_one_or_self_of_dvd r.natAbs ⟨r.natAbs, hpr⟩ with h1 | hp_eq
        · exact hp.ne_one (by simpa [h1] using hpr)
        · exact hp.ne_one (Nat.mul_left_cancel hp.pos (by simpa [← hp_eq] using hpr.symm))⟩
    let K := QuadraticAlgebra ℚ ((p : ℤ) : ℚ) 0
    let C : ℝ :=
      (1 / (((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
        (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K
    NumberField.discr K = (p : ℤ) ∧
      0 < C ∧
      (∃ (ε : (𝓞 K)ˣ) (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal),
        Subgroup.closure {ε} ⊔ torsion K = ⊤ ∧
        1 < w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K) ∧
        C = (2 * ((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) *
            Real.log (w₀.embedding_of_isReal hw₀ ((ε : 𝓞 K) : K)) *
            (NumberField.classNumber K : ℝ) /
            (NumberField.dedekindZeta K 2).re) *
          dyadicEulerFactorAtOne K) ∧
      (fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  let _ : Fact (¬ IsSquare (p : ℤ)) :=
    ⟨by
      rintro ⟨r, hr⟩
      have hpr : p = r.natAbs * r.natAbs := by
        have := congrArg Int.natAbs hr
        simpa [Int.natAbs_mul] using this
      rcases hp.eq_one_or_self_of_dvd r.natAbs ⟨r.natAbs, hpr⟩ with h1 | hp_eq
      · exact hp.ne_one (by simpa [h1] using hpr)
      · exact hp.ne_one (Nat.mul_left_cancel hp.pos (by simpa [← hp_eq] using hpr.symm))⟩
  let K := QuadraticAlgebra ℚ ((p : ℤ) : ℚ) 0
  let θ : 𝓞 K :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (p : ℤ)))
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (p : ℤ) :=
    QuadraticAlgebra.minpoly_integralSqrt_omega
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := QuadraticAlgebra.adjoin_integralSqrt_omega
  have hsf : Squarefree (p : ℤ) := Int.squarefree_natAbs.mp hp.squarefree
  have hmod1 : (p : ℤ) % 4 = 1 := by omega
  have hdisc : NumberField.discr K = (p : ℤ) :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hmod1
  have htr : IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by positivity)
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  obtain ⟨ε, w₀, hw₀, hε, hε_gt⟩ := exists_fundamental_unit_gt_one_of_isTotallyReal K hK
  obtain ⟨hpos, hC2, ho⟩ := quadExtCountLE_asymptotic_mainreal K hK hp hp4 hdisc ε hε w₀ hw₀ hε_gt
  exact ⟨hdisc, hpos, ⟨ε, w₀, hw₀, hε, hε_gt, hC2⟩, ho⟩

end MainRealTheorem

end Papers.arxiv_2109_09848

end
