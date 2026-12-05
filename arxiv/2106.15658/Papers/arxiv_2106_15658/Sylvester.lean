module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.BinarySplitting
public import Mathlib.Algebra.GCDMonoid.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Sylvester's Algorithm for Binary Forms

Complete intersection structure of the binary apolar ideal and Sylvester's algorithm:
1. **Complete intersection generators (`exists_second_generator_apolarIdeal`)**: any minimal-degree
   nonzero homogeneous element `g₁` of `apolarIdeal F` extends to a two-element homogeneous
   generating set `{g₁, g₂}` of `apolarIdeal F` with `deg g₂ = d + 2 - deg g₁`.
2. **Square-free pencil members (`exists_squarefree_in_pencil`)**: any pencil spanned by two
   coprime homogeneous binary forms of degrees `d₁ ≤ d₂` (`d₂ ≥ 1`) over `ℂ` contains a nonzero
   square-free degree-`d₂` member.
3. **Sylvester's algorithm (`sylvesters_algorithm`)**: for a nonzero binary form `F` of degree
   `d` over `ℂ` with homogeneous generators `g₁, g₂` of `apolarIdeal F` (`deg g₁ ≤ deg g₂`),
   `MvPolynomial.waringRank F d` equals `deg g₁` if `g₁` is square-free and `d + 2 - deg g₁`
   otherwise.

## Main declarations

- `Papers.arxiv_2106_15658.apolarIdeal_eq_span_pair`
- `Papers.arxiv_2106_15658.exists_second_generator_apolarIdeal`
- `Papers.arxiv_2106_15658.exists_squarefree_in_pencil`
- `Papers.arxiv_2106_15658.sylvesters_algorithm`
- `Papers.arxiv_2106_15658.sylvesters_algorithm_of_squarefree`
- `Papers.arxiv_2106_15658.sylvesters_algorithm_of_not_squarefree`
- `Papers.arxiv_2106_15658.waringRank_eq_of_min_apolar`

## Source correspondence

- Theorem 2.2 (`thr:sylvesters-algorithm`): `sylvesters_algorithm`,
  `sylvesters_algorithm_of_squarefree`, `sylvesters_algorithm_of_not_squarefree`,
  `waringRank_eq_of_min_apolar`, `apolarIdeal_eq_span_pair`,
  `exists_second_generator_apolarIdeal`, and `exists_squarefree_in_pencil`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 3. Complete Intersection Generators of Binary Apolar Ideals -/

section CompleteIntersection

private lemma exists_mem_not_mem_iUnion_subspace {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] {ι : Type*} [Finite ι]
    (U : Submodule K V) (W : ι → Submodule K V) (hW : ∀ i : ι, ¬ U ≤ W i) :
    ∃ x ∈ U, ∀ i : ι, x ∉ W i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, ∃ x ∈ U, ∀ i ∈ s, x ∉ W i := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, U.zero_mem, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨x, hxU, hx⟩ := ih
      have hy_ex : ∃ y ∈ U, y ∉ W a := by
        by_contra hall; apply hW a; intro y hyU; by_contra hyW; exact hall ⟨y, hyU, hyW⟩
      obtain ⟨y, hyU, hy⟩ := hy_ex
      let bad : Set K := ⋃ i ∈ insert a s, {c : K | x + c • y ∈ W i}
      have hbad_fin : bad.Finite := by
        refine (Finset.finite_toSet _).biUnion fun i hi ↦ Set.Subsingleton.finite ?_
        intro c₁ hc₁ c₂ hc₂
        simp only [Set.mem_ofPred_eq] at hc₁ hc₂
        by_contra hne
        have hsub : (c₁ - c₂) • y ∈ W i := by
          simpa [sub_smul, add_sub_add_left_eq_sub] using (W i).sub_mem hc₁ hc₂
        have hy_in : y ∈ W i := by
          have := (W i).smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hy hy_in
        · exact hx i his (by simpa using (W i).sub_mem hc₁ ((W i).smul_mem c₁ hy_in))
      obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      exact ⟨x + c • y, U.add_mem hxU (U.smul_mem c hyU),
        fun i hi hmem ↦ hc.2 (Set.mem_biUnion hi hmem)⟩
  obtain ⟨x, hxU, hx⟩ := hfin Finset.univ
  exact ⟨x, hxU, fun i ↦ hx i (Finset.mem_univ i)⟩

private noncomputable def homogShift (K : Type*) [Field K] (n k : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  if n < k then ⊥ else homogeneousSubmodule (Fin 2) K (n - k)

private lemma finrank_homogShift (K : Type*) [Field K] (n k : ℕ) :
    Module.finrank K (homogShift K n k) = if n < k then 0 else n - k + 1 := by
  by_cases hnk : n < k
  · have h : homogShift K n k = ⊥ := ite_eq_left hnk
    rw [h, ite_eq_left hnk, finrank_bot]
  · have h : homogShift K n k = homogeneousSubmodule (Fin 2) K (n - k) := ite_eq_right hnk
    rw [h, ite_eq_right hnk, finrank_homogeneousSubmodule_fin2]

private lemma finite_homogShift (K : Type*) [Field K] (n k : ℕ) :
    Module.Finite K (homogShift K n k) := by
  by_cases hnk : n < k
  · have h : homogShift K n k = ⊥ := ite_eq_left hnk
    rw [h]; infer_instance
  · have h : homogShift K n k = homogeneousSubmodule (Fin 2) K (n - k) := ite_eq_right hnk
    rw [h]; exact Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K (n - k))

private lemma mem_homogShift_iff {K : Type*} [Field K] {n k : ℕ} {a : MvPolynomial (Fin 2) K} :
    a ∈ homogShift K n k ↔ (n < k ∧ a = 0) ∨ (k ≤ n ∧ a.IsHomogeneous (n - k)) := by
  unfold homogShift; split_ifs with hnk
  · simp [hnk]
  · simp [hnk, Nat.not_lt.mp hnk, mem_homogeneousSubmodule]

private lemma mul_mem_homogeneous_of_mem_homogShift {K : Type*} [Field K] {n k : ℕ}
    {a g : MvPolynomial (Fin 2) K} (ha : a ∈ homogShift K n k) (hg : g.IsHomogeneous k) :
    (a * g).IsHomogeneous n := by
  rcases mem_homogShift_iff.mp ha with ⟨_, rfl⟩ | ⟨hkn, ha_hom⟩
  · simpa using isHomogeneous_zero (Fin 2) K n
  · convert ha_hom.mul hg using 1; omega

private lemma homogeneousComponent_mul_of_isHomogeneous {K : Type*} [CommRing K]
    {g : MvPolynomial (Fin 2) K} {k : ℕ} (hg : g.IsHomogeneous k)
    (u : MvPolynomial (Fin 2) K) (n : ℕ) :
    homogeneousComponent n (u * g) =
      (if n < k then 0 else homogeneousComponent (n - k) u) * g := by
  conv_lhs => rw [← sum_homogeneousComponent u]
  rw [Finset.sum_mul, map_sum]
  by_cases hnk : n < k
  · rw [ite_eq_left hnk, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ homogeneousComponent_eq_zero_of_isHomogeneous_ne
      ((homogeneousComponent_isHomogeneous j u).mul hg) (by omega)
  · rw [ite_eq_right hnk]
    by_cases hmem : n - k ∈ Finset.range (u.totalDegree + 1)
    · rw [Finset.sum_eq_single (n - k)]
      · have hhom : (homogeneousComponent (n - k) u * g).IsHomogeneous n := by
          convert (homogeneousComponent_isHomogeneous (n - k) u).mul hg using 1; omega
        exact homogeneousComponent_eq_self hhom
      · intro j _ hjne
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          ((homogeneousComponent_isHomogeneous j u).mul hg) (by omega)
      · intro hnot; exact False.elim (hnot hmem)
    · rw [homogeneousComponent_eq_zero (n - k) u (by rw [Finset.mem_range] at hmem; omega),
        zero_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj hmem
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
        ((homogeneousComponent_isHomogeneous j u).mul hg) (by omega)

private lemma finrank_span_two_piece {K : Type*} [Field K]
    {g₁ g₂ : MvPolynomial (Fin 2) K} {d₁ d₂ : ℕ}
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂)
    (hg₂0 : g₂ ≠ 0) (hcop : IsRelPrime g₁ g₂) (n : ℕ) :
    Module.finrank K
        (((Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 2) K))).restrictScalars K).comap
          (homogeneousSubmodule (Fin 2) K n).subtype) +
      Module.finrank K (homogShift K n (d₁ + d₂)) =
    Module.finrank K (homogShift K n d₁) + Module.finrank K (homogShift K n d₂) := by
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K n)
  have : Module.Finite K (homogShift K n d₁) := finite_homogShift K n d₁
  have : Module.Finite K (homogShift K n d₂) := finite_homogShift K n d₂
  let Φ : homogShift K n d₁ × homogShift K n d₂ →ₗ[K] homogeneousSubmodule (Fin 2) K n :=
    { toFun := fun ab ↦ ⟨ab.1.1 * g₁ + ab.2.1 * g₂,
        (mem_homogeneousSubmodule n _).mpr
          ((mul_mem_homogeneous_of_mem_homogShift ab.1.2 hg₁).add
            (mul_mem_homogeneous_of_mem_homogShift ab.2.2 hg₂))⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul]; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
  have hrange : LinearMap.range Φ =
      ((Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 2) K))).restrictScalars K).comap
        (homogeneousSubmodule (Fin 2) K n).subtype := by
    ext p
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, Ideal.mem_span_pair, Subtype.ext_iff, Φ, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine ⟨fun ⟨⟨a, b⟩, hp⟩ ↦ ⟨a.1, b.1, hp⟩, fun ⟨u, v, huv⟩ ↦ ?_⟩
    have hp_hom : p.1.IsHomogeneous n := (mem_homogeneousSubmodule n p.1).mp p.2
    have hu_mem : (if n < d₁ then 0 else homogeneousComponent (n - d₁) u) ∈ homogShift K n d₁ := by
      rw [mem_homogShift_iff]; split_ifs with h1
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr ⟨Nat.not_lt.mp h1, homogeneousComponent_isHomogeneous _ _⟩
    have hv_mem : (if n < d₂ then 0 else homogeneousComponent (n - d₂) v) ∈ homogShift K n d₂ := by
      rw [mem_homogShift_iff]; split_ifs with h2
      · exact Or.inl ⟨h2, rfl⟩
      · exact Or.inr ⟨Nat.not_lt.mp h2, homogeneousComponent_isHomogeneous _ _⟩
    refine ⟨(⟨_, hu_mem⟩, ⟨_, hv_mem⟩), ?_⟩
    calc
      (if n < d₁ then 0 else homogeneousComponent (n - d₁) u) * g₁ +
          (if n < d₂ then 0 else homogeneousComponent (n - d₂) v) * g₂ =
        homogeneousComponent n (u * g₁ + v * g₂) := by
        rw [map_add, homogeneousComponent_mul_of_isHomogeneous hg₁ u n,
          homogeneousComponent_mul_of_isHomogeneous hg₂ v n]
      _ = p.1 := by rw [huv, homogeneousComponent_eq_self hp_hom]
  let ψ : homogShift K n (d₁ + d₂) →ₗ[K] LinearMap.ker Φ :=
    { toFun := fun c ↦
        ⟨(⟨c.1 * g₂, by
            rcases mem_homogShift_iff.mp c.2 with ⟨_, hc0⟩ | ⟨h12, hc_hom⟩
            · rw [hc0, zero_mul]; exact (homogShift K n d₁).zero_mem
            · rw [mem_homogShift_iff]; refine Or.inr ⟨by omega, ?_⟩
              convert hc_hom.mul hg₂ using 1; omega⟩,
          ⟨-(c.1 * g₁), by
            rcases mem_homogShift_iff.mp c.2 with ⟨_, hc0⟩ | ⟨h12, hc_hom⟩
            · rw [hc0, zero_mul, neg_zero]; exact (homogShift K n d₂).zero_mem
            · rw [mem_homogShift_iff]; refine Or.inr ⟨by omega, ?_⟩
              convert (hc_hom.mul hg₁).neg using 1; omega⟩),
          by
            rw [LinearMap.mem_ker]; apply Subtype.ext
            simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero]; ring⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (Subtype.ext (by simp [add_mul]))
        (Subtype.ext (by simp [add_mul]; ring)))
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (Subtype.ext (by simp [smul_eq_C_mul]; ring))
        (Subtype.ext (by simp [smul_eq_C_mul]; ring))) }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hc1 := congrArg (fun x : LinearMap.ker Φ ↦ x.1.1.1) hc
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Prod.fst_zero] at hc1
    exact Subtype.ext ((mul_eq_zero.mp hc1).resolve_right hg₂0)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨⟨a, b⟩, hab⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hab
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at hab
    have hdvd_a : g₂ ∣ a.1 :=
      hcop.symm.dvd_of_dvd_mul_right ⟨-b.1, by linear_combination hab⟩
    obtain ⟨c, hc⟩ := hdvd_a
    rw [mul_comm] at hc
    have hc_mem : c ∈ homogShift K n (d₁ + d₂) := by
      by_cases hc0 : c = 0
      · subst hc0; exact (homogShift K n (d₁ + d₂)).zero_mem
      · have ha0 : a.1 ≠ 0 := by rw [hc]; exact mul_ne_zero hc0 hg₂0
        rcases mem_homogShift_iff.mp a.2 with ⟨_, ha0'⟩ | ⟨hd1n, ha_hom⟩
        · exact False.elim (ha0 ha0')
        · obtain ⟨hc_hom, _, hdeg_eq⟩ := isHomogeneous_of_mul (hc ▸ ha_hom) hc0 hg₂0
          rw [totalDegree_eq_of_isHomogeneous hg₂ hg₂0] at hdeg_eq
          rw [mem_homogShift_iff]; refine Or.inr ⟨by omega, ?_⟩
          convert hc_hom using 1; omega
    refine ⟨⟨c, hc_mem⟩, Subtype.ext (Prod.ext (Subtype.ext hc.symm) (Subtype.ext ?_))⟩
    exact mul_left_cancel₀ hg₂0 (by
      calc g₂ * -(c * g₁) = -(c * g₂ * g₁) := by ring
      _ = -(a.1 * g₁) := by rw [← hc]
      _ = g₂ * b.1 := by linear_combination -hab)
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, Module.finrank_prod,
    ← (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq] at hrk
  exact hrk

private lemma finrank_apolarIdealPiece_add_apolarSpanPiece {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (hF : F.IsHomogeneous d) (m : ℕ) :
    Module.finrank K (apolarIdealPiece F m) + Module.finrank K (apolarSpanPiece F m) = m + 1 := by
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K m)
  have hhf := hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece hF m
  rw [hilbertFunction_def, ← apolarIdealPiece_def, finrank_homogeneousSubmodule_fin2] at hhf
  have hle : Module.finrank K (apolarIdealPiece F m) ≤ m + 1 := by
    rw [← finrank_homogeneousSubmodule_fin2 K m]; exact Submodule.finrank_le _
  omega

private lemma finrank_apolarSpanPiece_add_dual {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d m : ℕ} (hF : F.IsHomogeneous d) (hmd : m ≤ d) :
    Module.finrank K (apolarSpanPiece F m) + Module.finrank K (apolarIdealPiece F (d - m)) =
      d - m + 1 := by
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K (d - m)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K (d - m))
  let Ψ : homogeneousSubmodule (Fin 2) K (d - m) →ₗ[K] homogeneousSubmodule (Fin 2) K m :=
    { toFun := fun g ↦ ⟨diffOp g.1 F, (mem_homogeneousSubmodule m _).mpr <| by
        convert isHomogeneous_diffOp ((mem_homogeneousSubmodule (d - m) g.1).mp g.2)
          hF (Nat.sub_le d m) using 1; omega⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hker : LinearMap.ker Ψ = apolarIdealPiece F (d - m) := by
    ext g; simp [Ψ, LinearMap.mem_ker, Subtype.ext_iff]
  have hrange : LinearMap.range Ψ = apolarSpanPiece F m := by
    ext H
    simp only [LinearMap.mem_range, mem_apolarSpanPiece_iff, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Subtype.ext_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, hg⟩, fun ⟨p, hp⟩ ↦ ?_⟩
    refine ⟨⟨homogeneousComponent (d - m) p,
      (mem_homogeneousSubmodule (d - m) _).mpr (homogeneousComponent_isHomogeneous _ _)⟩, ?_⟩
    have hH_hom : H.1.IsHomogeneous m := (mem_homogeneousSubmodule m H.1).mp H.2
    have hcomp : homogeneousComponent m (diffOp p F) = H.1 := by
      rw [hp, homogeneousComponent_eq_self hH_hom]
    rw [← hcomp]; conv_rhs => rw [← sum_homogeneousComponent p]
    rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single (d - m)]
    · have hhom : (diffOp (homogeneousComponent (d - m) p) F).IsHomogeneous m := by
        convert isHomogeneous_diffOp (homogeneousComponent_isHomogeneous (d - m) p) hF
          (Nat.sub_le d m) using 1; omega
      exact (homogeneousComponent_eq_self hhom).symm
    · intro k _ hkne
      by_cases hkd : k ≤ d
      · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          (isHomogeneous_diffOp (homogeneousComponent_isHomogeneous k p) hF hkd) (by omega)
      · rw [diffOp_eq_zero_of_lt (homogeneousComponent_isHomogeneous k p) hF (by omega), map_zero]
    · intro hnot
      rw [homogeneousComponent_eq_zero (d - m) p (by rw [Finset.mem_range] at hnot; omega),
        map_zero, LinearMap.zero_apply, map_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hrange, hker, finrank_homogeneousSubmodule_fin2] at hrk
  exact hrk

private lemma apolarIdealPiece_eq_bot_of_min_deg {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d₁ m : ℕ}
    (hmin : ∀ (h : MvPolynomial (Fin 2) K) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ h.totalDegree)
    (hmd1 : m < d₁) :
    apolarIdealPiece F m = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨g, hg_mem⟩ hg_mem'
  rw [Submodule.mem_bot, Subtype.ext_iff]; by_contra hg0
  have hg_in : g ∈ apolarIdeal F := mem_apolarIdeal_iff.mpr (mem_apolarIdealPiece_iff.mp hg_mem')
  have hle := hmin g m hg_in ((mem_homogeneousSubmodule m g).mp hg_mem) hg0
  rw [totalDegree_eq_of_isHomogeneous ((mem_homogeneousSubmodule m g).mp hg_mem) hg0] at hle
  omega

private lemma exists_linearForm_not_dvd_three {g₁ g₂ g₃ : MvPolynomial (Fin 2) ℂ}
    (hg₁0 : g₁ ≠ 0) (hg₂0 : g₂ ≠ 0) (hg₃0 : g₃ ≠ 0) :
    ∃ c₀ : ℂ, ¬ (X 0 + C c₀ * X 1 ∣ g₁) ∧ ¬ (X 0 + C c₀ * X 1 ∣ g₂) ∧
      ¬ (X 0 + C c₀ * X 1 ∣ g₃) := by
  classical
  let g := g₁ * g₂ * g₃
  have hg0 : g ≠ 0 := mul_ne_zero (mul_ne_zero hg₁0 hg₂0) hg₃0
  let L : ℂ → MvPolynomial (Fin 2) ℂ := fun c ↦ X 0 + C c * X 1
  have hL_eq : ∀ c : ℂ, L c = linearForm ![1, c] := fun c ↦ by
    simp [L, linearForm_def, Fin.sum_univ_two]
  have hL_irr : ∀ c : ℂ, Irreducible (L c) := fun c ↦ by
    rw [hL_eq c]; exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))
  have hL_inj : ∀ c₁ c₂ : ℂ, Associated (L c₁) (L c₂) → c₁ = c₂ := by
    intro c₁ c₂ hass; obtain ⟨q, hq⟩ := hass.dvd
    have hev := congrArg (eval ![-c₁, 1]) hq
    simp only [L, map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one] at hev
    linear_combination -hev
  let bad : Set ℂ := ⋃ p ∈ UniqueFactorizationMonoid.factors g, {c : ℂ | Associated p (L c)}
  have hbad_fin : bad.Finite := by
    refine (Multiset.finite_toSet _).biUnion fun p _ ↦ Set.Subsingleton.finite ?_
    intro c₁ hc₁ c₂ hc₂; exact hL_inj c₁ c₂ (hc₁.symm.trans hc₂)
  obtain ⟨c₀, hc₀⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  refine ⟨c₀, fun hdvd1 ↦ hc₀.2 ?_, fun hdvd2 ↦ hc₀.2 ?_, fun hdvd3 ↦ hc₀.2 ?_⟩
  · obtain ⟨p, hp_mem, hp_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hg0 (hL_irr c₀)
        (hdvd1.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, hp_ass.symm⟩
  · obtain ⟨p, hp_mem, hp_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hg0 (hL_irr c₀)
        (hdvd2.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _)))
    exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, hp_ass.symm⟩
  · obtain ⟨p, hp_mem, hp_ass⟩ :=
      UniqueFactorizationMonoid.exists_mem_factors_of_dvd hg0 (hL_irr c₀)
        (hdvd3.trans (dvd_mul_left _ _))
    exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, hp_ass.symm⟩

private lemma finrank_apolarIdealPiece_add_one_le {F g₁ : MvPolynomial (Fin 2) ℂ} {d₁ : ℕ}
    (hg₁ : g₁ ∈ apolarIdeal F) (hg₁_hom : g₁.IsHomogeneous d₁) (hg₁0 : g₁ ≠ 0)
    (hd₁_pos : 1 ≤ d₁) {m : ℕ} (hm : d₁ - 1 ≤ m) :
    Module.finrank ℂ (apolarIdealPiece F m) + 1 ≤
      Module.finrank ℂ (apolarIdealPiece F (m + 1)) := by
  obtain ⟨c₀, hc₀, _, _⟩ := exists_linearForm_not_dvd_three hg₁0 one_ne_zero one_ne_zero
  let L : MvPolynomial (Fin 2) ℂ := X 0 + C c₀ * X 1
  have hL_hom : L.IsHomogeneous 1 :=
    (isHomogeneous_X (R := ℂ) (0 : Fin 2)).add (isHomogeneous_C_mul_X (σ := Fin 2) c₀ 1)
  have hL_prime : Prime L := by
    have hLeq : L = linearForm ![1, c₀] := by simp [L, linearForm_def, Fin.sum_univ_two]
    rw [hLeq]; exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))).prime
  let L' : MvPolynomial (Fin 2) ℂ := X 0 + C (c₀ + 1) * X 1
  have hL'_hom : L'.IsHomogeneous 1 :=
    (isHomogeneous_X (R := ℂ) (0 : Fin 2)).add (isHomogeneous_C_mul_X (σ := Fin 2) (c₀ + 1) 1)
  have hnot_L_L' : ¬ (L ∣ L') := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval ![-c₀, 1]) hq
    simp [L, L'] at hev
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ (m + 1)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ (m + 1))
  let mulL : apolarIdealPiece F m →ₗ[ℂ] homogeneousSubmodule (Fin 2) ℂ (m + 1) :=
    { toFun := fun p ↦
        ⟨L * p.1.1, (mem_homogeneousSubmodule (m + 1) _).mpr <| by
          convert hL_hom.mul ((mem_homogeneousSubmodule m p.1.1).mp p.1.2) using 1; omega⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
  have hmulL_inj : Function.Injective mulL := by
    rw [injective_iff_map_eq_zero]; intro p hp
    have hp1 := congrArg Subtype.val hp
    simp only [mulL, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at hp1
    exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp hp1).resolve_left hL_prime.ne_zero))
  have hrange_le : LinearMap.range mulL ≤ apolarIdealPiece F (m + 1) := by
    rintro _ ⟨p, rfl⟩
    exact mem_apolarIdealPiece_iff.mpr <| mem_apolarIdeal_iff.mp <|
      Ideal.mul_mem_left _ L (mem_apolarIdeal_iff.mpr (mem_apolarIdealPiece_iff.mp p.2))
  let q : homogeneousSubmodule (Fin 2) ℂ (m + 1) :=
    ⟨L' ^ (m + 1 - d₁) * g₁, (mem_homogeneousSubmodule (m + 1) _).mpr <| by
      convert (hL'_hom.pow (m + 1 - d₁)).mul hg₁_hom using 1; omega⟩
  have hq_mem : q ∈ apolarIdealPiece F (m + 1) :=
    mem_apolarIdealPiece_iff.mpr <| mem_apolarIdeal_iff.mp <| Ideal.mul_mem_left _ _ hg₁
  have hq_not_mem : q ∉ LinearMap.range mulL := by
    rintro ⟨p, hp⟩
    have hp1 := congrArg Subtype.val hp
    simp only [mulL, q, LinearMap.coe_mk, AddHom.coe_mk] at hp1
    have hdvd : L ∣ L' ^ (m + 1 - d₁) * g₁ := ⟨p.1.1, hp1.symm⟩
    rcases hL_prime.dvd_mul.mp hdvd with h1 | h2
    · exact hnot_L_L' (hL_prime.dvd_of_dvd_pow h1)
    · exact hc₀ h2
  have hlt : LinearMap.range mulL < apolarIdealPiece F (m + 1) :=
    lt_of_le_of_ne hrange_le fun heq ↦ hq_not_mem (heq.symm ▸ hq_mem)
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hmulL_inj] at hfin_lt
  exact hfin_lt

private lemma finrank_apolarIdealPiece_add_sub_le {F g₁ : MvPolynomial (Fin 2) ℂ} {d₁ : ℕ}
    (hg₁ : g₁ ∈ apolarIdeal F) (hg₁_hom : g₁.IsHomogeneous d₁) (hg₁0 : g₁ ≠ 0)
    (hd₁_pos : 1 ≤ d₁) {a b : ℕ} (ha : d₁ - 1 ≤ a) (hab : a ≤ b) :
    Module.finrank ℂ (apolarIdealPiece F a) + (b - a) ≤
      Module.finrank ℂ (apolarIdealPiece F b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := finrank_apolarIdealPiece_add_one_le hg₁ hg₁_hom hg₁0 hd₁_pos
      (m := a + k) (by omega)
    have hih := ih (by omega)
    rw [← add_assoc]
    omega

private lemma mem_apolarIdeal_of_piece_eq_top {K : Type*} [CommRing K]
    {F p : MvPolynomial (Fin 2) K} {m : ℕ}
    (hm : apolarIdealPiece F m = ⊤) (hp : p.IsHomogeneous m) :
    p ∈ apolarIdeal F := by
  have hmem : (⟨p, (mem_homogeneousSubmodule m p).mpr hp⟩ :
      homogeneousSubmodule (Fin 2) K m) ∈ apolarIdealPiece F m := by
    rw [hm]; exact Submodule.mem_top
  exact mem_apolarIdeal_iff.mpr (mem_apolarIdealPiece_iff.mp hmem)

private lemma apolarIdealPiece_eq_top_of_le {K : Type*} [CommRing K]
    {F : MvPolynomial (Fin 2) K} {m n : ℕ} (hm : apolarIdealPiece F m = ⊤) (hmn : m ≤ n) :
    apolarIdealPiece F n = ⊤ := by
  rw [eq_top_iff]; rintro ⟨g, hg_mem⟩ _
  rw [mem_apolarIdealPiece_iff, ← mem_apolarIdeal_iff]
  change g ∈ apolarIdeal F
  have hg_hom : g.IsHomogeneous n := (mem_homogeneousSubmodule n g).mp hg_mem
  rw [g.as_sum]
  refine Ideal.sum_mem (apolarIdeal F) fun s hs ↦ ?_
  have hdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]; exact hg_hom (mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  let a := min (s 0) m
  let b := m - a
  have ha : a ≤ s 0 := min_le_left _ _
  have hb : b ≤ s 1 := by omega
  have hhom_m : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) K).IsHomogeneous m := by
    convert (isHomogeneous_X_pow (R := K) (0 : Fin 2) a).mul
      (isHomogeneous_X_pow (R := K) (1 : Fin 2) b) using 1; omega
  have hmon_m : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) K) ∈ apolarIdeal F :=
    mem_apolarIdeal_of_piece_eq_top hm hhom_m
  have hfac : monomial s (g.coeff s) =
      (C (g.coeff s) * X 0 ^ (s 0 - a) * X 1 ^ (s 1 - b)) * (X 0 ^ a * X 1 ^ b) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have h0 : s 0 = (s 0 - a) + a := by omega
    have h1 : s 1 = (s 1 - b) + b := by omega
    conv_lhs => rw [h0, h1, pow_add, pow_add]
    ring
  rw [hfac]
  exact Ideal.mul_mem_left _ _ hmon_m

/-- If `g₁` is a minimal-degree nonzero homogeneous element of `apolarIdeal F` (`F ≠ 0`) and
`g₂ ∈ apolarIdeal F` is a nonzero homogeneous form coprime to `g₁` with `d₁ + d₂ = d + 2`, then
`Ideal.span {g₁, g₂} = apolarIdeal F`. -/
theorem apolarIdeal_eq_span_pair {F g₁ g₂ : MvPolynomial (Fin 2) ℂ} {d d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hg₁ : g₁ ∈ apolarIdeal F) (hg₁_hom : g₁.IsHomogeneous d₁) (hg₁0 : g₁ ≠ 0)
    (hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ h.totalDegree)
    (hg₂ : g₂ ∈ apolarIdeal F) (hg₂_hom : g₂.IsHomogeneous d₂) (hg₂0 : g₂ ≠ 0)
    (hcop : IsRelPrime g₁ g₂) (hsum : d₁ + d₂ = d + 2) :
    Ideal.span {g₁, g₂} = apolarIdeal F := by
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0; obtain rfl : d₁ = 0 := by omega
    let c := g₁.coeff 0
    have hc : g₁ = C c :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hg₁_hom)
    have hc0 : c ≠ 0 := fun hc0 ↦ hg₁0 (by simp [hc, hc0])
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F := by
      simpa [hc, hc0] using (apolarIdeal F).smul_mem (C c⁻¹) hg₁
    rw [apolarIdeal_def] at h1
    exact hF0 (apolarAnnihilator_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1))
  have hd₁_le_d₂ : d₁ ≤ d₂ := by
    have hle := hmin g₂ d₂ hg₂ hg₂_hom hg₂0
    rwa [totalDegree_eq_of_isHomogeneous hg₂_hom hg₂0] at hle
  let J : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {g₁, g₂}
  have hJ_le : J ≤ apolarIdeal F := Ideal.span_le.mpr (by
    rintro x (rfl | rfl)
    · exact hg₁
    · exact hg₂)
  refine le_antisymm hJ_le fun p hp ↦ ?_
  rw [← sum_homogeneousComponent p]
  refine Ideal.sum_mem J fun n _ ↦ ?_
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ n)
  have hpn_in : (⟨homogeneousComponent n p,
      (mem_homogeneousSubmodule n _).mpr (homogeneousComponent_isHomogeneous n p)⟩ :
      homogeneousSubmodule (Fin 2) ℂ n) ∈ apolarIdealPiece F n := by
    rw [mem_apolarIdealPiece_iff, ← mem_apolarIdeal_iff, apolarIdeal_def]
    exact homogeneousComponent_mem_of_mem (isHomogeneous_apolarAnnihilator hF)
      (apolarIdeal_def F ▸ hp) n
  let Jn : Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ n) :=
    (J.restrictScalars ℂ).comap (homogeneousSubmodule (Fin 2) ℂ n).subtype
  have hJn_le : Jn ≤ apolarIdealPiece F n := fun x hx ↦
    mem_apolarIdealPiece_iff.mpr (mem_apolarIdeal_iff.mp (hJ_le hx))
  have hJn_eq : Jn = apolarIdealPiece F n := by
    refine Submodule.eq_of_le_of_finrank_eq hJn_le ?_
    have hkosz := finrank_span_two_piece hg₁_hom hg₂_hom hg₂0 hcop n
    change Module.finrank ℂ Jn + _ = _ at hkosz
    rw [finrank_homogShift, finrank_homogShift, finrank_homogShift] at hkosz
    have hmono : Module.finrank ℂ Jn ≤ Module.finrank ℂ (apolarIdealPiece F n) :=
      Submodule.finrank_mono hJn_le
    by_cases hnd₁ : n < d₁
    · have hbot : apolarIdealPiece F n = ⊥ := apolarIdealPiece_eq_bot_of_min_deg hmin hnd₁
      rw [hbot, finrank_bot]
      exact Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr (hbot ▸ hJn_le))
    · by_cases hnd₂ : n < d₂
      · have htop_m := finrank_apolarIdealPiece_add_sub_le hg₁ hg₁_hom hg₁0 hd₁_pos
          (a := n) (b := d + 1 - d₁) (by omega) (by omega)
        have hbot_d1 : apolarIdealPiece F (d - (d + 1 - d₁)) = ⊥ :=
          apolarIdealPiece_eq_bot_of_min_deg hmin (by omega)
        have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF (d + 1 - d₁)
        have h2 := finrank_apolarSpanPiece_add_dual hF (by omega : d + 1 - d₁ ≤ d)
        rw [hbot_d1, finrank_bot] at h2
        simp only [hnd₁, hnd₂, ↓reduceIte, show n < d₁ + d₂ by omega] at hkosz
        omega
      · by_cases hnd : n ≤ d
        · have hbot : apolarIdealPiece F (d - n) = ⊥ :=
            apolarIdealPiece_eq_bot_of_min_deg hmin (by omega)
          have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF n
          have h2 := finrank_apolarSpanPiece_add_dual hF hnd
          rw [hbot, finrank_bot] at h2
          simp only [hnd₁, hnd₂, ↓reduceIte, show n < d₁ + d₂ by omega] at hkosz; omega
        · by_cases hnd1 : n = d + 1
          · simp only [hnd₁, hnd₂, ↓reduceIte, show n < d₁ + d₂ by omega] at hkosz
            have hle : Module.finrank ℂ (apolarIdealPiece F n) ≤ n + 1 := by
              rw [← finrank_homogeneousSubmodule_fin2 ℂ n]; exact Submodule.finrank_le _
            omega
          · simp only [hnd₁, hnd₂, ↓reduceIte, show ¬ (n < d₁ + d₂) by omega] at hkosz
            have hle : Module.finrank ℂ (apolarIdealPiece F n) ≤ n + 1 := by
              rw [← finrank_homogeneousSubmodule_fin2 ℂ n]; exact Submodule.finrank_le _
            omega
  have hmem_Jn : (⟨homogeneousComponent n p,
      (mem_homogeneousSubmodule n _).mpr (homogeneousComponent_isHomogeneous n p)⟩ :
      homogeneousSubmodule (Fin 2) ℂ n) ∈ Jn := hJn_eq.symm ▸ hpn_in
  exact hmem_Jn

/-- Any nonzero homogeneous element `g₁ ∈ apolarIdeal F` of minimal degree `d₁` (`F ≠ 0`) satisfies
`d₁ ≤ d + 2 - d₁` and extends to a two-element homogeneous generating set `{g₁, g₂}` of
`apolarIdeal F` with `deg g₂ = d + 2 - d₁`. -/
theorem exists_second_generator_apolarIdeal {F g₁ : MvPolynomial (Fin 2) ℂ} {d d₁ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hg₁ : g₁ ∈ apolarIdeal F)
    (hg₁_hom : g₁.IsHomogeneous d₁) (hg₁0 : g₁ ≠ 0)
    (hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ h.totalDegree) :
    d₁ ≤ d + 2 - d₁ ∧ ∃ g₂ : MvPolynomial (Fin 2) ℂ,
      g₂.IsHomogeneous (d + 2 - d₁) ∧ Ideal.span {g₁, g₂} = apolarIdeal F := by
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0; obtain rfl : d₁ = 0 := by omega
    let c := g₁.coeff 0
    have hc : g₁ = C c :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hg₁_hom)
    have hc0 : c ≠ 0 := fun hc0 ↦ hg₁0 (by simp [hc, hc0])
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F := by
      simpa [hc, hc0] using (apolarIdeal F).smul_mem (C c⁻¹) hg₁
    rw [apolarIdeal_def] at h1
    exact hF0 (apolarAnnihilator_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1))
  have hd₁_le_succ : d₁ ≤ d + 1 := by
    have hX : (X 0 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F :=
      mem_apolarIdeal_iff.mpr
        (diffOp_eq_zero_of_lt (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (d + 1)) hF (by omega))
    have hle := hmin (X 0 ^ (d + 1)) (d + 1) hX
      (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (d + 1)) (pow_ne_zero _ (X_ne_zero 0))
    rwa [totalDegree_eq_of_isHomogeneous (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (d + 1))
      (pow_ne_zero _ (X_ne_zero 0))] at hle
  have hd₁_le_d₂ : d₁ ≤ d + 2 - d₁ := by
    have hbot : apolarIdealPiece F (d₁ - 1) = ⊥ :=
      apolarIdealPiece_eq_bot_of_min_deg hmin (by omega)
    have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF (d₁ - 1)
    have h2 := finrank_apolarSpanPiece_add_dual hF (by omega : d₁ - 1 ≤ d)
    rw [hbot, finrank_bot] at h1; omega
  refine ⟨hd₁_le_d₂, ?_⟩
  let d₂ : ℕ := d + 2 - d₁
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ d₂) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ d₂)
  have hfin_Id₂ : Module.finrank ℂ (apolarIdealPiece F d₂) = d₂ - d₁ + 2 := by
    by_cases hd₁_eq1 : d₁ = 1
    · have htop : apolarIdealPiece F d₂ = ⊤ := by
        rw [eq_top_iff]; intro g _
        exact mem_apolarIdealPiece_iff.mpr
          (diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule d₂ g.1).mp g.2) hF (by omega))
      rw [htop, finrank_top, finrank_homogeneousSubmodule_fin2]; omega
    · have hbot : apolarIdealPiece F (d - d₂) = ⊥ :=
        apolarIdealPiece_eq_bot_of_min_deg hmin (by omega)
      have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF d₂
      have h2 := finrank_apolarSpanPiece_add_dual hF (by omega : d₂ ≤ d)
      rw [hbot, finrank_bot] at h2; omega
  obtain ⟨c₁, w, hc₁0, hw, hg₁_eq⟩ :=
    splitsIntoLinearFactors_iff.mp (splitsIntoLinearFactors_complex hg₁_hom hg₁0)
  let W : Fin d₁ → Submodule ℂ (homogeneousSubmodule (Fin 2) ℂ d₂) := fun i ↦
    { carrier := {g | g ∈ apolarIdealPiece F d₂ ∧ linearForm (w i) ∣ g.1}
      add_mem' := fun ha hb ↦ ⟨(apolarIdealPiece F d₂).add_mem ha.1 hb.1, dvd_add ha.2 hb.2⟩
      zero_mem' := ⟨(apolarIdealPiece F d₂).zero_mem, dvd_zero _⟩
      smul_mem' := fun c {a} ha ↦
        ⟨(apolarIdealPiece F d₂).smul_mem c ha.1, by
          rw [Submodule.coe_smul, smul_eq_C_mul]; exact dvd_mul_of_dvd_right ha.2 _⟩ }
  have hW_not_le : ∀ i : Fin d₁, ¬ apolarIdealPiece F d₂ ≤ W i := by
    intro i hle
    let Li := linearForm (w i)
    have hLi_hom : Li.IsHomogeneous 1 := isHomogeneous_linearForm (w i)
    have hLi0 : Li ≠ 0 := mt linearForm_eq_zero_iff.mp (hw i)
    let F' := diffOp Li F
    let ψ : apolarIdealPiece F' (d₂ - 1) →ₗ[ℂ] homogeneousSubmodule (Fin 2) ℂ d₂ :=
      { toFun := fun q ↦
          ⟨Li * q.1.1, (mem_homogeneousSubmodule d₂ _).mpr <| by
            convert hLi_hom.mul ((mem_homogeneousSubmodule (d₂ - 1) q.1.1).mp q.1.2) using 1
            omega⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]; intro q hq
      have hq1 := congrArg Subtype.val hq
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at hq1
      exact Subtype.ext (Subtype.ext ((mul_eq_zero.mp hq1).resolve_left hLi0))
    have hfin_Wi : Module.finrank ℂ (W i) ≤ d₂ - d₁ + 1 := by
      have hle_piece : Module.finrank ℂ (W i) ≤
          Module.finrank ℂ (apolarIdealPiece F' (d₂ - 1)) := by
        have hsub : W i ≤ LinearMap.range ψ := by
          rintro g ⟨hg_ap, ⟨q, hq⟩⟩
          let q' := homogeneousComponent (d₂ - 1) q
          have hq'_mul : Li * q' = g.1 := by
            have hg_hom : g.1.IsHomogeneous d₂ := (mem_homogeneousSubmodule d₂ g.1).mp g.2
            have hcomp := congrArg (homogeneousComponent d₂) hq
            rw [homogeneousComponent_eq_self hg_hom, mul_comm,
              homogeneousComponent_mul_of_isHomogeneous hLi_hom q d₂,
              ite_eq_right (by omega : ¬ d₂ < 1), mul_comm] at hcomp
            exact hcomp.symm
          have hq'_apolar : q' ∈ apolarIdeal F' := by
            rw [mem_apolarIdeal_iff]
            have hg_ap' : diffOp (Li * q') F = 0 := hq'_mul ▸ mem_apolarIdealPiece_iff.mp hg_ap
            rwa [mul_comm, diffOp_mul, mul_apply_eq_comp] at hg_ap'
          exact ⟨⟨⟨q', (mem_homogeneousSubmodule (d₂ - 1) q').mpr
              (homogeneousComponent_isHomogeneous _ _)⟩,
              mem_apolarIdealPiece_iff.mpr (mem_apolarIdeal_iff.mp hq'_apolar)⟩,
            Subtype.ext hq'_mul⟩
        have hfin_sub := Submodule.finrank_mono hsub
        rwa [LinearMap.finrank_range_of_inj hψ_inj] at hfin_sub
      refine hle_piece.trans ?_
      have : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ (d₂ - 1)) :=
        Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ (d₂ - 1))
      by_cases hd₁_eq1 : d₁ = 1
      · calc
          Module.finrank ℂ (apolarIdealPiece F' (d₂ - 1)) ≤
              Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ (d₂ - 1)) :=
            Submodule.finrank_le _
          _ = (d₂ - 1) + 1 := finrank_homogeneousSubmodule_fin2 ℂ (d₂ - 1)
          _ = d₂ - d₁ + 1 := by omega
      · have hF'_hom : F'.IsHomogeneous (d - 1) := isHomogeneous_diffOp hLi_hom hF (by omega)
        have hmin' : ∀ (q : MvPolynomial (Fin 2) ℂ) (k : ℕ),
            q ∈ apolarIdeal F' → q.IsHomogeneous k → q ≠ 0 → d₁ - 1 ≤ q.totalDegree := by
          intro q k hq hqk hq0
          have hmul_in : Li * q ∈ apolarIdeal F := by
            rw [mem_apolarIdeal_iff, mul_comm, diffOp_mul, mul_apply_eq_comp]
            exact mem_apolarIdeal_iff.mp hq
          have hle := hmin (Li * q) (1 + k) hmul_in (hLi_hom.mul hqk) (mul_ne_zero hLi0 hq0)
          rw [totalDegree_eq_of_isHomogeneous (hLi_hom.mul hqk) (mul_ne_zero hLi0 hq0)] at hle
          rw [totalDegree_eq_of_isHomogeneous hqk hq0]
          omega
        have hbot' : apolarIdealPiece F' ((d - 1) - (d₂ - 1)) = ⊥ :=
          apolarIdealPiece_eq_bot_of_min_deg hmin' (by omega)
        have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF'_hom (d₂ - 1)
        have h2 := finrank_apolarSpanPiece_add_dual hF'_hom (by omega : d₂ - 1 ≤ d - 1)
        rw [hbot', finrank_bot] at h2; omega
    have hle_fin : Module.finrank ℂ (apolarIdealPiece F d₂) ≤ Module.finrank ℂ (W i) :=
      Submodule.finrank_mono hle
    omega
  obtain ⟨g₂_sub, hg₂_ap, hg₂_not_mem⟩ :=
    exists_mem_not_mem_iUnion_subspace (apolarIdealPiece F d₂) W hW_not_le
  refine ⟨g₂_sub.1, (mem_homogeneousSubmodule d₂ g₂_sub.1).mp g₂_sub.2, ?_⟩
  have hg₂0 : g₂_sub.1 ≠ 0 := fun h0 ↦ hg₂_not_mem ⟨0, hd₁_pos⟩ <| by
    refine ⟨hg₂_ap, ?_⟩; rw [h0]; exact dvd_zero _
  have hcop : IsRelPrime g₁ g₂_sub.1 := by
    intro u hu1 hu2; by_contra hnu
    have hu0 : u ≠ 0 := fun h0 ↦ hg₁0 (zero_dvd_iff.mp (h0 ▸ hu1))
    obtain ⟨p, hp_irr, hp_dvd_u⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu0
    have hp_prime : Prime p := hp_irr.prime
    have hp_dvd_g₁ : p ∣ g₁ := hp_dvd_u.trans hu1
    rw [hg₁_eq] at hp_dvd_g₁
    rcases hp_prime.dvd_mul.mp hp_dvd_g₁ with hpC | hpProd
    · exact hp_prime.not_isUnit (isUnit_of_dvd_unit hpC
        (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc₁0)))
    · obtain ⟨i, _, hpi⟩ := hp_prime.exists_mem_finset_dvd hpProd
      have hass : Associated (linearForm (w i)) p :=
        ((linearForm_irreducible (hw i)).dvd_iff.mp hpi).resolve_left hp_prime.not_isUnit
      exact hg₂_not_mem i ⟨hg₂_ap, hass.dvd.trans (hp_dvd_u.trans hu2)⟩
  exact apolarIdeal_eq_span_pair hF hF0 hg₁ hg₁_hom hg₁0 hmin
    (mem_apolarIdeal_iff.mpr (mem_apolarIdealPiece_iff.mp hg₂_ap))
    ((mem_homogeneousSubmodule d₂ g₂_sub.1).mp g₂_sub.2) hg₂0 hcop (by omega)

end CompleteIntersection

/-! ### 4. Square-Free Pencil Members and Sylvester's Algorithm -/

section PencilAndSylvester

private lemma isRelPrime_X_zero_X_one (K : Type*) [Field K] :
    IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) := by
  have hX0_eq : (X 0 : MvPolynomial (Fin 2) K) = linearForm ![1, 0] := by
    simp [linearForm_def, Fin.sum_univ_two]
  have hX0_irr : Irreducible (X 0 : MvPolynomial (Fin 2) K) := by
    rw [hX0_eq]; exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))
  refine hX0_irr.isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ ?_
  have hev := congrArg (eval ![0, (1 : K)]) hq
  simp at hev

private lemma natDegree_dehomogX1_eq_of_not_X1_dvd {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hnot : ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ F)) :
    (dehomogX1 F).natDegree = d := by
  refine le_antisymm (dehomogX1_natDegree_le hF) ?_
  by_contra hlt; apply hnot
  rw [F.as_sum]
  refine Finset.dvd_sum fun s hs ↦ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  have hs0_le : s 0 ≤ (dehomogX1 F).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    have hcoeff : (dehomogX1 F).coeff (s 0) = F.coeff s := by
      rw [dehomogX1_def, F.as_sum, map_sum, poly_coeff_sum, Finset.sum_eq_single s]
      · rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [Polynomial.C_mul_X_pow_eq_monomial]
      · intro t ht hts
        have htdeg : t.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp ht)
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at htdeg
        have ht0_ne : t 0 ≠ s 0 := fun h0 ↦ hts (by ext i; fin_cases i <;> simp <;> omega)
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, ht0_ne]
      · intro hnot_s; exact False.elim (hnot_s hs)
    rw [hcoeff]; exact mem_support_iff.mp hs
  obtain ⟨k, hk⟩ : ∃ k, s 1 = k + 1 := ⟨s 1 - 1, by omega⟩
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, hk, pow_succ]
  exact ⟨C (F.coeff s) * (X 0 ^ s 0 * X 1 ^ k), by ring⟩

private lemma squarefree_homogenize_of_natDegree_eq {K : Type*} [Field K]
    {p : Polynomial K} {d : ℕ} (hp_deg : p.natDegree = d) (hsq : Squarefree p) :
    Squarefree (p.homogenize d) := by
  have hp0 : p ≠ 0 := by
    intro h0; subst h0; rw [Polynomial.natDegree_zero] at hp_deg; subst hp_deg
    exact not_isUnit_zero (hsq 0 (by simp))
  intro u hu; obtain ⟨q, hq⟩ := hu
  have hdehom : p = dehomogX1 u * dehomogX1 u * dehomogX1 q := by
    have h1 := congrArg dehomogX1 hq
    rw [dehomogX1_def (p.homogenize d), Polynomial.aeval_homogenize_X_one p hp_deg.le,
      dehomogX1_mul, dehomogX1_mul] at h1
    exact h1
  have hu_dehom_unit : IsUnit (dehomogX1 u) := hsq (dehomogX1 u) ⟨dehomogX1 q, hdehom⟩
  have hu0 : u ≠ 0 := fun h0 ↦ hp0 (by simp [hdehom, h0, dehomogX1_def])
  have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by simp [hdehom, h0, dehomogX1_def])
  obtain ⟨hu_hom, _, _⟩ := isHomogeneous_of_mul
    (show (u * (u * q)).IsHomogeneous d by
      rw [← mul_assoc, ← hq]; exact Polynomial.isHomogeneous_homogenize p)
    hu0 (mul_ne_zero hu0 hq0)
  have hnot_X1 : ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ u) := by
    intro hdvd
    have hdvd_hom : (X 1 : MvPolynomial (Fin 2) K) ∣ p.homogenize d :=
      hdvd.trans ⟨u * q, by rw [hq]; ring⟩
    have hcoeff0 : (p.homogenize d).coeff (Finsupp.single 0 d) = 0 := by
      obtain ⟨r, hr⟩ := hdvd_hom; rw [hr, coeff_X_mul']; simp
    rw [Polynomial.coeff_homogenize, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, ite_eq_left rfl,
      ← hp_deg] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcoeff0
  have hu_deg0 : u.totalDegree = 0 := by
    rw [← natDegree_dehomogX1_eq_of_not_X1_dvd hu_hom hnot_X1]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu_dehom_unit
  let c := u.coeff 0
  have hc : u = C c := totalDegree_eq_zero_iff_eq_C.mp hu_deg0
  rw [hc]; exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr fun hc0 ↦ hu0 (by simp [hc, hc0]))

private lemma squarefree_unit_mul {R : Type*} [CommRing R] {u x : R}
    (hu : IsUnit u) (hx : Squarefree x) : Squarefree (u * x) := by
  intro d hd; apply hx d; obtain ⟨q, hq⟩ := hd; obtain ⟨v, rfl⟩ := hu
  exact ⟨(↑v⁻¹ : R) * q, by
    calc x = (↑v⁻¹ : R) * ((v : R) * x) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑v⁻¹ : R) * (d * d * q) := by rw [hq]
    _ = d * d * ((↑v⁻¹ : R) * q) := by ring⟩

private lemma squarefree_coordChange_of_inv {K : Type*} [Field K]
    {M N : Matrix (Fin 2) (Fin 2) K} (hMN : N * M = 1) (hNM : M * N = 1)
    {F : MvPolynomial (Fin 2) K} (hsq : Squarefree F) :
    Squarefree (coordChange M F) := by
  intro d hd
  have hd' : coordChange N d * coordChange N d ∣ F := by
    have h1 := map_dvd (coordChange N) hd
    rwa [map_mul, coordChange_mul, hNM, coordChange_one] at h1
  have hu := (hsq (coordChange N d) hd').map (coordChange M).toRingHom
  change IsUnit (coordChange M (coordChange N d)) at hu
  rwa [coordChange_mul, hMN, coordChange_one] at hu

/-- Over `ℂ`, any pencil spanned by two coprime homogeneous binary forms `g₁, g₂` of degrees
`d₁ ≤ d₂` (`d₂ ≥ 1`) contains a nonzero square-free form of degree `d₂`. -/
theorem exists_squarefree_in_pencil {g₁ g₂ : MvPolynomial (Fin 2) ℂ} {d₁ d₂ : ℕ}
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂)
    (hcop : IsRelPrime g₁ g₂) (hd : d₁ ≤ d₂) (hd₂ : 1 ≤ d₂) :
    ∃ (h : MvPolynomial (Fin 2) ℂ) (t : ℂ),
      h.IsHomogeneous (d₂ - d₁) ∧ (g₂ + C t * (h * g₁)).IsHomogeneous d₂ ∧
      g₂ + C t * (h * g₁) ≠ 0 ∧ Squarefree (g₂ + C t * (h * g₁)) := by
  by_cases hg₂0 : g₂ = 0
  · subst hg₂0
    have hu1 : IsUnit g₁ := hcop (d := g₁) dvd_rfl (dvd_zero g₁)
    let c := g₁.coeff 0
    have hc : g₁ = C c := eq_C_of_isUnit_homogeneous hg₁ hu1
    have hc0 : c ≠ 0 := fun hc0 ↦ by simp [hc, hc0] at hu1
    have hg₁0 : g₁ ≠ 0 := hu1.ne_zero
    obtain rfl : d₁ = 0 := by
      have hdeg := totalDegree_eq_of_isHomogeneous hg₁ hg₁0
      rw [totalDegree_eq_zero_iff_eq_C.mpr hc] at hdeg
      exact hdeg.symm
    let h : MvPolynomial (Fin 2) ℂ := X 0 ^ d₂ + X 1 ^ d₂
    have hh_hom : h.IsHomogeneous (d₂ - 0) := by
      simpa using (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) d₂).add
        (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) d₂)
    refine ⟨h, 1, hh_hom,
      by simpa [h, hc, mul_comm] using (isHomogeneous_C (σ := Fin 2) c).mul hh_hom,
      fun h0 ↦ ?_, ?_⟩
    · have hev := congrArg (eval ![1, 0]) h0
      simp [h, hc, zero_pow (by omega : d₂ ≠ 0), hc0] at hev
    · have heq : (0 + C (1 : ℂ) * (h * g₁) : MvPolynomial (Fin 2) ℂ) =
          C c * (X 0 ^ d₂ + C (1 : ℂ) * X 1 ^ d₂) := by simp [h, hc]; ring
      rw [heq]
      exact squarefree_unit_mul (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0))
        (squarefree_X_pow_add_C_mul_Y_pow hd₂ one_ne_zero)
  · have hg₁0 : g₁ ≠ 0 := by
      intro h0; subst h0
      have hu2 : IsUnit g₂ := hcop (d := g₂) (dvd_zero g₂) dvd_rfl
      have hdeg0 := totalDegree_eq_zero_iff_eq_C.mpr (eq_C_of_isUnit_homogeneous hg₂ hu2)
      rw [totalDegree_eq_of_isHomogeneous hg₂ hg₂0] at hdeg0; omega
    obtain ⟨c₀, hc₀_1, hc₀_2, _⟩ := exists_linearForm_not_dvd_three hg₁0 hg₂0 one_ne_zero
    let L₀ : MvPolynomial (Fin 2) ℂ := X 0 + C c₀ * X 1
    have hL₀_prime : Prime L₀ := by
      have hL₀_eq : L₀ = linearForm ![1, c₀] := by simp [L₀, linearForm_def, Fin.sum_univ_two]
      rw [hL₀_eq]; exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))).prime
    obtain ⟨c₁, _, hc₁_2, hc₁_L₀⟩ := exists_linearForm_not_dvd_three hg₁0 hg₂0 hL₀_prime.ne_zero
    let L₁ : MvPolynomial (Fin 2) ℂ := X 0 + C c₁ * X 1
    have hL₁_prime : Prime L₁ := by
      have hL₁_eq : L₁ = linearForm ![1, c₁] := by simp [L₁, linearForm_def, Fin.sum_univ_two]
      rw [hL₁_eq]; exact (linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 0))).prime
    let h : MvPolynomial (Fin 2) ℂ := L₁ ^ (d₂ - d₁)
    have hh_hom : h.IsHomogeneous (d₂ - d₁) := by
      simpa [h, L₁] using ((isHomogeneous_X (R := ℂ) (0 : Fin 2)).add
        (isHomogeneous_C_mul_X (σ := Fin 2) c₁ 1)).pow (d₂ - d₁)
    let G₁ : MvPolynomial (Fin 2) ℂ := h * g₁
    let G₂ : MvPolynomial (Fin 2) ℂ := g₂
    have hG₁_hom : G₁.IsHomogeneous d₂ := by convert hh_hom.mul hg₁ using 1; omega
    have hG₁0 : G₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hL₁_prime.ne_zero) hg₁0
    have hnot_L₀_G₁ : ¬ (L₀ ∣ G₁) := fun hdvd ↦
      (hL₀_prime.dvd_mul.mp hdvd).elim
        (fun h1 ↦ hc₁_L₀ ((hL₁_prime.irreducible.dvd_iff.mp
          (hL₀_prime.dvd_of_dvd_pow h1)).resolve_left hL₀_prime.not_isUnit).dvd) hc₀_1
    have hcop_G : IsRelPrime G₁ G₂ :=
      ((hL₁_prime.irreducible.isRelPrime_iff_not_dvd.mpr hc₁_2).pow_left
        (m := d₂ - d₁)).mul_left hcop
    let M : Matrix (Fin 2) (Fin 2) ℂ := ![![-c₀, 1], ![1, 0]]
    let N : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, c₀]]
    have hMN : N * M = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [M, N]
    have hNM : M * N = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [M, N]
    have hN_X1 : coordChange N (X 1) = L₀ := by
      rw [coordChange_X]; simp [L₀, N]
    let F₁ : MvPolynomial (Fin 2) ℂ := coordChange M G₁
    let F₂ : MvPolynomial (Fin 2) ℂ := coordChange M G₂
    have hF₁_hom : F₁.IsHomogeneous d₂ := coordChange_isHomogeneous M hG₁_hom
    have hF₂_hom : F₂.IsHomogeneous d₂ := coordChange_isHomogeneous M hg₂
    have hF₁0 : F₁ ≠ 0 := fun h0 ↦ hG₁0 <| by
      have h1 := congrArg (coordChange N) h0
      rwa [coordChange_mul, hNM, coordChange_one, map_zero] at h1
    have hF₂0 : F₂ ≠ 0 := fun h0 ↦ hg₂0 <| by
      have h1 := congrArg (coordChange N) h0
      rwa [coordChange_mul, hNM, coordChange_one, map_zero] at h1
    have hnot_X1_F₁ : ¬ ((X 1 : MvPolynomial (Fin 2) ℂ) ∣ F₁) := fun hdvd ↦ hnot_L₀_G₁ <| by
      have h1 := map_dvd (coordChange N) hdvd
      rwa [hN_X1, coordChange_mul, hNM, coordChange_one] at h1
    have hnot_X1_F₂ : ¬ ((X 1 : MvPolynomial (Fin 2) ℂ) ∣ F₂) := fun hdvd ↦ hc₀_2 <| by
      have h1 := map_dvd (coordChange N) hdvd
      rwa [hN_X1, coordChange_mul, hNM, coordChange_one] at h1
    have hcop_F : IsRelPrime F₁ F₂ := by
      intro u hu1 hu2
      have hu1' : coordChange N u ∣ G₁ := by
        have h1 := map_dvd (coordChange N) hu1; rwa [coordChange_mul, hNM, coordChange_one] at h1
      have hu2' : coordChange N u ∣ G₂ := by
        have h1 := map_dvd (coordChange N) hu2; rwa [coordChange_mul, hNM, coordChange_one] at h1
      have hu' := (hcop_G hu1' hu2').map (coordChange M).toRingHom
      change IsUnit (coordChange M (coordChange N u)) at hu'
      rwa [coordChange_mul, hMN, coordChange_one] at hu'
    let p₁ : Polynomial ℂ := dehomogX1 F₁
    let p₂ : Polynomial ℂ := dehomogX1 F₂
    have hp₁_deg : p₁.natDegree = d₂ := natDegree_dehomogX1_eq_of_not_X1_dvd hF₁_hom hnot_X1_F₁
    have hp₂_deg : p₂.natDegree = d₂ := natDegree_dehomogX1_eq_of_not_X1_dvd hF₂_hom hnot_X1_F₂
    have hp₁0 : p₁ ≠ 0 := dehomogX1_ne_zero hF₁_hom hF₁0
    have hcop_p : IsCoprime p₁ p₂ := by
      rw [← isRelPrime_iff_isCoprime]
      intro u hu1 hu2
      have hu_hom1 : u.homogenize u.natDegree ∣ F₁ := by
        rw [← homogenize_dehomogX1 hF₁_hom, ← hp₁_deg]; exact Polynomial.homogenize_dvd hu1
      have hu_hom2 : u.homogenize u.natDegree ∣ F₂ := by
        rw [← homogenize_dehomogX1 hF₂_hom, ← hp₂_deg]; exact Polynomial.homogenize_dvd hu2
      have hu_unit := hcop_F hu_hom1 hu_hom2
      have hu0 : u ≠ 0 := fun h0 ↦ hp₁0 (zero_dvd_iff.mp (h0 ▸ hu1))
      have hu_hom0 : u.homogenize u.natDegree ≠ 0 := fun h0 ↦ hu0
        ((Polynomial.homogenize_eq_zero_iff le_rfl).mp h0)
      have hu_deg0 : u.natDegree = 0 := by
        have h1 := totalDegree_eq_zero_iff_eq_C.mpr
          (eq_C_of_isUnit_homogeneous (Polynomial.isHomogeneous_homogenize u) hu_unit)
        rwa [totalDegree_eq_of_isHomogeneous (Polynomial.isHomogeneous_homogenize u) hu_hom0] at h1
      let c := u.coeff 0
      have hc : u = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      rw [hc]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 ↦ hu0 (by simp [hc, hc0]))
    let W : Polynomial ℂ := p₂ * Polynomial.derivative p₁ - p₁ * Polynomial.derivative p₂
    have hW0 : W ≠ 0 := by
      intro hW
      have hdvd_der : p₁ ∣ Polynomial.derivative p₁ :=
        hcop_p.dvd_of_dvd_mul_left ⟨Polynomial.derivative p₂, by linear_combination hW⟩
      have hder0 : Polynomial.derivative p₁ ≠ 0 := fun hd0 ↦ by
        have := Polynomial.derivative_eq_zero.mp hd0; omega
      have hle_deg := Polynomial.natDegree_le_of_dvd hdvd_der hder0
      have hlt_deg := Polynomial.natDegree_derivative_lt (by omega : p₁.natDegree ≠ 0)
      omega
    let bad : Finset ℂ := insert (-p₂.leadingCoeff / p₁.leadingCoeff)
      (W.roots.toFinset.biUnion fun α ↦
        if p₁.eval α = 0 then ∅ else {-p₂.eval α / p₁.eval α})
    obtain ⟨t, ht_not_mem⟩ := Infinite.exists_notMem_finset bad
    have ht_lead : p₂.leadingCoeff + t * p₁.leadingCoeff ≠ 0 := by
      intro h0; apply ht_not_mem; refine Finset.mem_insert.mpr (Or.inl ?_)
      have hp1_lc : p₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₁0
      field_simp [hp1_lc]; linear_combination h0
    let pt : Polynomial ℂ := p₂ + Polynomial.C t * p₁
    have hpt_coeff : pt.coeff d₂ = p₂.leadingCoeff + t * p₁.leadingCoeff := by
      rw [show pt = p₂ + Polynomial.C t * p₁ from rfl, Polynomial.coeff_add,
        Polynomial.coeff_C_mul]
      rw [← hp₂_deg, Polynomial.coeff_natDegree, hp₂_deg, ← hp₁_deg, Polynomial.coeff_natDegree]
    have hpt_deg : pt.natDegree = d₂ :=
      le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le hp₂_deg.le
        ((Polynomial.natDegree_C_mul_le _ _).trans hp₁_deg.le)))
        (Polynomial.le_natDegree_of_ne_zero (hpt_coeff ▸ ht_lead))
    have hpt0 : pt ≠ 0 := fun h0 ↦ ht_lead (by simp [← hpt_coeff, h0])
    have hpt_sq : Squarefree pt := by
      intro u hu; by_contra hnu
      have hu_deg_pos : 0 < u.natDegree := by
        by_contra h0
        let c := u.coeff 0
        have hc : u = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hc0 : c ≠ 0 := fun hc0 ↦ hpt0 (by simpa [hc, hc0] using hu)
        exact hnu (by rw [hc]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root u
        (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by omega))
      obtain ⟨q, hq⟩ := hu
      have hpt_α : pt.eval α = 0 := by
        rw [hq]; simp [Polynomial.eval_mul, Polynomial.IsRoot.def.mp hα]
      have hpt'_α : (Polynomial.derivative pt).eval α = 0 := by
        have hder : Polynomial.derivative pt =
            u * (Polynomial.derivative u * q + u * Polynomial.derivative q) +
              Polynomial.derivative u * (u * q) := by
          rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]; ring
        rw [hder]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hα]
      have hW_α : W.eval α = 0 := by
        have hW_eq : W = pt * Polynomial.derivative p₁ - p₁ * Polynomial.derivative pt := by
          simp only [W, pt, Polynomial.derivative_add, Polynomial.derivative_C_mul]; ring
        rw [hW_eq]; simp [Polynomial.eval_sub, Polynomial.eval_mul, hpt_α, hpt'_α]
      have hα_root : α ∈ W.roots := (Polynomial.mem_roots hW0).mpr hW_α
      by_cases hp1_α : p₁.eval α = 0
      · have hp2_α : p₂.eval α = 0 := by
          have h1 : p₂.eval α + t * p₁.eval α = 0 := by
            simpa [pt, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hpt_α
          rw [hp1_α, mul_zero, add_zero] at h1; exact h1
        obtain ⟨a, b, hab⟩ := hcop_p
        have h1 := congrArg (Polynomial.eval α) hab
        simp [Polynomial.eval_add, Polynomial.eval_mul, hp1_α, hp2_α] at h1
      · apply ht_not_mem
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨α,
          Multiset.mem_toFinset.mpr hα_root, ?_⟩)
        rw [ite_eq_right hp1_α, Finset.mem_singleton]
        have h1 : p₂.eval α + t * p₁.eval α = 0 := by
          simpa [pt, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hpt_α
        field_simp [hp1_α]; linear_combination h1
    have hFt_eq : F₂ + C t * F₁ = pt.homogenize d₂ := by
      refine (Polynomial.homogenize_eq_of_isHomogeneous
        (hF₂_hom.add (by simpa using (isHomogeneous_C (σ := Fin 2) t).mul hF₁_hom)) ?_).symm
      rw [← dehomogX1_def]
      simp [pt, p₁, p₂]
    have hFt_sq : Squarefree (F₂ + C t * F₁) := by
      rw [hFt_eq]; exact squarefree_homogenize_of_natDegree_eq hpt_deg hpt_sq
    have hGt_eq : G₂ + C t * G₁ = coordChange N (F₂ + C t * F₁) := by
      simp only [F₁, F₂, map_add, map_mul, coordChange_C, coordChange_mul, hNM, coordChange_one]
    refine ⟨h, t, hh_hom,
      hg₂.add (by simpa using (isHomogeneous_C (σ := Fin 2) t).mul hG₁_hom),
      fun h0 ↦ ?_, ?_⟩
    · have h1 : F₂ + C t * F₁ = 0 := by
        calc F₂ + C t * F₁ = coordChange M (G₂ + C t * G₁) := by simp [F₁, F₂, G₁, G₂]
        _ = 0 := by rw [h0, map_zero]
      rw [hFt_eq] at h1; exact hpt0 ((Polynomial.homogenize_eq_zero_iff hpt_deg.le).mp h1)
    · change Squarefree (G₂ + C t * G₁); rw [hGt_eq]
      exact squarefree_coordChange_of_inv hNM hMN hFt_sq

private lemma exists_squarefree_apolar_of_waringRank {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    ∃ (m : ℕ) (h : MvPolynomial (Fin 2) ℂ),
      m ≤ MvPolynomial.waringRank F d ∧ h.IsHomogeneous m ∧ h ∈ apolarIdeal F ∧ Squarefree h := by
  classical
  obtain ⟨α, v, hv, hdecomp⟩ := hasWaringDecomp_waringRank hF
  let X : Finset (Projectivization ℂ (Fin 2 → ℂ)) :=
    Finset.univ.image fun i ↦ Projectivization.mk ℂ (v i) (hv i)
  let h : MvPolynomial (Fin 2) ℂ := ∏ P ∈ X, linearForm (perpVec P.rep)
  have hh_hom : h.IsHomogeneous X.card := by
    simpa using IsHomogeneous.prod X (fun P ↦ linearForm (perpVec P.rep)) (fun _ ↦ 1)
      (fun P _ ↦ isHomogeneous_linearForm (perpVec P.rep))
  have hh_in : h ∈ apolarIdeal F := by
    rw [apolarIdeal_def]
    exact ((apolarity_lemma_fin hF v hv).mpr ⟨α, hdecomp⟩) (prod_perpVec_mem_projPointsIdeal X)
  exact ⟨X.card, h, Finset.card_image_le.trans_eq (Finset.card_fin _), hh_hom, hh_in,
    prod_perpVec_squarefree X⟩

/-- **Sylvester's algorithm (`\label{thr:sylvesters-algorithm}`)**: for a nonzero binary form `F` of
degree `d` over `ℂ` and homogeneous generators `g₁, g₂` of `apolarIdeal F` with
`deg g₁ ≤ deg g₂`, the Waring rank of `F` is `deg g₁` if `g₁` is square-free and `d + 2 - deg g₁`
otherwise. -/
theorem sylvesters_algorithm {F g₁ g₂ : MvPolynomial (Fin 2) ℂ} {d d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂)
    (hgen : Ideal.span {g₁, g₂} = apolarIdeal F)
    (hdeg : g₁.totalDegree ≤ g₂.totalDegree) :
    (Squarefree g₁ → MvPolynomial.waringRank F d = g₁.totalDegree) ∧
      (¬ Squarefree g₁ → MvPolynomial.waringRank F d = d + 2 - g₁.totalDegree) := by
  classical
  have hX0_in : (X 0 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F :=
    mem_apolarIdeal_iff.mpr
      (diffOp_eq_zero_of_lt (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (d + 1)) hF (by omega))
  have hX1_in : (X 1 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F :=
    mem_apolarIdeal_iff.mpr
      (diffOp_eq_zero_of_lt (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (d + 1)) hF (by omega))
  have hcop_X : IsRelPrime (X 0 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) (X 1 ^ (d + 1)) :=
    (isRelPrime_X_zero_X_one ℂ).pow (m := d + 1) (n := d + 1)
  have hg₁0 : g₁ ≠ 0 := by
    intro h0
    have hsp : Ideal.span ({g₂} : Set (MvPolynomial (Fin 2) ℂ)) = apolarIdeal F := by
      simpa [h0] using hgen
    have htop : apolarAnnihilator F = ⊤ := by
      rw [← apolarIdeal_def, ← hsp, Ideal.span_singleton_eq_top]
      exact hcop_X (Ideal.mem_span_singleton.mp (hsp ▸ hX0_in))
        (Ideal.mem_span_singleton.mp (hsp ▸ hX1_in))
    exact hF0 (apolarAnnihilator_eq_top_iff.mp htop)
  have hg₂0 : g₂ ≠ 0 := by
    intro h0
    have hsp : Ideal.span ({g₁} : Set (MvPolynomial (Fin 2) ℂ)) = apolarIdeal F := by
      simpa [h0] using hgen
    have htop : apolarAnnihilator F = ⊤ := by
      rw [← apolarIdeal_def, ← hsp, Ideal.span_singleton_eq_top]
      exact hcop_X (Ideal.mem_span_singleton.mp (hsp ▸ hX0_in))
        (Ideal.mem_span_singleton.mp (hsp ▸ hX1_in))
    exact hF0 (apolarAnnihilator_eq_top_iff.mp htop)
  have hg₁_deg : g₁.totalDegree = d₁ := totalDegree_eq_of_isHomogeneous hg₁ hg₁0
  have hg₂_deg : g₂.totalDegree = d₂ := totalDegree_eq_of_isHomogeneous hg₂ hg₂0
  have hd₁_le_d₂ : d₁ ≤ d₂ := by omega
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0; obtain rfl : d₁ = 0 := by omega
    let c := g₁.coeff 0
    have hc : g₁ = C c :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hg₁)
    have hc0 : c ≠ 0 := fun hc0 ↦ hg₁0 (by simp [hc, hc0])
    have hg₁_in : g₁ ∈ apolarIdeal F := hgen ▸ Ideal.subset_span (Set.mem_insert g₁ {g₂})
    have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F := by
      simpa [hc, hc0] using (apolarIdeal F).smul_mem (C c⁻¹) hg₁_in
    rw [apolarIdeal_def] at h1
    exact hF0 (apolarAnnihilator_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1))
  have hcop : IsRelPrime g₁ g₂ := by
    intro u hu1 hu2
    have hle_u : apolarIdeal F ≤ Ideal.span ({u} : Set (MvPolynomial (Fin 2) ℂ)) := by
      rw [← hgen, Ideal.span_le]; rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hu1
      · exact Ideal.mem_span_singleton.mpr hu2
    exact hcop_X (Ideal.mem_span_singleton.mp (hle_u hX0_in))
      (Ideal.mem_span_singleton.mp (hle_u hX1_in))
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ h.totalDegree := by
    intro h k hh hhk hh0
    rw [← hgen, Ideal.mem_span_pair] at hh; obtain ⟨u, v, huv⟩ := hh
    have hk_eq : h.totalDegree = k := totalDegree_eq_of_isHomogeneous hhk hh0
    by_contra hlt; have hk_lt : k < d₁ := by omega
    have hcomp := congrArg (homogeneousComponent k) huv
    rw [homogeneousComponent_eq_self hhk, map_add,
      homogeneousComponent_mul_of_isHomogeneous hg₁ u k,
      homogeneousComponent_mul_of_isHomogeneous hg₂ v k,
      ite_eq_left hk_lt, ite_eq_left (by omega : k < d₂), zero_mul, zero_mul, add_zero] at hcomp
    exact hh0 hcomp.symm
  have hsum_deg : d₁ + d₂ = d + 2 := by
    have hJ_eq : ∀ n : ℕ,
        (((Ideal.span ({g₁, g₂} : Set (MvPolynomial (Fin 2) ℂ))).restrictScalars ℂ).comap
          (homogeneousSubmodule (Fin 2) ℂ n).subtype) = apolarIdealPiece F n := by
      intro n; rw [apolarIdealPiece_def, hgen]
    have hkosz1 := finrank_span_two_piece hg₁ hg₂ hg₂0 hcop (d₁ + d₂ - 2)
    have hkosz2 := finrank_span_two_piece hg₁ hg₂ hg₂0 hcop (d₁ + d₂ - 1)
    have hkosz1_val : Module.finrank ℂ (apolarIdealPiece F (d₁ + d₂ - 2)) = d₁ + d₂ - 2 := by
      rw [hJ_eq, finrank_homogShift, finrank_homogShift, finrank_homogShift] at hkosz1
      split_ifs at hkosz1 <;> omega
    have hkosz2_val : Module.finrank ℂ (apolarIdealPiece F (d₁ + d₂ - 1)) = d₁ + d₂ := by
      rw [hJ_eq, finrank_homogShift, finrank_homogShift, finrank_homogShift] at hkosz2
      split_ifs at hkosz2 <;> omega
    have hle_d : d₁ + d₂ - 2 ≤ d := by
      by_contra hgt
      have htop : apolarIdealPiece F (d₁ + d₂ - 2) = ⊤ := by
        rw [eq_top_iff]; intro g _
        exact mem_apolarIdealPiece_iff.mpr
          (diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule _ g.1).mp g.2) hF (by omega))
      rw [htop, finrank_top, finrank_homogeneousSubmodule_fin2] at hkosz1_val; omega
    have hgt_d : d < d₁ + d₂ - 1 := by
      by_contra hle
      have : Module.Finite ℂ (homogeneousSubmodule (Fin 2) ℂ (d₁ + d₂ - 1)) :=
        Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ (d₁ + d₂ - 1))
      have htop_m : apolarIdealPiece F (d₁ + d₂ - 1) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_homogeneousSubmodule_fin2]; omega)
      have htop_d : apolarIdealPiece F d = ⊤ :=
        apolarIdealPiece_eq_top_of_le htop_m (by omega)
      have hbot0 : apolarIdealPiece F 0 = ⊥ := apolarIdealPiece_eq_bot_of_min_deg hmin hd₁_pos
      have h1 := finrank_apolarIdealPiece_add_apolarSpanPiece hF 0
      have h2 := finrank_apolarSpanPiece_add_dual hF (Nat.zero_le d)
      rw [hbot0, finrank_bot] at h1
      rw [Nat.sub_zero, htop_d, finrank_top, finrank_homogeneousSubmodule_fin2] at h2
      omega
    omega
  obtain ⟨m, h, hm_le, hh_hom, hh_in, hh_sq⟩ := exists_squarefree_apolar_of_waringRank hF
  have hh0 : h ≠ 0 := hh_sq.ne_zero
  constructor
  · intro hsq
    rw [hg₁_deg]
    refine le_antisymm
      (waringRank_le_of_squarefree_mem_apolar hF
        (hgen ▸ Ideal.subset_span (by simp)) hg₁ hg₁0 hsq) ?_
    have hle := hmin h m hh_in hh_hom hh0
    rw [totalDegree_eq_of_isHomogeneous hh_hom hh0] at hle
    exact hle.trans hm_le
  · intro hsq
    have hd₂_eq : d + 2 - g₁.totalDegree = d₂ := by omega
    rw [hd₂_eq]
    obtain ⟨p, t, _, hgt_hom, hgt0, hgt_sq⟩ :=
      exists_squarefree_in_pencil hg₁ hg₂ hcop hd₁_le_d₂ (by omega)
    have hgt_in : g₂ + C t * (p * g₁) ∈ apolarIdeal F := by
      rw [← hgen]; refine Ideal.add_mem _ (Ideal.subset_span (by simp)) ?_
      rw [← mul_assoc]
      exact Ideal.mul_mem_left _ (C t * p) (Ideal.subset_span (by simp))
    refine le_antisymm (waringRank_le_of_squarefree_mem_apolar hF hgt_in hgt_hom hgt0 hgt_sq) ?_
    by_contra hlt
    have hm_lt : m < d₂ := hm_le.trans_lt (by omega)
    rw [← hgen, Ideal.mem_span_pair] at hh_in; obtain ⟨u, w, huw⟩ := hh_in
    have hcomp := congrArg (homogeneousComponent m) huw
    rw [homogeneousComponent_eq_self hh_hom, map_add,
      homogeneousComponent_mul_of_isHomogeneous hg₁ u m,
      homogeneousComponent_mul_of_isHomogeneous hg₂ w m,
      ite_eq_left hm_lt, zero_mul, add_zero] at hcomp
    exact hsq (hh_sq.squarefree_of_dvd ⟨if m < d₁ then 0 else homogeneousComponent (m - d₁) u,
      by rw [← hcomp, mul_comm]⟩)

/-- Square-free case of Sylvester's algorithm: if a minimal-degree homogeneous generator `g₁` of
`apolarIdeal F` is square-free, then `MvPolynomial.waringRank F d = g₁.totalDegree`. -/
theorem sylvesters_algorithm_of_squarefree {F g₁ g₂ : MvPolynomial (Fin 2) ℂ} {d d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂)
    (hgen : Ideal.span {g₁, g₂} = apolarIdeal F)
    (hdeg : g₁.totalDegree ≤ g₂.totalDegree) (hsq : Squarefree g₁) :
    MvPolynomial.waringRank F d = g₁.totalDegree :=
  (sylvesters_algorithm hF hF0 hg₁ hg₂ hgen hdeg).1 hsq

/-- Non-square-free case of Sylvester's algorithm: if a minimal-degree homogeneous generator `g₁` of
`apolarIdeal F` is not square-free, then `MvPolynomial.waringRank F d = d + 2 - g₁.totalDegree`. -/
theorem sylvesters_algorithm_of_not_squarefree {F g₁ g₂ : MvPolynomial (Fin 2) ℂ} {d d₁ d₂ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂)
    (hgen : Ideal.span {g₁, g₂} = apolarIdeal F)
    (hdeg : g₁.totalDegree ≤ g₂.totalDegree) (hsq : ¬ Squarefree g₁) :
    MvPolynomial.waringRank F d = d + 2 - g₁.totalDegree :=
  (sylvesters_algorithm hF hF0 hg₁ hg₂ hgen hdeg).2 hsq

/-- Direct form of Sylvester's algorithm from a minimal-degree homogeneous apolar form `g₁` of
degree `d₁`: `MvPolynomial.waringRank F d = d₁` if `g₁` is square-free and `d + 2 - d₁`
otherwise. -/
theorem waringRank_eq_of_min_apolar {F g₁ : MvPolynomial (Fin 2) ℂ} {d d₁ : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hg₁ : g₁ ∈ apolarIdeal F) (hg₁_hom : g₁.IsHomogeneous d₁) (hg₁0 : g₁ ≠ 0)
    (hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ k) :
    (Squarefree g₁ → MvPolynomial.waringRank F d = d₁) ∧
      (¬ Squarefree g₁ → MvPolynomial.waringRank F d = d + 2 - d₁) := by
  have hmin' : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal F → h.IsHomogeneous k → h ≠ 0 → d₁ ≤ h.totalDegree := fun h k hh hhk hh0 ↦ by
    rw [totalDegree_eq_of_isHomogeneous hhk hh0]
    exact hmin h k hh hhk hh0
  obtain ⟨hd_le, g₂, hg₂_hom, hgen⟩ :=
    exists_second_generator_apolarIdeal hF hF0 hg₁ hg₁_hom hg₁0 hmin'
  have hg₁_deg : g₁.totalDegree = d₁ := totalDegree_eq_of_isHomogeneous hg₁_hom hg₁0
  have hg₂0 : g₂ ≠ 0 := by
    intro h0
    have hsp : Ideal.span ({g₁} : Set (MvPolynomial (Fin 2) ℂ)) = apolarIdeal F := by
      simpa [h0] using hgen
    have hX0 : (X 0 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F :=
      mem_apolarIdeal_iff.mpr
        (diffOp_eq_zero_of_lt (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (d + 1)) hF (by omega))
    have hX1 : (X 1 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal F :=
      mem_apolarIdeal_iff.mpr
        (diffOp_eq_zero_of_lt (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (d + 1)) hF (by omega))
    have hcop_X : IsRelPrime (X 0 ^ (d + 1) : MvPolynomial (Fin 2) ℂ) (X 1 ^ (d + 1)) :=
      (isRelPrime_X_zero_X_one ℂ).pow (m := d + 1) (n := d + 1)
    have htop : apolarAnnihilator F = ⊤ := by
      rw [← apolarIdeal_def, ← hsp, Ideal.span_singleton_eq_top]
      exact hcop_X (Ideal.mem_span_singleton.mp (hsp ▸ hX0))
        (Ideal.mem_span_singleton.mp (hsp ▸ hX1))
    exact hF0 (apolarAnnihilator_eq_top_iff.mp htop)
  have hg₂_deg : g₂.totalDegree = d + 2 - d₁ := totalDegree_eq_of_isHomogeneous hg₂_hom hg₂0
  have hres := sylvesters_algorithm hF hF0 hg₁_hom hg₂_hom hgen (by omega)
  rwa [hg₁_deg] at hres

end PencilAndSylvester

end Papers.arxiv_2106_15658
