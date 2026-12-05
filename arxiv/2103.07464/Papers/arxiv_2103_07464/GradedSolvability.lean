module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07464.CyclicGraded
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index

/-!
# Solvability of $\mathbb{Z}_n$-Graded and Finite Abelian Graded Novikov Algebras

Formalization of Proposition 2 and Theorem 2 from Section 6 of Umirbaev–Zhelyabin
(`arXiv:2103.07464`):

## Main declarations

- `Papers.arxiv_2103_07464.isSolvable_of_zmod_graded`: **Proposition 2** (``,
  `main.tex:632-643`): if `N` is a `ZMod n`-graded left Novikov algebra over a field `K` with
  `char K ∤ n` whose `0`-component `A = N_0` is solvable, then `N` is solvable.
- `Papers.arxiv_2103_07464.isSolvable_of_finite_abelian_graded`: **Theorem 2** (``,
  `main.tex:653-686`): if `G` is a finite additive abelian group and `N` is a `G`-graded left
  Novikov algebra over a field `K` with `char K ∤ |G|` whose `0`-component `N_0` is solvable,
  then `N` is solvable.

## Source correspondence

- `main.tex`:
  - Section 6 (`main.tex:626-686`): ``, ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra LeftNovikovRing
open scoped DirectSum NonUnitalAlgEquiv

/-! ### 1. Derived Series Helpers and Proposition 2 -/

section DerivedHelpers
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

private theorem subDerivedSeries_add (S : Submodule R A) (a b : ℕ) :
    subDerivedSeries R (subDerivedSeries R S a) b = subDerivedSeries R S (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, subDerivedSeries_succ, subDerivedSeries_succ, ih]

private theorem subDerivedSeries_le_subRightPower {S : Submodule R A}
    (hmul : mulSubmodule R S S ≤ S) (m : ℕ) :
    subDerivedSeries R S m ≤ subRightPower R S (m + 1) := by
  induction m with
  | zero =>
    rw [subDerivedSeries_zero, subRightPower_one]
  | succ m ih =>
    rw [subDerivedSeries_succ, subRightPower_succ R S (by omega)]
    exact mulSubmodule_mono ih (subDerivedSeries_antitone R hmul (Nat.zero_le m))

private theorem subDerivedSeries_map (f : A →ₙₐ[R] B) (S : Submodule R A) (m : ℕ) :
    (subDerivedSeries R S m).map (NonUnitalAlgHom.toLinearMap' R f) =
      subDerivedSeries R (S.map (NonUnitalAlgHom.toLinearMap' R f)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [subDerivedSeries_succ, subDerivedSeries_succ, ← ih]
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
      intro x hx y hy
      rw [Submodule.mem_comap, NonUnitalAlgHom.toLinearMap'_apply, map_mul]
      exact mul_mem_mulSubmodule
        (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
    · rw [mulSubmodule_le_iff]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [NonUnitalAlgHom.toLinearMap'_apply, NonUnitalAlgHom.toLinearMap'_apply, ← map_mul]
      exact Submodule.mem_map_of_mem (mul_mem_mulSubmodule hx hy)

private theorem subDerivedSeries_subalg_subtype (S : NonUnitalSubalgebra R A) (m : ℕ) :
    (derivedSeries R S m).map S.toSubmodule.subtype = subDerivedSeries R S.toSubmodule m := by
  rw [← subDerivedSeries_top (R := R) (A := S) m]
  let valHom : S →ₙₐ[R] A :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := subDerivedSeries_map (R := R) valHom (⊤ : Submodule R S) m
  have htop : (⊤ : Submodule R S).map (NonUnitalAlgHom.toLinearMap' R valHom) = S.toSubmodule := by
    ext x
    simp [valHom]
  rw [htop] at h
  exact h

end DerivedHelpers

section ZModGradedSolvability
variable {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]

/-- **Proposition 2** (``, `main.tex:632-643`): let `N` be a `ZMod n`-graded left
Novikov algebra over a field `K` such that `A = N_0` is solvable and `char K ∤ n`. Then `N` is
solvable. -/
theorem isSolvable_of_zmod_graded
    {n : ℕ} [NeZero n] (𝒩 : ZMod n → Submodule K N)
    [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (h0 : IsSolvable K (zeroSubalgebra K 𝒩))
    (hchar : (n : K) ≠ 0) :
    IsSolvable K N := by
  let A := zeroSubalgebra K 𝒩
  have h0_rnil : IsRightNilpotent K A :=
    ((LeftNovikovAlgebra.nilpotent_solvable_tfae (R := K) (A := A)).out 3 1).mp h0
  rcases exists_rightPower_le_subalgRightIdeal_one 𝒩 h0_rnil with ⟨m, hm1, hm⟩
  let B := quotientStepOneTwo 𝒩
  have hB_rnil : IsRightNilpotent K B :=
    isRightNilpotent_of_graded_annihilated (QuotientStepOneTwo.grading 𝒩)
      (QuotientStepOneTwo.mul_zero_component_eq_bot 𝒩)
      (fun i _ hx _ hy ↦ QuotientStepOneTwo.jordanProd_eq_zero 𝒩 i hx hy) hchar
  have hB_solv : IsSolvable K B :=
    ((LeftNovikovAlgebra.nilpotent_solvable_tfae (R := K) (A := B)).out 1 3).mp hB_rnil
  rcases hB_solv with ⟨d₁, hd₁⟩
  let I₁ := rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal A 1)
  have h_d1 : subDerivedSeries K (subalgRightIdeal K A 1) d₁ ≤ subalgRightIdeal K A 2 := by
    have hmap : (derivedSeries K I₁ d₁).map
        (NonUnitalAlgHom.toLinearMap' K (QuotientStepOneTwo.mk 𝒩)) = ⊥ := by
      rw [← subDerivedSeries_top (R := K) (A := I₁) d₁,
        subDerivedSeries_map (QuotientStepOneTwo.mk 𝒩)]
      have htop : (⊤ : Submodule K I₁).map
          (NonUnitalAlgHom.toLinearMap' K (QuotientStepOneTwo.mk 𝒩)) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        rcases QuotientStepOneTwo.mk_surjective 𝒩 y with ⟨x, rfl⟩
        exact Submodule.mem_map_of_mem Submodule.mem_top
      rw [htop, subDerivedSeries_top, hd₁]
    have hsub : subDerivedSeries K I₁.toSubmodule d₁ =
        (derivedSeries K I₁ d₁).map I₁.toSubmodule.subtype :=
      (subDerivedSeries_subalg_subtype I₁ d₁).symm
    change subDerivedSeries K I₁.toSubmodule d₁ ≤ subalgRightIdeal K A 2
    rw [hsub]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.coe_subtype, ← QuotientStepOneTwo.mk_eq_zero_iff (𝒩 := 𝒩),
      ← Submodule.mem_bot (R := K), ← hmap]
    exact Submodule.mem_map_of_mem hx
  have hI₂_nil : IsNilpotent K
      (rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal A 2)) :=
    isNilpotent_subalgRightIdeal_two_subalgebra A h0_rnil
  rcases hI₂_nil with ⟨s, hs1, hs⟩
  have h_d2 : subDerivedSeries K (subalgRightIdeal K A 2) s = ⊥ := by
    let I₂ := rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal A 2)
    have hsub : subDerivedSeries K I₂.toSubmodule s =
        (derivedSeries K I₂ s).map I₂.toSubmodule.subtype :=
      (subDerivedSeries_subalg_subtype I₂ s).symm
    change subDerivedSeries K I₂.toSubmodule s = ⊥
    rw [hsub, ← subDerivedSeries_top (R := K) (A := I₂) s]
    have hle : subDerivedSeries K (⊤ : Submodule K I₂) s ≤
        subLowerPower K (⊤ : Submodule K I₂) (2 ^ s) :=
      subDerivedSeries_le_subLowerPower K _ s
    have hpow : subLowerPower K (⊤ : Submodule K I₂) (2 ^ s) = ⊥ := by
      refine le_bot_iff.mp ((subLowerPower_antitone (R := K) (S := (⊤ : Submodule K I₂))
        (fun _ _ ↦ Submodule.mem_top) (hm := hs1)
        (hmn := Nat.le_of_lt (Nat.lt_two_pow_self (n := s)))).trans ?_)
      rw [subLowerPower_top]
      · exact le_of_eq hs
      · exact hs1
    rw [le_bot_iff.mp (hle.trans (le_of_eq hpow)), Submodule.map_bot]
  have hN_m : derivedSeries K N (m - 1) ≤ subalgRightIdeal K A 1 := by
    rw [← subDerivedSeries_top (R := K) (A := N) (m - 1)]
    have hle := subDerivedSeries_le_subRightPower (R := K) (S := (⊤ : Submodule K N))
      (fun _ _ ↦ Submodule.mem_top) (m - 1)
    rw [show m - 1 + 1 = m by omega, subRightPower_top] at hle
    exact hle.trans hm
  refine ⟨(m - 1) + d₁ + s, le_bot_iff.mp ?_⟩
  rw [← subDerivedSeries_top (R := K) (A := N), ← subDerivedSeries_add, ← subDerivedSeries_add,
    subDerivedSeries_top]
  refine (subDerivedSeries_mono K (subDerivedSeries_mono K hN_m d₁) s).trans ?_
  refine (subDerivedSeries_mono K h_d1 s).trans ?_
  exact le_of_eq h_d2

end ZModGradedSolvability

/-! ### 2. Theorem 2: Finite Abelian Graded Novikov Algebras -/

section FiniteAbelianGraded
variable {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]

private theorem isSolvable_of_subsingleton_graded
    {G : Type*} [AddCommGroup G] [Subsingleton G] [DecidableEq G]
    (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (h0 : IsSolvable K (zeroSubalgebra K 𝒩)) :
    IsSolvable K N := by
  classical
  have htop : (𝒩 0 : Submodule K N) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← DirectSum.sum_support_decompose 𝒩 x]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    have hg0 : g = 0 := Subsingleton.elim g 0
    subst hg0
    exact (DirectSum.decompose 𝒩 x 0).2
  let e : zeroSubalgebra K 𝒩 ≃ₙₐ[K] N :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by change x ∈ 𝒩 0; rw [htop]; exact Submodule.mem_top⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rcases h0 with ⟨k, hk⟩
  refine ⟨k, le_bot_iff.mp ?_⟩
  have hmap : (derivedSeries K (zeroSubalgebra K 𝒩) k).map
      (NonUnitalAlgHom.toLinearMap' K e.toNonUnitalAlgHom) = derivedSeries K N k := by
    rw [← subDerivedSeries_top, subDerivedSeries_map]
    have htopMap : (⊤ : Submodule K (zeroSubalgebra K 𝒩)).map
        (NonUnitalAlgHom.toLinearMap' K e.toNonUnitalAlgHom) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact ⟨⟨x, by change x ∈ 𝒩 0; rw [htop]; exact Submodule.mem_top⟩,
        Submodule.mem_top, rfl⟩
    rw [htopMap, subDerivedSeries_top]
  rw [← hmap, hk, Submodule.map_bot]

private def coarsenGrading {G : Type*} [AddCommGroup G] {m : ℕ}
    (𝒩 : G → Submodule K N) (pr : G →+ ZMod m) (c : ZMod m) : Submodule K N :=
  ⨆ (g : {g : G // pr g = c}), 𝒩 g.1

private instance instGradedMul_coarsenGrading {G : Type*} [AddCommGroup G] {m : ℕ}
    (𝒩 : G → Submodule K N) [SetLike.GradedMul 𝒩] (pr : G →+ ZMod m) :
    SetLike.GradedMul (coarsenGrading 𝒩 pr) where
  mul_mem {c₁ c₂ x y} hx hy := by
    induction hx using Submodule.iSup_induction' with
    | mem g₁ u hu =>
      induction hy using Submodule.iSup_induction' with
      | mem g₂ v hv =>
        have hpr : pr (g₁.1 + g₂.1) = c₁ + c₂ := by rw [map_add, g₁.2, g₂.2]
        exact Submodule.mem_iSup_of_mem ⟨g₁.1 + g₂.1, hpr⟩ (SetLike.GradedMul.mul_mem hu hv)
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add p q _ _ hp hq => rw [mul_add]; exact Submodule.add_mem _ hp hq
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add p q _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq

private noncomputable def coarsenDecompLinear {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {m : ℕ} (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩]
    (pr : G →+ ZMod m) :
    N →ₗ[K] ⨁ c : ZMod m, coarsenGrading 𝒩 pr c where
  toFun x := ∑ g : G, DirectSum.lof K (ZMod m) (fun c ↦ coarsenGrading 𝒩 pr c) (pr g)
    ⟨((DirectSum.decompose 𝒩 x) g : N),
      Submodule.mem_iSup_of_mem ⟨g, rfl⟩ ((DirectSum.decompose 𝒩 x) g).2⟩
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    have hsm : DirectSum.decompose 𝒩 (r • x) = r • DirectSum.decompose 𝒩 x :=
      map_smul (DirectSum.decomposeLinearEquiv 𝒩) r x
    rw [hsm, DirectSum.smul_apply]
    rfl

private noncomputable instance instDecomposition_coarsenGrading
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩]
    (pr : G →+ ZMod m) :
    DirectSum.Decomposition (coarsenGrading 𝒩 pr) :=
  DirectSum.Decomposition.ofLinearMap (ℳ := coarsenGrading 𝒩 pr)
    (coarsenDecompLinear 𝒩 pr)
    (by
      classical
      refine LinearMap.ext fun x ↦ ?_
      change DirectSum.coeLinearMap (coarsenGrading 𝒩 pr) (coarsenDecompLinear 𝒩 pr x) = x
      have hd : coarsenDecompLinear 𝒩 pr x =
          ∑ g : G, DirectSum.lof K (ZMod m) (fun c ↦ coarsenGrading 𝒩 pr c) (pr g)
            ⟨((DirectSum.decompose 𝒩 x) g : N),
              Submodule.mem_iSup_of_mem ⟨g, rfl⟩ ((DirectSum.decompose 𝒩 x) g).2⟩ := rfl
      rw [hd, map_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      rw [← Finset.sum_subset (Finset.subset_univ (DirectSum.decompose 𝒩 x).support)
        (fun g _ hg ↦ by
          rw [DFinsupp.notMem_support_iff] at hg
          simp [hg])]
      exact DirectSum.sum_support_decompose 𝒩 x)
    (by
      classical
      refine DirectSum.linearMap_ext (R := K) fun c ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      change coarsenDecompLinear 𝒩 pr y =
        DirectSum.lof K (ZMod m) (fun d ↦ coarsenGrading 𝒩 pr d) c ⟨y, hy⟩
      induction hy using Submodule.iSup_induction' with
      | mem g u hu =>
        rcases g with ⟨g₀, hg₀⟩
        subst hg₀
        have hdec : DirectSum.decompose 𝒩 u = DirectSum.of (fun h ↦ 𝒩 h) g₀ ⟨u, hu⟩ := by
          rw [← DirectSum.lof_eq_of K]
          exact DirectSum.decompose_of_mem 𝒩 hu
        have hd : coarsenDecompLinear 𝒩 pr u =
            ∑ h : G, DirectSum.lof K (ZMod m) (fun d ↦ coarsenGrading 𝒩 pr d) (pr h)
              ⟨((DirectSum.decompose 𝒩 u) h : N),
                Submodule.mem_iSup_of_mem ⟨h, rfl⟩ ((DirectSum.decompose 𝒩 u) h).2⟩ := rfl
        rw [hd, Finset.sum_eq_single g₀]
        · apply congrArg (DirectSum.lof K (ZMod m) (fun d ↦ coarsenGrading 𝒩 pr d) (pr g₀))
          exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒩 hu)
        · intro h _ hhg
          have h0 : ((DirectSum.decompose 𝒩 u) h : N) = 0 := by
            rw [hdec]
            change ((DirectSum.of (fun k ↦ ↥(𝒩 k)) g₀ ⟨u, hu⟩) h : N) = 0
            rw [DirectSum.of_eq_of_ne _ _ _ hhg]
            rfl
          have hsub0 : (⟨((DirectSum.decompose 𝒩 u) h : N),
              Submodule.mem_iSup_of_mem ⟨h, rfl⟩ ((DirectSum.decompose 𝒩 u) h).2⟩ :
              coarsenGrading 𝒩 pr (pr h)) = 0 :=
            Subtype.ext h0
          rw [hsub0, map_zero]
        · intro hg; exact False.elim (hg (Finset.mem_univ g₀))
      | zero =>
        have h0 : (⟨0, Submodule.zero_mem (coarsenGrading 𝒩 pr c)⟩ :
            coarsenGrading 𝒩 pr c) = 0 := rfl
        rw [map_zero, h0, map_zero]
      | add p q _ _ hp hq =>
        have hsub : (⟨p + q, _⟩ : coarsenGrading 𝒩 pr c) =
            ⟨p, ‹p ∈ coarsenGrading 𝒩 pr c›⟩ + ⟨q, ‹q ∈ coarsenGrading 𝒩 pr c›⟩ := rfl
        rw [map_add, hp, hq, hsub, map_add])

private def kerGrading {G : Type*} [AddCommGroup G] {m : ℕ}
    (𝒩 : G → Submodule K N) [SetLike.GradedMul 𝒩] (pr : G →+ ZMod m)
    (h : pr.ker) : Submodule K (zeroSubalgebra K (coarsenGrading 𝒩 pr)) :=
  (𝒩 h.1).comap (zeroSubalgebra K (coarsenGrading 𝒩 pr)).toSubmodule.subtype

private instance instGradedMul_kerGrading {G : Type*} [AddCommGroup G] {m : ℕ}
    (𝒩 : G → Submodule K N) [SetLike.GradedMul 𝒩] (pr : G →+ ZMod m) :
    SetLike.GradedMul (kerGrading 𝒩 pr) where
  mul_mem {h₁ h₂ x y} hx hy := by
    rw [kerGrading, Submodule.mem_comap] at hx hy ⊢
    exact SetLike.GradedMul.mul_mem hx hy

private noncomputable def kerDecompLinear {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {m : ℕ}
    (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (pr : G →+ ZMod m) :
    zeroSubalgebra K (coarsenGrading 𝒩 pr) →ₗ[K] ⨁ h : pr.ker, kerGrading 𝒩 pr h where
  toFun x := ∑ h : pr.ker, DirectSum.lof K pr.ker (fun k ↦ kerGrading 𝒩 pr k) h
    ⟨⟨((DirectSum.decompose 𝒩 (x : N)) h.1 : N),
        Submodule.mem_iSup_of_mem ⟨h.1, h.2⟩ ((DirectSum.decompose 𝒩 (x : N)) h.1).2⟩,
      ((DirectSum.decompose 𝒩 (x : N)) h.1).2⟩
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← map_add]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    simp only [NonUnitalSubalgebra.coe_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    have hsm : DirectSum.decompose 𝒩 (r • (x : N)) = r • DirectSum.decompose 𝒩 (x : N) :=
      map_smul (DirectSum.decomposeLinearEquiv 𝒩) r (x : N)
    rw [NonUnitalSubalgebra.coe_smul, hsm, DirectSum.smul_apply]
    rfl

private noncomputable instance instDecomposition_kerGrading
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (pr : G →+ ZMod m) :
    DirectSum.Decomposition (kerGrading 𝒩 pr) :=
  DirectSum.Decomposition.ofLinearMap (ℳ := kerGrading 𝒩 pr)
    (kerDecompLinear 𝒩 pr)
    (by
      classical
      refine LinearMap.ext fun x ↦ ?_
      change DirectSum.coeLinearMap (kerGrading 𝒩 pr) (kerDecompLinear 𝒩 pr x) = x
      have hd : kerDecompLinear 𝒩 pr x =
          ∑ h : pr.ker, DirectSum.lof K pr.ker (fun k ↦ kerGrading 𝒩 pr k) h
            ⟨⟨((DirectSum.decompose 𝒩 (x : N)) h.1 : N),
                Submodule.mem_iSup_of_mem ⟨h.1, h.2⟩ ((DirectSum.decompose 𝒩 (x : N)) h.1).2⟩,
              ((DirectSum.decompose 𝒩 (x : N)) h.1).2⟩ := rfl
      rw [hd, map_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      apply Subtype.ext
      have hcoe_sum : ∀ s : Finset pr.ker,
          Subtype.val (∑ h ∈ s, (⟨((DirectSum.decompose 𝒩 (x : N)) h.1 : N),
            Submodule.mem_iSup_of_mem ⟨h.1, h.2⟩ ((DirectSum.decompose 𝒩 (x : N)) h.1).2⟩ :
            zeroSubalgebra K (coarsenGrading 𝒩 pr))) =
          ∑ h ∈ s, ((DirectSum.decompose 𝒩 (x : N)) h.1 : N) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (_ + ·) ih
      change Subtype.val (∑ h ∈ Finset.univ, _) = (x : N)
      rw [hcoe_sum]
      have hvanish0 : ∀ y₀ ∈ coarsenGrading 𝒩 pr 0,
          ∀ g : G, pr g ≠ 0 → ((DirectSum.decompose 𝒩 y₀) g : N) = 0 := by
        intro y₀ hy₀
        induction hy₀ using Submodule.iSup_induction' with
        | mem g₀ u hu =>
          intro g hg
          have hdec : DirectSum.decompose 𝒩 u = DirectSum.of (fun k ↦ 𝒩 k) g₀.1 ⟨u, hu⟩ := by
            rw [← DirectSum.lof_eq_of K]
            exact DirectSum.decompose_of_mem 𝒩 hu
          have hne : g ≠ g₀.1 := fun hgg ↦ hg (hgg ▸ g₀.2)
          rw [hdec]
          change ((DirectSum.of (fun k ↦ ↥(𝒩 k)) g₀.1 ⟨u, hu⟩) g : N) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hne]
          rfl
        | zero => intro g _; simp
        | add p q _ _ hp hq =>
          intro g hg
          simp [DirectSum.decompose_add, hp g hg, hq g hg]
      have hvanish : ∀ g : G, pr g ≠ 0 → ((DirectSum.decompose 𝒩 (x : N)) g : N) = 0 :=
        hvanish0 (x : N) x.2
      have hsum_ker : (∑ h : pr.ker, ((DirectSum.decompose 𝒩 (x : N)) h.1 : N)) =
          ∑ g : G, ((DirectSum.decompose 𝒩 (x : N)) g : N) := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun g : G ↦ pr g = 0))
          (fun g ↦ by simp [AddMonoidHom.mem_ker])
          (fun g ↦ ((DirectSum.decompose 𝒩 (x : N)) g : N))]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_
        rw [Finset.mem_filter] at hg
        exact hvanish g (fun hpr0 ↦ hg ⟨Finset.mem_univ g, hpr0⟩)
      rw [hsum_ker, ← Finset.sum_subset (Finset.subset_univ (DirectSum.decompose 𝒩 (x : N)).support)
        (fun g _ hg ↦ by
          rw [DFinsupp.notMem_support_iff] at hg
          simp [hg])]
      exact DirectSum.sum_support_decompose 𝒩 (x : N))
    (by
      classical
      refine DirectSum.linearMap_ext (R := K) fun h ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      change kerDecompLinear 𝒩 pr y =
        DirectSum.lof K pr.ker (fun k ↦ kerGrading 𝒩 pr k) h ⟨y, hy⟩
      have hy' : (y : N) ∈ 𝒩 h.1 := hy
      have hdec : DirectSum.decompose 𝒩 (y : N) =
          DirectSum.of (fun k ↦ 𝒩 k) h.1 ⟨(y : N), hy'⟩ := by
        rw [← DirectSum.lof_eq_of K]
        exact DirectSum.decompose_of_mem 𝒩 hy'
      have hd : kerDecompLinear 𝒩 pr y =
          ∑ k : pr.ker, DirectSum.lof K pr.ker (fun l ↦ kerGrading 𝒩 pr l) k
            ⟨⟨((DirectSum.decompose 𝒩 (y : N)) k.1 : N),
                Submodule.mem_iSup_of_mem ⟨k.1, k.2⟩ ((DirectSum.decompose 𝒩 (y : N)) k.1).2⟩,
              ((DirectSum.decompose 𝒩 (y : N)) k.1).2⟩ := rfl
      rw [hd, Finset.sum_eq_single h]
      · apply congrArg (DirectSum.lof K pr.ker (fun l ↦ kerGrading 𝒩 pr l) h)
        apply Subtype.ext
        apply Subtype.ext
        exact DirectSum.decompose_of_mem_same 𝒩 hy'
      · intro k _ hkh
        have hne : k.1 ≠ h.1 := fun hval ↦ hkh (Subtype.ext hval)
        have h0 : ((DirectSum.decompose 𝒩 (y : N)) k.1 : N) = 0 := by
          rw [hdec]
          change ((DirectSum.of (fun l ↦ ↥(𝒩 l)) h.1 ⟨(y : N), hy'⟩) k.1 : N) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hne]
          rfl
        have hsub0 : (⟨⟨((DirectSum.decompose 𝒩 (y : N)) k.1 : N),
            Submodule.mem_iSup_of_mem ⟨k.1, k.2⟩ ((DirectSum.decompose 𝒩 (y : N)) k.1).2⟩,
          ((DirectSum.decompose 𝒩 (y : N)) k.1).2⟩ :
            kerGrading 𝒩 pr k) = 0 :=
          Subtype.ext (Subtype.ext h0)
        rw [hsub0, map_zero]
      · intro hh; exact False.elim (hh (Finset.mem_univ h)))

private def kerZeroEquiv {G : Type*} [AddCommGroup G] {m : ℕ}
    (𝒩 : G → Submodule K N) [SetLike.GradedMul 𝒩] (pr : G →+ ZMod m) :
    zeroSubalgebra K 𝒩 ≃ₙₐ[K] zeroSubalgebra K (kerGrading 𝒩 pr) where
  toFun x := ⟨⟨(x : N), Submodule.mem_iSup_of_mem ⟨0, map_zero pr⟩ x.2⟩, x.2⟩
  invFun y := ⟨((y : zeroSubalgebra K (coarsenGrading 𝒩 pr)) : N), y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Theorem 2** (``, `main.tex:653-686`): let `G` be a finite additive abelian group
and let `N` be a `G`-graded left Novikov algebra over a field `K` with solvable `0`-component
`N_0`. If `char K ∤ |G|`, then `N` is solvable. -/
theorem isSolvable_of_finite_abelian_graded
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (𝒩 : G → Submodule K N) [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (h0 : IsSolvable K (zeroSubalgebra K 𝒩))
    (hchar : (Nat.card G : K) ≠ 0) :
    IsSolvable K N := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hchar
  suffices h : ∀ (s : ℕ) (M : Type _) [LeftNovikovRing M] [LeftNovikovAlgebra K M]
      (H : Type _) [AddCommGroup H] [Fintype H] [DecidableEq H]
      (ℳ : H → Submodule K M) [DirectSum.Decomposition ℳ] [SetLike.GradedMul ℳ],
      Fintype.card H = s → IsSolvable K (zeroSubalgebra K ℳ) →
      ((Fintype.card H : K) ≠ 0) → IsSolvable K M from
    h (Fintype.card G) N G 𝒩 rfl h0 hchar
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    classical
    intro M _ _ H _ _ _ ℳ _ _ hcard h0H hcharH
    by_cases hs1 : s ≤ 1
    · have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hs1)
      exact isSolvable_of_subsingleton_graded (N := M) ℳ h0H
    · have hs2 : 2 ≤ s := by omega
      obtain ⟨ι, _, d, hd1, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
      have hi_nonempty : Nonempty ι := by
        by_contra h_empty
        rw [not_nonempty_iff] at h_empty
        have hcard1 : Fintype.card H = 1 := by
          rw [Fintype.card_congr e.toEquiv, Fintype.card_eq_one_iff]
          exact ⟨0, fun x ↦ DirectSum.ext fun i ↦ False.elim (h_empty.false i)⟩
        omega
      rcases hi_nonempty with ⟨i₀⟩
      have : NeZero (d i₀) := ⟨by have := hd1 i₀; omega⟩
      let pr : H →+ ZMod (d i₀) :=
        (DirectSum.component ℕ ι (fun i ↦ ZMod (d i)) i₀).toAddMonoidHom.comp e.toAddMonoidHom
      have hpr_surj : Function.Surjective pr := by
        intro c
        refine ⟨e.symm (DirectSum.lof ℕ ι (fun i ↦ ZMod (d i)) i₀ c), ?_⟩
        simp [pr]
      have : SetLike.GradedMul (coarsenGrading ℳ pr) := instGradedMul_coarsenGrading ℳ pr
      let : DirectSum.Decomposition (coarsenGrading ℳ pr) :=
        instDecomposition_coarsenGrading ℳ pr
      let N'₀ := zeroSubalgebra K (coarsenGrading ℳ pr)
      have : SetLike.GradedMul (kerGrading ℳ pr) := instGradedMul_kerGrading ℳ pr
      let : DirectSum.Decomposition (kerGrading ℳ pr) := instDecomposition_kerGrading ℳ pr
      have h0_ker : IsSolvable K (zeroSubalgebra K (kerGrading ℳ pr)) := by
        let eq0 := kerZeroEquiv ℳ pr
        rcases h0H with ⟨k, hk⟩
        refine ⟨k, le_bot_iff.mp ?_⟩
        have htopMap : (⊤ : Submodule K (zeroSubalgebra K ℳ)).map
            (NonUnitalAlgHom.toLinearMap' K eq0.toNonUnitalAlgHom) = ⊤ := by
          rw [eq_top_iff]
          intro y _
          exact ⟨eq0.symm y, Submodule.mem_top, eq0.apply_symm_apply y⟩
        have hmap : (derivedSeries K (zeroSubalgebra K ℳ) k).map
            (NonUnitalAlgHom.toLinearMap' K eq0.toNonUnitalAlgHom) =
            derivedSeries K (zeroSubalgebra K (kerGrading ℳ pr)) k := by
          rw [← subDerivedSeries_top, subDerivedSeries_map, htopMap, subDerivedSeries_top]
        rw [← hmap, hk, Submodule.map_bot]
      have hquot : (H ⧸ pr.ker) ≃+ ZMod (d i₀) :=
        QuotientAddGroup.quotientKerEquivOfSurjective pr hpr_surj
      have hlagr : Fintype.card pr.ker * d i₀ = Fintype.card H := by
        have h := AddSubgroup.card_mul_index pr.ker
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
        have hidx : pr.ker.index = d i₀ := by
          rw [AddSubgroup.index_eq_card, Nat.card_congr hquot.toEquiv, Nat.card_zmod]
        rwa [hidx] at h
      have hd_pos : 1 < d i₀ := hd1 i₀
      have hH_pos : 0 < Fintype.card H := by omega
      have hker_lt : Fintype.card pr.ker < s := by
        rw [← hcard]; nlinarith
      have hprod_ne : ((Fintype.card pr.ker : K) * (d i₀ : K)) ≠ 0 := by
        rw [← Nat.cast_mul, hlagr]
        exact hcharH
      have hker_char : (Fintype.card pr.ker : K) ≠ 0 := left_ne_zero_of_mul hprod_ne
      have hd_char : (d i₀ : K) ≠ 0 := right_ne_zero_of_mul hprod_ne
      have hN'₀_solv : IsSolvable K N'₀ :=
        ih (Fintype.card pr.ker) hker_lt N'₀ pr.ker (kerGrading ℳ pr) rfl h0_ker hker_char
      exact isSolvable_of_zmod_graded (coarsenGrading ℳ pr) hN'₀_solv hd_char

end FiniteAbelianGraded

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 2 -/

section Witness

/-- Local left Novikov ring instance on the 2-dimensional algebra `a * b = b`,
`a^2 = b^2 = b * a = 0` (`LinearMap.nonAssocLeftSymmMul ℚ`). -/
local instance instWitness2LeftNovikovRing :
    LeftNovikovRing (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)) where
  __ := LinearMap.BilinAlg.leftPreLieRing (LinearMap.isLeftSymmetric_nonAssocLeftSymmMul ℚ)
  mul_right_comm' _ _ z := LinearMap.BilinAlg.ext <| Prod.ext rfl (by
    change (0 : ℚ) * z.val.2 = (0 : ℚ) * _
    rw [zero_mul, zero_mul])

/-- Local left Novikov `ℚ`-algebra instance on the 2-dimensional algebra `a * b = b`,
`a^2 = b^2 = b * a = 0` (`LinearMap.nonAssocLeftSymmMul ℚ`). -/
local instance instWitness2LeftNovikovAlgebra :
    LeftNovikovAlgebra ℚ (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)) :=
  let _ := instWitness2LeftNovikovRing
  { smul_assoc := fun r x y ↦ LinearMap.BilinAlg.ext <| Prod.ext (smul_zero r).symm (by
      change (r * x.val.1) * y.val.2 = r * (x.val.1 * y.val.2)
      exact mul_assoc r x.val.1 y.val.2)
    smul_comm := fun r x y ↦ LinearMap.BilinAlg.ext <| Prod.ext (smul_zero r) (by
      change r * (x.val.1 * y.val.2) = x.val.1 * (r * y.val.2)
      exact mul_left_comm r x.val.1 y.val.2) }

private abbrev Witness2Alg := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)

/-- Canonical `ZMod 2`-grading `ℚ a ⊕ ℚ b` on the 2-dimensional left Novikov `ℚ`-algebra
`LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)` (`a * b = b`, `a^2 = b^2 = b * a = 0`). -/
def witness2Grading :
    ZMod 2 → Submodule ℚ (LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ))
  | ⟨0, _⟩ => Submodule.span ℚ {LinearMap.toBilinAlg _ (1, 0)}
  | ⟨1, _⟩ => Submodule.span ℚ {LinearMap.toBilinAlg _ (0, 1)}

private theorem mem_witness2Grading_zero_iff (x : Witness2Alg) :
    x ∈ witness2Grading 0 ↔ x.val.2 = 0 := by
  change x ∈ Submodule.span ℚ {LinearMap.toBilinAlg _ (1, 0)} ↔ x.val.2 = 0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change r * (0 : ℚ) = 0
    exact mul_zero r
  · intro hx2
    refine ⟨x.val.1, LinearMap.BilinAlg.ext <| Prod.ext ?_ ?_⟩
    · change x.val.1 * (1 : ℚ) = x.val.1; exact mul_one _
    · change x.val.1 * (0 : ℚ) = x.val.2; rw [mul_zero, hx2]

private theorem mem_witness2Grading_one_iff (x : Witness2Alg) :
    x ∈ witness2Grading 1 ↔ x.val.1 = 0 := by
  change x ∈ Submodule.span ℚ {LinearMap.toBilinAlg _ (0, 1)} ↔ x.val.1 = 0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change r * (0 : ℚ) = 0
    exact mul_zero r
  · intro hx1
    refine ⟨x.val.2, LinearMap.BilinAlg.ext <| Prod.ext ?_ ?_⟩
    · change x.val.2 * (0 : ℚ) = x.val.1; rw [mul_zero, hx1]
    · change x.val.2 * (1 : ℚ) = x.val.2; exact mul_one _

/-- Graded multiplication instance for `witness2Grading`. -/
instance instGradedMul_witness2Grading : SetLike.GradedMul witness2Grading where
  mul_mem {i j x y} hx hy := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rw [add_zero]
      rw [mem_witness2Grading_zero_iff] at hx hy ⊢
      change x.val.1 * y.val.2 = 0
      rw [hy, mul_zero]
    · rw [zero_add]
      rw [mem_witness2Grading_zero_iff] at hx
      rw [mem_witness2Grading_one_iff] at hy ⊢
      change (0 : ℚ) = 0; rfl
    · rw [add_zero]
      rw [mem_witness2Grading_one_iff] at hx
      rw [mem_witness2Grading_zero_iff] at hy
      rw [mem_witness2Grading_one_iff]
      change (0 : ℚ) = 0; rfl
    · rw [mem_witness2Grading_one_iff] at hx hy
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_witness2Grading_zero_iff]
      change x.val.1 * y.val.2 = 0
      rw [hx, zero_mul]

private noncomputable def witness2DecompLinear :
    Witness2Alg →ₗ[ℚ] ⨁ i : ZMod 2, witness2Grading i where
  toFun x :=
    DirectSum.lof ℚ (ZMod 2) (fun i ↦ witness2Grading i) 0
      ⟨LinearMap.toBilinAlg _ (x.val.1, 0), (mem_witness2Grading_zero_iff _).mpr rfl⟩ +
    DirectSum.lof ℚ (ZMod 2) (fun i ↦ witness2Grading i) 1
      ⟨LinearMap.toBilinAlg _ (0, x.val.2), (mem_witness2Grading_one_iff _).mpr rfl⟩
  map_add' x y := by
    have h0 :
        (⟨LinearMap.toBilinAlg _ ((x + y).val.1, 0),
          (mem_witness2Grading_zero_iff _).mpr rfl⟩ : witness2Grading 0) =
        ⟨LinearMap.toBilinAlg _ (x.val.1, 0), (mem_witness2Grading_zero_iff _).mpr rfl⟩ +
        ⟨LinearMap.toBilinAlg _ (y.val.1, 0), (mem_witness2Grading_zero_iff _).mpr rfl⟩ :=
      Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext rfl (add_zero 0).symm)
    have h1 :
        (⟨LinearMap.toBilinAlg _ (0, (x + y).val.2),
          (mem_witness2Grading_one_iff _).mpr rfl⟩ : witness2Grading 1) =
        ⟨LinearMap.toBilinAlg _ (0, x.val.2), (mem_witness2Grading_one_iff _).mpr rfl⟩ +
        ⟨LinearMap.toBilinAlg _ (0, y.val.2), (mem_witness2Grading_one_iff _).mpr rfl⟩ :=
      Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext (add_zero 0).symm rfl)
    rw [h0, h1, map_add, map_add]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply]
    have h0 :
        (⟨LinearMap.toBilinAlg _ ((r • x).val.1, 0),
          (mem_witness2Grading_zero_iff _).mpr rfl⟩ : witness2Grading 0) =
        r • ⟨LinearMap.toBilinAlg _ (x.val.1, 0), (mem_witness2Grading_zero_iff _).mpr rfl⟩ :=
      Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext rfl (smul_zero r).symm)
    have h1 :
        (⟨LinearMap.toBilinAlg _ (0, (r • x).val.2),
          (mem_witness2Grading_one_iff _).mpr rfl⟩ : witness2Grading 1) =
        r • ⟨LinearMap.toBilinAlg _ (0, x.val.2), (mem_witness2Grading_one_iff _).mpr rfl⟩ :=
      Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext (smul_zero r).symm rfl)
    rw [h0, h1, map_smul, map_smul, smul_add]

private noncomputable instance instDecomposition_witness2Grading :
    DirectSum.Decomposition witness2Grading :=
  DirectSum.Decomposition.ofLinearMap witness2Grading witness2DecompLinear
    (LinearMap.ext fun x ↦ by
      change DirectSum.coeLinearMap witness2Grading (witness2DecompLinear x) = x
      dsimp [witness2DecompLinear]
      rw [map_add]
      simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      exact LinearMap.BilinAlg.ext <| Prod.ext (add_zero x.val.1) (zero_add x.val.2))
    (DirectSum.linearMap_ext (R := ℚ) fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · have hy2 : y.val.2 = 0 := (mem_witness2Grading_zero_iff y).mp hy
        change witness2DecompLinear y =
          DirectSum.lof ℚ (ZMod 2) (fun i ↦ witness2Grading i) 0 ⟨y, hy⟩
        dsimp [witness2DecompLinear]
        have h0 : (⟨LinearMap.toBilinAlg _ (y.val.1, 0),
            (mem_witness2Grading_zero_iff _).mpr rfl⟩ : witness2Grading 0) = ⟨y, hy⟩ :=
          Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext rfl hy2.symm)
        have h1 : (⟨LinearMap.toBilinAlg _ (0, y.val.2),
            (mem_witness2Grading_one_iff _).mpr rfl⟩ : witness2Grading 1) = 0 :=
          Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext rfl hy2)
        rw [h0, h1, map_zero, add_zero]
      · have hy1 : y.val.1 = 0 := (mem_witness2Grading_one_iff y).mp hy
        change witness2DecompLinear y =
          DirectSum.lof ℚ (ZMod 2) (fun i ↦ witness2Grading i) 1 ⟨y, hy⟩
        dsimp [witness2DecompLinear]
        have h0 : (⟨LinearMap.toBilinAlg _ (y.val.1, 0),
            (mem_witness2Grading_zero_iff _).mpr rfl⟩ : witness2Grading 0) = 0 :=
          Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext hy1 rfl)
        have h1 : (⟨LinearMap.toBilinAlg _ (0, y.val.2),
            (mem_witness2Grading_one_iff _).mpr rfl⟩ : witness2Grading 1) = ⟨y, hy⟩ :=
          Subtype.ext (LinearMap.BilinAlg.ext <| Prod.ext hy1.symm rfl)
        rw [h0, h1, map_zero, zero_add])

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2**
(`isSolvable_of_finite_abelian_graded`): on the non-commutative 2-dimensional left Novikov
`ℚ`-algebra `N = LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)` (`a * b = b`,
`a^2 = b^2 = b * a = 0`) equipped with the non-trivial `ZMod 2`-grading `N = ℚ a ⊕ ℚ b`,
`N` is non-commutative, `N_1 ≠ ⊥`, `N_0 = ℚ a` is solvable (`(N_0)^2 = 0`), `char ℚ ∤ |ZMod 2|`,
and `N` is solvable by Theorem 2. -/
theorem witness_theorem2_isSolvable_of_finite_abelian_graded :
    let N := LinearMap.BilinAlg (LinearMap.nonAssocLeftSymmMul ℚ)
    Nat.card (ZMod 2) = 2 ∧ (Nat.card (ZMod 2) : ℚ) ≠ 0 ∧
      (∃ x y : N, x * y ≠ y * x) ∧ witness2Grading 1 ≠ ⊥ ∧
      IsSolvable ℚ (zeroSubalgebra ℚ witness2Grading) ∧ IsSolvable ℚ N := by
  intro N
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hchar : (Nat.card (ZMod 2) : ℚ) ≠ 0 := by rw [hcard]; norm_num
  have hnoncomm : ∃ x y : N, x * y ≠ y * x := by
    refine ⟨LinearMap.toBilinAlg _ (1, 0), LinearMap.toBilinAlg _ (0, 1), fun h ↦ ?_⟩
    have h0 := congrArg (fun z : N ↦ z.val.2) h
    change (1 : ℚ) * 1 = 0 * 0 at h0
    norm_num at h0
  have hne1 : witness2Grading 1 ≠ ⊥ := by
    intro hbot
    have hb : LinearMap.toBilinAlg (LinearMap.nonAssocLeftSymmMul ℚ) (0, 1) ∈
        witness2Grading 1 :=
      (mem_witness2Grading_one_iff _).mpr rfl
    rw [hbot, Submodule.mem_bot] at hb
    exact zero_ne_one (congrArg (fun z : N ↦ z.val.2) hb).symm
  have h0_solv : IsSolvable ℚ (zeroSubalgebra ℚ witness2Grading) := by
    refine ⟨1, le_bot_iff.mp ?_⟩
    rw [derivedSeries_succ, derivedSeries_zero, mulSubmodule_le_iff]
    intro x _ y _
    rw [Submodule.mem_bot]
    apply Subtype.ext; apply LinearMap.BilinAlg.ext; apply Prod.ext
    · rfl
    · change x.1.val.1 * y.1.val.2 = 0
      rw [(mem_witness2Grading_zero_iff y.1).mp y.2, mul_zero]
  exact ⟨hcard, hchar, hnoncomm, hne1, h0_solv,
    isSolvable_of_finite_abelian_graded witness2Grading h0_solv hchar⟩

end Witness

end Papers.arxiv_2103_07464
