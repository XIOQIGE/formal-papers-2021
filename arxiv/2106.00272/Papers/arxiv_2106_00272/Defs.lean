module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna R. Gharibyan, Hakop A. Hakopian, "On
   polynomial solutions of PDE", arXiv:2106.00272v1, https://arxiv.org/abs/2106.00272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial Spaces, Homogeneous Layers, Zero Orders, and Differential Operators

Formalizes the foundational definitions and structural properties from Section 1 and Section 3 of
Anna R. Gharibyan and Hakop A. Hakopian, *On polynomial solutions of PDE* (`arXiv:2106.00272v1`):

1. **Bounded-degree and homogeneous polynomial spaces (`Π_n`, `Π_n^{(k)}`, `\overline{Π}_n`,
   `\overline{Π}_n^{(k)}`)**: stated directly on the canonical submodules
   `MvPolynomial.restrictTotalDegree σ R n` and `MvPolynomial.homogeneousSubmodule σ R n`, with
   dimension formulas `finrank_restrictTotalDegree_fin_two` and
   `finrank_homogeneousSubmodule_pos_card` (complementing `TauCeti.finrank_restrictTotalDegree` and
   `TauCeti.finrank_homogeneousSubmodule_fin_two`).
2. **Homogeneous layers and zero orders (Definitions 1.1 and 1.2)**: `upperHomogeneousLayer`
   (`p^↑`), `lowerHomogeneousLayer` (`p_↓`), `HasZeroOrderAtOrigin` (origin as an `m`-fold zero),
   and `HasZeroOrderAt` (arbitrary point `a` as an `m`-fold zero).
3. **Constant-coefficient differential operators (`p(D)`)**: stated on `MvPolynomial.diffOp`, with
   vanishing and degree-drop bounds under `HasZeroOrderAtOrigin` and top-layer extraction
   `homogeneousComponent_diffOp_of_hasZeroOrderAtOrigin`.

## Main declarations

* `finrank_restrictTotalDegree_fin_two`: `Module.finrank R (restrictTotalDegree (Fin 2) R n) =
  (n + 1) * (n + 2) / 2`.
* `finrank_homogeneousSubmodule_pos_card`: `Module.finrank R (homogeneousSubmodule σ R n) =
  Nat.choose (n + Fintype.card σ - 1) (Fintype.card σ - 1)` when `1 ≤ Fintype.card σ`.
* `upperHomogeneousLayer`, `lowerHomogeneousLayer`: upper and lower nonzero homogeneous layers.
* `HasZeroOrderAtOrigin`, `HasZeroOrderAt`: `m`-fold zero order predicates at the origin and at
  an arbitrary point `a : σ → R`.
* `homogeneousComponent_diffOp_of_hasZeroOrderAtOrigin`: extracts the `m`-th homogeneous component
  of `diffOp p f` when `HasZeroOrderAtOrigin p s` and `f ∈ restrictTotalDegree σ R (m + s)`.

## Source correspondence

* Section 1, lines 83–105, and Section 3, lines 271–281 of `main.tex` (`arXiv:2106.00272v1`):
  - Spaces `Π_n`, `Π_n^{(k)}`: `MvPolynomial.restrictTotalDegree`,
    `TauCeti.finrank_restrictTotalDegree`, `finrank_restrictTotalDegree_fin_two`.
  - Spaces `\overline{Π}_n`, `\overline{Π}_n^{(k)}`: `MvPolynomial.homogeneousSubmodule`,
    `TauCeti.finrank_homogeneousSubmodule_fin_two`, `finrank_homogeneousSubmodule_pos_card`.
  - Differential operator `p(D)`: `MvPolynomial.diffOp`.
  - Definition 1.1 (`p_{(k)}`, `p^↑`, `p_↓`): `MvPolynomial.homogeneousComponent`,
    `upperHomogeneousLayer`, `lowerHomogeneousLayer`.
  - Definition 1.2 (`m`-fold zero at `O` and at `a`): `HasZeroOrderAtOrigin`, `HasZeroOrderAt`.
-/

public section

namespace Papers.arxiv_2106_00272

open MvPolynomial

section PolynomialSpaces

/-- Dimension `(n + 1) * (n + 2) / 2` of the bivariate bounded-degree polynomial space `Π_n`. -/
theorem finrank_restrictTotalDegree_fin_two (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (n : ℕ) :
    Module.finrank R (MvPolynomial.restrictTotalDegree (Fin 2) R n) = (n + 1) * (n + 2) / 2 := by
  rw [TauCeti.finrank_restrictTotalDegree]
  simp [Nat.choose_two_right, mul_comm]

/-- Dimension `Nat.choose (n + k - 1) (k - 1)` of the space `\overline{Π}_n^{(k)}` of homogeneous
polynomials of total degree `n` in `k = Fintype.card σ ≥ 1` variables. -/
theorem finrank_homogeneousSubmodule_pos_card (σ R : Type*) [Fintype σ] [CommSemiring R]
    [StrongRankCondition R] (hk : 1 ≤ Fintype.card σ) (n : ℕ) :
    Module.finrank R (MvPolynomial.homogeneousSubmodule σ R n) =
      Nat.choose (n + Fintype.card σ - 1) (Fintype.card σ - 1) := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq,
    ← Nat.choose_symm (by omega)]
  have hsub : Fintype.card σ + n - 1 - n = Fintype.card σ - 1 := by omega
  have hadd : Fintype.card σ + n - 1 = n + Fintype.card σ - 1 := by omega
  rw [hsub, hadd]

/-- Scoped `Module.Finite` instance for `MvPolynomial.restrictTotalDegree σ R n`. -/
scoped instance instModuleFiniteRestrictTotalDegree (σ R : Type*) [Finite σ] [CommSemiring R]
    (n : ℕ) : Module.Finite R (MvPolynomial.restrictTotalDegree σ R n) := by
  cases nonempty_fintype σ
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree σ R n)

end PolynomialSpaces

section HomogeneousLayersAndZeroOrder

variable {σ R : Type*} [CommSemiring R]

/-- The upper nonzero homogeneous layer `p^↑` of `p`, equal to
`MvPolynomial.homogeneousComponent p.totalDegree p` (which vanishes when `p = 0` and is nonzero
whenever `p ≠ 0`). -/
@[expose] noncomputable def upperHomogeneousLayer (p : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.homogeneousComponent p.totalDegree p

/-- Definitional expansion of `upperHomogeneousLayer`. -/
theorem upperHomogeneousLayer_def (p : MvPolynomial σ R) :
    upperHomogeneousLayer p = MvPolynomial.homogeneousComponent p.totalDegree p :=
  rfl

/-- The lower nonzero homogeneous layer `p_↓` of `p`, equal to
`MvPolynomial.homogeneousComponent m p` for the minimal degree `m` occurring in `p.support`
(and `0` when `p = 0`). -/
@[expose] noncomputable def lowerHomogeneousLayer (p : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact if h : p = 0 then 0 else
    MvPolynomial.homogeneousComponent
      ((p.support.image Finsupp.degree).min'
        (Finset.image_nonempty.mpr (MvPolynomial.support_nonempty.mpr h))) p

/-- `HasZeroOrderAtOrigin p m` holds when the origin `0` is an `m`-fold zero of `p`, i.e., all
homogeneous layers of `p` of degree strictly less than `m` vanish and the `m`-th homogeneous layer
`MvPolynomial.homogeneousComponent m p` is nonzero. -/
@[expose] def HasZeroOrderAtOrigin (p : MvPolynomial σ R) (m : ℕ) : Prop :=
  (∀ k < m, MvPolynomial.homogeneousComponent k p = 0) ∧
    MvPolynomial.homogeneousComponent m p ≠ 0

/-- Definitional expansion of `HasZeroOrderAtOrigin`. -/
theorem hasZeroOrderAtOrigin_def (p : MvPolynomial σ R) (m : ℕ) :
    HasZeroOrderAtOrigin p m =
      ((∀ k < m, MvPolynomial.homogeneousComponent k p = 0) ∧
        MvPolynomial.homogeneousComponent m p ≠ 0) :=
  rfl

/-- `HasZeroOrderAt p a m` holds when `a : σ → R` is an `m`-fold zero of `p`, i.e., the origin is
an `m`-fold zero of the translated polynomial `x ↦ p(x + a)`. -/
@[expose] noncomputable def HasZeroOrderAt (p : MvPolynomial σ R) (a : σ → R) (m : ℕ) : Prop :=
  HasZeroOrderAtOrigin
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) p) m

/-- Definitional expansion of `HasZeroOrderAt`. -/
theorem hasZeroOrderAt_def (p : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    HasZeroOrderAt p a m =
      HasZeroOrderAtOrigin
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) p) m :=
  rfl

@[simp]
theorem upperHomogeneousLayer_zero :
    upperHomogeneousLayer (0 : MvPolynomial σ R) = 0 := by
  simp [upperHomogeneousLayer]

theorem upperHomogeneousLayer_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    upperHomogeneousLayer p ≠ 0 := by
  classical
  obtain ⟨d, hd₁, hd₂⟩ := p.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hp) Finsupp.degree
  have hdeg : d.degree = p.totalDegree := by
    rw [← hd₂, MvPolynomial.totalDegree]
    rfl
  intro hzero
  have hcoeff : (upperHomogeneousLayer p).coeff d = 0 := by rw [hzero]; simp
  rw [upperHomogeneousLayer, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg] at hcoeff
  exact Finsupp.mem_support_iff.mp hd₁ hcoeff

@[simp]
theorem lowerHomogeneousLayer_zero :
    lowerHomogeneousLayer (0 : MvPolynomial σ R) = 0 := by
  classical
  simp [lowerHomogeneousLayer]

theorem HasZeroOrderAtOrigin.ne_zero {p : MvPolynomial σ R} {m : ℕ}
    (h : HasZeroOrderAtOrigin p m) : p ≠ 0 := by
  rintro rfl
  exact h.2 (by simp)

theorem HasZeroOrderAtOrigin.le_totalDegree {p : MvPolynomial σ R} {m : ℕ}
    (h : HasZeroOrderAtOrigin p m) : m ≤ p.totalDegree := by
  by_contra hlt
  push Not at hlt
  exact h.2 (MvPolynomial.homogeneousComponent_eq_zero m p hlt)

theorem HasZeroOrderAtOrigin.coeff_eq_zero_of_degree_lt {p : MvPolynomial σ R} {m : ℕ}
    (h : HasZeroOrderAtOrigin p m) {d : σ →₀ ℕ} (hd : d.degree < m) :
    p.coeff d = 0 := by
  have hcomp := congr_arg (fun q ↦ q.coeff d) (h.1 d.degree hd)
  simpa [MvPolynomial.coeff_homogeneousComponent] using hcomp

theorem HasZeroOrderAtOrigin.lowerHomogeneousLayer_eq {p : MvPolynomial σ R} {m : ℕ}
    (h : HasZeroOrderAtOrigin p m) :
    lowerHomogeneousLayer p = MvPolynomial.homogeneousComponent m p := by
  classical
  have hp : p ≠ 0 := h.ne_zero
  simp only [lowerHomogeneousLayer, dite_eq_right hp]
  refine congrArg (fun k ↦ MvPolynomial.homogeneousComponent k p) (le_antisymm ?_ ?_)
  · refine Finset.min'_le _ _ ?_
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr h.2
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd with hdeg
    · have hdsupp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
      rw [← hdeg]
      exact Finset.mem_image_of_mem _ hdsupp
    · exact absurd rfl hd
  · refine Finset.le_min' _ _ _ fun k hk ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    by_contra hlt
    push Not at hlt
    exact MvPolynomial.mem_support_iff.mp hd (h.coeff_eq_zero_of_degree_lt hlt)

theorem lowerHomogeneousLayer_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    lowerHomogeneousLayer p ≠ 0 := by
  classical
  simp only [lowerHomogeneousLayer, dite_eq_right hp]
  set S := p.support.image Finsupp.degree
  have hS : S.Nonempty := Finset.image_nonempty.mpr (MvPolynomial.support_nonempty.mpr hp)
  have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨d, hd, hdeg⟩
  intro hzero
  have hcoeff : (MvPolynomial.homogeneousComponent (S.min' hS) p).coeff d = 0 := by
    rw [hzero]; simp
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd hcoeff

theorem HasZeroOrderAtOrigin.of_isHomogeneous {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hne : p ≠ 0) : HasZeroOrderAtOrigin p n := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [MvPolynomial.homogeneousComponent_of_mem hp, ite_eq_right (Nat.ne_of_lt hk)]
  · rw [MvPolynomial.homogeneousComponent_eq_self hp]
    exact hne

@[simp]
theorem hasZeroOrderAtOrigin_zero_iff {p : MvPolynomial σ R} :
    HasZeroOrderAtOrigin p 0 ↔ p.coeff 0 ≠ 0 := by
  simp [HasZeroOrderAtOrigin, MvPolynomial.C_eq_zero]

@[simp]
theorem hasZeroOrderAt_zero_point_iff {p : MvPolynomial σ R} {m : ℕ} :
    HasZeroOrderAt p 0 m ↔ HasZeroOrderAtOrigin p m := by
  have haeval :
      MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.X i + MvPolynomial.C ((0 : σ → R) i)) p = p := by
    simp [MvPolynomial.aeval_X_left]
  rw [HasZeroOrderAt, haeval]

end HomogeneousLayersAndZeroOrder

section DifferentialOperator

variable {σ R : Type*} [CommSemiring R]

/-- Constant-coefficient differential operators commute with formal partial derivatives. -/
theorem diffOp_comm_pderiv (p : MvPolynomial σ R) (i : σ) (f : MvPolynomial σ R) :
    MvPolynomial.diffOp p (MvPolynomial.pderiv i f) =
      MvPolynomial.pderiv i (MvPolynomial.diffOp p f) := by
  have h1 : MvPolynomial.diffOp (MvPolynomial.X i : MvPolynomial σ R) f =
      MvPolynomial.pderiv i f := by
    simp [MvPolynomial.diffOp_X]
  have h2 : MvPolynomial.diffOp (MvPolynomial.X i : MvPolynomial σ R) (MvPolynomial.diffOp p f) =
      MvPolynomial.pderiv i (MvPolynomial.diffOp p f) := by
    simp [MvPolynomial.diffOp_X]
  rw [← h1, ← h2, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← MvPolynomial.diffOp_mul, ← MvPolynomial.diffOp_mul, mul_comm]

/-- Evaluating `p(D)` on the constant polynomial `1` extracts the constant term `C (p.coeff 0)`. -/
@[simp]
theorem diffOp_one_apply (p : MvPolynomial σ R) :
    MvPolynomial.diffOp p (1 : MvPolynomial σ R) = MvPolynomial.C (p.coeff 0) := by
  have h := MvPolynomial.constantCoeff_diffOp_eq_fischerBilin p (1 : MvPolynomial σ R)
  rw [← C_1, MvPolynomial.fischerBilin_C_right, mul_one, C_1] at h
  have hdeg : (MvPolynomial.diffOp p (1 : MvPolynomial σ R)).totalDegree ≤ 0 := by
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, LinearMap.sum_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun d _ ↦ ?_
    by_cases hd : d = 0
    · subst hd
      rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.diffOp_C]
      exact (MvPolynomial.totalDegree_smul_le (p.coeff 0) _).trans (by simp)
    · have hlt : 0 < d := Nat.pos_of_ne_zero hd
      rw [MvPolynomial.diffOp_eq_zero_of_lt (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (MvPolynomial.isHomogeneous_one σ R) hlt, MvPolynomial.totalDegree_zero]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)]
  simp only [MvPolynomial.constantCoeff_eq] at h
  exact congrArg (MvPolynomial.C (σ := σ)) h

/-- If `O` is an `s`-fold zero of `p` and `f` has total degree strictly less than `s`, then
`p(D) f = 0`. -/
theorem diffOp_eq_zero_of_hasZeroOrderAtOrigin_of_totalDegree_lt
    {p f : MvPolynomial σ R} {s : ℕ} (hp : HasZeroOrderAtOrigin p s)
    (hf : f.totalDegree < s) : MvPolynomial.diffOp p f = 0 := by
  rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent f,
    map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  have hm_lt : m < s := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hf
  by_cases hds : d < s
  · rw [hp.1 d hds, map_zero, LinearMap.zero_apply]
  · exact MvPolynomial.diffOp_eq_zero_of_lt
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)
      (MvPolynomial.homogeneousComponent_isHomogeneous m f) (by omega)

/-- If `O` is an `s`-fold zero of `p`, then `(p(D) f).totalDegree ≤ f.totalDegree - s`. -/
theorem diffOp_totalDegree_le_of_hasZeroOrderAtOrigin
    {p f : MvPolynomial σ R} {s : ℕ} (hp : HasZeroOrderAtOrigin p s) :
    (MvPolynomial.diffOp p f).totalDegree ≤ f.totalDegree - s := by
  conv_lhs =>
    rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent f,
      map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦
    MvPolynomial.totalDegree_finsetSum_le fun d _ ↦ ?_
  have hm_le : m ≤ f.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hds : d < s
  · rw [hp.1 d hds, map_zero, LinearMap.zero_apply, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · by_cases hdm : d ≤ m
    · exact (MvPolynomial.isHomogeneous_diffOp
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (MvPolynomial.homogeneousComponent_isHomogeneous m f) hdm).totalDegree_le.trans (by omega)
    · rw [MvPolynomial.diffOp_eq_zero_of_lt
        (MvPolynomial.homogeneousComponent_isHomogeneous d p)
        (MvPolynomial.homogeneousComponent_isHomogeneous m f) (by omega),
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _

/-- If `O` is an `s`-fold zero of `p` and `f ∈ Π_{m + s}`, then the `m`-th homogeneous layer of
`p(D) f` equals `p_{(s)}(D) f_{(m + s)}`. -/
theorem homogeneousComponent_diffOp_of_hasZeroOrderAtOrigin
    {p f : MvPolynomial σ R} {m s : ℕ} (hp : HasZeroOrderAtOrigin p s)
    (hf : f ∈ MvPolynomial.restrictTotalDegree σ R (m + s)) :
    MvPolynomial.homogeneousComponent m (MvPolynomial.diffOp p f) =
      MvPolynomial.diffOp (MvPolynomial.homogeneousComponent s p)
        (MvPolynomial.homogeneousComponent (m + s) f) := by
  have hf_deg : f.totalDegree ≤ m + s := by simpa [MvPolynomial.mem_restrictTotalDegree] using hf
  have hsum_f : f = ∑ j ∈ Finset.range (m + s + 1), MvPolynomial.homogeneousComponent j f := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hf_deg 1)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    exact MvPolynomial.homogeneousComponent_eq_zero j f (by omega)
  conv_lhs =>
    rw [← MvPolynomial.sum_homogeneousComponent p, hsum_f, map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single (m + s)]
  · by_cases hs_mem : s ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single s]
      · have hhom := MvPolynomial.isHomogeneous_diffOp
          (MvPolynomial.homogeneousComponent_isHomogeneous s p)
          (MvPolynomial.homogeneousComponent_isHomogeneous (m + s) f) (by omega)
        rw [Nat.add_sub_cancel] at hhom
        exact MvPolynomial.homogeneousComponent_eq_self hhom
      · intro d _ hds
        by_cases hlt : d < s
        · rw [hp.1 d hlt, map_zero, LinearMap.zero_apply, map_zero]
        · by_cases hdm : d ≤ m + s
          · have hhom := MvPolynomial.isHomogeneous_diffOp
              (MvPolynomial.homogeneousComponent_isHomogeneous d p)
              (MvPolynomial.homogeneousComponent_isHomogeneous (m + s) f) hdm
            rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right (by omega)]
          · rw [MvPolynomial.diffOp_eq_zero_of_lt
              (MvPolynomial.homogeneousComponent_isHomogeneous d p)
              (MvPolynomial.homogeneousComponent_isHomogeneous (m + s) f) (by omega), map_zero]
      · intro hnotmem
        exact absurd hs_mem hnotmem
    · exfalso
      rw [Finset.mem_range, not_lt] at hs_mem
      have hle := hp.le_totalDegree
      omega
  · intro j hj hne
    rw [Finset.mem_range] at hj
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hlt : d < s
    · rw [hp.1 d hlt, map_zero, LinearMap.zero_apply, map_zero]
    · by_cases hdj : d ≤ j
      · have hhom := MvPolynomial.isHomogeneous_diffOp
          (MvPolynomial.homogeneousComponent_isHomogeneous d p)
          (MvPolynomial.homogeneousComponent_isHomogeneous j f) hdj
        rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right (by omega)]
      · rw [MvPolynomial.diffOp_eq_zero_of_lt
          (MvPolynomial.homogeneousComponent_isHomogeneous d p)
          (MvPolynomial.homogeneousComponent_isHomogeneous j f) (by omega), map_zero]
  · intro hnotmem
    exact absurd (Finset.mem_range.mpr (by omega)) hnotmem

end DifferentialOperator

end Papers.arxiv_2106_00272
