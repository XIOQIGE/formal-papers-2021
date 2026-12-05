module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.HigherOrderInstantons
public import Papers.arxiv_2102_05578.G2FrameTransitivity
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.FiberBundle.Separation

/-!
# Vanishing Theorems, Introduction Summary Theorem, and Flat $\mathbb{R}^7$ Example

Formalizes Section 3 (`main.tex` L1067–1228) and the Introduction Summary Theorem (`main.tex`
L383–390) of Hu–Zong (`arXiv:2102.05578v1`) under standard Lean axioms: self-dual higher-order
vanishing (`\label{th}`), decomposable $3$-form non-membership with literal counterexample and
sharp repair (`\label{mkl}`), special higher-order instanton vanishing (`\label{thh}`), the
Introduction Summary Theorem, and the explicit flat $\mathbb{R}^7$ example family (including
the missing factor of `2` in `main.tex` L1216).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Pointwise exterior-algebra helpers on `EuclideanSpace ℝ (Fin 7)` -/

section PointwiseAlgebra

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

private lemma stdBasis7_ofLp' (m n : Fin 7) : (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]; by_cases h : n = m <;> simp [EuclideanSpace.basisFun_apply, h]
private lemma stdBasisForm_one_apply_vec (m : Fin 7) (v : V₇) :
    stdBasisForm ![m] ![v] = v.ofLp m := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.default_eq_zero, Matrix.cons_val_zero,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, stdBasis7_ofLp']
  rw [Fin.sum_univ_seven]; fin_cases m <;> simp
private lemma stdBasisForm_one_apply_basis (m n : Fin 7) :
    stdBasisForm ![m] ![stdBasis7 n] = if n = m then 1 else 0 := by
  rw [stdBasisForm_one_apply_vec, stdBasis7_ofLp']; simp only [eq_comm]
private lemma wedge_zero_left_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (β : V [⋀^Fin l]→L[ℝ] ℝ) : (0 : V [⋀^Fin k]→L[ℝ] ℝ).wedge β = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin k]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_left, zero_smul]
private lemma wedge_zero_right_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) : α.wedge (0 : V [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin l]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right, zero_smul]
private lemma wedge_neg_left_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) : (-α).wedge β = -(α.wedge β) := by
  rw [← neg_one_smul ℝ α, ContinuousAlternatingMap.wedge_smul_left]
  exact neg_one_smul ℝ (α.wedge β)
private lemma wedge_sub_right_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin l]→L[ℝ] ℝ) :
    α.wedge (β₁ - β₂) = α.wedge β₁ - α.wedge β₂ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.wedge_add_right, ← neg_one_smul ℝ β₂,
    ContinuousAlternatingMap.wedge_smul_right, neg_one_smul ℝ (α.wedge β₂), ← sub_eq_add_neg]
private lemma wedge_sum_left_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} {ι : Type*} (s : Finset ι) (α : ι → V [⋀^Fin k]→L[ℝ] ℝ) (β : V [⋀^Fin l]→L[ℝ] ℝ) :
    (∑ i ∈ s, α i).wedge β = ∑ i ∈ s, (α i).wedge β := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousAlternatingMap.wedge_add_left, ih]
private lemma wedge_sum_right_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} {ι : Type*} (s : Finset ι) (α : V [⋀^Fin k]→L[ℝ] ℝ) (β : ι → V [⋀^Fin l]→L[ℝ] ℝ) :
    α.wedge (∑ i ∈ s, β i) = ∑ i ∈ s, α.wedge (β i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousAlternatingMap.wedge_add_right, ih]
private lemma wedge_one_one_wedge_zero {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin k]→L[ℝ] ℝ) : α.wedge (α.wedge β) = 0 := by
  have h1 : α.wedge α = 0 := by
    ext w; rw [show w = ![w 0, w 1] from funext fun r ↦ by fin_cases r <;> rfl,
      ContinuousAlternatingMap.wedge_apply_one_one]
    change α ![w 0] * α ![w 1] - α ![w 1] * α ![w 0] = 0; ring
  ext v
  have h := ContinuousAlternatingMap.wedge_assoc α α β (v ∘ Fin.cast (Nat.add_assoc 1 1 k))
  have hc : (v ∘ Fin.cast (Nat.add_assoc 1 1 k)) ∘ Fin.cast (Nat.add_assoc 1 1 k).symm = v := rfl
  rw [hc, h1, wedge_zero_left_pt] at h; exact h.symm
private lemma wedge_deg2_one_assoc_apply {k : ℕ} (F : Ω[2]) (α : Ω[1]) (η : Ω[k])
    (v : Fin (2 + (1 + k)) → V₇) :
    (F.wedge (α.wedge η)) v = (α.wedge (F.wedge η)) (v ∘ Fin.cast (by omega)) := by
  have hcomm : F.wedge α = α.wedge F := by
    ext w; simpa [show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num] using F.wedge_comm α w
  have h1 := ContinuousAlternatingMap.wedge_assoc F α η (v ∘ Fin.cast (Nat.add_assoc 2 1 k))
  have h2 := ContinuousAlternatingMap.wedge_assoc α F η
    (v ∘ Fin.cast (by omega : 1 + 2 + k = 2 + (1 + k)))
  have c1 : (v ∘ Fin.cast (Nat.add_assoc 2 1 k)) ∘ Fin.cast (Nat.add_assoc 2 1 k).symm = v := rfl
  have c2 : (v ∘ Fin.cast (by omega : 1 + 2 + k = 2 + (1 + k))) ∘
      Fin.cast (Nat.add_assoc 1 2 k).symm = v ∘ Fin.cast (by omega) := rfl
  rw [c1, hcomm] at h1; rw [c2] at h2; exact h1.symm.trans h2
private lemma eq_of_apply_stdBasis7' {k : ℕ} {α β : Ω[k]}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → α (stdBasis7 ∘ f) = β (stdBasis7 ∘ f)) : α = β := by
  apply (alternatingFormEquiv V₇ k).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower k) fun s ↦ ?_
  rw [show stdBasis7.toBasis.exteriorPower k s =
      ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis],
    inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono
private lemma oneForm_eq_sum_stdBasisForm (α : Ω[1]) :
    α = ∑ i : Fin 7, α ![stdBasis7 i] • stdBasisForm ![i] := by
  refine eq_of_apply_stdBasis7' fun f _ ↦ ?_
  rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0)] by funext r; fin_cases r; rfl,
    ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdBasisForm_one_apply_basis]
  rw [Fin.sum_univ_seven]; generalize f 0 = m; fin_cases m <;> simp
private lemma twoForm_eq_sum_stdBasisForm (F : Ω[2]) :
    F = ∑ p ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p ↦ p.1 < p.2),
        F ![stdBasis7 p.1, stdBasis7 p.2] • stdBasisForm ![p.1, p.2] := by
  refine eq_of_apply_stdBasis7' fun f hf ↦ ?_
  have hlt : f 0 < f 1 := hf (by decide : (0 : Fin 2) < 1)
  rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1)] by funext r; fin_cases r <;> rfl,
    ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdBasisForm_apply_two]
  rw [Finset.sum_eq_single (f 0, f 1)]
  · rw [show det2Int (f 0) (f 1) (f 0) (f 1) = 1 by simp [det2Int_def, kDelta_def, hlt.ne]]
    norm_num
  · intro p hp hne; have hplt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    rw [show det2Int p.1 p.2 (f 0) (f 1) = 0 by
      simp only [det2Int_def, kDelta_def]
      split_ifs <;> first | rfl | omega | exact (hne (Prod.ext ‹_› ‹_›)).elim]
    norm_num
  · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)).elim
private lemma wedge_apply_one_three {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w z : V) :
    (α.wedge β) ![u, v, w, z] = α ![u] * β ![v, w, z] - α ![v] * β ![u, w, z] +
      α ![w] * β ![u, v, z] - α ![z] * β ![u, v, w] := by
  rw [show ![u, v, w, z] = Matrix.vecCons u ![v, w, z] from rfl,
    ← ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.curryLeft_pairedWedge (k := 0) (l := 2),
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousLinearMap.mul_apply']
  rw [show (![v, w, z] ∘ Fin.cast (show 0 + (2 + 1) = 0 + 1 + 2 by omega)) ∘
      Fin.cast (Nat.zero_add 3).symm = ![v, w, z] from funext fun i ↦ by fin_cases i <;> rfl,
    show Matrix.vecCons u (0 : Fin 0 → V) = ![u] from funext fun i ↦ by fin_cases i; rfl,
    wedge_apply_one_two]
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [show Matrix.vecCons u ![w, z] = ![u, w, z] from rfl,
    show Matrix.vecCons u ![v, z] = ![u, v, z] from rfl,
    show Matrix.vecCons u ![v, w] = ![u, v, w] from rfl]; norm_num; ring

/-! ### Universal permutation-sign, linear-combination, and Hodge-star evaluators -/

private def permInvSignN {n : ℕ} (u : Fin n → Fin 7) : ℤ :=
  ∏ x ∈ Equiv.Perm.finPairsLT n, if u x.1 ≤ u x.2 then -1 else 1
private lemma permInvSignN_mul_self {n : ℕ} (u : Fin n → Fin 7) :
    (permInvSignN u : ℝ) * (permInvSignN u : ℝ) = 1 := by
  have h : (permInvSignN u) ^ 2 = 1 := by
    rw [permInvSignN, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num
  have h' : ((permInvSignN u : ℝ)) ^ 2 = 1 := by exact_mod_cast h
  linarith [sq (permInvSignN u : ℝ)]
private lemma sign_eq_signAuxN {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hxy, ih]
private lemma stdBasisForm_eq_sign_smul {n : ℕ} (u v : Fin n → Fin 7)
    (hv : ∀ i j : Fin n, i < j → v i < v j) (hu : ∀ i j : Fin n, u i = u j → i = j)
    (hsub : ∀ i : Fin n, ∃ j : Fin n, u i = v j) :
    stdBasisForm u = (permInvSignN u : ℝ) • stdBasisForm v := by
  have hv_mono : StrictMono v := fun _ _ h ↦ hv _ _ h
  choose p hp using hsub
  have hp_inj : Function.Injective p := fun i j hij ↦ hu i j (by rw [hp i, hp j, hij])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp_inj)
  have hcomp : stdBasis7 ∘ u = (stdBasis7 ∘ v) ∘ ⇑σ := funext fun i ↦ congrArg stdBasis7 (hp i)
  have hsign : (Equiv.Perm.sign σ : ℤ) = permInvSignN u := by
    rw [sign_eq_signAuxN σ]
    simp only [Equiv.Perm.signAux, permInvSignN, ← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hiff : σ x.1 ≤ σ x.2 ↔ u x.1 ≤ u x.2 := by
      rw [← hv_mono.le_iff_le]
      exact ⟨fun h ↦ by rw [hp, hp]; exact h,
        fun h ↦ by change v (p x.1) ≤ v (p x.2); rw [← hp, ← hp]; exact h⟩
    change ((if σ x.1 ≤ σ x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) = if u x.1 ≤ u x.2 then -1 else 1
    simp only [hiff]; split_ifs <;> rfl
  rw [stdBasisForm_def, stdBasisForm_def, hcomp, (ιMulti ℝ n).map_perm (stdBasis7 ∘ v) σ,
    Units.smul_def, map_zsmul, hsign]
  exact (Int.cast_smul_eq_zsmul ℝ (permInvSignN u) _).symm
private lemma wedgeBasisEq {k l : ℕ} (u : Fin k → Fin 7) (v : Fin l → Fin 7)
    (w : Fin (k + l) → Fin 7) (s : ℤ)
    (h : (∀ i j : Fin (k + l), i < j → w i < w j) ∧
      (∀ i j : Fin (k + l), Fin.append u v i = Fin.append u v j → i = j) ∧
      (∀ i : Fin (k + l), ∃ j : Fin (k + l), Fin.append u v i = w j) ∧
      permInvSignN (Fin.append u v) = s := by decide) :
    (stdBasisForm u).wedge (stdBasisForm v) = (s : ℝ) • stdBasisForm w := by
  rw [stdBasisForm_wedge, stdBasisForm_eq_sign_smul (Fin.append u v) w h.1 h.2.1 h.2.2.1, h.2.2.2]
private lemma wedgeBasisZero {k l : ℕ} (u : Fin k → Fin 7) (v : Fin l → Fin 7)
    (h : ∃ i : Fin k, ∃ j : Fin l, u i = v j := by decide) :
    (stdBasisForm u).wedge (stdBasisForm v) = 0 := by
  obtain ⟨i, j, hij⟩ := h; exact stdBasisForm_wedge_eq_zero u v i j hij
private lemma stdBasisForm_id_seven : stdBasisForm (id : Fin 7 → Fin 7) stdBasis7 = 1 := by
  change stdBasisForm (id : Fin 7 → Fin 7) (stdBasis7 ∘ id) = 1
  rw [stdBasisForm_apply_basis, show (Matrix.of fun i j : Fin 7 ↦
    if (id j : Fin 7) = id i then (1 : ℝ) else 0) = 1 by ext i j; simp [Matrix.one_apply, eq_comm],
    Matrix.det_one]
private lemma stdBasisForm_id_eq_stdVol7 : stdBasisForm (id : Fin 7 → Fin 7) = stdVol7 := by
  refine eq_of_apply_stdBasis7' fun f hf ↦ ?_
  let e : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf.injective)
  have hinv : StrictMono e.symm := fun a b hab ↦ by
    by_contra hle; have h1 : e (e.symm b) ≤ e (e.symm a) := hf.monotone (not_lt.1 hle)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1; exact hab.not_ge h1
  have hfid : f = id := funext fun i ↦ le_antisymm
    (by have h := hinv.id_le (e i); rwa [e.symm_apply_apply] at h) (hf.id_le i)
  rw [hfid]; change stdBasisForm (id : Fin 7 → Fin 7) stdBasis7 = stdVol7 stdBasis7
  rw [stdBasisForm_id_seven, stdVol7_def,
    stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm]
private lemma inner_wedge_eq_hodgeStar_eval {k l : ℕ}
    (hkl : k + l = finrank ℝ V₇) (hlk : l + k = finrank ℝ V₇) (α : Ω[k]) (β : Ω[l]) :
    (α.wedge β) (stdBasis7 ∘ Fin.cast (hkl.trans (by simp))) =
      alternatingFormInner V₇ k α (stdOrientation7.formHodgeStar hlk β) := by
  have h := stdOrientation7.wedge_formHodgeStar_apply hkl α
    (stdOrientation7.formHodgeStar hlk β) (stdBasis7 ∘ Fin.cast (hkl.trans (by simp)))
  rw [formHodgeStar_invol hlk hkl β, show stdOrientation7.volumeForm
      ((stdBasis7 ∘ Fin.cast (hkl.trans (by simp))) ∘ finCongr (hkl.trans (by simp)).symm) = 1 by
    rw [show ((stdBasis7 ∘ Fin.cast (hkl.trans (by simp))) ∘
        finCongr (hkl.trans (by simp)).symm) = stdBasis7 from rfl,
      ← _root_.Orientation.volumeFormL_apply]
    exact stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm,
    mul_one] at h; exact h
private lemma formHodgeStar_stdBasisForm_of_inj {k l : ℕ} (hkl : k + l = 7)
    (u : Fin k → Fin 7) (v : Fin l → Fin 7)
    (hinj : ∀ i j : Fin 7,
      Fin.append u v (Fin.cast hkl.symm i) = Fin.append u v (Fin.cast hkl.symm j) → i = j) :
    stdOrientation7.formHodgeStar (by rw [finrank_euclideanSpace_fin]; exact hkl)
      (stdBasisForm u) =
      (permInvSignN (Fin.append u v ∘ Fin.cast hkl.symm) : ℝ) • stdBasisForm v := by
  have hlk : l + k = finrank ℝ V₇ := by rw [finrank_euclideanSpace_fin]; omega
  have hkl' : k + l = finrank ℝ V₇ := by rw [finrank_euclideanSpace_fin]; exact hkl
  have hu_inj : Function.Injective u := fun a b hab ↦ Fin.ext <| by
    simpa [Fin.val_cast, Fin.val_castAdd] using congrArg Fin.val (hinj
      (Fin.cast hkl (Fin.castAdd l a)) (Fin.cast hkl (Fin.castAdd l b))
      (by simp [Fin.append_left, hab]))
  have hv_inj : Function.Injective v := fun a b hab ↦ Fin.ext <| by
    have h := congrArg Fin.val (hinj (Fin.cast hkl (Fin.natAdd k a))
      (Fin.cast hkl (Fin.natAdd k b)) (by simp [Fin.append_right, hab]))
    simp only [Fin.val_cast, Fin.val_natAdd] at h; omega
  let f₇ : Fin 7 → Fin 7 := Fin.append u v ∘ Fin.cast hkl.symm
  have heven : Even (l * k) := (Nat.even_or_odd l).elim (·.mul_right k) fun h ↦
    (Nat.even_iff.2 (by have := Nat.odd_iff.1 h; omega)).mul_left l
  have hinner : alternatingFormInner V₇ l
      (stdOrientation7.formHodgeStar hkl' (stdBasisForm u)) (stdBasisForm v) =
      (permInvSignN f₇ : ℝ) := by
    rw [alternatingFormInner_comm, ← inner_wedge_eq_hodgeStar_eval hlk hkl' (stdBasisForm v)
      (stdBasisForm u)]
    have hcomm := (stdBasisForm v).wedge_comm (stdBasisForm u) (stdBasis7 ∘ Fin.cast (by omega))
    rw [heven.neg_one_pow, one_smul] at hcomm
    have harg : (stdBasis7 ∘ Fin.cast (by omega : l + k = 7)) ∘ Fin.cast (Nat.add_comm k l) =
        stdBasis7 ∘ (Fin.cast hkl : Fin (k + l) → Fin 7) := rfl
    rw [hcomm, stdBasisForm_wedge, harg, stdBasisForm_apply_basis,
      show (Matrix.of fun i j : Fin (k + l) ↦
        if Fin.append u v j = Fin.cast hkl i then (1 : ℝ) else 0).det =
        (Matrix.of fun i j : Fin 7 ↦ if f₇ j = i then (1 : ℝ) else 0).det by
        let e : Fin (k + l) ≃ Fin 7 := finCongr hkl; rw [← Matrix.det_reindex_self e]; congr 1]
    have hb := stdBasisForm_apply_basis f₇ id
    change _ = (Matrix.of fun i j : Fin 7 ↦ if f₇ j = i then (1 : ℝ) else 0).det at hb
    rw [← hb, stdBasisForm_eq_sign_smul f₇ id (fun _ _ h ↦ h) hinj (fun i ↦ ⟨f₇ i, rfl⟩),
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Function.comp_id, stdBasisForm_id_seven,
      mul_one]
  rw [← sub_eq_zero, ← alternatingFormInner_self_eq_zero (V := V₇) (k := l)]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    _root_.Orientation.alternatingFormInner_formHodgeStar,
    inner_stdBasisForm_self hu_inj, inner_stdBasisForm_self hv_inj]
  rw [alternatingFormInner_comm (stdBasisForm v), hinner]
  linear_combination -permInvSignN_mul_self f₇
private lemma wedge_twoForm_stdBasisForm5 (F : Ω[2]) (u : Fin 5 → Fin 7) (p q : Fin 7)
    (hinj : ∀ i j : Fin 7, Fin.append u ![p, q] i = Fin.append u ![p, q] j → i = j := by decide) :
    (F.wedge (stdBasisForm u)) stdBasis7 =
      (permInvSignN (Fin.append u ![p, q]) : ℝ) * F ![stdBasis7 p, stdBasis7 q] := by
  have hw := inner_wedge_eq_hodgeStar_eval (by simp : 2 + 5 = finrank ℝ V₇)
    (by simp : 5 + 2 = finrank ℝ V₇) F (stdBasisForm u)
  change (F.wedge (stdBasisForm u)) stdBasis7 = _ at hw
  rw [hw, formHodgeStar_stdBasisForm_of_inj (by rfl : 5 + 2 = 7) u ![p, q] hinj, map_smul,
    smul_eq_mul, inner_stdBasisForm_eq_apply,
    show stdBasis7 ∘ ![p, q] = ![stdBasis7 p, stdBasis7 q] by funext r; fin_cases r <;> rfl]; rfl
private def phiTerms : Fin 7 → Fin 3 → Fin 7
  | 0 => ![0, 1, 2] | 1 => ![0, 3, 4] | 2 => ![1, 3, 5] | 3 => ![2, 3, 6]
  | 4 => ![0, 5, 6] | 5 => ![1, 4, 6] | 6 => ![2, 4, 5]
private def phiSigns : Fin 7 → ℝ | 4 => -1 | 6 => -1 | _ => 1
private def dualPhiTerms : Fin 7 → Fin 4 → Fin 7
  | 0 => ![3, 4, 5, 6] | 1 => ![1, 2, 5, 6] | 2 => ![1, 2, 3, 4] | 3 => ![0, 2, 4, 6]
  | 4 => ![0, 2, 3, 5] | 5 => ![0, 1, 4, 5] | 6 => ![0, 1, 3, 6]
private def dualPhiSigns : Fin 7 → ℝ | 2 => -1 | 6 => -1 | _ => 1
private lemma paperStdG2Form_eq_sum :
    paperStdG2Form = ∑ r : Fin 7, phiSigns r • stdBasisForm (phiTerms r) := by
  rw [paperStdG2Form_eq, Fin.sum_univ_seven]; simp only [phiSigns, phiTerms]; module
private lemma paperStdG2DualForm_eq_sum :
    paperStdG2DualForm = ∑ r : Fin 7, dualPhiSigns r • stdBasisForm (dualPhiTerms r) := by
  rw [paperStdG2DualForm_eq, Fin.sum_univ_seven]; simp only [dualPhiSigns, dualPhiTerms]; module
private lemma wedgeLinZero {k m : ℕ} (terms : Fin 7 → Fin m → Fin 7) (signs : Fin 7 → ℝ)
    (u : Fin k → Fin 7) (h : ∀ r : Fin 7, ∃ i : Fin k, ∃ j : Fin m, u i = terms r j := by decide) :
    (stdBasisForm u).wedge (∑ r : Fin 7, signs r • stdBasisForm (terms r)) = 0 := by
  rw [wedge_sum_right_pt]; exact Finset.sum_eq_zero fun r _ ↦ by
    rw [ContinuousAlternatingMap.wedge_smul_right, wedgeBasisZero u _ (h r), smul_zero]
private lemma wedgeLinSingle {k m : ℕ} (terms : Fin 7 → Fin m → Fin 7) (signs : Fin 7 → ℝ)
    (u : Fin k → Fin 7) (r₀ : Fin 7) (w : Fin (k + m) → Fin 7) (s : ℤ)
    (h : (∀ r : Fin 7, r ≠ r₀ → ∃ i : Fin k, ∃ j : Fin m, u i = terms r j) ∧
      (∀ i j : Fin (k + m), i < j → w i < w j) ∧
      (∀ i j : Fin (k + m), Fin.append u (terms r₀) i = Fin.append u (terms r₀) j → i = j) ∧
      (∀ i : Fin (k + m), ∃ j : Fin (k + m), Fin.append u (terms r₀) i = w j) ∧
      permInvSignN (Fin.append u (terms r₀)) = s := by decide) :
    (stdBasisForm u).wedge (∑ r : Fin 7, signs r • stdBasisForm (terms r)) =
      (signs r₀ * (s : ℝ)) • stdBasisForm w := by
  rw [wedge_sum_right_pt, Finset.sum_eq_single r₀]
  · rw [ContinuousAlternatingMap.wedge_smul_right, wedgeBasisEq u (terms r₀) w s h.2, smul_smul]
  · intro r _ hr
    rw [ContinuousAlternatingMap.wedge_smul_right, wedgeBasisZero u _ (h.1 r hr), smul_zero]
  · intro hm; exact (hm (Finset.mem_univ r₀)).elim
private lemma wedgeLinPair {k m : ℕ} (terms : Fin 7 → Fin m → Fin 7) (signs : Fin 7 → ℝ)
    (u : Fin k → Fin 7) (r₁ r₂ : Fin 7) (w₁ w₂ : Fin (k + m) → Fin 7) (s₁ s₂ : ℤ)
    (h : r₁ ≠ r₂ ∧ (∀ r : Fin 7, r ≠ r₁ → r ≠ r₂ → ∃ i : Fin k, ∃ j : Fin m, u i = terms r j) ∧
      ((∀ i j : Fin (k + m), i < j → w₁ i < w₁ j) ∧
        (∀ i j, Fin.append u (terms r₁) i = Fin.append u (terms r₁) j → i = j) ∧
        (∀ i, ∃ j, Fin.append u (terms r₁) i = w₁ j) ∧
        permInvSignN (Fin.append u (terms r₁)) = s₁) ∧
      ((∀ i j : Fin (k + m), i < j → w₂ i < w₂ j) ∧
        (∀ i j, Fin.append u (terms r₂) i = Fin.append u (terms r₂) j → i = j) ∧
        (∀ i, ∃ j, Fin.append u (terms r₂) i = w₂ j) ∧
        permInvSignN (Fin.append u (terms r₂)) = s₂) := by decide) :
    (stdBasisForm u).wedge (∑ r : Fin 7, signs r • stdBasisForm (terms r)) =
      (signs r₁ * (s₁ : ℝ)) • stdBasisForm w₁ + (signs r₂ * (s₂ : ℝ)) • stdBasisForm w₂ := by
  rw [wedge_sum_right_pt, Finset.sum_eq_add r₁ r₂ h.1 (fun r _ ⟨hr1, hr2⟩ ↦ by
      rw [ContinuousAlternatingMap.wedge_smul_right, wedgeBasisZero u _ (h.2.1 r hr1 hr2),
        smul_zero])
      (fun hm ↦ (hm (Finset.mem_univ r₁)).elim) (fun hm ↦ (hm (Finset.mem_univ r₂)).elim),
    ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.wedge_smul_right,
    wedgeBasisEq u (terms r₁) w₁ s₁ h.2.2.1, wedgeBasisEq u (terms r₂) w₂ s₂ h.2.2.2,
    smul_smul, smul_smul]

/-! ### Part 1: Pointwise self-dual higher-order instanton vanishing -/

/-- Pointwise algebraic core of self-dual higher-order vanishing: if `F ∈ Λ²(ℝ⁷)` and
`α ∈ Λ¹(ℝ⁷)` satisfy `F ∧ F = α ∧ φ₀`, then `α = 0` and `F ∧ F = 0`. -/
theorem pointwise_selfDualHigherOrder_eq_zero (F : Ω[2]) (α : Ω[1])
    (h : F.wedge F = α.wedge paperStdG2Form) : α = 0 ∧ F.wedge F = 0 := by
  suffices hα : α = 0 by exact ⟨hα, by rw [h, hα, wedge_zero_left_pt]⟩
  by_contra hα0
  let riesz : V₇ := WithLp.toLp 2 fun k ↦ α ![stdBasis7 k]
  have hnorm_pos : 0 < ‖riesz‖ := norm_pos_iff.2 fun hr ↦ hα0 <| by
    rw [oneForm_eq_sum_stdBasisForm α]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [show α ![stdBasis7 k] = 0 by change riesz.ofLp k = 0; rw [hr]; rfl, zero_smul]
  let u : V₇ := ‖riesz‖⁻¹ • riesz
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨g, _, hg_φ, hgu⟩ := g2_acts_transitively_on_sphere u hu
  let gSL := g.symm.toLinearIsometry.toContinuousLinearMap
  let F' : Ω[2] := F.compContinuousLinearMap gSL
  have hα'_eq : α.compContinuousLinearMap gSL = ‖riesz‖ • stdBasisForm ![0] := by
    ext v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, stdBasisForm_one_apply_vec,
      show gSL ∘ ![v 0] = ![g.symm (v 0)] from funext fun r ↦ by fin_cases r; rfl]
    have hinner (w : V₇) : α ![w] = inner ℝ riesz w := by
      rw [oneForm_eq_sum_stdBasisForm α, ContinuousAlternatingMap.sum_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdBasisForm_one_apply_vec,
        dotProduct, star_trivial, riesz]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hru : riesz = ‖riesz‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    rw [hinner]; conv_lhs => rw [hru]
    rw [inner_smul_left, RCLike.conj_to_real, ← g.inner_map_map u (g.symm (v 0)), hgu,
      g.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, stdBasis7_ofLp']; rw [Fin.sum_univ_seven]; simp
  have hg_φ_symm : paperStdG2Form.compContinuousLinearMap gSL = paperStdG2Form := by
    have hc := congrArg (fun η ↦ η.compContinuousLinearMap gSL) hg_φ
    rw [compCLM_comp_symm g] at hc; exact hc.symm
  have h' : F'.wedge F' = ‖riesz‖ • ((stdBasisForm ![0]).wedge paperStdG2Form) := by
    have hc := congrArg (fun η ↦ η.compContinuousLinearMap gSL) h
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, hg_φ_symm, hα'_eq,
      ContinuousAlternatingMap.wedge_smul_left] at hc; exact hc
  let a : Ω[1] := F'.curryLeft (stdBasis7 0)
  let γ : Ω[3] := stdBasisForm ![1, 3, 5] + stdBasisForm ![2, 3, 6] +
    stdBasisForm ![1, 4, 6] - stdBasisForm ![2, 4, 5]
  have hcurry_lhs : (F'.wedge F').curryLeft (stdBasis7 0) = (2 : ℝ) • (a.wedge F') := by
    ext v; rw [show v = ![v 0, v 1, v 2] from funext fun r ↦ by fin_cases r <;> rfl,
      ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    change (F'.wedge F') ![stdBasis7 0, v 0, v 1, v 2] = _
    rw [wedge_apply_two_two_self, wedge_apply_one_two]
    simp only [a, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hcurry_rhs :
      (‖riesz‖ • ((stdBasisForm ![0]).wedge paperStdG2Form)).curryLeft (stdBasis7 0) =
        ‖riesz‖ • γ := by
    refine eq_of_apply_stdBasis7' fun f hf ↦ ?_
    rw [show stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] by
      funext r; fin_cases r <;> rfl, ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smul_eq_mul]; congr 1
    change ((stdBasisForm ![0]).wedge paperStdG2Form)
      ![stdBasis7 0, stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] = _
    by_cases h0 : f 0 = 0
    · rw [show ((stdBasisForm ![0]).wedge paperStdG2Form)
          ![stdBasis7 0, stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] = 0 from
        ((stdBasisForm ![0]).wedge paperStdG2Form).map_eq_zero_of_eq (i := 0) (j := 1)
          ![stdBasis7 0, stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] (by simp [h0])
          (by decide)]
      dsimp only [γ]; simp only [ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.sub_apply, stdBasisForm_apply_three, h0]
      have hz (p q r : Fin 7) (hp : p ≠ 0 := by decide) (hq : q ≠ 0 := by decide)
          (hr : r ≠ 0 := by decide) :
          det3Int p q r 0 (f 1) (f 2) = 0 := by simp [det3Int_def, kDelta_def, hp, hq, hr]
      rw [hz 1 3 5, hz 2 3 6, hz 1 4 6, hz 2 4 5]; norm_num
    · have h1 : f 1 ≠ 0 := by have := hf (by decide : (0 : Fin 3) < 1); omega
      have h2 : f 2 ≠ 0 := by have := hf (by decide : (0 : Fin 3) < 2); omega
      rw [wedge_apply_one_three]
      simp only [stdBasisForm_one_apply_basis, ↓reduceIte, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h2, one_mul, zero_mul, sub_zero, add_zero, paperStdG2Form_eq, γ,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
        stdBasisForm_apply_three]
      have hz (p q : Fin 7) : det3Int 0 p q (f 0) (f 1) (f 2) = 0 := by
        simp [det3Int_def, det2Int_def, kDelta_def, Ne.symm h0, Ne.symm h1, Ne.symm h2]
      simp [hz]
  have h2aF : (2 : ℝ) • (a.wedge F') = ‖riesz‖ • γ := by rw [← hcurry_lhs, ← hcurry_rhs, h']
  have haγ : a.wedge γ = 0 := (smul_eq_zero.1 <| by
    rw [← ContinuousAlternatingMap.wedge_smul_right, ← h2aF,
      ContinuousAlternatingMap.wedge_smul_right, wedge_one_one_wedge_zero, smul_zero]).resolve_left
    hnorm_pos.ne'
  have hγ_c (i j k : Fin 7) (c : ℤ)
      (hc : det3Int 1 3 5 i j k + det3Int 2 3 6 i j k +
        det3Int 1 4 6 i j k - det3Int 2 4 5 i j k = c := by decide) :
      γ ![stdBasis7 i, stdBasis7 j, stdBasis7 k] = (c : ℝ) := by
    dsimp only [γ]; simp only [ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, stdBasisForm_apply_three]
    rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_sub, hc]
  have ha_eval (i j k l : Fin 7) (c1 c2 c3 c4 : ℤ)
      (hc : (det3Int 1 3 5 j k l + det3Int 2 3 6 j k l + det3Int 1 4 6 j k l -
          det3Int 2 4 5 j k l = c1) ∧ (det3Int 1 3 5 i k l + det3Int 2 3 6 i k l +
          det3Int 1 4 6 i k l - det3Int 2 4 5 i k l = c2) ∧ (det3Int 1 3 5 i j l +
          det3Int 2 3 6 i j l + det3Int 1 4 6 i j l - det3Int 2 4 5 i j l = c3) ∧
        (det3Int 1 3 5 i j k + det3Int 2 3 6 i j k + det3Int 1 4 6 i j k -
          det3Int 2 4 5 i j k = c4) := by decide) :
      a ![stdBasis7 i] * (c1 : ℝ) - a ![stdBasis7 j] * (c2 : ℝ) +
      a ![stdBasis7 k] * (c3 : ℝ) - a ![stdBasis7 l] * (c4 : ℝ) = 0 := by
    have h0 := congrArg (fun η : Ω[4] ↦ η ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l]) haγ
    rw [wedge_apply_one_three, hγ_c _ _ _ _ hc.1, hγ_c _ _ _ _ hc.2.1,
      hγ_c _ _ _ _ hc.2.2.1, hγ_c _ _ _ _ hc.2.2.2] at h0; exact h0
  have ha_zero : a = 0 := by
    rw [oneForm_eq_sum_stdBasisForm a, Fin.sum_univ_seven]
    have h0 : a ![stdBasis7 0] = 0 :=
      F'.map_eq_zero_of_eq (i := 0) (j := 1) ![stdBasis7 0, stdBasis7 0] rfl Fin.zero_ne_one
    have h1 := ha_eval 1 2 3 6 1 0 0 0; have h2 := ha_eval 1 2 3 5 0 1 0 0
    have h3 := ha_eval 1 3 4 6 0 1 0 0; have h4 := ha_eval 1 3 4 5 0 0 1 0
    have h5 := ha_eval 2 3 5 6 0 0 1 0; have h6 := ha_eval 1 3 5 6 0 0 0 1
    norm_num at h1 h2 h3 h4 h5 h6; simp [h0, h1, h2, h3, h4, h5, h6]
  rw [ha_zero, wedge_zero_left_pt, smul_zero] at h2aF
  have h135 := congrArg (fun η : Ω[3] ↦ η ![stdBasis7 1, stdBasis7 3, stdBasis7 5]) h2aF
  change (0 : ℝ) = ‖riesz‖ * γ ![stdBasis7 1, stdBasis7 3, stdBasis7 5] at h135
  rw [hγ_c 1 3 5 1] at h135; norm_num at h135; exact hnorm_pos.ne' h135.symm

/-! ### Part 2: Pointwise algebraic core of decomposable $3$-form non-membership -/

private def paperPhiInt (i j l : Fin 7) : ℤ :=
  det3Int 0 1 2 i j l + det3Int 0 3 4 i j l + det3Int 1 3 5 i j l +
    det3Int 2 3 6 i j l - det3Int 0 5 6 i j l + det3Int 1 4 6 i j l - det3Int 2 4 5 i j l
private def paperDualInt (m i j l : Fin 7) : ℤ :=
  det4Int 3 4 5 6 m i j l + det4Int 1 2 5 6 m i j l - det4Int 1 2 3 4 m i j l +
    det4Int 0 2 4 6 m i j l + det4Int 0 2 3 5 m i j l + det4Int 0 1 4 5 m i j l -
    det4Int 0 1 3 6 m i j l
private lemma pointwise_mkl_aligned (k : ℝ) (v : V₇)
    (h : (stdBasisForm ![0]).wedge (k • paperStdG2Form + paperStdG2DualForm.curryLeft v) = 0) :
    k = 0 ∧ v = 0 := by
  have heval (i j l : Fin 7) (hi : i ≠ 0) (hj : j ≠ 0) (hl : l ≠ 0) :
      k * (paperPhiInt i j l : ℝ) + ∑ m : Fin 7, v.ofLp m * (paperDualInt m i j l : ℝ) = 0 := by
    have h0 := congrArg (fun η : Ω[4] ↦ η ![stdBasis7 0, stdBasis7 i, stdBasis7 j, stdBasis7 l]) h
    rw [wedge_apply_one_three] at h0
    simp only [stdBasisForm_one_apply_basis, ite_eq_right hi, ite_eq_right hj, ite_eq_right hl,
      zero_mul, sub_zero, add_zero] at h0
    change (if (0 : Fin 7) = 0 then (1 : ℝ) else 0) *
        (k * paperStdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 l] +
          paperStdG2DualForm ![v, stdBasis7 i, stdBasis7 j, stdBasis7 l]) = 0 at h0
    rw [ite_eq_left rfl, one_mul, show paperStdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 l] =
      (paperPhiInt i j l : ℝ) by rw [paperStdG2Form_eq]; simp only
        [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
          stdBasisForm_apply_three, paperPhiInt, Int.cast_add, Int.cast_sub]] at h0
    have hsum : paperStdG2DualForm ![v, stdBasis7 i, stdBasis7 j, stdBasis7 l] =
        ∑ m : Fin 7, v.ofLp m * (paperDualInt m i j l : ℝ) := by
      let L : V₇ →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ paperStdG2DualForm ![u, stdBasis7 i, stdBasis7 j, stdBasis7 l]
          map_add' := fun u₁ u₂ ↦ paperStdG2DualForm.toAlternatingMap.map_vecCons_add _ u₁ u₂
          map_smul' := fun c u ↦ paperStdG2DualForm.toAlternatingMap.map_vecCons_smul _ c u }
      change L v = _; conv_lhs => rw [show v = ∑ m : Fin 7, v.ofLp m • stdBasis7 m by
        ext r; simp [stdBasis7_ofLp']]
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul]; congr 1
      change paperStdG2DualForm ![stdBasis7 m, stdBasis7 i, stdBasis7 j, stdBasis7 l] = _
      rw [paperStdG2DualForm_eq]; simp only [ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.sub_apply, stdBasisForm_apply_four, paperDualInt,
        Int.cast_add, Int.cast_sub]
    rwa [hsum] at h0
  have hv (m i j l : Fin 7) (s : ℤ) (hs : s = 1 ∨ s = -1)
      (hc : i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 ∧ paperPhiInt i j l = 0 ∧
        ∀ r : Fin 7, paperDualInt r i j l = if r = m then s else 0 := by decide) :
      v.ofLp m = 0 := by
    have h1 := heval i j l hc.1 hc.2.1 hc.2.2.1
    simp only [hc.2.2.2.1, hc.2.2.2.2, Int.cast_zero, mul_zero, zero_add] at h1
    rw [Finset.sum_eq_single m (fun r _ hr ↦ by simp [hr]) (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
      at h1
    simp only [ite_true] at h1; rcases hs with rfl | rfl <;> norm_num at h1 <;> exact h1
  refine ⟨by have h1 := heval 1 3 5 (by decide) (by decide) (by decide)
             simp only [show paperPhiInt 1 3 5 = 1 by decide,
               show ∀ m : Fin 7, paperDualInt m 1 3 5 = 0 by decide, Int.cast_one, Int.cast_zero,
               mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h1; exact h1, ?_⟩
  ext m; fin_cases m
  · exact hv 0 2 4 6 1 (Or.inl rfl)
  · exact hv 1 2 5 6 1 (Or.inl rfl)
  · exact hv 2 1 5 6 (-1) (Or.inr rfl)
  · exact hv 3 4 5 6 1 (Or.inl rfl)
  · exact hv 4 3 5 6 (-1) (Or.inr rfl)
  · exact hv 5 3 4 6 1 (Or.inl rfl)
  · exact hv 6 3 4 5 (-1) (Or.inr rfl)

/-! ### Part 3: Pointwise $SU(3)$ sum-of-squares lemma -/

/-- Pointwise $SU(3)$ sum-of-squares vanishing lemma: if `F ∈ Λ²(ℝ⁷)` satisfies
`e⁰ ∧ F ∧ φ₀ = 0`, `e⁰ ∧ F ∧ ⋆φ₀ = 0`, and `(F ∧ F) ∧ φ₀ = 0`, then `F(eᵢ, eⱼ) = 0` for all
`1 ≤ i, j ≤ 6`, hence `e⁰ ∧ F = 0` and `F ∧ F = 0`. -/
theorem pointwise_su3_twoForm_vanish (F : Ω[2])
    (h1 : (stdBasisForm ![0]).wedge (F.wedge paperStdG2Form) = 0)
    (h2 : (stdBasisForm ![0]).wedge (F.wedge paperStdG2DualForm) = 0)
    (h3 : (F.wedge F).wedge paperStdG2Form = 0) :
    (∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → F ![stdBasis7 i, stdBasis7 j] = 0) ∧
      (stdBasisForm ![0]).wedge F = 0 ∧ F.wedge F = 0 := by
  set f : Fin 7 → Fin 7 → ℝ := fun i j ↦ F ![stdBasis7 i, stdBasis7 j]
  have hm_eq (m : Fin 7) :
      (F.wedge ((stdBasisForm ![m, 0]).wedge paperStdG2Form)) stdBasis7 = 0 := by
    have hpair : (stdBasisForm ![m, 0]).wedge paperStdG2Form =
        (stdBasisForm ![m]).wedge ((stdBasisForm ![0]).wedge paperStdG2Form) := by
      rw [show stdBasisForm ![m, 0] = (stdBasisForm ![m]).wedge (stdBasisForm ![0]) by
        rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl]
      ext v; exact ContinuousAlternatingMap.wedge_assoc (stdBasisForm ![m]) (stdBasisForm ![0]) _ v
    rw [hpair, wedge_deg2_one_assoc_apply F (stdBasisForm ![m])
      ((stdBasisForm ![0]).wedge paperStdG2Form) ⇑stdBasis7]
    have hinner : F.wedge ((stdBasisForm ![0]).wedge paperStdG2Form) = 0 := by
      ext v; rw [wedge_deg2_one_assoc_apply, h1]; rfl
    rw [hinner, wedge_zero_right_pt]; rfl
  have hr (m r₁ r₂ p₁ q₁ p₂ q₂ : Fin 7) (t₁ t₂ : ℤ) (s : ℝ)
      (hc : r₁ ≠ r₂ ∧ (∀ r : Fin 7, r ≠ r₁ → r ≠ r₂ →
          ∃ i : Fin 2, ∃ j : Fin 3, (![m, 0] : Fin 2 → Fin 7) i = phiTerms r j) ∧
        (∀ i j : Fin 7, Fin.append (Fin.append ![m, 0] (phiTerms r₁)) ![p₁, q₁] i =
          Fin.append (Fin.append ![m, 0] (phiTerms r₁)) ![p₁, q₁] j → i = j) ∧
        (∀ i j : Fin 7, Fin.append (Fin.append ![m, 0] (phiTerms r₂)) ![p₂, q₂] i =
          Fin.append (Fin.append ![m, 0] (phiTerms r₂)) ![p₂, q₂] j → i = j) ∧
        permInvSignN (Fin.append (Fin.append ![m, 0] (phiTerms r₁)) ![p₁, q₁]) = t₁ ∧
        permInvSignN (Fin.append (Fin.append ![m, 0] (phiTerms r₂)) ![p₂, q₂]) = t₂ := by decide)
      (hs : phiSigns r₁ * (t₁ : ℝ) + s * (phiSigns r₂ * (t₂ : ℝ)) = 0 := by norm_num [phiSigns])
      (hb : phiSigns r₂ * (t₂ : ℝ) ≠ 0 := by norm_num [phiSigns]) :
      f p₂ q₂ = s * f p₁ q₁ := by
    have hm := hm_eq m
    rw [paperStdG2Form_eq_sum, wedge_sum_right_pt,
      Finset.sum_eq_add r₁ r₂ hc.1 (fun r _ ⟨h1', h2'⟩ ↦ by
        rw [ContinuousAlternatingMap.wedge_smul_right,
          wedgeBasisZero _ _ (hc.2.1 r h1' h2'), smul_zero])
        (fun h ↦ (h (Finset.mem_univ r₁)).elim) (fun h ↦ (h (Finset.mem_univ r₂)).elim),
      ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
      ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.wedge_smul_right,
      ContinuousAlternatingMap.wedge_smul_right, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smul_eq_mul, stdBasisForm_wedge, stdBasisForm_wedge,
      wedge_twoForm_stdBasisForm5 F _ p₁ q₁ hc.2.2.1,
      wedge_twoForm_stdBasisForm5 F _ p₂ q₂ hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at hm
    exact mul_left_cancel₀ hb (by linear_combination hm - hs * f p₁ q₁)
  have hr1 : f 1 3 = f 2 4 := by simpa using hr 6 2 6 2 4 1 3 (-1) (-1) 1
  have hr2 : f 1 4 = -f 2 3 := by linarith [hr 5 3 5 1 4 2 3 (-1) (-1) (-1)]
  have hr3 : f 1 5 = -f 2 6 := by simpa using hr 4 2 3 2 6 1 5 1 1 (-1)
  have hr4 : f 1 6 = f 2 5 := by simpa using hr 3 5 6 2 5 1 6 1 1 1
  have hr5 : f 3 5 = -f 4 6 := by simpa using hr 2 2 5 4 6 3 5 (-1) (-1) (-1)
  have hr6 : f 3 6 = f 4 5 := by simpa using hr 1 3 6 4 5 3 6 (-1) (-1) 1
  have hr7 : f 1 2 = f 5 6 - f 3 4 := by
    have h0' : (F.wedge ((stdBasisForm ![0]).wedge paperStdG2DualForm)) stdBasis7 = 0 := by
      rw [wedge_deg2_one_assoc_apply F (stdBasisForm ![0]) paperStdG2DualForm ⇑stdBasis7, h2]; rfl
    rw [paperStdG2DualForm_eq] at h0'
    simp only [ContinuousAlternatingMap.wedge_add_right, wedge_sub_right_pt,
      wedgeBasisZero ![0] ![0, 2, 4, 6], wedgeBasisZero ![0] ![0, 2, 3, 5],
      wedgeBasisZero ![0] ![0, 1, 4, 5], wedgeBasisZero ![0] ![0, 1, 3, 6], add_zero, sub_zero,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, stdBasisForm_wedge,
      wedge_twoForm_stdBasisForm5 F (Fin.append ![0] ![3, 4, 5, 6]) 1 2,
      wedge_twoForm_stdBasisForm5 F (Fin.append ![0] ![1, 2, 5, 6]) 3 4,
      wedge_twoForm_stdBasisForm5 F (Fin.append ![0] ![1, 2, 3, 4]) 5 6,
      show permInvSignN (Fin.append (Fin.append ![0] ![3, 4, 5, 6]) ![1, 2]) = 1 by decide,
      show permInvSignN (Fin.append (Fin.append ![0] ![1, 2, 5, 6]) ![3, 4]) = 1 by decide,
      show permInvSignN (Fin.append (Fin.append ![0] ![1, 2, 3, 4]) ![5, 6]) = 1 by decide] at h0'
    norm_num at h0'; linarith
  have hquad :
      2 * (f 2 3 ^ 2 + f 2 4 ^ 2 + f 2 5 ^ 2 + f 2 6 ^ 2 + f 4 5 ^ 2 + f 4 6 ^ 2) +
        f 3 4 ^ 2 + f 5 6 ^ 2 + (f 3 4 - f 5 6) ^ 2 = 0 := by
    have h0 := congrArg (fun η : Ω[7] ↦ η stdBasis7) h3
    change ((F.wedge F).wedge paperStdG2Form) stdBasis7 = 0 at h0
    have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 4 + 3 = finrank ℝ V₇)
      (F.wedge F) paperStdG2DualForm stdBasis7
    rw [formHodgeStar_paperStdG2DualForm, show stdOrientation7.volumeForm
      (stdBasis7 ∘ finCongr (by simp)) = 1 by simpa [_root_.Orientation.volumeFormL_apply] using
        stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm,
      mul_one] at hw
    rw [hw, paperStdG2DualForm_eq] at h0
    simp only [map_add, map_sub, inner_stdBasisForm_eq_apply,
      show ∀ a b c d : Fin 7, stdBasis7 ∘ ![a, b, c, d] =
        ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] from
        fun a b c d ↦ funext fun r ↦ by fin_cases r <;> rfl, wedge_apply_two_two_self] at h0
    change 2 * (f 3 4 * f 5 6 - f 3 5 * f 4 6 + f 3 6 * f 4 5) +
      2 * (f 1 2 * f 5 6 - f 1 5 * f 2 6 + f 1 6 * f 2 5) -
      2 * (f 1 2 * f 3 4 - f 1 3 * f 2 4 + f 1 4 * f 2 3) +
      2 * (f 0 2 * f 4 6 - f 0 4 * f 2 6 + f 0 6 * f 2 4) +
      2 * (f 0 2 * f 3 5 - f 0 3 * f 2 5 + f 0 5 * f 2 3) +
      2 * (f 0 1 * f 4 5 - f 0 4 * f 1 5 + f 0 5 * f 1 4) -
      2 * (f 0 1 * f 3 6 - f 0 3 * f 1 6 + f 0 6 * f 1 3) = 0 at h0
    rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at h0; linear_combination h0
  have hsq {x : ℝ} (hx : x ^ 2 ≤ 0) : x = 0 := sq_eq_zero_iff.1 (le_antisymm hx (sq_nonneg x))
  have := sq_nonneg (f 2 3); have := sq_nonneg (f 2 4); have := sq_nonneg (f 2 5)
  have := sq_nonneg (f 2 6); have := sq_nonneg (f 4 5); have := sq_nonneg (f 4 6)
  have := sq_nonneg (f 3 4); have := sq_nonneg (f 5 6); have := sq_nonneg (f 3 4 - f 5 6)
  have ⟨h23, h24, h25, h26, h45, h46, h34, h56⟩ :
      f 2 3 = 0 ∧ f 2 4 = 0 ∧ f 2 5 = 0 ∧ f 2 6 = 0 ∧ f 4 5 = 0 ∧ f 4 6 = 0 ∧
        f 3 4 = 0 ∧ f 5 6 = 0 :=
    ⟨hsq (by linarith), hsq (by linarith), hsq (by linarith), hsq (by linarith),
      hsq (by linarith), hsq (by linarith), hsq (by linarith), hsq (by linarith)⟩
  have ⟨h13, h14, h15, h16, h35, h36, h12⟩ :
      f 1 3 = 0 ∧ f 1 4 = 0 ∧ f 1 5 = 0 ∧ f 1 6 = 0 ∧ f 3 5 = 0 ∧ f 3 6 = 0 ∧ f 1 2 = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hvan : ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → f i j = 0 := by
    intro i j hi hj
    have hskew (a b : Fin 7) : f a b = -f b a := by
      have hs := F.map_swap ![stdBasis7 a, stdBasis7 b] Fin.zero_ne_one
      rw [show ![stdBasis7 a, stdBasis7 b] ∘ Equiv.swap (0 : Fin 2) 1 =
        ![stdBasis7 b, stdBasis7 a] from funext fun r ↦ by fin_cases r <;> rfl] at hs
      change f b a = -f a b at hs; linarith
    have hdiag (a : Fin 7) : f a a = 0 :=
      F.map_eq_zero_of_eq (i := 0) (j := 1) ![stdBasis7 a, stdBasis7 a] rfl Fin.zero_ne_one
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first | exact hdiag _ | assumption |
      (rw [hskew]; simp [h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56])
  have hF_0 : F = ∑ p ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p ↦ p.1 < p.2),
      if p.1 = 0 then f 0 p.2 • stdBasisForm ![0, p.2] else 0 := by
    rw [twoForm_eq_sum_stdBasisForm F]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    split_ifs with h0
    · rw [h0]
    · change f p.1 p.2 • _ = 0; rw [hvan p.1 p.2 h0 (by omega), zero_smul]
  refine ⟨hvan, ?_, ?_⟩
  · rw [hF_0, wedge_sum_right_pt]; exact Finset.sum_eq_zero fun p _ ↦ by
      split_ifs
      · rw [ContinuousAlternatingMap.wedge_smul_right,
          stdBasisForm_wedge_eq_zero ![0] ![0, p.2] 0 0 rfl, smul_zero]
      · exact wedge_zero_right_pt _
  · rw [hF_0, wedge_sum_left_pt]; exact Finset.sum_eq_zero fun p _ ↦ by
      rw [wedge_sum_right_pt]; exact Finset.sum_eq_zero fun q _ ↦ by
        split_ifs
        · rw [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right,
            stdBasisForm_wedge_eq_zero ![0, p.2] ![0, q.2] 0 0 rfl, smul_zero, smul_zero]
        · exact wedge_zero_right_pt _
        · exact wedge_zero_left_pt _
        · exact wedge_zero_left_pt _
private lemma pointwise_twoForm_eq_zero_of_e0_wedge_hodgeStar (F : Ω[2])
    (hvan : ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → F ![stdBasis7 i, stdBasis7 j] = 0)
    (hstar : (stdBasisForm ![0]).wedge
      (stdOrientation7.formHodgeStar (by simp : 2 + 5 = finrank ℝ V₇) F) = 0) : F = 0 := by
  have h0j (j : Fin 7) : F ![stdBasis7 0, stdBasis7 j] = 0 := by
    have hin := inner_stdBasisForm_eq_apply F ![0, j]
    rw [show stdBasis7 ∘ ![0, j] = ![stdBasis7 0, stdBasis7 j] by funext r; fin_cases r <;> rfl]
      at hin
    rw [← hin, alternatingFormInner_comm]
    have hw := stdOrientation7.wedge_formHodgeStar_apply (by simp : 2 + 5 = finrank ℝ V₇)
      (stdBasisForm ![0, j]) F stdBasis7
    rw [show stdOrientation7.volumeForm (stdBasis7 ∘ finCongr (by simp)) = 1 by
      simpa [_root_.Orientation.volumeFormL_apply] using
        stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm,
      mul_one] at hw
    rw [← hw, show stdBasisForm ![0, j] = -((stdBasisForm ![j]).wedge (stdBasisForm ![0])) by
      rw [show stdBasisForm ![0, j] = (stdBasisForm ![0]).wedge (stdBasisForm ![j]) by
        rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl]
      ext v; simpa [show (-1 : ℝ) ^ (1 * 1) = -1 by norm_num, neg_smul] using
        (stdBasisForm ![0]).wedge_comm (stdBasisForm ![j]) v,
      wedge_neg_left_pt, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.wedge_assoc,
      hstar, wedge_zero_right_pt]; simp
  rw [twoForm_eq_sum_stdBasisForm F]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
  by_cases h1 : p.1 = 0
  · rw [h1, h0j p.2, zero_smul]
  · rw [hvan p.1 p.2 h1 (by omega), zero_smul]

end PointwiseAlgebra

/-! ### Manifold vanishing theorems and Introduction Summary Theorem -/

section ManifoldVanishingTheorems

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
private lemma smoothForm_wedge_coe_apply {k l : ℕ} (α : SmoothForm I M ℝ k)
    (β : SmoothForm I M ℝ l) (x : M) : (SmoothForm.wedge α β).1 x = (α.1 x).wedge (β.1 x) := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ← ContinuousAlternatingMap.wedge_def]

/-- Every self-dual higher-order $U(1)$-instanton (`F ∧ F ∈ Λ⁴_{(2)}(M)`) on a $G_2$-manifold is
higher-order flat (`F ∧ F = 0`). -/
theorem isHigherOrderFlatInstanton_of_isSelfDualHigherOrderInstanton
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ)
    {F : SmoothForm I M ℝ 2} (hsd : IsSelfDualHigherOrderInstanton φ F) :
    IsHigherOrderFlatInstanton F := by
  obtain ⟨α, hα⟩ := (mem_lambdaFour2_iff φ _).1 ((isSelfDualHigherOrderInstanton_iff φ F).1 hsd)
  rw [isHigherOrderFlatInstanton_iff]; apply Subtype.ext; funext x
  obtain ⟨e, _, hfx⟩ := (isG2Form_def o x (φ.1 x)).1 ((isG2Structure_def o φ).1 hφ x)
  let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
  have hx := congrArg (fun η : SmoothForm I M ℝ 4 ↦ (η.1 x).compContinuousLinearMap eSL) hα.symm
  rw [smoothForm_wedge_coe_apply, smoothForm_wedge_coe_apply, hfx,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_comp_symm e] at hx
  rw [smoothForm_wedge_coe_apply, (compCLM_symm_comp e (F.1 x)).symm,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    (pointwise_selfDualHigherOrder_eq_zero _ _ hx).2]; ext v; rfl

/-- Connection-form specialization: every self-dual higher-order $U(1)$-instanton connection `B`
on a $G_2$-manifold is higher-order flat (`dB ∧ dB = 0`). -/
theorem theorem_th {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hsd : IsSelfDualHigherOrderInstanton φ (mextDerivₗ I 1 B)) :
    IsHigherOrderFlatInstanton (mextDerivₗ I 1 B) :=
  isHigherOrderFlatInstanton_of_isSelfDualHigherOrderInstanton hφ hsd

/-- On a $G_2$-manifold, a smooth $2$-form `F` is a self-dual higher-order instanton if and only
if it is higher-order flat (`F ∧ F = 0`). -/
theorem isSelfDualHigherOrderInstanton_iff_isHigherOrderFlatInstanton
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ)
    (F : SmoothForm I M ℝ 2) :
    IsSelfDualHigherOrderInstanton φ F ↔ IsHigherOrderFlatInstanton F :=
  ⟨isHigherOrderFlatInstanton_of_isSelfDualHigherOrderInstanton hφ, fun hflat ↦ by
    rw [isSelfDualHigherOrderInstanton_iff, (isHigherOrderFlatInstanton_iff F).1 hflat]
    exact (lambdaFour2 φ).zero_mem⟩

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma exists_g2Frame_oneForm_eq_smul_e0 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) {α : SmoothForm I M ℝ 1}
    {x : M} (hαx : α.1 x ≠ 0) :
    ∃ (e : TangentSpace I x ≃ₗᵢ[ℝ] V₇) (c : ℝ), c ≠ 0 ∧
      (let _ := o.fact_finrank_tangentSpace x
       _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7) ∧
      φ.1 x = paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap ∧
      (α.1 x).compContinuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap =
        c • stdBasisForm ![0] ∧
      (∀ h34 : 3 + 4 = 7, (SmoothForm.hodgeStar o h34 φ).1 x =
        paperStdG2DualForm.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) := by
  let αL : TangentSpace I x →L[ℝ] ℝ :=
    { toFun := fun v ↦ α.1 x ![v]
      map_add' := fun u v ↦ (α.1 x).toAlternatingMap.map_vecCons_add ![] u v
      map_smul' := fun c u ↦ (α.1 x).toAlternatingMap.map_vecCons_smul ![] c u
      cont := (α.1 x).cont.comp (continuous_pi fun i ↦ by fin_cases i; exact continuous_id) }
  have hαL_ne : αL ≠ 0 := fun h0 ↦ hαx <| by
    ext v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (v 0)) h0
  obtain ⟨e, c, _, he_or, he_φ, he_α, hc_iff⟩ := exists_g2Frame_covector_eq_smul_e0 hφ x αL
  refine ⟨e, c, fun hc0 ↦ hαL_ne (hc_iff.1 hc0), he_or, he_φ, ?_, ?_⟩
  · ext v; rw [show v = ![v 0] from funext fun r ↦ by fin_cases r; rfl,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, stdBasisForm_one_apply_vec,
      show e.symm.toLinearIsometry.toContinuousLinearMap ∘ ![v 0] = ![e.symm (v 0)] from
        funext fun r ↦ by fin_cases r; rfl]
    change αL (e.symm (v 0)) = c * (v 0).ofLp 0; rw [he_α, e.apply_symm_apply]
  · intro h34; let _ := o.fact_finrank_tangentSpace x
    rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, he_φ,
      formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he_or
        (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 3 + 4 = finrank ℝ V₇),
      paperStdG2DualForm_def]

/-- Sharp decomposable $3$-form non-membership theorem: on any $G_2$-manifold, if `α ∈ Ω¹(M)` and
`β ∈ Ω²(M)` satisfy `α ∧ β ∈ Λ³_{(1)}(M) ⊔ Λ³_{(2)}(M)`, then `α ∧ β = 0`. -/
theorem wedge_eq_zero_of_mem_lambdaThree1_sup_lambdaThree2
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ)
    {α : SmoothForm I M ℝ 1} {β : SmoothForm I M ℝ 2}
    (hmem : SmoothForm.wedge α β ∈ lambdaThree1 φ ⊔ lambdaThree2 o φ) :
    SmoothForm.wedge α β = 0 := by
  obtain ⟨γ₁, h₁, γ₂, h₂, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨f, rfl⟩ := (mem_lambdaThree1_iff φ γ₁).1 h₁
  obtain ⟨X, _, hX⟩ := (mem_lambdaThree2_iff o φ γ₂).1 h₂
  apply Subtype.ext; funext x
  by_cases hαx : α.1 x = 0
  · rw [smoothForm_wedge_coe_apply, hαx, wedge_zero_left_pt]; rfl
  · obtain ⟨e, c, hc_ne, _, he_φ, hα_pull, hdual_x⟩ := exists_g2Frame_oneForm_eq_smul_e0 hφ hαx
    let eL := e.toLinearIsometry.toContinuousLinearMap
    let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
    have hγ₂_pull : (γ₂.1 x).compContinuousLinearMap eSL =
        paperStdG2DualForm.curryLeft (e (X x)) := by
      ext w
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        show γ₂.1 x (eSL ∘ w) = (SmoothForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ).1 x
          (Matrix.vecCons (X x) (eSL ∘ w)) by rw [← hX, RoughForm.interior_apply],
        hdual_x, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply]
      congr 1; funext i; exact Fin.cases rfl (fun j ↦ e.apply_symm_apply (w j)) i
    have hsum_pull : ((SmoothForm.wedge α β).1 x).compContinuousLinearMap eSL =
        f x • paperStdG2Form + paperStdG2DualForm.curryLeft (e (X x)) := by
      have hx := congrArg (fun η : SmoothForm I M ℝ 3 ↦ (η.1 x).compContinuousLinearMap eSL) hsum
      rw [Submodule.coe_add, Pi.add_apply, compCLM_add, SmoothForm.coe_funSMulₗ, compCLM_smul,
        he_φ, compCLM_comp_symm e, hγ₂_pull] at hx; exact hx.symm
    have hα_wedge_sum :
        (c • stdBasisForm ![0]).wedge
          (f x • paperStdG2Form + paperStdG2DualForm.curryLeft (e (X x))) = 0 := by
      rw [← hα_pull, ← hsum_pull, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
        smoothForm_wedge_coe_apply, wedge_one_one_wedge_zero]; ext v; rfl
    rw [ContinuousAlternatingMap.wedge_smul_left] at hα_wedge_sum
    obtain ⟨hf0, hv0⟩ := pointwise_mkl_aligned (f x) (e (X x))
      ((smul_eq_zero.1 hα_wedge_sum).resolve_left hc_ne)
    have hpull0 : ((SmoothForm.wedge α β).1 x).compContinuousLinearMap eSL = 0 := by
      rw [hsum_pull, hf0, zero_smul, zero_add, hv0]; ext w
      change paperStdG2DualForm (Matrix.vecCons (0 : V₇) w) = 0
      simpa using paperStdG2DualForm.toAlternatingMap.map_vecCons_smul w (0 : ℝ) 0
    have hback := congrArg (fun η ↦ η.compContinuousLinearMap eL) hpull0
    rw [compCLM_symm_comp e] at hback; exact hback.trans (by ext v; rfl)

/-- For a closed $G_2$-structure (`dφ = 0`), a special higher-order instanton `B` satisfies
`(dB ∧ dB) ∧ φ = 0` (`d(B ∧ dB ∧ φ) = dB ∧ dB ∧ φ = 0`). -/
theorem mextDeriv_wedge_mextDeriv_wedge_eq_zero_of_isSpecialHigherOrderInstanton
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) :
    SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 B)) φ = 0 := by
  have hdφ : mextDerivₗ I 3 φ = 0 := ((isClosedG2Structure_def o φ).1 hφ).2
  have h1 := ((mem_lambdaThree3_iff o φ _).1 ((isSpecialHigherOrderInstanton_iff o φ B).1 hB)).1
  have hB_dB_φ : SmoothForm.wedge (SmoothForm.wedge B (mextDerivₗ I 1 B)) φ = 0 := by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.wedge_comm (SmoothForm.wedge B (mextDerivₗ I 1 B)) φ x v]
    change _ • (SmoothForm.wedge φ (SmoothForm.wedge B (mextDerivₗ I 1 B))).1 x _ = 0
    rw [h1]; simp
  have hd := congrArg (mextDerivₗ I ((1 + 2) + 3)) hB_dB_φ
  rw [map_zero, SmoothForm.mextDerivₗ_wedge] at hd
  simp only [hdφ, map_zero, smul_zero, add_zero] at hd
  have hd_BdB : mextDerivₗ I (1 + 2) (SmoothForm.wedge B (mextDerivₗ I 1 B)) =
      SmoothForm.wedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 B) := by
    rw [SmoothForm.mextDerivₗ_wedge, show mextDerivₗ I 2 (mextDerivₗ I 1 B) = 0 by
      apply Subtype.ext; simp]
    simp only [map_zero, smul_zero, add_zero]; apply Subtype.ext; funext x; ext v; simp
  rw [hd_BdB] at hd; apply Subtype.ext; funext x; ext v
  simpa [SmoothForm.cast_apply] using
    congrArg (fun η : SmoothForm I M ℝ ((1 + 2) + 3 + 1) ↦ η.1 x v) hd

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma dense_nonzero_union_interior_zero (B : SmoothForm I M ℝ 1) :
    Dense ({x : M | B.1 x ≠ 0} ∪ interior {x : M | B.1 x = 0}) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x; rw [mem_closure_iff]; intro U hU hxU
  by_cases hsub : U ⊆ {y : M | B.1 y = 0}
  · exact ⟨x, hxU, Or.inr (mem_interior.2 ⟨U, hsub, hU, hxU⟩)⟩
  · obtain ⟨y, hyU, hyne⟩ := Set.not_subset.1 hsub; exact ⟨y, hyU, Or.inl hyne⟩
omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mextDeriv_eq_zero_of_mem_interior_zero (B : SmoothForm I M ℝ 1) {x : M}
    (hx : x ∈ interior {y : M | B.1 y = 0}) : (mextDerivₗ I 1 B).1 x = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, B.1 y = (0 : RoughForm I M ℝ 1) y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy; exact interior_subset hy
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hev, mextDeriv_zero]; rfl
private lemma wedge_deg1_deg2_comm_assoc {k : ℕ} {c : ℝ} (hc : c ≠ 0)
    (F₀ : V₇ [⋀^Fin 2]→L[ℝ] ℝ) (η : V₇ [⋀^Fin k]→L[ℝ] ℝ)
    (h0 : η.wedge ((c • stdBasisForm ![0]).wedge F₀) = 0) :
    (stdBasisForm ![0]).wedge (F₀.wedge η) = 0 := by
  have h0' : (c • stdBasisForm ![0]).wedge (F₀.wedge η) = 0 := by
    ext v
    have h := ContinuousAlternatingMap.wedge_assoc (c • stdBasisForm ![0]) F₀ η
      (v ∘ Fin.cast (Nat.add_assoc 1 2 k))
    have hc' : (v ∘ Fin.cast (Nat.add_assoc 1 2 k)) ∘ Fin.cast (Nat.add_assoc 1 2 k).symm = v := rfl
    rw [hc'] at h; rw [← h, ((c • stdBasisForm ![0]).wedge F₀).wedge_comm η
      (v ∘ Fin.cast (Nat.add_assoc 1 2 k))]
    change _ • (η.wedge ((c • stdBasisForm ![0]).wedge F₀)) _ = 0; rw [h0]; simp
  rw [ContinuousAlternatingMap.wedge_smul_left] at h0'
  exact (smul_eq_zero.1 h0').resolve_left hc
private lemma pointwise_special_at_nonzero {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) {x : M} (hBx : B.1 x ≠ 0) :
    (SmoothForm.wedge B (mextDerivₗ I 1 B)).1 x = 0 ∧
      (SmoothForm.wedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 B)).1 x = 0 ∧
      ((SmoothForm.wedge B
          (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) (mextDerivₗ I 1 B))).1 x = 0 →
        (mextDerivₗ I 1 B).1 x = 0) := by
  have hB3 := (mem_lambdaThree3_iff o φ _).1 ((isSpecialHigherOrderInstanton_iff o φ B).1 hB)
  obtain ⟨e, c, hc_ne, he_or, he_φ, hB_pull, hdual_x⟩ :=
    exists_g2Frame_oneForm_eq_smul_e0 ((isClosedG2Structure_def o φ).1 hφ).1 hBx
  let eL := e.toLinearIsometry.toContinuousLinearMap
  let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
  let _ := o.fact_finrank_tangentSpace x
  set F₀ : V₇ [⋀^Fin 2]→L[ℝ] ℝ := ((mextDerivₗ I 1 B).1 x).compContinuousLinearMap eSL
  have hF_back : (mextDerivₗ I 1 B).1 x = F₀.compContinuousLinearMap eL :=
    (compCLM_symm_comp e _).symm
  have hB_back : B.1 x = (c • stdBasisForm ![0]).compContinuousLinearMap eL := by
    rw [← hB_pull, compCLM_symm_comp e]
  have hpullR {k l m : ℕ} {α : SmoothForm I M ℝ k} {β : SmoothForm I M ℝ l}
      {γ : SmoothForm I M ℝ m} {α₀ : V₇ [⋀^Fin k]→L[ℝ] ℝ} {β₀ : V₇ [⋀^Fin l]→L[ℝ] ℝ}
      {γ₀ : V₇ [⋀^Fin m]→L[ℝ] ℝ} (hα : α.1 x = α₀.compContinuousLinearMap eL)
      (hβ : β.1 x = β₀.compContinuousLinearMap eL) (hγ : γ.1 x = γ₀.compContinuousLinearMap eL)
      (hz : SmoothForm.wedge α (SmoothForm.wedge β γ) = 0) : α₀.wedge (β₀.wedge γ₀) = 0 := by
    have hx := congrArg (fun η : SmoothForm I M ℝ _ ↦ (η.1 x).compContinuousLinearMap eSL) hz
    rw [smoothForm_wedge_coe_apply, smoothForm_wedge_coe_apply, hα, hβ, hγ,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_comp_symm e] at hx
    exact hx.trans (by ext v; rfl)
  have h1 := wedge_deg1_deg2_comm_assoc hc_ne F₀ paperStdG2Form
    (hpullR he_φ hB_back hF_back hB3.1)
  have h2 := wedge_deg1_deg2_comm_assoc hc_ne F₀ paperStdG2DualForm
    (hpullR (hdual_x (by norm_num)) hB_back hF_back hB3.2)
  have h3 : (F₀.wedge F₀).wedge paperStdG2Form = 0 := by
    have hx := congrArg (fun η : SmoothForm I M ℝ 7 ↦ (η.1 x).compContinuousLinearMap eSL)
      (mextDeriv_wedge_mextDeriv_wedge_eq_zero_of_isSpecialHigherOrderInstanton hφ hB)
    rw [smoothForm_wedge_coe_apply, smoothForm_wedge_coe_apply, hF_back, he_φ,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_comp_symm e] at hx
    exact hx.trans (by ext v; rfl)
  obtain ⟨hvan, he0F, hFF0⟩ := pointwise_su3_twoForm_vanish F₀ h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [smoothForm_wedge_coe_apply, hB_back, hF_back,
      ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedge_smul_left, he0F, smul_zero]; ext v; rfl
  · rw [smoothForm_wedge_coe_apply, hF_back, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      hFF0]; ext v; rfl
  · intro hstar_x
    rw [smoothForm_wedge_coe_apply, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, hB_back,
      hF_back, formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he_or
        (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 2 + 5 = finrank ℝ V₇),
      ContinuousAlternatingMap.wedge_compContinuousLinearMap] at hstar_x
    have hpull := congrArg (fun η ↦ η.compContinuousLinearMap eSL) hstar_x
    rw [compCLM_comp_symm e, ContinuousAlternatingMap.wedge_smul_left] at hpull
    have hst0 : (stdBasisForm ![0]).wedge
        (stdOrientation7.formHodgeStar (by simp : 2 + 5 = finrank ℝ V₇) F₀) = 0 :=
      (smul_eq_zero.1 (hpull.trans (by ext v; rfl))).resolve_left hc_ne
    rw [hF_back, pointwise_twoForm_eq_zero_of_e0_wedge_hodgeStar F₀ hvan hst0]; ext v; rfl

/-- On any closed $G_2$-manifold, every special higher-order $U(1)$-instanton is trivial
(`B ∧ dB = 0`). -/
theorem isTrivialSpecialHigherOrderInstanton_of_isSpecialHigherOrderInstanton [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) : IsTrivialSpecialHigherOrderInstanton B := by
  rw [isTrivialSpecialHigherOrderInstanton_iff]
  refine SmoothBundleForm.eq_of_forall_mem_dense (dense_nonzero_union_interior_zero B) ?_
  rintro x (hx | hx)
  · exact (pointwise_special_at_nonzero hφ hB hx).1
  · rw [smoothForm_wedge_coe_apply, mextDeriv_eq_zero_of_mem_interior_zero B hx,
      wedge_zero_right_pt]; rfl

/-- On any closed $G_2$-manifold, every special higher-order $U(1)$-instanton is higher-order
flat (`dB ∧ dB = 0`). -/
theorem isHigherOrderFlatInstanton_of_isSpecialHigherOrderInstanton [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) :
    IsHigherOrderFlatInstanton (mextDerivₗ I 1 B) := by
  rw [isHigherOrderFlatInstanton_iff]
  refine SmoothBundleForm.eq_of_forall_mem_dense (dense_nonzero_union_interior_zero B) ?_
  rintro x (hx | hx)
  · exact (pointwise_special_at_nonzero hφ hB hx).2.1
  · rw [smoothForm_wedge_coe_apply, mextDeriv_eq_zero_of_mem_interior_zero B hx,
      wedge_zero_right_pt]; rfl

/-- On any closed $G_2$-manifold, every special higher-order $U(1)$-instanton is an
anti-self-dual higher-order $U(1)$-instanton (`dB ∧ dB ∈ Λ⁴_{(3)}(M)`). -/
theorem isAntiSelfDualHigherOrderInstanton_of_isSpecialHigherOrderInstanton [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) :
    IsAntiSelfDualHigherOrderInstanton o φ (mextDerivₗ I 1 B) := by
  rw [isAntiSelfDualHigherOrderInstanton_iff,
    (isHigherOrderFlatInstanton_iff _).1
      (isHigherOrderFlatInstanton_of_isSpecialHigherOrderInstanton hφ hB)]
  exact (lambdaFour3 o φ).zero_mem

/-- On any closed $G_2$-manifold, a special higher-order $U(1)$-instanton `B` satisfies
`dB = 0 ↔ B ∧ ⋆(dB) = 0`. -/
theorem mextDeriv_eq_zero_iff_wedge_hodgeStar_eq_zero_of_isSpecialHigherOrderInstanton [T2Space M]
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hB : IsSpecialHigherOrderInstanton o φ B) :
    mextDerivₗ I 1 B = 0 ↔
      SmoothForm.wedge B (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) (mextDerivₗ I 1 B)) =
        0 := by
  refine ⟨fun hd ↦ by rw [hd, map_zero, map_zero], fun hstar ↦ ?_⟩
  refine SmoothBundleForm.eq_of_forall_mem_dense (dense_nonzero_union_interior_zero B) ?_
  rintro x (hx | hx)
  · exact (pointwise_special_at_nonzero hφ hB hx).2.2
      (congrArg (fun η : SmoothForm I M ℝ 6 ↦ η.1 x) hstar)
  · exact mextDeriv_eq_zero_of_mem_interior_zero B hx

/-- Introduction Summary Theorem (`main.tex` L383–390): for a higher-order $U(1)$-instanton `B`
on a closed $G_2$-manifold `(M, o, φ)`, (1) self-duality, anti-self-duality, `dB = 0`, and
`dB ∧ φ = 0` are equivalent, (2) self-dual higher-order instantonity is equivalent to
higher-order flatness, and (3) if `B` is special then `dB = 0 ↔ B ∧ ⋆(dB) = 0`. -/
theorem intro_summary_theorem [T2Space M] {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsClosedG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hinst : IsHigherOrderInstanton o φ (mextDerivₗ I 1 B)) :
    ([IsSelfDualInstanton o φ (mextDerivₗ I 1 B), IsAntiSelfDualInstanton o φ (mextDerivₗ I 1 B),
      mextDerivₗ I 1 B = 0, SmoothForm.wedge (mextDerivₗ I 1 B) φ = 0].TFAE) ∧
    (IsSelfDualHigherOrderInstanton φ (mextDerivₗ I 1 B) ↔
      IsHigherOrderFlatInstanton (mextDerivₗ I 1 B)) ∧
    (IsSpecialHigherOrderInstanton o φ B →
      (mextDerivₗ I 1 B = 0 ↔ SmoothForm.wedge B
        (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) (mextDerivₗ I 1 B)) = 0)) :=
  ⟨corollary_mk_connection_tfae ((isClosedG2Structure_def o φ).1 hφ).1 hinst,
   isSelfDualHigherOrderInstanton_iff_isHigherOrderFlatInstanton
     ((isClosedG2Structure_def o φ).1 hφ).1 (mextDerivₗ I 1 B),
   fun hsp ↦ mextDeriv_eq_zero_iff_wedge_hodgeStar_eq_zero_of_isSpecialHigherOrderInstanton hφ hsp⟩

end ManifoldVanishingTheorems

/-! ### Flat $\mathbb{R}^7$ counterexample and explicit $1$-form example family -/

section FlatR7Examples

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

private lemma const_zero_eq {k : ℕ} :
    SmoothForm.const (0 : Ω[k]) = (0 : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ k) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.const_apply]
private lemma const_eq_zero_iff {k : ℕ} (α : Ω[k]) :
    SmoothForm.const α = (0 : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ k) ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, const_zero_eq]⟩
  ext v
  have hv := congrArg (fun η : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ k ↦
    η.1 0 (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := V₇) (0 : V₇)).symm (v i))) h
  rw [SmoothForm.const_apply] at hv
  have harg : (fun i : Fin k ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V₇)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : V₇)).symm (v i))) = v :=
    funext fun i ↦ by
      rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
  rwa [harg] at hv

/-- Counterexample to the literal wording of the decomposable $3$-form lemma: on flat
$\mathbb{R}^7$ with `stdFlatG2Form`, `α = dx⁰ ≠ 0` and `β = dx⁰ ∧ dx¹ ≠ 0` satisfy
`α ∧ β = 0 ∈ Λ³_{(1)}(ℝ⁷) ⊔ Λ³_{(2)}(ℝ⁷)`. -/
theorem counterexample_literal_lemma_mkl :
    ∃ (α : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 1) (β : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 2),
      α ≠ 0 ∧ β ≠ 0 ∧ SmoothForm.wedge α β ∈
        lambdaThree1 stdFlatG2Form ⊔ lambdaThree2 stdFlatOrientation7 stdFlatG2Form := by
  refine ⟨SmoothForm.const (stdBasisForm ![0]), SmoothForm.const (stdBasisForm ![0, 1]), ?_, ?_, ?_⟩
  · intro h0; have hv := congrArg (fun η : Ω[1] ↦ η ![stdBasis7 0]) ((const_eq_zero_iff _).1 h0)
    simp [stdBasisForm_one_apply_basis] at hv
  · intro h0
    have hv := congrArg (fun η : Ω[2] ↦ η ![stdBasis7 0, stdBasis7 1]) ((const_eq_zero_iff _).1 h0)
    change stdBasisForm ![0, 1] ![stdBasis7 0, stdBasis7 1] = 0 at hv
    rw [stdBasisForm_apply_two, show det2Int 0 1 0 1 = 1 by decide] at hv; norm_num at hv
  · rw [show SmoothForm.wedge (SmoothForm.const (stdBasisForm ![0]))
        (SmoothForm.const (stdBasisForm ![0, 1])) = 0 by
      apply Subtype.ext; funext x; ext v
      rw [smoothForm_wedge_coe_apply, SmoothForm.const_toRoughForm, SmoothForm.const_toRoughForm,
        ContinuousAlternatingMap.wedge_compContinuousLinearMap,
        stdBasisForm_wedge_eq_zero ![0] ![0, 1] 0 0 rfl]; rfl]
    exact (lambdaThree1 stdFlatG2Form ⊔ lambdaThree2 stdFlatOrientation7 stdFlatG2Form).zero_mem

/-- Coordinate projection `x ↦ x.ofLp i` on `V₇ = EuclideanSpace ℝ (Fin 7)` as a smooth function. -/
def coordFun7 (i : Fin 7) : C^∞⟮𝓘(ℝ, V₇), V₇; ℝ⟯ :=
  ⟨⇑(EuclideanSpace.proj (𝕜 := ℝ) i), (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff⟩

private def flatIso7 (x : V₇) : TangentSpace 𝓘(ℝ, V₇) x ≃ₗᵢ[ℝ] V₇ where
  toLinearEquiv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := V₇) x).toLinearEquiv
  norm_map' v := by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl

private lemma flatIso7_map_orientation (x : V₇) :
    let _ := stdFlatOrientation7.fact_finrank_tangentSpace x
    _root_.Orientation.map (Fin 7) (flatIso7 x).toLinearEquiv
      (stdFlatOrientation7.orientationAt x) = stdOrientation7 := by
  let _ := stdFlatOrientation7.fact_finrank_tangentSpace x
  rw [stdFlatOrientation7_def, Manifold.Orientation.orientationAt_model]
  change _root_.Orientation.map (Fin 7) (LinearEquiv.refl ℝ V₇) stdOrientation7 = stdOrientation7
  simp only [_root_.Orientation.map_refl, Equiv.refl_apply]

private lemma mextDeriv_coordFun7_const (i j : Fin 7) :
    mextDerivₗ 𝓘(ℝ, V₇) 1
        (SmoothForm.funSMulₗ (coordFun7 i) (SmoothForm.const (stdBasisForm ![j]))) =
      SmoothForm.const (stdBasisForm ![i, j]) := by
  apply Subtype.ext; funext x; ext v
  rw [show v = ![v 0, v 1] from funext fun r ↦ by fin_cases r <;> rfl,
    mextDerivₗ_apply, SmoothForm.coe_funSMulₗ,
    mextDeriv_fun_smul_apply (((coordFun7 i).contMDiff.contMDiffAt).mdifferentiableAt (by simp))
      ((SmoothForm.const (stdBasisForm ![j])).mdifferentiableAt x),
    congrArg (fun η : RoughForm 𝓘(ℝ, V₇) V₇ ℝ 2 ↦ η x ![v 0, v 1])
      ((SmoothForm.isClosed_def _).1 (SmoothForm.isClosed_const (stdBasisForm ![j])))]
  change _ + _ * (0 : ℝ) = _; rw [mul_zero, add_zero]
  have hmf (w : TangentSpace 𝓘(ℝ, V₇) x) :
      (d% (fun y : V₇ ↦ coordFun7 i y) x) w = (NormedSpace.fromTangentSpace x w).ofLp i := by
    have hfun : (fun y : V₇ ↦ coordFun7 i y) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) := rfl
    rw [hfun, TauCeti.mvfderiv_eq_fderiv_apply, (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; rfl
  have hw : stdBasisForm ![i, j] = (stdBasisForm ![i]).wedge (stdBasisForm ![j]) := by
    rw [stdBasisForm_wedge]; congr 1; funext r; fin_cases r <;> rfl
  have hfl' : (fun r : Fin 2 ↦ NormedSpace.fromTangentSpace x (![v 0, v 1] r)) =
      ![NormedSpace.fromTangentSpace x (v 0), NormedSpace.fromTangentSpace x (v 1)] := by
    funext r; fin_cases r <;> rfl
  have hfl0 : (fun r : Fin 1 ↦ NormedSpace.fromTangentSpace x (![v 0] r)) =
      ![NormedSpace.fromTangentSpace x (v 0)] := by funext r; fin_cases r; rfl
  have hfl1 : (fun r : Fin 1 ↦ NormedSpace.fromTangentSpace x (![v 1] r)) =
      ![NormedSpace.fromTangentSpace x (v 1)] := by funext r; fin_cases r; rfl
  rw [hmf, hmf, SmoothForm.const_apply, SmoothForm.const_apply, SmoothForm.const_apply, hw, hfl',
    ContinuousAlternatingMap.wedge_apply_one_one, hfl0, hfl1]
  simp only [stdBasisForm_one_apply_vec]
private lemma const_wedge_const {k l : ℕ} (α : Ω[k]) (β : Ω[l]) :
    SmoothForm.wedge (SmoothForm.const α) (SmoothForm.const β) = SmoothForm.const (α.wedge β) := by
  apply Subtype.ext; funext x; ext v
  rw [smoothForm_wedge_coe_apply, SmoothForm.const_toRoughForm, SmoothForm.const_toRoughForm,
    SmoothForm.const_toRoughForm, ContinuousAlternatingMap.wedge_compContinuousLinearMap]
private lemma funSMul_wedge_const {k l : ℕ} (f : C^∞⟮𝓘(ℝ, V₇), V₇; ℝ⟯) (α : Ω[k]) (β : Ω[l]) :
    SmoothForm.wedge (SmoothForm.funSMulₗ f (SmoothForm.const α)) (SmoothForm.const β) =
      SmoothForm.funSMulₗ f (SmoothForm.const (α.wedge β)) := by
  apply Subtype.ext; funext x; ext v
  rw [smoothForm_wedge_coe_apply, SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
    SmoothForm.const_toRoughForm, SmoothForm.const_toRoughForm, SmoothForm.const_toRoughForm,
    ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap]
private lemma const_add_const {k : ℕ} (α β : Ω[k]) :
    SmoothForm.const α + SmoothForm.const β = SmoothForm.const (α + β) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.const_apply]
private lemma smul_const {k : ℕ} (c : ℝ) (α : Ω[k]) :
    c • SmoothForm.const α = SmoothForm.const (c • α) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.const_apply]
private lemma funSMul_const_add {k : ℕ} (f : C^∞⟮𝓘(ℝ, V₇), V₇; ℝ⟯) (α β : Ω[k]) :
    SmoothForm.funSMulₗ f (SmoothForm.const (α + β)) =
      SmoothForm.funSMulₗ f (SmoothForm.const α) + SmoothForm.funSMulₗ f (SmoothForm.const β) := by
  rw [← const_add_const, map_add]
private lemma funSMul_const_smul {k : ℕ} (f : C^∞⟮𝓘(ℝ, V₇), V₇; ℝ⟯) (c : ℝ) (α : Ω[k]) :
    SmoothForm.funSMulₗ f (SmoothForm.const (c • α)) =
      c • SmoothForm.funSMulₗ f (SmoothForm.const α) := by rw [← smul_const, map_smul]
private lemma hodgeStar_flatModel_const {k l : ℕ} (hkl : k + l = 7) (α : Ω[k]) :
    SmoothForm.hodgeStar stdFlatOrientation7 hkl (SmoothForm.const α) =
      SmoothForm.const
        (stdOrientation7.formHodgeStar (by rw [finrank_euclideanSpace_fin]; exact hkl) α) := by
  apply Subtype.ext; funext x; let _ := stdFlatOrientation7.fact_finrank_tangentSpace x
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, SmoothForm.const_toRoughForm,
    SmoothForm.const_toRoughForm]
  have hh := formHodgeStar_compLinearIsometryEquiv (stdFlatOrientation7.orientationAt x)
    stdOrientation7 (flatIso7 x) (flatIso7_map_orientation x)
    (by rw [stdFlatOrientation7.finrank_tangentSpace_eq]; exact hkl)
    (by rw [finrank_euclideanSpace_fin]; exact hkl) α
  rwa [show (flatIso7 x).toLinearIsometry.toContinuousLinearMap =
    (NormedSpace.fromTangentSpace x).toContinuousLinearMap by ext v; rfl] at hh

/-- Explicit $1$-form family (`B = x^2 dx^3 + a x^4 dx^5 + b x^6 dx^7`, `0`-indexed
`x₁ dx² + a x₃ dx⁴ + b x₅ dx⁶`) on flat $\mathbb{R}^7$. -/
def exampleForm (a b : ℝ) : SmoothForm 𝓘(ℝ, V₇) V₇ ℝ 1 :=
  SmoothForm.funSMulₗ (coordFun7 1) (SmoothForm.const (stdBasisForm ![2])) +
    a • SmoothForm.funSMulₗ (coordFun7 3) (SmoothForm.const (stdBasisForm ![4])) +
    b • SmoothForm.funSMulₗ (coordFun7 5) (SmoothForm.const (stdBasisForm ![6]))

/-- Constant pointwise curvature $2$-form `e^{12} + a e^{34} + b e^{56}` of `exampleForm a b`. -/
def exampleCurvaturePt (a b : ℝ) : Ω[2] :=
  stdBasisForm ![1, 2] + a • stdBasisForm ![3, 4] + b • stdBasisForm ![5, 6]

/-- The exterior derivative of `exampleForm a b` is `e^{12} + a e^{34} + b e^{56}`. -/
theorem mextDeriv_exampleForm (a b : ℝ) :
    mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b) = SmoothForm.const (exampleCurvaturePt a b) := by
  simp only [exampleForm, exampleCurvaturePt, map_add, map_smul, mextDeriv_coordFun7_const,
    const_add_const, smul_const]

/-- The curvature `dB` of `exampleForm a b` is nonzero for all `a, b : ℝ`. -/
theorem mextDeriv_exampleForm_ne_zero (a b : ℝ) :
    mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b) ≠ 0 := by
  intro h0; rw [mextDeriv_exampleForm, const_eq_zero_iff] at h0
  have hv := congrArg (fun η : Ω[2] ↦ η ![stdBasis7 1, stdBasis7 2]) h0
  simp only [exampleCurvaturePt, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdBasisForm_apply_two] at hv
  rw [show det2Int 1 2 1 2 = 1 by decide, show det2Int 3 4 1 2 = 0 by decide,
    show det2Int 5 6 1 2 = 0 by decide] at hv; norm_num at hv

/-- Identity 1: `B ∧ dB = a(x₁ e^{234} + x₃ e^{124}) + b(x₅ e^{126} + x₁ e^{256}) +
ab(x₃ e^{456} + x₅ e^{346})`. -/
theorem exampleForm_wedge_dB (a b : ℝ) :
    SmoothForm.wedge (exampleForm a b) (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) =
      a • (SmoothForm.funSMulₗ (coordFun7 1) (SmoothForm.const (stdBasisForm ![2, 3, 4])) +
          SmoothForm.funSMulₗ (coordFun7 3) (SmoothForm.const (stdBasisForm ![1, 2, 4]))) +
        b • (SmoothForm.funSMulₗ (coordFun7 5) (SmoothForm.const (stdBasisForm ![1, 2, 6])) +
          SmoothForm.funSMulₗ (coordFun7 1) (SmoothForm.const (stdBasisForm ![2, 5, 6]))) +
        (a * b) • (SmoothForm.funSMulₗ (coordFun7 3) (SmoothForm.const (stdBasisForm ![4, 5, 6])) +
          SmoothForm.funSMulₗ (coordFun7 5) (SmoothForm.const (stdBasisForm ![3, 4, 6]))) := by
  rw [mextDeriv_exampleForm]
  simp only [exampleForm, exampleCurvaturePt, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, funSMul_wedge_const, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_right,
    wedgeBasisZero ![2] ![1, 2], wedgeBasisZero ![4] ![3, 4], wedgeBasisZero ![6] ![5, 6],
    wedgeBasisEq ![2] ![3, 4] ![2, 3, 4] 1, wedgeBasisEq ![2] ![5, 6] ![2, 5, 6] 1,
    wedgeBasisEq ![4] ![1, 2] ![1, 2, 4] 1, wedgeBasisEq ![4] ![5, 6] ![4, 5, 6] 1,
    wedgeBasisEq ![6] ![1, 2] ![1, 2, 6] 1, wedgeBasisEq ![6] ![3, 4] ![3, 4, 6] 1,
    Int.cast_one, one_smul, smul_zero, add_zero, zero_add, funSMul_const_add, funSMul_const_smul]
  module

/-- Identity 2: `dB ∧ dB = 2a e^{1234} + 2b e^{1256} + 2ab e^{3456}`. -/
theorem dB_wedge_dB_exampleForm (a b : ℝ) :
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
        (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) =
      SmoothForm.const
        ((2 * a) • stdBasisForm ![1, 2, 3, 4] + (2 * b) • stdBasisForm ![1, 2, 5, 6] +
          (2 * a * b) • stdBasisForm ![3, 4, 5, 6]) := by
  rw [mextDeriv_exampleForm, const_wedge_const]; congr 1
  simp only [exampleCurvaturePt, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right,
    wedgeBasisZero ![1, 2] ![1, 2], wedgeBasisZero ![3, 4] ![3, 4], wedgeBasisZero ![5, 6] ![5, 6],
    wedgeBasisEq ![1, 2] ![3, 4] ![1, 2, 3, 4] 1, wedgeBasisEq ![3, 4] ![1, 2] ![1, 2, 3, 4] 1,
    wedgeBasisEq ![1, 2] ![5, 6] ![1, 2, 5, 6] 1, wedgeBasisEq ![5, 6] ![1, 2] ![1, 2, 5, 6] 1,
    wedgeBasisEq ![3, 4] ![5, 6] ![3, 4, 5, 6] 1, wedgeBasisEq ![5, 6] ![3, 4] ![3, 4, 5, 6] 1,
    Int.cast_one, one_smul, smul_zero, add_zero, zero_add]
  module

/-- Identity 3: `dB ∧ φ₀ = (1 + a) e^{01234} + (b - 1) e^{01256} + (b - a) e^{03456}`. -/
theorem dB_wedge_phi_exampleForm (a b : ℝ) :
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) stdFlatG2Form =
      SmoothForm.const
        ((1 + a) • stdBasisForm ![0, 1, 2, 3, 4] + (b - 1) • stdBasisForm ![0, 1, 2, 5, 6] +
          (b - a) • stdBasisForm ![0, 3, 4, 5, 6]) := by
  rw [mextDeriv_exampleForm, stdFlatG2Form_def, const_wedge_const, paperStdG2Form_eq_sum]; congr 1
  simp only [exampleCurvaturePt, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left,
    wedgeLinPair phiTerms phiSigns ![1, 2] 1 4 ![0, 1, 2, 3, 4] ![0, 1, 2, 5, 6] 1 1,
    wedgeLinPair phiTerms phiSigns ![3, 4] 0 4 ![0, 1, 2, 3, 4] ![0, 3, 4, 5, 6] 1 1,
    wedgeLinPair phiTerms phiSigns ![5, 6] 0 1 ![0, 1, 2, 5, 6] ![0, 3, 4, 5, 6] 1 1]
  simp only [phiSigns]; module

/-- `dB ∧ φ₀ ≠ 0` for all `a, b : ℝ`. -/
theorem dB_wedge_phi_exampleForm_ne_zero (a b : ℝ) :
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) stdFlatG2Form ≠ 0 := by
  intro h0; rw [dB_wedge_phi_exampleForm, const_eq_zero_iff] at h0
  have hcoeff (u : Fin 2 → Fin 7) (v₅ : Fin 5 → Fin 7) (c : ℝ)
      (h1 : (stdBasisForm v₅).wedge (stdBasisForm u) = (1 : ℝ) • stdBasisForm (id : Fin 7 → Fin 7))
      (hc : c • (stdBasisForm v₅).wedge (stdBasisForm u) = 0) : c = 0 := by
    have hv := congrArg (fun η : Ω[7] ↦ η stdBasis7) hc
    rw [h1, one_smul] at hv; change c * stdBasisForm (id : Fin 7 → Fin 7) stdBasis7 = 0 at hv
    rw [stdBasisForm_id_seven, mul_one] at hv; exact hv
  have h56 : 1 + a = 0 := hcoeff ![5, 6] ![0, 1, 2, 3, 4] (1 + a)
    (by simpa using wedgeBasisEq ![0, 1, 2, 3, 4] ![5, 6] (id : Fin 7 → Fin 7) 1) <| by
    simpa [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
      wedge_zero_left_pt, wedgeBasisZero ![0, 1, 2, 5, 6] ![5, 6],
      wedgeBasisZero ![0, 3, 4, 5, 6] ![5, 6]] using
      congrArg (fun η : Ω[5] ↦ η.wedge (stdBasisForm ![5, 6])) h0
  have h34 : b - 1 = 0 := hcoeff ![3, 4] ![0, 1, 2, 5, 6] (b - 1)
    (by simpa using wedgeBasisEq ![0, 1, 2, 5, 6] ![3, 4] (id : Fin 7 → Fin 7) 1) <| by
    simpa [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
      wedge_zero_left_pt, wedgeBasisZero ![0, 1, 2, 3, 4] ![3, 4],
      wedgeBasisZero ![0, 3, 4, 5, 6] ![3, 4]] using
      congrArg (fun η : Ω[5] ↦ η.wedge (stdBasisForm ![3, 4])) h0
  have h12 : b - a = 0 := hcoeff ![1, 2] ![0, 3, 4, 5, 6] (b - a)
    (by simpa using wedgeBasisEq ![0, 3, 4, 5, 6] ![1, 2] (id : Fin 7 → Fin 7) 1) <| by
    simpa [ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
      wedge_zero_left_pt, wedgeBasisZero ![0, 1, 2, 3, 4] ![1, 2],
      wedgeBasisZero ![0, 1, 2, 5, 6] ![1, 2]] using
      congrArg (fun η : Ω[5] ↦ η.wedge (stdBasisForm ![1, 2])) h0
  linarith

/-- Identity 4: `dB ∧ ⋆φ₀ = (1 + a - b) e^{123456}`. -/
theorem dB_wedge_dualPhi_exampleForm (a b : ℝ) :
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
        (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 3 + 4 = 7)
          stdFlatG2Form) =
      SmoothForm.const ((1 + a - b) • stdBasisForm ![1, 2, 3, 4, 5, 6]) := by
  rw [mextDeriv_exampleForm, stdFlatG2Form_def, hodgeStar_flatModel_const,
    ← paperStdG2DualForm_def, const_wedge_const, paperStdG2DualForm_eq_sum]; congr 1
  simp only [exampleCurvaturePt, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left,
    wedgeLinSingle dualPhiTerms dualPhiSigns ![1, 2] 0 ![1, 2, 3, 4, 5, 6] 1,
    wedgeLinSingle dualPhiTerms dualPhiSigns ![3, 4] 1 ![1, 2, 3, 4, 5, 6] 1,
    wedgeLinSingle dualPhiTerms dualPhiSigns ![5, 6] 2 ![1, 2, 3, 4, 5, 6] 1]
  simp only [dualPhiSigns]; module

/-- Identity 5: `B ∧ dB ∧ φ₀ = -(b - a) x₁ e^{023456} - a(b - 1) x₃ e^{012456} -
b(1 + a) x₅ e^{012346}`. -/
theorem B_wedge_dB_wedge_phi_exampleForm (a b : ℝ) :
    SmoothForm.wedge
        (SmoothForm.wedge (exampleForm a b) (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)))
        stdFlatG2Form =
      (-(b - a)) • SmoothForm.funSMulₗ (coordFun7 1)
          (SmoothForm.const (stdBasisForm ![0, 2, 3, 4, 5, 6])) -
        (a * (b - 1)) • SmoothForm.funSMulₗ (coordFun7 3)
          (SmoothForm.const (stdBasisForm ![0, 1, 2, 4, 5, 6])) -
        (b * (1 + a)) • SmoothForm.funSMulₗ (coordFun7 5)
          (SmoothForm.const (stdBasisForm ![0, 1, 2, 3, 4, 6])) := by
  rw [exampleForm_wedge_dB, stdFlatG2Form_def, paperStdG2Form_eq_sum]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, funSMul_wedge_const,
    wedgeLinSingle phiTerms phiSigns ![2, 3, 4] 4 ![0, 2, 3, 4, 5, 6] (-1),
    wedgeLinSingle phiTerms phiSigns ![1, 2, 4] 4 ![0, 1, 2, 4, 5, 6] (-1),
    wedgeLinSingle phiTerms phiSigns ![1, 2, 6] 1 ![0, 1, 2, 3, 4, 6] (-1),
    wedgeLinSingle phiTerms phiSigns ![2, 5, 6] 1 ![0, 2, 3, 4, 5, 6] (-1),
    wedgeLinSingle phiTerms phiSigns ![4, 5, 6] 0 ![0, 1, 2, 4, 5, 6] (-1),
    wedgeLinSingle phiTerms phiSigns ![3, 4, 6] 0 ![0, 1, 2, 3, 4, 6] (-1), funSMul_const_smul]
  simp only [phiSigns]; module

/-- Identity 6: `dB ∧ dB ∧ φ₀ = 2(-a + b + ab) vol` on flat $\mathbb{R}^7$. -/
theorem dB_wedge_dB_wedge_phi_exampleForm (a b : ℝ) :
    SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
        (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))) stdFlatG2Form =
      SmoothForm.const ((2 * (-a + b + a * b)) • stdVol7) := by
  rw [dB_wedge_dB_exampleForm, stdFlatG2Form_def, const_wedge_const, paperStdG2Form_eq_sum]
  congr 1; simp only [ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left,
    wedgeLinSingle phiTerms phiSigns ![1, 2, 3, 4] 4 (id : Fin 7 → Fin 7) 1,
    wedgeLinSingle phiTerms phiSigns ![1, 2, 5, 6] 1 (id : Fin 7 → Fin 7) 1,
    wedgeLinSingle phiTerms phiSigns ![3, 4, 5, 6] 0 (id : Fin 7 → Fin 7) 1]
  rw [stdBasisForm_id_eq_stdVol7]; simp only [phiSigns]; module

/-- Discrepancy witness for the missing factor of `2` in `dB ∧ dB ∧ φ₀`: at `(a, b) = (0, 1)`,
`(dB ∧ dB ∧ φ₀)(e₀, …, e₆) = 2 ≠ 1 = -a + b + ab`. -/
theorem dB_wedge_dB_wedge_phi_exampleForm_factor_two_discrepancy :
    (SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm 0 1))
        (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm 0 1))) stdFlatG2Form).1 0
      (fun i ↦ (NormedSpace.fromTangentSpace (0 : V₇)).symm (stdBasis7 i)) = 2 ∧
    (2 : ℝ) ≠ (-(0 : ℝ) + 1 + 0 * 1) := by
  refine ⟨?_, by norm_num⟩
  rw [dB_wedge_dB_wedge_phi_exampleForm, SmoothForm.const_apply]
  simp only [NormedSpace.fromTangentSpace_symm_apply]
  change (2 * (-(0 : ℝ) + 1 + 0 * 1)) * stdVol7 stdBasis7 = 2
  rw [stdVol7_def, stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm]
  norm_num

/-- Identity 7 (first part): `(B ∧ dB) ∧ ⋆φ₀ = 0` for all `a, b : ℝ`. -/
theorem B_wedge_dB_wedge_dualPhi_exampleForm (a b : ℝ) :
    SmoothForm.wedge (SmoothForm.wedge (exampleForm a b) (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)))
        (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 3 + 4 = 7)
          stdFlatG2Form) = 0 := by
  rw [exampleForm_wedge_dB, stdFlatG2Form_def, hodgeStar_flatModel_const,
    ← paperStdG2DualForm_def, paperStdG2DualForm_eq_sum]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, funSMul_wedge_const,
    wedgeLinZero dualPhiTerms dualPhiSigns ![2, 3, 4],
    wedgeLinZero dualPhiTerms dualPhiSigns ![1, 2, 4],
    wedgeLinZero dualPhiTerms dualPhiSigns ![1, 2, 6],
    wedgeLinZero dualPhiTerms dualPhiSigns ![2, 5, 6],
    wedgeLinZero dualPhiTerms dualPhiSigns ![4, 5, 6],
    wedgeLinZero dualPhiTerms dualPhiSigns ![3, 4, 6],
    const_zero_eq, map_zero, add_zero, smul_zero]

/-- Identity 7 (second part): `⋆(dB ∧ dB) ∧ φ₀ = 0` for all `a, b : ℝ`. -/
theorem hodgeStar_dB_wedge_dB_wedge_phi_exampleForm (a b : ℝ) :
    SmoothForm.wedge (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 4 + 3 = 7)
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
          (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)))) stdFlatG2Form = 0 := by
  rw [dB_wedge_dB_exampleForm, hodgeStar_flatModel_const, stdFlatG2Form_def, const_wedge_const,
    paperStdG2Form_eq_sum]
  have hs (u : Fin 4 → Fin 7) (v : Fin 3 → Fin 7)
      (hinj : ∀ i j : Fin 7, Fin.append u v i = Fin.append u v j → i = j := by decide)
      (h1 : permInvSignN (Fin.append u v ∘ Fin.cast rfl) = 1 := by decide) :
      stdOrientation7.formHodgeStar (by rw [finrank_euclideanSpace_fin]) (stdBasisForm u) =
        stdBasisForm v := by
    rw [formHodgeStar_stdBasisForm_of_inj (by rfl : 4 + 3 = 7) u v hinj, h1]; simp
  simp only [map_add, map_smul, hs ![1, 2, 3, 4] ![0, 5, 6], hs ![1, 2, 5, 6] ![0, 3, 4],
    hs ![3, 4, 5, 6] ![0, 1, 2], ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left, wedgeLinZero phiTerms phiSigns ![0, 5, 6],
    wedgeLinZero phiTerms phiSigns ![0, 3, 4], wedgeLinZero phiTerms phiSigns ![0, 1, 2],
    smul_zero, add_zero, const_zero_eq]

/-- Example bullet 1: `exampleForm a b` is an anti-self-dual $U(1)$-instanton iff `b - a = 1`. -/
theorem exampleForm_isAntiSelfDualInstanton_iff (a b : ℝ) :
    IsAntiSelfDualInstanton stdFlatOrientation7 stdFlatG2Form
      (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) ↔ b - a = 1 := by
  rw [isAntiSelfDualInstanton_iff, mem_lambdaTwo2_iff_wedge_dual isG2Structure_stdFlatG2Form,
    dB_wedge_dualPhi_exampleForm, const_eq_zero_iff]
  refine ⟨fun hpt ↦ ?_, fun h ↦ by rw [show 1 + a - b = 0 by linarith, zero_smul]⟩
  have hw := congrArg (fun η : Ω[6] ↦ ((stdBasisForm ![0]).wedge η) stdBasis7) hpt
  rw [ContinuousAlternatingMap.wedge_smul_right, wedge_zero_right_pt,
    wedgeBasisEq ![0] ![1, 2, 3, 4, 5, 6] (id : Fin 7 → Fin 7) 1, Int.cast_one, one_smul] at hw
  change (1 + a - b) * stdBasisForm (id : Fin 7 → Fin 7) stdBasis7 = 0 at hw
  rw [stdBasisForm_id_seven, mul_one] at hw; linarith

/-- Example bullet 2: `exampleForm a b` is an anti-self-dual higher-order $U(1)$-instanton iff
`-a + b + a * b = 0`. -/
theorem exampleForm_isAntiSelfDualHigherOrderInstanton_iff (a b : ℝ) :
    IsAntiSelfDualHigherOrderInstanton stdFlatOrientation7 stdFlatG2Form
      (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) ↔ -a + b + a * b = 0 := by
  rw [isAntiSelfDualHigherOrderInstanton_iff, mem_lambdaFour3_iff]
  have hstar_comm : SmoothForm.wedge stdFlatG2Form
      (SmoothForm.hodgeStar stdFlatOrientation7 (by norm_num : 4 + 3 = 7)
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
          (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)))) = 0 := by
    apply Subtype.ext; funext x; ext v; rw [SmoothForm.wedge_comm]
    change _ • (SmoothForm.wedge _ stdFlatG2Form).1 x _ = 0
    rw [hodgeStar_dB_wedge_dB_wedge_phi_exampleForm]; simp
  have hphi_comm : SmoothForm.wedge stdFlatG2Form
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
        (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))) =
      SmoothForm.wedge (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
          (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))) stdFlatG2Form := by
    apply Subtype.ext; funext x; ext v
    simpa [show (-1 : ℝ) ^ (3 * 4) = 1 by norm_num] using SmoothForm.wedge_comm stdFlatG2Form
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))
        (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))) x v
  simp only [hstar_comm, and_true]
  rw [hphi_comm, dB_wedge_dB_wedge_phi_exampleForm, const_eq_zero_iff]
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, mul_zero, zero_smul]⟩
  have hv := congrArg (fun η : Ω[7] ↦ η stdBasis7) h0
  change (2 * (-a + b + a * b)) * stdVol7 stdBasis7 = 0 at hv
  rw [stdVol7_def, stdOrientation7.volumeFormL_apply_orthonormal stdBasis7
    stdOrientation7_def.symm, mul_one] at hv; linarith

/-- Example bullet 3: `exampleForm a b` cannot be simultaneously an anti-self-dual $U(1)$-instanton
and an anti-self-dual higher-order $U(1)$-instanton on flat $\mathbb{R}^7$ (since `dB ≠ 0`). -/
theorem exampleForm_not_both_asd_and_higherOrder (a b : ℝ) :
    ¬ (IsAntiSelfDualInstanton stdFlatOrientation7 stdFlatG2Form
          (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) ∧
        IsAntiSelfDualHigherOrderInstanton stdFlatOrientation7 stdFlatG2Form
          (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b))) := by
  rintro ⟨hasd, hho⟩
  have hinst : IsHigherOrderInstanton stdFlatOrientation7 stdFlatG2Form
      (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)) :=
    (isHigherOrderInstanton_def _ _ _).2
      (Submodule.mem_sup_right ((isAntiSelfDualHigherOrderInstanton_iff _ _ _).1 hho))
  exact mextDeriv_exampleForm_ne_zero a b
    (((corollary_mk_connection_tfae isG2Structure_stdFlatG2Form hinst).out 2 3).1 hasd)

/-- Example bullet 4: for `exampleForm a b` on flat $\mathbb{R}^7$, being a special higher-order
$U(1)$-instanton, satisfying `a = 0 ∧ b = 0`, being higher-order flat (`dB ∧ dB = 0`), and being
a trivial special higher-order instanton (`B ∧ dB = 0`) are all equivalent. -/
theorem exampleForm_special_tfae (a b : ℝ) :
    [IsSpecialHigherOrderInstanton stdFlatOrientation7 stdFlatG2Form (exampleForm a b),
     a = 0 ∧ b = 0,
     IsHigherOrderFlatInstanton (mextDerivₗ 𝓘(ℝ, V₇) 1 (exampleForm a b)),
     IsTrivialSpecialHigherOrderInstanton (exampleForm a b)].TFAE := by
  tfae_have 1 → 3 :=
    isHigherOrderFlatInstanton_of_isSpecialHigherOrderInstanton
      isClosedG2Structure_stdFlatG2Form
  tfae_have 3 → 2 := fun hflat ↦ by
    rw [isHigherOrderFlatInstanton_iff, dB_wedge_dB_exampleForm, const_eq_zero_iff] at hflat
    have hev (i j k l : Fin 7) (c1 c2 c3 : ℤ)
        (hc : det4Int 1 2 3 4 i j k l = c1 ∧ det4Int 1 2 5 6 i j k l = c2 ∧
          det4Int 3 4 5 6 i j k l = c3 := by decide) :
        2 * a * (c1 : ℝ) + 2 * b * (c2 : ℝ) + 2 * a * b * (c3 : ℝ) = 0 := by
      have h := congrArg (fun η : Ω[4] ↦ η ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l])
        hflat
      change ((2 * a) • stdBasisForm ![1, 2, 3, 4] + (2 * b) • stdBasisForm ![1, 2, 5, 6] +
        (2 * a * b) • stdBasisForm ![3, 4, 5, 6])
          ![stdBasis7 i, stdBasis7 j, stdBasis7 k, stdBasis7 l] = 0 at h
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, stdBasisForm_apply_four, hc.1, hc.2.1, hc.2.2] at h; exact h
    have ha := hev 1 2 3 4 1 0 0; have hb := hev 1 2 5 6 0 1 0
    norm_num at ha hb; exact ⟨ha, hb⟩
  tfae_have 2 → 4 := by
    rintro ⟨rfl, rfl⟩; rw [isTrivialSpecialHigherOrderInstanton_iff, exampleForm_wedge_dB]; simp
  tfae_have 4 → 1 := fun htriv ↦ by
    rw [isSpecialHigherOrderInstanton_iff, (isTrivialSpecialHigherOrderInstanton_iff _).1 htriv]
    exact (lambdaThree3 stdFlatOrientation7 stdFlatG2Form).zero_mem
  tfae_finish

end FlatR7Examples

end Papers.arxiv_2102_05578
end
end
