module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05019.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of Cutting Planes and Facelike Stabbing Planes

This module formalizes Section 3.1 (`ConversionToLinSP.tex`) and Theorem 1 (`thm:main`,
`intro.tex:152-153`) of `arXiv:2102.05019`:

## Main results

* `isFarkasRefutation_iff_polyOfSystem_eq_empty`: Farkas refutability characterizes empty
  polyhedra.
* `pathlike_query_isCGCut`, `isCGCut_imp_pathlike_query`: correspondence between pathlike
  Stabbing Planes queries and Chvátal–Gomory cuts (`lem:cg-cut`, `ConversionToLinSP.tex:21-29`).
* `primitive_cg_cut_counterexample`: counterexample showing that pathlike SP queries need not be
  *primitive* (`gcd = 1`) CG cuts (`definitions.tex:25` vs `ConversionToLinSP.tex:21-29`).
* `cp_to_pathlikeSP`, `pathlikeSP_to_cp`: polynomial equivalence of Cutting Planes and Pathlike
  Stabbing Planes (`lem:pathsp-cp`, `ConversionToLinSP.tex:31-59`).
* `schrijver_cut_lifting`: lifting CG cuts from faces to the ambient polyhedron (`lem:shrijver`,
  `ConversionToLinSP.tex:60-90`).
* `facelikeSP_to_pathlikeSP`: size-preserving conversion from Facelike SP to Pathlike SP
  (`lem:SPtopSP`, `ConversionToLinSP.tex:116-143`).
* `cp_equiv_facelikeSP`, `cp_equiv_facelikeSP_cnf`: Cutting Planes and Facelike Stabbing Planes
  polynomially simulate each other (`thm:main`, `intro.tex:152-153`).
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Finset Matrix

/-! ### Matrix Representation and Farkas Equivalence -/

/-- Matrix `A` with rows `-Γ[j].coeff` so that `x ∈ polyOfSystem Γ ↔ A *ᵥ x ≤ b`. -/
private def sysMatrix {n : ℕ} (Γ : List (Ineq (Fin n))) : Matrix (Fin Γ.length) (Fin n) ℝ :=
  Matrix.of fun j i => -(Γ[j].coeff i : ℝ)

/-- Right-hand side `b` with entries `-Γ[j].bound`. -/
private def sysRhs {n : ℕ} (Γ : List (Ineq (Fin n))) : Fin Γ.length → ℝ :=
  fun j => -(Γ[j].bound : ℝ)

private theorem mem_polyOfSystem_iff_mulVec_le {n : ℕ} (Γ : List (Ineq (Fin n)))
    (x : Fin n → ℝ) :
    x ∈ polyOfSystem Γ ↔ sysMatrix Γ *ᵥ x ≤ sysRhs Γ := by
  constructor
  · intro hx j
    have hj := hx Γ[j] (List.getElem_mem j.isLt)
    simp only [sysMatrix, sysRhs, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
      neg_le_neg_iff]
    exact hj
  · intro hx I hI
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hI
    have h := hx ⟨j, hj⟩
    simp only [sysMatrix, sysRhs, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
      neg_le_neg_iff] at h
    exact h

/-- A finite integer linear system has a Farkas refutation if and only if its polyhedron is
empty. -/
theorem isFarkasRefutation_iff_polyOfSystem_eq_empty {n : ℕ} (Γ : List (Ineq (Fin n))) :
    IsFarkasRefutation Γ ↔ polyOfSystem Γ = ∅ := by
  refine ⟨polyOfSystem_eq_empty_of_isFarkasRefutation, fun hempty => ?_⟩
  have hno : ¬ ∃ x : Fin n → ℝ, sysMatrix Γ *ᵥ x ≤ sysRhs Γ := by
    rintro ⟨x, hx⟩
    have hxmem : x ∈ polyOfSystem Γ := (mem_polyOfSystem_iff_mulVec_le Γ x).2 hx
    rw [hempty] at hxmem
    exact hxmem
  obtain ⟨y, hy, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff (sysMatrix Γ) (sysRhs Γ)).1 hno
  refine isFarkasRefutation_of_pos (w := y) (fun j => hy j) (fun i => ?_) ?_
  · have hi := congr_fun hyA i
    simp only [vecMul, dotProduct, sysMatrix, of_apply, mul_neg, Finset.sum_neg_distrib,
      Pi.zero_apply, neg_eq_zero] at hi
    exact hi
  · simp only [dotProduct, sysRhs, mul_neg, Finset.sum_neg_distrib, neg_lt_zero] at hyb
    exact hyb

/-! ### Support-Size Bound and Small Integer Farkas Certificates -/

private theorem card_support_le_of_basic {m k : Type*} [Fintype m] [Fintype k]
    {A : Matrix m k ℝ} {y : k → ℝ}
    (hmin : ∀ w : k → ℝ, (∀ j, y j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0) :
    (Finset.univ.filter fun j => y j ≠ 0).card ≤ Fintype.card m := by
  classical
  set S : Finset k := Finset.univ.filter fun j => y j ≠ 0
  let f : (S → ℝ) →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun v => A *ᵥ fun j => if h : j ∈ S then v ⟨j, h⟩ else 0
      map_add' := fun v₁ v₂ => by
        rw [← mulVec_add]
        congr 1
        funext j
        by_cases h : j ∈ S <;> simp [h]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, ← mulVec_smul]
        congr 1
        funext j
        by_cases h : j ∈ S <;> simp [h] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let w : k → ℝ := fun j => if h : j ∈ S then v ⟨j, h⟩ else 0
    have hw0 : ∀ j, y j = 0 → w j = 0 := fun j hj => by
      have : j ∉ S := by simp [S, hj]
      simp [w, this]
    have hw : w = 0 := hmin w hw0 hv
    funext ⟨j, hj⟩
    have := congr_fun hw j
    simpa [w, hj] using this
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hfin
  exact hfin

/-- Every Farkas refutation in `ℝ^n` can be compressed to an integer nonnegative combination of
at most `n + 1` inequalities yielding `0 ≥ d` with `d > 0`. -/
private theorem exists_small_int_farkas {n : ℕ} {Γ : List (Ineq (Fin n))}
    (h : IsFarkasRefutation Γ) :
    ∃ (S : Finset (Fin Γ.length)) (p : Fin Γ.length → ℕ) (d : ℕ),
      S.card ≤ n + 1 ∧ 0 < d ∧ (∀ j ∈ S, 0 < p j) ∧
      (∑ j ∈ S, p j • Γ[j]) = ⟨0, (d : ℤ)⟩ := by
  classical
  obtain ⟨w, hw, hcoeff, hbound⟩ := h
  let M : Matrix (Fin n ⊕ Unit) (Fin Γ.length) ℤ :=
    Matrix.of fun r j => Sum.elim (fun i => Γ[j].coeff i) (fun _ => Γ[j].bound) r
  let e : Fin n ⊕ Unit → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hMw : M.map (Int.cast : ℤ → ℝ) *ᵥ w = fun r => (e r : ℝ) := by
    funext r
    rcases r with i | ⟨⟩
    · simp only [M, e, mulVec, dotProduct, map_apply, of_apply, Sum.elim_inl, Int.cast_zero]
      rw [← hcoeff i]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp only [M, e, mulVec, dotProduct, map_apply, of_apply, Sum.elim_inr, Int.cast_one]
      rw [← hbound]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨y, hy, hMy, -, hymin⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero (fun j => hw j) hMw
  set S₀ : Finset (Fin Γ.length) := Finset.univ.filter fun j => y j ≠ 0
  have hS₀card : S₀.card ≤ n + 1 := by
    have := card_support_le_of_basic hymin
    simpa [Fintype.card_sum] using this
  let Ms : Matrix (Fin n ⊕ Unit) S₀ ℤ := Matrix.of fun r j => M r j.1
  let ys : S₀ → ℝ := fun j => y j.1
  have hMs_ys : Ms.map (Int.cast : ℤ → ℝ) *ᵥ ys = fun r => (e r : ℝ) := by
    funext r
    have hr := congr_fun hMy r
    rw [← hr]
    simp only [Ms, ys, mulVec, dotProduct, map_apply, of_apply]
    have hcoe : (∑ i : S₀, (M r i.1 : ℝ) * y i.1) = ∑ j ∈ S₀, (M r j : ℝ) * y j :=
      Finset.sum_attach S₀ (fun j => (M r j : ℝ) * y j)
    rw [hcoe]
    refine Finset.sum_subset (Finset.subset_univ S₀) fun j _ hj => ?_
    have hy0 : y j = 0 := by simpa [S₀] using hj
    simp [hy0]
  let B : ℕ := 1 + Finset.univ.sup fun r : Fin n ⊕ Unit =>
    Finset.univ.sup fun j : S₀ => (Ms r j).natAbs
  have hMsB : ∀ r j, |Ms r j| ≤ (B : ℤ) := fun r j => by
    have h1 : (Ms r j).natAbs ≤ Finset.univ.sup fun j' : S₀ => (Ms r j').natAbs :=
      Finset.le_sup (f := fun j' : S₀ => (Ms r j').natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun j' : S₀ => (Ms r j').natAbs) ≤
        Finset.univ.sup fun r' : Fin n ⊕ Unit =>
          Finset.univ.sup fun j' : S₀ => (Ms r' j').natAbs :=
      Finset.le_sup (f := fun r' : Fin n ⊕ Unit =>
        Finset.univ.sup fun j' : S₀ => (Ms r' j').natAbs) (Finset.mem_univ r)
    have h3 : (Ms r j).natAbs ≤ B := le_trans (le_trans h1 h2) (Nat.le_add_left _ 1)
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.2 h3
  have heB : ∀ r, |e r| ≤ (B : ℤ) := fun r => by
    rcases r with i | ⟨⟩
    · simp only [e, Sum.elim_inl, abs_zero]
      exact Int.natCast_nonneg B
    · simp only [e, Sum.elim_inr, abs_one]
      exact_mod_cast Nat.le_add_right 1 _
  obtain ⟨d, q, hd, hq, hMq, -, -⟩ :=
    Matrix.exists_int_nonneg_mulVec_eq hMsB heB (fun j => hy j.1) hMs_ys
  let p : Fin Γ.length → ℕ := fun j => if h : j ∈ S₀ then (q ⟨j, h⟩).toNat else 0
  let S : Finset (Fin Γ.length) := S₀.filter fun j => 0 < p j
  refine ⟨S, p, d.toNat, (Finset.card_filter_le _ _).trans hS₀card,
    by omega, fun j hj => (Finset.mem_filter.1 hj).2, ?_⟩
  have hp_eq : ∀ j : S₀, (p j.1 : ℤ) = q j := fun j => by
    simp only [p, j.2, ↓reduceDIte]
    exact Int.toNat_of_nonneg (hq j)
  ext i
  · have hsum_coeff : (∑ j ∈ S, p j • Γ[j]).coeff i = ∑ j ∈ S, (p j : ℤ) * Γ[j].coeff i := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Ineq.coeff_add, Finsupp.add_apply,
          Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, ih]
    rw [hsum_coeff, Finsupp.zero_apply]
    have hzero : ∑ j ∈ S, (p j : ℤ) * Γ[j].coeff i = ∑ j ∈ S₀, (p j : ℤ) * Γ[j].coeff i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjS₀ hjS => ?_
      have hp0 : p j = 0 := by
        simp only [S, Finset.mem_filter, hjS₀, true_and, not_lt, Nat.le_zero] at hjS
        exact hjS
      simp [hp0]
    rw [hzero, ← Finset.sum_attach S₀ (fun j => (p j : ℤ) * Γ[j].coeff i)]
    have hi := congr_fun hMq (.inl i)
    simp only [Ms, M, e, mulVec, dotProduct, of_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      mul_zero] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp_eq j, mul_comm]
  · simp only [Ineq.bound_sum, Ineq.bound_nsmul, nsmul_eq_mul]
    have hzero : ∑ j ∈ S, (p j : ℤ) * Γ[j].bound = ∑ j ∈ S₀, (p j : ℤ) * Γ[j].bound := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjS₀ hjS => ?_
      have hp0 : p j = 0 := by
        simp only [S, Finset.mem_filter, hjS₀, true_and, not_lt, Nat.le_zero] at hjS
        exact hjS
      simp [hp0]
    rw [hzero, ← Finset.sum_attach S₀ (fun j => (p j : ℤ) * Γ[j].bound)]
    have hb := congr_fun hMq (.inr ())
    simp only [Ms, M, e, mulVec, dotProduct, of_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      mul_one] at hb
    rw [Int.toNat_of_nonneg hd.le, ← hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp_eq j, mul_comm]

/-! ### Cutting Planes Derivations of Positive Combinations and Farkas Refutations -/

private theorem cpDerivableInSize_mono {n s t : ℕ} {Γ : List (Ineq (Fin n))} {I : Ineq (Fin n)}
    (h : CPDerivableInSize Γ I s) (hst : s ≤ t) : CPDerivableInSize Γ I t := by
  obtain ⟨ls, hls, hI, hlen⟩ := h
  exact ⟨ls, hls, hI, hlen.trans hst⟩

private theorem cpDerivableInSize_add {n s t : ℕ} {Γ : List (Ineq (Fin n))} {I J : Ineq (Fin n)}
    (hI : CPDerivableInSize Γ I s) (hJ : CPDerivableInSize Γ J t) :
    CPDerivableInSize Γ (I + J) (s + t + 1) := by
  obtain ⟨ls₁, h₁, hI₁, hl₁⟩ := hI
  obtain ⟨ls₂, h₂, hJ₂, hl₂⟩ := hJ
  refine ⟨(I + J) :: (ls₁ ++ ls₂),
    (h₁.append h₂).add (List.mem_append_left _ hI₁) (List.mem_append_right _ hJ₂),
    List.mem_cons_self, ?_⟩
  simp only [List.length_cons, List.length_append]
  omega

private theorem cpDerivableInSize_smul {n s : ℕ} {Γ : List (Ineq (Fin n))} {I : Ineq (Fin n)}
    (hI : CPDerivableInSize Γ I s) (c : ℕ) (hc : 0 < c) :
    CPDerivableInSize Γ (c • I) (s + 1) := by
  obtain ⟨ls, h, hI, hl⟩ := hI
  exact ⟨(c • I) :: ls, h.smul c hc hI, List.mem_cons_self, by simp; omega⟩

private theorem cpDerivableInSize_div {n s : ℕ} {Γ : List (Ineq (Fin n))} {I : Ineq (Fin n)}
    (hI : CPDerivableInSize Γ I s) (c : ℕ) (hc : 0 < c)
    (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v) :
    CPDerivableInSize Γ (I.div c) (s + 1) := by
  obtain ⟨ls, h, hI, hl⟩ := hI
  exact ⟨I.div c :: ls, h.div c hc hdvd hI, List.mem_cons_self, by simp; omega⟩

private theorem cpDerivableInSize_sum_smul {n : ℕ} {Γ : List (Ineq (Fin n))}
    {S : Finset (Fin Γ.length)} (hS : S.Nonempty) (p : Fin Γ.length → ℕ)
    (hp : ∀ j ∈ S, 0 < p j) :
    CPDerivableInSize Γ (∑ j ∈ S, p j • Γ[j]) (3 * S.card) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.sum_singleton, Finset.card_singleton]
    have hhyp : CPDerivableInSize Γ Γ[a] 1 :=
      ⟨[Γ[a]], IsCPProof.nil.hyp (List.getElem_mem a.isLt), List.mem_singleton_self _, le_rfl⟩
    exact cpDerivableInSize_mono
      (cpDerivableInSize_smul hhyp (p a) (hp a (Finset.mem_singleton_self a))) (by omega)
  | cons a u ha hu ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    have ha_der : CPDerivableInSize Γ (p a • Γ[a]) 2 :=
      cpDerivableInSize_smul
        ⟨[Γ[a]], IsCPProof.nil.hyp (List.getElem_mem a.isLt), List.mem_singleton_self _, le_rfl⟩
        (p a) (hp a (Finset.mem_cons_self a u))
    have hu_der := ih (fun j hj => hp j (Finset.mem_cons_of_mem hj))
    exact cpDerivableInSize_mono (cpDerivableInSize_add ha_der hu_der) (by omega)

/-- Any Farkas-refutable system in `ℝ^n` has a Cutting Planes refutation of size at most
`3 * n + 4`. -/
theorem cpRefutableInSize_of_isFarkasRefutation {n : ℕ} {Γ : List (Ineq (Fin n))}
    (h : IsFarkasRefutation Γ) : CPRefutableInSize Γ (3 * n + 4) := by
  obtain ⟨S, p, d, hScard, hd, hp, hsum⟩ := exists_small_int_farkas h
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    have hb := congrArg Ineq.bound hsum
    simp only [Ineq.bound_zero] at hb
    omega
  have hder := cpDerivableInSize_sum_smul hSne p hp
  rw [hsum] at hder
  have hdiv := cpDerivableInSize_div hder d hd (fun _ => dvd_zero _)
  have hcontra : (⟨0, (d : ℤ)⟩ : Ineq (Fin n)).div d = Ineq.contra := by
    have hdZ : (0 : ℤ) < d := Int.natCast_pos.2 hd
    ext v
    · simp [Ineq.div]
    · simp only [Ineq.bound_div, Ineq.bound_contra]
      rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self hdZ.ne', neg_neg]
  rw [hcontra] at hdiv
  exact cpDerivableInSize_mono hdiv (by omega)

private theorem isCPProof_replay {n : ℕ} {Γ : List (Ineq (Fin n))} {J : Ineq (Fin n)}
    {ls₁ ls₂ : List (Ineq (Fin n))}
    (h₁ : IsCPProof Γ ls₁) (hJ : J ∈ ls₁) (h₂ : IsCPProof (J :: Γ) ls₂) :
    ∃ ls', IsCPProof Γ (ls' ++ ls₁) ∧ (∀ I ∈ ls₂, I ∈ ls' ++ ls₁) ∧
      ls'.length ≤ ls₂.length := by
  induction h₂ with
  | nil => exact ⟨[], h₁, by simp, le_rfl⟩
  | @hyp ls I _ hI ih =>
    obtain ⟨ls', h', hmem, hlen⟩ := ih
    rcases List.mem_cons.1 hI with rfl | hIΓ
    · exact ⟨ls', h', fun K hK => by
        rcases List.mem_cons.1 hK with rfl | hK
        · exact List.mem_append_right _ hJ
        · exact hmem K hK, hlen.trans (Nat.le_succ _)⟩
    · exact ⟨I :: ls', h'.hyp hIΓ, fun K hK => by
        rcases List.mem_cons.1 hK with rfl | hK
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem K hK), by simp; omega⟩
  | @add ls I K _ hI hK ih =>
    obtain ⟨ls', h', hmem, hlen⟩ := ih
    exact ⟨(I + K) :: ls', h'.add (hmem I hI) (hmem K hK), fun M hM => by
      rcases List.mem_cons.1 hM with rfl | hM
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem M hM), by simp; omega⟩
  | @smul ls I _ c hc hI ih =>
    obtain ⟨ls', h', hmem, hlen⟩ := ih
    exact ⟨(c • I) :: ls', h'.smul c hc (hmem I hI), fun M hM => by
      rcases List.mem_cons.1 hM with rfl | hM
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem M hM), by simp; omega⟩
  | @div ls I _ c hc hdvd hI ih =>
    obtain ⟨ls', h', hmem, hlen⟩ := ih
    exact ⟨I.div c :: ls', h'.div c hc hdvd (hmem I hI), fun M hM => by
      rcases List.mem_cons.1 hM with rfl | hM
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem M hM), by simp; omega⟩

private theorem cpRefutableInSize_comp_cons {n s₁ s₂ : ℕ} {Γ : List (Ineq (Fin n))}
    {J : Ineq (Fin n)} (h₁ : CPDerivableInSize Γ J s₁) (h₂ : CPRefutableInSize (J :: Γ) s₂) :
    CPRefutableInSize Γ (s₁ + s₂) := by
  obtain ⟨ls₁, hp₁, hJ, hl₁⟩ := h₁
  obtain ⟨ls₂, hp₂, hc₂, hl₂⟩ := h₂
  obtain ⟨ls', hp', hmem', hl'⟩ := isCPProof_replay hp₁ hJ hp₂
  exact ⟨ls' ++ ls₁, hp', hmem' _ hc₂, by simp only [List.length_append]; omega⟩

/-! ### Lemma `lem:cg-cut` and Primitive CG Cut Counterexample -/

/-- **Lemma `lem:cg-cut` (`ConversionToLinSP.tex:21-29`), forward direction**: if `q` is a
pathlike query at a polyhedron `P = polyOfSystem Γ` with empty left branch
`P ∩ {a·x ≤ b - 1} = ∅`, then `q` is a Chvátal–Gomory cut for `P`. -/
theorem pathlike_query_isCGCut {n : ℕ} (Γ : List (Ineq (Fin n))) (q : Ineq (Fin n))
    (hempty : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) = ∅) :
    IsCGCut (polyOfSystem Γ) q := by
  by_cases hP : (polyOfSystem Γ).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hP
    have hlt : ∀ x ∈ polyOfSystem Γ, (q.bound : ℝ) - 1 < evalReal q x := by
      intro x hx
      by_contra hle
      push Not at hle
      have hxneg : x ∈ halfspaceOfIneq (intNeg q) := (holdsReal_intNeg_iff q x).2 hle
      have : x ∈ (∅ : Set (Fin n → ℝ)) := hempty ▸ ⟨hx, hxneg⟩
      exact this
    let c : Fin n → ℝ := fun i => -(q.coeff i : ℝ)
    have hbdd : BddAbove ((c ⬝ᵥ ·) '' {x | sysMatrix Γ *ᵥ x ≤ sysRhs Γ}) := by
      refine ⟨1 - (q.bound : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hxP : x ∈ polyOfSystem Γ := (mem_polyOfSystem_iff_mulVec_le Γ x).2 hx
      have hgt := hlt x hxP
      have hdot : c ⬝ᵥ x = -evalReal q x := by
        simp [c, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
      linarith
    obtain ⟨x_opt, y, hx_opt, hy, hyA, hxy⟩ := Matrix.exists_dual_eq_of_bddAbove
      (sysMatrix Γ) (sysRhs Γ) c ⟨x₀, (mem_polyOfSystem_iff_mulVec_le Γ x₀).1 hx₀⟩ hbdd
    have hx_opt_P : x_opt ∈ polyOfSystem Γ := (mem_polyOfSystem_iff_mulVec_le Γ x_opt).2 hx_opt
    set m : ℝ := evalReal q x_opt
    have hm_gt : (q.bound : ℝ) - 1 < m := hlt x_opt hx_opt_P
    have hm_le : ∀ x ∈ polyOfSystem Γ, m ≤ evalReal q x := by
      intro x hx
      have hweak := Matrix.dotProduct_le_dotProduct_of_mulVec_le
        ((mem_polyOfSystem_iff_mulVec_le Γ x).1 hx) hy hyA
      rw [hxy] at hweak
      have h1 : c ⬝ᵥ x = -evalReal q x := by
        simp [c, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
      have h2 : c ⬝ᵥ x_opt = -m := by
        simp [c, m, dotProduct, evalReal_eq_sum, neg_mul, Finset.sum_neg_distrib]
      linarith
    refine ⟨min m (q.bound : ℝ), fun x hx => (min_le_left _ _).trans (hm_le x hx), ?_⟩
    symm
    rw [Int.ceil_eq_iff]
    exact ⟨lt_min hm_gt (by linarith), min_le_right _ _⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hP
    refine ⟨(q.bound : ℝ), fun x hx => by rw [hP] at hx; exact hx.elim, ?_⟩
    simp

/-- **Lemma `lem:cg-cut` (`ConversionToLinSP.tex:21-29`), converse direction**: every
Chvátal–Gomory cut for `P` defines a pathlike query at `P` with empty left branch. -/
theorem isCGCut_imp_empty_intNeg {n : ℕ} {P : Set (Fin n → ℝ)} {q : Ineq (Fin n)}
    (h : IsCGCut P q) : P ∩ halfspaceOfIneq (intNeg q) = ∅ := by
  obtain ⟨β, hval, hceil⟩ := h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hneg
  have h1 : β ≤ evalReal q x := hval x hx
  have h2 : evalReal q x ≤ (q.bound : ℝ) - 1 := (holdsReal_intNeg_iff q x).1 hneg
  have h3 : (q.bound : ℝ) - 1 < β := by
    have := (Int.ceil_eq_iff.1 hceil.symm).1
    exact_mod_cast this
  linarith

/-- Every Chvátal–Gomory cut for `P` is a pathlike query at `P`. -/
theorem isCGCut_imp_pathlike_query {n : ℕ} {P : Set (Fin n → ℝ)} {q : Ineq (Fin n)}
    (h : IsCGCut P q) : SPTree.IsPathlikeQuery P q :=
  Or.inl (isCGCut_imp_empty_intNeg h)

/-- Symmetric form of `lem:cg-cut`: a pathlike query at `P = polyOfSystem Γ` has either `q` or
`intNeg q` as a Chvátal–Gomory cut for `P`. -/
theorem pathlike_query_iff_isCGCut {n : ℕ} (Γ : List (Ineq (Fin n))) (q : Ineq (Fin n)) :
    SPTree.IsPathlikeQuery (polyOfSystem Γ) q ↔
      IsCGCut (polyOfSystem Γ) q ∨ IsCGCut (polyOfSystem Γ) (intNeg q) := by
  constructor
  · rintro (hL | hR)
    · exact Or.inl (pathlike_query_isCGCut Γ q hL)
    · exact Or.inr (pathlike_query_isCGCut Γ (intNeg q) (by rwa [intNeg_intNeg]))
  · rintro (hL | hR)
    · exact Or.inl (isCGCut_imp_empty_intNeg hL)
    · refine Or.inr ?_
      have := isCGCut_imp_empty_intNeg hR
      rwa [intNeg_intNeg] at this

/-- **Counterexample to primitive CG cut phrasing (`definitions.tex:25` vs
`ConversionToLinSP.tex:21-29`)**: On `P = [1/4, 3/4] ⊆ ℝ¹`, the query `q : 2x ≥ 1` is pathlike
(`P ∩ {2x ≤ 0} = ∅`) and strictly refines `P` (`P ∩ {2x ≥ 1} = [1/2, 3/4]`), yet `q` is not a
primitive (`gcd = 1`) CG cut, and no primitive CG cut cuts out the same subset of `P`. -/
theorem primitive_cg_cut_counterexample :
    ∃ (Γ : List (Ineq (Fin 1))) (q : Ineq (Fin 1)),
      SPTree.IsPathlikeQuery (polyOfSystem Γ) q ∧
      polyOfSystem Γ ∩ halfspaceOfIneq q ≠ polyOfSystem Γ ∧
      (polyOfSystem Γ ∩ halfspaceOfIneq q).Nonempty ∧
      ¬ IsPrimitiveCGCut (polyOfSystem Γ) q ∧
      ∀ I : Ineq (Fin 1), IsPrimitiveCGCut (polyOfSystem Γ) I →
        polyOfSystem Γ ∩ halfspaceOfIneq I ≠ polyOfSystem Γ ∩ halfspaceOfIneq q := by
  let Γ : List (Ineq (Fin 1)) := [⟨Finsupp.single 0 4, 1⟩, ⟨Finsupp.single 0 (-4), -3⟩]
  let q : Ineq (Fin 1) := ⟨Finsupp.single 0 2, 1⟩
  have hmemΓ : ∀ x : Fin 1 → ℝ, x ∈ polyOfSystem Γ ↔ (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4 := by
    intro x
    simp only [mem_polyOfSystem, Γ, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, holdsReal_iff, evalReal_eq_sum, Fin.sum_univ_one,
      Finsupp.single_eq_same,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    constructor <;> intro h <;> constructor <;> linarith
  have hq_iff : ∀ x : Fin 1 → ℝ, x ∈ halfspaceOfIneq q ↔ (1 / 2 : ℝ) ≤ x 0 := by
    intro x
    simp only [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum, q, Fin.sum_univ_one,
      Finsupp.single_eq_same, Int.cast_ofNat, Int.cast_one]
    constructor <;> intro h <;> linarith
  refine ⟨Γ, q, ?_, ?_, ?_, ?_, ?_⟩
  · left
    ext x
    simp only [Set.mem_inter_iff, hmemΓ, mem_halfspaceOfIneq, holdsReal_intNeg_iff,
      evalReal_eq_sum, q, Fin.sum_univ_one, Finsupp.single_eq_same, Int.cast_ofNat, Int.cast_one,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, h2⟩
    linarith
  · intro heq
    have hpt : (fun _ : Fin 1 => (1 / 4 : ℝ)) ∈ polyOfSystem Γ := (hmemΓ _).2 (by norm_num)
    rw [← heq] at hpt
    have hqpt := (hq_iff _).1 hpt.2
    norm_num at hqpt
  · refine ⟨fun _ => (1 / 2 : ℝ), (hmemΓ _).2 (by norm_num), (hq_iff _).2 (by norm_num)⟩
  · rintro ⟨_, hgcd⟩
    simp [q] at hgcd
  · intro I ⟨⟨β, hval, hceil⟩, hgcd⟩ heq
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.gcd_singleton] at hgcd
    have habs : (I.coeff 0).natAbs = 1 := by simpa using hgcd
    have h12 : (fun _ : Fin 1 => (1 / 2 : ℝ)) ∈ polyOfSystem Γ ∩ halfspaceOfIneq I := by
      rw [heq]
      exact ⟨(hmemΓ _).2 (by norm_num), (hq_iff _).2 (by norm_num)⟩
    have h14 : (fun _ : Fin 1 => (1 / 4 : ℝ)) ∉ polyOfSystem Γ ∩ halfspaceOfIneq I := by
      rw [heq]
      rintro ⟨_, h⟩
      have := (hq_iff _).1 h
      norm_num at this
    have hI12 : (I.bound : ℝ) ≤ (I.coeff 0 : ℝ) * (1 / 2 : ℝ) := by
      simpa [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum] using h12.2
    have hI14 : (I.coeff 0 : ℝ) * (1 / 4 : ℝ) < (I.bound : ℝ) := by
      have hnot : ¬ HoldsReal I (fun _ => (1 / 4 : ℝ)) := fun h =>
        h14 ⟨(hmemΓ _).2 (by norm_num), h⟩
      simpa [holdsReal_iff, evalReal_eq_sum] using not_le.1 hnot
    rcases Int.natAbs_eq_iff.1 habs with hc | hc
    · rw [hc] at hI12 hI14
      have hb1 : (I.bound : ℝ) ≤ 1 / 2 := by linarith
      have hb2 : (1 / 4 : ℝ) < (I.bound : ℝ) := by linarith
      have hb_le : I.bound ≤ 0 := by
        by_contra hgt
        have : (1 : ℤ) ≤ I.bound := by omega
        have : (1 : ℝ) ≤ (I.bound : ℝ) := by exact_mod_cast this
        linarith
      have hb_ge : 1 ≤ I.bound := by
        by_contra hlt
        have : I.bound ≤ 0 := by omega
        have : (I.bound : ℝ) ≤ 0 := by exact_mod_cast this
        linarith
      omega
    · rw [hc] at hI12 hI14
      linarith

/-! ### Lemma `lem:pathsp-cp`: Equivalence of Cutting Planes and Pathlike SP -/

private theorem isFarkasRefutation_intNeg_of_cpStep {n : ℕ} {Γ : List (Ineq (Fin n))}
    {I : Ineq (Fin n)} (hstep : (I ∈ Γ) ∨ (∃ J ∈ Γ, ∃ K ∈ Γ, I = J + K) ∨
      (∃ c : ℕ, 0 < c ∧ ∃ J ∈ Γ, I = c • J) ∨
      (∃ c : ℕ, 0 < c ∧ ∃ J ∈ Γ, (∀ v, (c : ℤ) ∣ J.coeff v) ∧ I = J.div c)) :
    IsFarkasRefutation (intNeg I :: Γ) := by
  rw [isFarkasRefutation_iff_polyOfSystem_eq_empty]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hneg : evalReal I x ≤ (I.bound : ℝ) - 1 :=
    (holdsReal_intNeg_iff I x).1 (hx (intNeg I) List.mem_cons_self)
  have hΓ : ∀ J ∈ Γ, HoldsReal J x := fun J hJ => hx J (List.mem_cons_of_mem _ hJ)
  rcases hstep with hI | ⟨J, hJ, K, hK, rfl⟩ | ⟨c, hc, J, hJ, rfl⟩ | ⟨c, hc, J, hJ, hdvd, rfl⟩
  · have := hΓ I hI
    rw [holdsReal_iff] at this
    linarith
  · have h1 := hΓ J hJ
    have h2 := hΓ K hK
    rw [holdsReal_iff] at h1 h2
    simp only [evalReal_add, Ineq.bound_add, Int.cast_add] at hneg
    linarith
  · have h1 := hΓ J hJ
    rw [holdsReal_iff] at h1
    simp only [evalReal_nsmul, Ineq.bound_nsmul, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast] at hneg
    have hmul : (c : ℝ) * (J.bound : ℝ) ≤ (c : ℝ) * evalReal J x :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)
    linarith
  · have h1 := hΓ J hJ
    rw [holdsReal_iff] at h1
    have hmul_eval : (c : ℝ) * evalReal (J.div c) x = evalReal J x := by
      simp only [evalReal_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc]
      congr 1
      have hd := Int.mul_ediv_cancel' (hdvd i)
      exact_mod_cast hd
    have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
    have hbound : (J.bound : ℝ) > (c : ℝ) * (((J.div c).bound : ℝ) - 1) := by
      have hnot : ¬ (J.div c).bound ≤ (J.div c).bound - 1 := by omega
      have hgt : (c : ℤ) * ((J.div c).bound - 1) < J.bound := by
        by_contra hle
        exact hnot ((Ineq.bound_div_le_iff hc).2 (not_lt.1 hle))
      exact_mod_cast hgt
    have h2 : (c : ℝ) * evalReal (J.div c) x ≤ (c : ℝ) * (((J.div c).bound : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hneg hcR.le
    linarith

/-- Generalized induction for `cp_to_pathlikeSP`: prepending a CP proof `ls` from `Γ` to any
pathlike SP refutation of `ls ++ Δ` (where `Γ ⊆ Δ`) yields a pathlike SP refutation of `Δ`
adding at most `ls.length` leaves. -/
private theorem cp_to_pathlikeSP_gen {n : ℕ} {Γ ls : List (Ineq (Fin n))} (h : IsCPProof Γ ls) :
    ∀ {Δ : List (Ineq (Fin n))} {T : SPTree n},
      (∀ I ∈ Γ, I ∈ Δ) → T.IsRefutation (ls ++ Δ) → T.IsPathlike (ls ++ Δ) →
      ∃ T' : SPTree n, T'.IsRefutation Δ ∧ T'.IsPathlike Δ ∧
        T'.leafCount ≤ T.leafCount + ls.length := by
  induction h with
  | nil =>
    intro Δ T _ href hpath
    exact ⟨T, href, hpath, by simp⟩
  | @hyp ls I _ hI ih =>
    intro Δ T hΓΔ href hpath
    have hsub : ∀ K ∈ (I :: ls) ++ Δ, K ∈ ls ++ Δ := fun K hK => by
      rcases List.mem_cons.1 hK with rfl | hK
      · exact List.mem_append_right _ (hΓΔ _ hI)
      · exact hK
    obtain ⟨T', href', hpath', hlen'⟩ :=
      ih hΓΔ (href.mono hsub) (hpath.mono (polyOfSystem_mono hsub))
    exact ⟨T', href', hpath', by simp only [List.length_cons]; omega⟩
  | @add ls I J _ hI hJ ih =>
    intro Δ T hΓΔ href hpath
    have hstep : IsFarkasRefutation (intNeg (I + J) :: (ls ++ Δ)) :=
      isFarkasRefutation_intNeg_of_cpStep
        (Or.inr (Or.inl ⟨I, List.mem_append_left _ hI, J, List.mem_append_left _ hJ, rfl⟩))
    have hempty : polyOfSystem (ls ++ Δ) ∩ halfspaceOfIneq (intNeg (I + J)) = ∅ := by
      rw [← polyOfSystem_cons]
      exact polyOfSystem_eq_empty_of_isFarkasRefutation hstep
    let T₁ : SPTree n := .branch (I + J) .leaf T
    obtain ⟨T', href', hpath', hlen'⟩ :=
      ih (T := T₁) hΓΔ ⟨hstep, href⟩ ⟨Or.inl hempty, trivial, hpath⟩
    refine ⟨T', href', hpath', ?_⟩
    simp only [T₁, SPTree.leafCount_leaf, SPTree.leafCount_branch, List.length_cons] at hlen' ⊢
    omega
  | @smul ls I _ c hc hI ih =>
    intro Δ T hΓΔ href hpath
    have hstep : IsFarkasRefutation (intNeg (c • I) :: (ls ++ Δ)) :=
      isFarkasRefutation_intNeg_of_cpStep
        (Or.inr (Or.inr (Or.inl ⟨c, hc, I, List.mem_append_left _ hI, rfl⟩)))
    have hempty : polyOfSystem (ls ++ Δ) ∩ halfspaceOfIneq (intNeg (c • I)) = ∅ := by
      rw [← polyOfSystem_cons]
      exact polyOfSystem_eq_empty_of_isFarkasRefutation hstep
    let T₁ : SPTree n := .branch (c • I) .leaf T
    obtain ⟨T', href', hpath', hlen'⟩ :=
      ih (T := T₁) hΓΔ ⟨hstep, href⟩ ⟨Or.inl hempty, trivial, hpath⟩
    refine ⟨T', href', hpath', ?_⟩
    simp only [T₁, SPTree.leafCount_leaf, SPTree.leafCount_branch, List.length_cons] at hlen' ⊢
    omega
  | @div ls I _ c hc hdvd hI ih =>
    intro Δ T hΓΔ href hpath
    have hstep : IsFarkasRefutation (intNeg (I.div c) :: (ls ++ Δ)) :=
      isFarkasRefutation_intNeg_of_cpStep
        (Or.inr (Or.inr (Or.inr ⟨c, hc, I, List.mem_append_left _ hI, hdvd, rfl⟩)))
    have hempty : polyOfSystem (ls ++ Δ) ∩ halfspaceOfIneq (intNeg (I.div c)) = ∅ := by
      rw [← polyOfSystem_cons]
      exact polyOfSystem_eq_empty_of_isFarkasRefutation hstep
    let T₁ : SPTree n := .branch (I.div c) .leaf T
    obtain ⟨T', href', hpath', hlen'⟩ :=
      ih (T := T₁) hΓΔ ⟨hstep, href⟩ ⟨Or.inl hempty, trivial, hpath⟩
    refine ⟨T', href', hpath', ?_⟩
    simp only [T₁, SPTree.leafCount_leaf, SPTree.leafCount_branch, List.length_cons] at hlen' ⊢
    omega

/-- **Lemma `lem:pathsp-cp` (`ConversionToLinSP.tex:31-35`), CP → Pathlike SP**: every Cutting
Planes refutation of `Γ` of size `s` yields a pathlike Stabbing Planes refutation of `Γ` with at
most `s + 1` leaves. -/
theorem cp_to_pathlikeSP {n s : ℕ} {Γ : List (Ineq (Fin n))} (h : CPRefutableInSize Γ s) :
    ∃ T : SPTree n, T.IsRefutation Γ ∧ T.IsPathlike Γ ∧ T.leafCount ≤ s + 1 := by
  obtain ⟨ls, hls, hcontra, hlen⟩ := h
  have hleaf_ref : (SPTree.leaf : SPTree n).IsRefutation (ls ++ Γ) := by
    rw [SPTree.isRefutation_leaf, isFarkasRefutation_iff_polyOfSystem_eq_empty]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact holdsReal_contra_iff x (hx Ineq.contra (List.mem_append_left _ hcontra))
  obtain ⟨T, href, hpath, hTlen⟩ := cp_to_pathlikeSP_gen hls (fun _ hI => hI) hleaf_ref trivial
  exact ⟨T, href, hpath, by simp only [SPTree.leafCount_leaf] at hTlen; omega⟩

/-- One-step Cutting Planes simulation of a pathlike query: if `polyOfSystem Δ ∩ {intNeg q} = ∅`,
then either `Δ` is already CP-refutable in `≤ 3n + 4` lines, or `q` already holds on
`polyOfSystem Δ`, or there is a CP-derivable strengthening `J` of `q` (in `≤ 3n + 1` lines). -/
private theorem cpStep_of_empty_intNeg {n : ℕ} (Δ : List (Ineq (Fin n))) (q : Ineq (Fin n))
    (hempty : polyOfSystem Δ ∩ halfspaceOfIneq (intNeg q) = ∅) :
    CPRefutableInSize Δ (3 * n + 4) ∨
    polyOfSystem Δ ⊆ halfspaceOfIneq q ∨
    ∃ J : Ineq (Fin n), CPDerivableInSize Δ J (3 * n + 1) ∧
      halfspaceOfIneq J ⊆ halfspaceOfIneq q := by
  classical
  have hfar : IsFarkasRefutation (intNeg q :: Δ) := by
    rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
    exact hempty
  obtain ⟨S, p, d, hScard, hd, hp, hsum⟩ := exists_small_int_farkas hfar
  let c : ℕ := if (0 : Fin (intNeg q :: Δ).length) ∈ S then p 0 else 0
  let S' : Finset (Fin Δ.length) := Finset.univ.filter fun j => j.succ ∈ S
  let p' : Fin Δ.length → ℕ := fun j => p j.succ
  have hsplit : c • intNeg q + ∑ j ∈ S', p' j • Δ[j] = ⟨0, (d : ℤ)⟩ := by
    rw [← hsum]
    have htail : ∑ j ∈ S', p' j • Δ[j] = ∑ k ∈ S.erase 0, p k • (intNeg q :: Δ)[k] := by
      refine Finset.sum_nbij (fun j => j.succ)
        (fun j hj => Finset.mem_erase.2 ⟨Fin.succ_ne_zero j, (Finset.mem_filter.1 hj).2⟩)
        (fun a _ b _ h => Fin.succ_injective _ h) ?_ (fun j _ => rfl)
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
      have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      have hlt : k.val - 1 < Δ.length := by
        have := k.isLt; simp only [List.length_cons] at this; omega
      have hsucc : (⟨k.val - 1, hlt⟩ : Fin Δ.length).succ = k := by
        ext; simp; omega
      refine ⟨⟨k.val - 1, hlt⟩, ?_, hsucc⟩
      rw [Finset.mem_coe]
      simpa [S', hsucc] using (Finset.mem_erase.1 hk).2
    rw [htail]
    by_cases h0 : (0 : Fin (intNeg q :: Δ).length) ∈ S
    · simp only [c, h0, ↓reduceIte]
      have := Finset.add_sum_erase S (fun k => p k • (intNeg q :: Δ)[k]) h0
      simpa using this
    · simp only [c, h0, ↓reduceIte, zero_smul, zero_add, Finset.erase_eq_of_notMem h0]
  have hp' : ∀ j ∈ S', 0 < p' j := fun j hj => hp j.succ (Finset.mem_filter.1 hj).2
  have hS'card : S'.card = (S.erase 0).card := by
    refine Finset.card_nbij (fun j => j.succ)
      (fun j hj => Finset.mem_erase.2 ⟨Fin.succ_ne_zero j, (Finset.mem_filter.1 hj).2⟩)
      (fun a _ b _ h => Fin.succ_injective _ h) ?_
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
    have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
    refine ⟨⟨k.val - 1, by have := k.isLt; simp at this; omega⟩, ?_, ?_⟩
    · have hsucc : (⟨k.val - 1, by have := k.isLt; simp at this; omega⟩ : Fin Δ.length).succ =
          k := by ext; simp; omega
      simpa [S', hsucc] using (Finset.mem_erase.1 hk).2
    · ext; simp; omega
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, zero_add] at hsplit
    have hS'ne : S'.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hsplit
      have hb := congrArg Ineq.bound hsplit
      simp only [Ineq.bound_zero] at hb
      omega
    have hS'le : S'.card ≤ n + 1 := by
      rw [hS'card]
      exact (Finset.card_erase_le).trans hScard
    have hder := cpDerivableInSize_sum_smul hS'ne p' hp'
    rw [hsplit] at hder
    have hdiv := cpDerivableInSize_div hder d hd (fun _ => dvd_zero _)
    have hcontra : (⟨0, (d : ℤ)⟩ : Ineq (Fin n)).div d = Ineq.contra := by
      have hdZ : (0 : ℤ) < d := Int.natCast_pos.2 hd
      ext v
      · simp [Ineq.div]
      · simp only [Ineq.bound_div, Ineq.bound_contra]
        rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self hdZ.ne', neg_neg]
    rw [hcontra] at hdiv
    exact cpDerivableInSize_mono hdiv (by omega)
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have h0mem : (0 : Fin (intNeg q :: Δ).length) ∈ S := by
      by_contra h0
      simp [c, h0] at hc
    have hS'le : S'.card ≤ n := by
      rw [hS'card, Finset.card_erase_of_mem h0mem]
      omega
    by_cases hS'ne : S'.Nonempty
    · right; right
      set J : Ineq (Fin n) := ∑ j ∈ S', p' j • Δ[j]
      have hJcoeff : ∀ i, J.coeff i = (c : ℤ) * q.coeff i := fun i => by
        have hi := congrArg (fun K : Ineq (Fin n) => K.coeff i) hsplit
        simp only [Ineq.coeff_add, Finsupp.add_apply, Ineq.coeff_nsmul, Finsupp.smul_apply,
          nsmul_eq_mul, intNeg_coeff, Finsupp.neg_apply, Finsupp.zero_apply] at hi
        linarith
      have hJbound : (c : ℤ) * (q.bound - 1) < J.bound := by
        have hb := congrArg Ineq.bound hsplit
        simp only [Ineq.bound_add, Ineq.bound_nsmul, nsmul_eq_mul, intNeg_bound] at hb
        linarith
      have hdvd : ∀ i, (c : ℤ) ∣ J.coeff i := fun i => ⟨q.coeff i, hJcoeff i⟩
      have hder := cpDerivableInSize_div (cpDerivableInSize_sum_smul hS'ne p' hp') c hcpos hdvd
      refine ⟨J.div c, cpDerivableInSize_mono hder (by omega), fun x hx => ?_⟩
      have hcoeff_eq : (J.div c).coeff = q.coeff := by
        ext i
        rw [Ineq.coeff_div, hJcoeff i, Int.mul_ediv_cancel_left _ (Int.natCast_pos.2 hcpos).ne']
      have hbound_ge : q.bound ≤ (J.div c).bound := by
        by_contra hlt
        have hle : (J.div c).bound ≤ q.bound - 1 := by omega
        have := (Ineq.bound_div_le_iff hcpos).1 hle
        linarith
      rw [mem_halfspaceOfIneq, holdsReal_iff] at hx ⊢
      have heval : evalReal (J.div c) x = evalReal q x := by
        simp [evalReal_eq_sum, hcoeff_eq]
      rw [heval] at hx
      have hboundR : (q.bound : ℝ) ≤ ((J.div c).bound : ℝ) := Int.cast_le.2 hbound_ge
      linarith
    · right; left
      rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
      rw [hS'ne, Finset.sum_empty, add_zero] at hsplit
      have hqcoeff : q.coeff = 0 := by
        ext i
        have hi := congrArg (fun K : Ineq (Fin n) => K.coeff i) hsplit
        simp only [Ineq.coeff_nsmul, Finsupp.smul_apply, nsmul_eq_mul, intNeg_coeff,
          Finsupp.neg_apply,
          Finsupp.zero_apply, mul_neg, neg_eq_zero, mul_eq_zero] at hi
        rcases hi with h0 | h0
        · omega
        · exact h0
      have hqbound : q.bound ≤ 0 := by
        have hb := congrArg Ineq.bound hsplit
        simp only [Ineq.bound_nsmul, nsmul_eq_mul, intNeg_bound] at hb
        have hcZ : (0 : ℤ) < c := Int.natCast_pos.2 hcpos
        nlinarith
      intro x _
      rw [mem_halfspaceOfIneq, holdsReal_iff, evalReal_eq_sum]
      simp only [hqcoeff, Finsupp.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
      exact_mod_cast hqbound

private theorem pathlikeSP_to_cp_aux {n : ℕ} (T : SPTree n) :
    ∀ {Γ Δ : List (Ineq (Fin n))},
      T.IsRefutation Γ → T.IsPathlike Γ → polyOfSystem Δ ⊆ polyOfSystem Γ →
      CPRefutableInSize Δ ((3 * n + 4) * T.leafCount) := by
  induction T with
  | leaf =>
    intro Γ Δ href _ hsub
    have hemptyΓ : polyOfSystem Γ = ∅ := polyOfSystem_eq_empty_of_isFarkasRefutation href
    have hemptyΔ : polyOfSystem Δ = ∅ := Set.eq_empty_of_subset hsub hemptyΓ
    have hfarΔ : IsFarkasRefutation Δ := (isFarkasRefutation_iff_polyOfSystem_eq_empty Δ).2 hemptyΔ
    simpa [SPTree.leafCount_leaf] using cpRefutableInSize_of_isFarkasRefutation hfarΔ
  | branch q l r ihl ihr =>
    intro Γ Δ href hpath hsub
    have hlpos : 1 ≤ l.leafCount := l.leafCount_pos
    have hrpos : 1 ≤ r.leafCount := r.leafCount_pos
    rcases hpath.1 with hLempty | hRempty
    · have hemptyΔ : polyOfSystem Δ ∩ halfspaceOfIneq (intNeg q) = ∅ :=
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hsub) hLempty
      rcases cpStep_of_empty_intNeg Δ q hemptyΔ with hrefΔ | hqsub | ⟨J, hJder, hJsub⟩
      · exact cpDerivableInSize_mono hrefΔ
          (Nat.le_mul_of_pos_right _ (SPTree.leafCount_pos _))
      · have hsub' : polyOfSystem Δ ⊆ polyOfSystem (q :: Γ) := by
          rw [polyOfSystem_cons]
          exact Set.subset_inter hsub hqsub
        have hrec := ihr href.2 hpath.2.2 hsub'
        exact cpDerivableInSize_mono hrec
          (Nat.mul_le_mul_left _ (by simp [SPTree.leafCount_branch]))
      · have hsub' : polyOfSystem (J :: Δ) ⊆ polyOfSystem (q :: Γ) := by
          rw [polyOfSystem_cons, polyOfSystem_cons]
          exact Set.inter_subset_inter hsub hJsub
        have hrec := ihr href.2 hpath.2.2 hsub'
        have hcomp := cpRefutableInSize_comp_cons hJder hrec
        refine cpDerivableInSize_mono hcomp ?_
        simp only [SPTree.leafCount_branch]
        nlinarith
    · have hemptyΔ : polyOfSystem Δ ∩ halfspaceOfIneq (intNeg (intNeg q)) = ∅ := by
        rw [intNeg_intNeg]
        exact Set.eq_empty_of_subset (Set.inter_subset_inter_left _ hsub) hRempty
      rcases cpStep_of_empty_intNeg Δ (intNeg q) hemptyΔ with hrefΔ | hqsub | ⟨J, hJder, hJsub⟩
      · exact cpDerivableInSize_mono hrefΔ
          (Nat.le_mul_of_pos_right _ (SPTree.leafCount_pos _))
      · have hsub' : polyOfSystem Δ ⊆ polyOfSystem (intNeg q :: Γ) := by
          rw [polyOfSystem_cons]
          exact Set.subset_inter hsub hqsub
        have hrec := ihl href.1 hpath.2.1 hsub'
        exact cpDerivableInSize_mono hrec
          (Nat.mul_le_mul_left _ (by simp [SPTree.leafCount_branch]))
      · have hsub' : polyOfSystem (J :: Δ) ⊆ polyOfSystem (intNeg q :: Γ) := by
          rw [polyOfSystem_cons, polyOfSystem_cons]
          exact Set.inter_subset_inter hsub hJsub
        have hrec := ihl href.1 hpath.2.1 hsub'
        have hcomp := cpRefutableInSize_comp_cons hJder hrec
        refine cpDerivableInSize_mono hcomp ?_
        simp only [SPTree.leafCount_branch]
        nlinarith

/-- **Lemma `lem:pathsp-cp` (`ConversionToLinSP.tex:31-59`), Pathlike SP → CP**: every pathlike
Stabbing Planes refutation of `Γ` (over `n` variables) of size `s` leaves yields a Cutting Planes
refutation of `Γ` of size at most `(3 * n + 4) * s`. -/
theorem pathlikeSP_to_cp {n : ℕ} {Γ : List (Ineq (Fin n))} {T : SPTree n}
    (href : T.IsRefutation Γ) (hpath : T.IsPathlike Γ) :
    CPRefutableInSize Γ ((3 * n + 4) * T.leafCount) :=
  pathlikeSP_to_cp_aux T href hpath (Set.Subset.refl _)

/-! ### Lemma `lem:shrijver`: Schrijver's Face Cut-Lifting Lemma -/

/-- **Lemma `lem:shrijver` (`ConversionToLinSP.tex:60-90`, Schrijver / Cook–Coullard–Turán)**:
if `F` is a face of a polyhedron `P = polyOfSystem Γ` and `I` is a Chvátal–Gomory cut for `F`,
then there is a Chvátal–Gomory cut `I'` for `P` such that `F ∩ H(I') = F ∩ H(I)`. -/
theorem schrijver_cut_lifting {n : ℕ} (Γ : List (Ineq (Fin n))) {F : Set (Fin n → ℝ)}
    (hF : IsFace (polyOfSystem Γ) F) {I : Ineq (Fin n)} (hcut : IsCGCut F I) :
    ∃ I' : Ineq (Fin n), IsCGCut (polyOfSystem Γ) I' ∧
      F ∩ halfspaceOfIneq I' = F ∩ halfspaceOfIneq I := by
  classical
  by_cases hFne : F.Nonempty
  · rcases hF with rfl | ⟨c, d, hval_c, hFeq⟩
    · exact absurd hFne Set.not_nonempty_empty
    obtain ⟨x₀, hx₀F⟩ := hFne
    have hx₀P : x₀ ∈ polyOfSystem Γ := (hFeq ▸ hx₀F).1
    have hx₀eq : ∑ i, c i * x₀ i = d := (hFeq ▸ hx₀F).2
    -- Express `F` via the tight inequalities from complementary slackness.
    have hbdd : BddAbove (((-c) ⬝ᵥ ·) '' {x | sysMatrix Γ *ᵥ x ≤ sysRhs Γ}) := by
      refine ⟨-d, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hxP : x ∈ polyOfSystem Γ := (mem_polyOfSystem_iff_mulVec_le Γ x).2 hx
      have hc := hval_c x hxP
      simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hc
    obtain ⟨x₁, u, hx₁, hu, huA, hxu⟩ := Matrix.exists_dual_eq_of_bddAbove
      (sysMatrix Γ) (sysRhs Γ) (-c) ⟨x₀, (mem_polyOfSystem_iff_mulVec_le Γ x₀).1 hx₀P⟩ hbdd
    have hx₁P : x₁ ∈ polyOfSystem Γ := (mem_polyOfSystem_iff_mulVec_le Γ x₁).2 hx₁
    have hweak₀ := Matrix.dotProduct_le_dotProduct_of_mulVec_le
      ((mem_polyOfSystem_iff_mulVec_le Γ x₀).1 hx₀P) hu huA
    have hud : u ⬝ᵥ sysRhs Γ = -d := by
      have h1 : (-c) ⬝ᵥ x₀ = -d := by
        simp [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hx₀eq]
      have h2 : (-c) ⬝ᵥ x₁ ≤ -d := by
        have := hval_c x₁ hx₁P
        simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
        exact this
      linarith
    set T : Finset (Fin Γ.length) := Finset.univ.filter fun j => u j ≠ 0
    have hF_tight : ∀ x, x ∈ F ↔ x ∈ polyOfSystem Γ ∧
        ∀ j ∈ T, evalReal Γ[j] x = (Γ[j].bound : ℝ) := by
      intro x
      rw [hFeq]
      constructor
      · rintro ⟨hxP, hxc⟩
        have hxc' : ∑ i, c i * x i = d := hxc
        refine ⟨hxP, fun j hj => ?_⟩
        have hdot : (-c) ⬝ᵥ x = u ⬝ᵥ sysRhs Γ := by
          rw [hud]
          simp [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hxc']
        have hcs := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le
          ((mem_polyOfSystem_iff_mulVec_le Γ x).1 hxP) hu huA).1 hdot j
        rcases hcs with hu0 | htight
        · exact absurd hu0 (Finset.mem_filter.1 hj).2
        · simp only [sysMatrix, sysRhs, mulVec, dotProduct, of_apply, neg_mul,
            Finset.sum_neg_distrib, neg_inj] at htight
          exact htight
      · rintro ⟨hxP, htight⟩
        refine ⟨hxP, ?_⟩
        have hcs : ∀ j, u j = 0 ∨ (sysMatrix Γ *ᵥ x) j = sysRhs Γ j := fun j => by
          by_cases huj : u j = 0
          · exact Or.inl huj
          · right
            have hj := htight j (Finset.mem_filter.2 ⟨Finset.mem_univ j, huj⟩)
            simp only [sysMatrix, sysRhs, mulVec, dotProduct, of_apply, neg_mul,
              Finset.sum_neg_distrib, neg_inj]
            exact hj
        have hdot := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le
          ((mem_polyOfSystem_iff_mulVec_le Γ x).1 hxP) hu huA).2 hcs
        rw [hud] at hdot
        simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj] at hdot
        exact hdot
    -- Apply affine Farkas on `F` expressed as `M *ᵥ x ≤ r`.
    let M : Matrix (Fin Γ.length ⊕ T) (Fin n) ℝ :=
      Matrix.of fun r i => Sum.elim (fun j => -(Γ[j].coeff i : ℝ))
        (fun j => (Γ[j.1].coeff i : ℝ)) r
    let rhs : Fin Γ.length ⊕ T → ℝ :=
      Sum.elim (fun j => -(Γ[j].bound : ℝ)) (fun j => (Γ[j.1].bound : ℝ))
    have hF_sys : ∀ x, x ∈ F ↔ M *ᵥ x ≤ rhs := by
      intro x
      rw [hF_tight, mem_polyOfSystem_iff_mulVec_le]
      constructor
      · rintro ⟨hxP, ht⟩ (j | j)
        · exact hxP j
        · simp only [M, rhs, mulVec, dotProduct, of_apply, Sum.elim_inr]
          exact (ht j.1 j.2).le
      · intro hx
        refine ⟨fun j => hx (.inl j), fun j hj => le_antisymm ?_ ?_⟩
        · have h1 := hx (.inr ⟨j, hj⟩)
          simpa [M, rhs, mulVec, dotProduct, of_apply, evalReal_eq_sum] using h1
        · have h2 := hx (.inl j)
          simpa [M, rhs, mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib,
            evalReal_eq_sum] using h2
    obtain ⟨β, hval_β, hceil_β⟩ := hcut
    obtain ⟨y, hy, hyM, hyr⟩ := Matrix.exists_dual_le_of_forall_le M rhs
      (fun i => -(I.coeff i : ℝ)) (-β) ⟨x₀, (hF_sys x₀).1 hx₀F⟩ fun x hx => by
      have hβ := hval_β x ((hF_sys x).2 hx)
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hβ
    -- Extract multipliers `v` on `Fin Γ.length` and `w` on `T`.
    let v : Fin Γ.length → ℝ := fun j => y (.inl j)
    let w : Fin Γ.length → ℝ := fun j => if h : j ∈ T then y (.inr ⟨j, h⟩) else 0
    have hv0 : ∀ j, 0 ≤ v j := fun j => hy (.inl j)
    have hw0 : ∀ j, 0 ≤ w j := fun j => by
      dsimp only [w]
      split_ifs with h
      · exact hy (.inr ⟨j, h⟩)
      · exact le_rfl
    let k : Fin Γ.length → ℕ := fun j => (⌈w j⌉).toNat
    have hk_ge : ∀ j, w j ≤ (k j : ℝ) := fun j => by
      have hceil0 : (0 : ℤ) ≤ ⌈w j⌉ := Int.ceil_nonneg (hw0 j)
      have hcast : ((k j : ℕ) : ℝ) = (⌈w j⌉ : ℝ) := by
        dsimp only [k]
        exact_mod_cast Int.toNat_of_nonneg hceil0
      rw [hcast]
      exact Int.le_ceil (w j)
    have hk_out : ∀ j, j ∉ T → k j = 0 := fun j hj => by
      simp [k, w, hj]
    let I' : Ineq (Fin n) := I + ∑ j ∈ T, k j • Γ[j]
    let β' : ℝ := β + ∑ j ∈ T, (k j : ℝ) * (Γ[j].bound : ℝ)
    have hcoeff_comb : ∀ i : Fin n,
        ∑ j : Fin Γ.length, (v j - w j) * (Γ[j].coeff i : ℝ) = (I.coeff i : ℝ) := by
      intro i
      have hi := congr_fun hyM i
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, M, of_apply, Sum.elim_inl,
        Sum.elim_inr, mul_neg, Finset.sum_neg_distrib] at hi
      have hw_sum : ∑ j : T, y (.inr j) * (Γ[j.1].coeff i : ℝ) =
          ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ) := by
        symm
        calc ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ)
            = ∑ j ∈ T, w j * (Γ[j].coeff i : ℝ) := by
              refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
              intro j _ hj; simp [w, hj]
          _ = ∑ j : T, y (.inr j) * (Γ[j.1].coeff i : ℝ) := by
              rw [← Finset.sum_attach T]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [w, j.2]
      have hsub : ∑ j : Fin Γ.length, (v j - w j) * (Γ[j].coeff i : ℝ) =
          (∑ j : Fin Γ.length, v j * (Γ[j].coeff i : ℝ)) -
          ∑ j : Fin Γ.length, w j * (Γ[j].coeff i : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hsub, ← hw_sum]
      dsimp only [v]
      linarith
    have hbound_comb : β ≤ ∑ j : Fin Γ.length, (v j - w j) * (Γ[j].bound : ℝ) := by
      simp only [dotProduct, Fintype.sum_sum_type, rhs, Sum.elim_inl, Sum.elim_inr, mul_neg,
        Finset.sum_neg_distrib] at hyr
      have hw_sum : ∑ j : T, y (.inr j) * (Γ[j.1].bound : ℝ) =
          ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ) := by
        symm
        calc ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ)
            = ∑ j ∈ T, w j * (Γ[j].bound : ℝ) := by
              refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
              intro j _ hj; simp [w, hj]
          _ = ∑ j : T, y (.inr j) * (Γ[j.1].bound : ℝ) := by
              rw [← Finset.sum_attach T]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [w, j.2]
      have hsub : ∑ j : Fin Γ.length, (v j - w j) * (Γ[j].bound : ℝ) =
          (∑ j : Fin Γ.length, v j * (Γ[j].bound : ℝ)) -
          ∑ j : Fin Γ.length, w j * (Γ[j].bound : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hsub, ← hw_sum]
      dsimp only [v]
      linarith
    refine ⟨I', ⟨β', ?_, ?_⟩, ?_⟩
    · intro x hxP
      have hsum_k_coeff : ∀ i, (I'.coeff i : ℝ) =
          ∑ j : Fin Γ.length, (v j + ((k j : ℝ) - w j)) * (Γ[j].coeff i : ℝ) := by
        intro i
        have hI' : (I'.coeff i : ℝ) =
            (I.coeff i : ℝ) + ∑ j ∈ T, (k j : ℝ) * (Γ[j].coeff i : ℝ) := by
          simp [I', Int.cast_sum, nsmul_eq_mul]
        rw [hI', ← hcoeff_comb i]
        have hk_all : ∑ j ∈ T, (k j : ℝ) * (Γ[j].coeff i : ℝ) =
            ∑ j : Fin Γ.length, (k j : ℝ) * (Γ[j].coeff i : ℝ) := by
          refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
          simp [hk_out j hj]
        rw [hk_all, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have heval : ∑ i : Fin n, (I'.coeff i : ℝ) * x i =
          ∑ j : Fin Γ.length, (v j + ((k j : ℝ) - w j)) * evalReal Γ[j] x := by
        simp_rw [hsum_k_coeff, Finset.sum_mul, evalReal_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [heval]
      have hge : ∑ j : Fin Γ.length, (v j + ((k j : ℝ) - w j)) * (Γ[j].bound : ℝ) ≤
          ∑ j : Fin Γ.length, (v j + ((k j : ℝ) - w j)) * evalReal Γ[j] x := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (hxP Γ[j] (List.getElem_mem j.isLt)) (by linarith [hv0 j, hk_ge j])
      have hsum_b : ∑ j : Fin Γ.length, (v j + ((k j : ℝ) - w j)) * (Γ[j].bound : ℝ) =
          (∑ j : Fin Γ.length, (v j - w j) * (Γ[j].bound : ℝ)) +
          ∑ j ∈ T, (k j : ℝ) * (Γ[j].bound : ℝ) := by
        have hk_all : ∑ j ∈ T, (k j : ℝ) * (Γ[j].bound : ℝ) =
            ∑ j : Fin Γ.length, (k j : ℝ) * (Γ[j].bound : ℝ) := by
          refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
          simp [hk_out j hj]
        rw [hk_all, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [β']
      linarith
    · have hcast : β' = β + ((∑ j ∈ T, (k j : ℤ) * Γ[j].bound : ℤ) : ℝ) := by
        simp [β', Int.cast_sum]
      rw [hcast, Int.ceil_add_intCast, ← hceil_β]
      simp [I']
    · ext x
      simp only [Set.mem_inter_iff, mem_halfspaceOfIneq]
      refine and_congr_right fun hxF => ?_
      have htight := (hF_tight x).1 hxF
      have heval_eq : evalReal I' x = evalReal I x + ∑ j ∈ T, (k j : ℝ) * (Γ[j].bound : ℝ) := by
        have h1 : evalReal I' x = evalReal I x + ∑ j ∈ T, (k j : ℝ) * evalReal Γ[j] x := by
          simp only [I', evalReal_add]
          congr 1
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, evalReal_add, evalReal_nsmul, ih]
        rw [h1]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [htight.2 j hj]
      have hbound_eq : (I'.bound : ℝ) =
          (I.bound : ℝ) + ∑ j ∈ T, (k j : ℝ) * (Γ[j].bound : ℝ) := by
        simp [I', Int.cast_sum]
      simp only [holdsReal_iff, heval_eq, hbound_eq, add_le_add_iff_right]
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    refine ⟨0, ⟨0, fun _ _ => by simp, by simp⟩, ?_⟩
    simp [hFne]

/-! ### Lemma `lem:SPtopSP` and Theorem `thm:main`: Facelike SP = Cutting Planes -/

/-- If `F = P ∩ {a·x ≤ b - 1}` is a face of a convex set `P` and `P` contains a point with
`a·x ≥ b`, then `a·x ≥ b - 1` is valid on all of `P` (so `F = P ∩ {a·x = b - 1}`). -/
private theorem valid_pred_of_face_inter_intNeg {n : ℕ} {Γ : List (Ineq (Fin n))}
    {q : Ineq (Fin n)}
    (hface : IsFace (polyOfSystem Γ) (polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q)))
    (hR : (polyOfSystem Γ ∩ halfspaceOfIneq q).Nonempty) :
    IsValidIneq (polyOfSystem Γ) (fun i => (q.coeff i : ℝ)) ((q.bound : ℝ) - 1) := by
  obtain ⟨x₁, hx₁P, hx₁q⟩ := hR
  rcases hface with hempty | ⟨c, d, hval_c, hFeq⟩
  · intro x hx
    by_contra hlt
    push Not at hlt
    have : x ∈ polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) :=
      ⟨hx, (holdsReal_intNeg_iff q x).2 hlt.le⟩
    rw [hempty] at this
    exact this
  · intro x₀ hx₀P
    by_contra hlt
    push Not at hlt
    change evalReal q x₀ < (q.bound : ℝ) - 1 at hlt
    have hx₀F : x₀ ∈ polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) :=
      ⟨hx₀P, (holdsReal_intNeg_iff q x₀).2 hlt.le⟩
    have hx₀c : ∑ i, c i * x₀ i = d := (hFeq ▸ hx₀F).2
    have hx₁q' : (q.bound : ℝ) ≤ evalReal q x₁ := hx₁q
    have hdenom : 0 < evalReal q x₁ - evalReal q x₀ := by linarith
    set t : ℝ := ((q.bound : ℝ) - 1 - evalReal q x₀) / (evalReal q x₁ - evalReal q x₀)
    have ht0 : 0 < t := div_pos (by linarith) hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).2 (by linarith)
    let x_mid : Fin n → ℝ := fun i => (1 - t) * x₀ i + t * x₁ i
    have hx_mid_P : x_mid ∈ polyOfSystem Γ := by
      intro I hI
      have h0 := hx₀P I hI
      have h1 := hx₁P I hI
      rw [holdsReal_iff, evalReal_eq_sum] at h0 h1 ⊢
      have hlin : ∑ i, (I.coeff i : ℝ) * x_mid i =
          (1 - t) * ∑ i, (I.coeff i : ℝ) * x₀ i + t * ∑ i, (I.coeff i : ℝ) * x₁ i := by
        simp only [x_mid, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      nlinarith
    have hx_mid_q : evalReal q x_mid = (q.bound : ℝ) - 1 := by
      have hlin : evalReal q x_mid = (1 - t) * evalReal q x₀ + t * evalReal q x₁ := by
        simp only [evalReal_eq_sum, x_mid, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      have ht_mul : t * (evalReal q x₁ - evalReal q x₀) = (q.bound : ℝ) - 1 - evalReal q x₀ :=
        div_mul_cancel₀ _ hdenom.ne'
      linarith
    have hx_mid_F : x_mid ∈ polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) :=
      ⟨hx_mid_P, (holdsReal_intNeg_iff q x_mid).2 hx_mid_q.le⟩
    have hx_mid_c : ∑ i, c i * x_mid i = d := (hFeq ▸ hx_mid_F).2
    have hlin_c : ∑ i, c i * x_mid i =
        (1 - t) * (∑ i, c i * x₀ i) + t * (∑ i, c i * x₁ i) := by
      simp only [x_mid, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hx₀c] at hlin_c
    have hx₁c : ∑ i, c i * x₁ i = d := by
      have : t * ((∑ i, c i * x₁ i) - d) = 0 := by linarith
      rcases mul_eq_zero.1 this with htzero | hzero
      · linarith
      · linarith
    have hx₁F : x₁ ∈ polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) := by
      rw [hFeq]
      exact ⟨hx₁P, hx₁c⟩
    have := (holdsReal_intNeg_iff q x₁).1 hx₁F.2
    linarith

/-- **Claim (`ConversionToLinSP.tex:93-114`)**: given a pathlike SP refutation `T_L` of a face
`F = P ∩ {a·x ≤ b - 1}` (where `a·x ≥ b - 1` is valid on `P`) and any pathlike SP refutation
`T_R` of `P ∩ {a·x ≥ b}`, lifting the CG cuts of `T_L` via Schrijver's lemma produces a pathlike
SP refutation of `P` with at most `T_L.leafCount + T_R.leafCount` leaves. -/
private theorem pathlikeSP_lift_from_face {n : ℕ} (T_L : SPTree n) :
    ∀ {Γ Δ : List (Ineq (Fin n))} {q : Ineq (Fin n)} {T_R : SPTree n},
      IsValidIneq (polyOfSystem Γ) (fun i => (q.coeff i : ℝ)) ((q.bound : ℝ) - 1) →
      polyOfSystem Δ = polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) →
      T_L.IsRefutation Δ → T_L.IsPathlike Δ →
      T_R.IsRefutation (q :: Γ) → T_R.IsPathlike (q :: Γ) →
      ∃ T : SPTree n, T.IsRefutation Γ ∧ T.IsPathlike Γ ∧
        T.leafCount ≤ T_L.leafCount + T_R.leafCount := by
  induction T_L with
  | leaf =>
    intro Γ Δ q T_R _ hΔ hLref _ hRref hRpath
    have hemptyF : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q) = ∅ :=
      hΔ.symm.trans (polyOfSystem_eq_empty_of_isFarkasRefutation hLref)
    have hfarL : IsFarkasRefutation (intNeg q :: Γ) := by
      rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
      exact hemptyF
    refine ⟨.branch q .leaf T_R, ⟨hfarL, hRref⟩, ⟨Or.inl hemptyF, trivial, hRpath⟩, ?_⟩
    simp [SPTree.leafCount_leaf, SPTree.leafCount_branch]
  | branch qL lL rL ihl ihr =>
    intro Γ Δ q T_R hval hΔ hLref hLpath hRref hRpath
    have hF_face : IsFace (polyOfSystem Γ) (polyOfSystem Δ) := by
      right
      refine ⟨fun i => (q.coeff i : ℝ), (q.bound : ℝ) - 1, hval, ?_⟩
      rw [hΔ]
      ext x
      simp only [Set.mem_inter_iff, mem_halfspaceOfIneq, holdsReal_intNeg_iff]
      refine and_congr_right fun hx => ?_
      have hge := hval x hx
      constructor
      · intro hle; exact le_antisymm hle hge
      · intro heq; exact heq.le
    rcases hLpath.1 with hLempty | hRempty
    · have hcut : IsCGCut (polyOfSystem Δ) qL := pathlike_query_isCGCut Δ qL hLempty
      obtain ⟨q', hcut', hFeq⟩ := schrijver_cut_lifting Γ hF_face hcut
      have hq'empty : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q') = ∅ :=
        isCGCut_imp_empty_intNeg hcut'
      have hfar' : IsFarkasRefutation (intNeg q' :: Γ) := by
        rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
        exact hq'empty
      have hval' : IsValidIneq (polyOfSystem (q' :: Γ)) (fun i => (q.coeff i : ℝ))
          ((q.bound : ℝ) - 1) := fun x hx => hval x (by rw [polyOfSystem_cons] at hx; exact hx.1)
      have hΔ' : polyOfSystem (qL :: Δ) =
          polyOfSystem (q' :: Γ) ∩ halfspaceOfIneq (intNeg q) := by
        rw [polyOfSystem_cons, polyOfSystem_cons, ← hFeq, hΔ]
        ext x; simp [and_left_comm, and_comm]
      have hsubR : ∀ I ∈ q :: Γ, I ∈ q :: q' :: Γ := fun I hI => by
        rcases List.mem_cons.1 hI with rfl | hI
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hI)
      obtain ⟨T_next, hnext_ref, hnext_path, hnext_len⟩ :=
        ihr hval' hΔ' hLref.2 hLpath.2.2 (hRref.mono hsubR)
          (hRpath.mono (polyOfSystem_mono hsubR))
      refine ⟨.branch q' .leaf T_next, ⟨hfar', hnext_ref⟩,
        ⟨Or.inl hq'empty, trivial, hnext_path⟩, ?_⟩
      have hlpos : 1 ≤ lL.leafCount := lL.leafCount_pos
      simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch] at hnext_len ⊢
      omega
    · have hcut : IsCGCut (polyOfSystem Δ) (intNeg qL) :=
        pathlike_query_isCGCut Δ (intNeg qL) (by rwa [intNeg_intNeg])
      obtain ⟨q', hcut', hFeq⟩ := schrijver_cut_lifting Γ hF_face hcut
      have hq'empty : polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q') = ∅ :=
        isCGCut_imp_empty_intNeg hcut'
      have hfar' : IsFarkasRefutation (intNeg q' :: Γ) := by
        rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
        exact hq'empty
      have hval' : IsValidIneq (polyOfSystem (q' :: Γ)) (fun i => (q.coeff i : ℝ))
          ((q.bound : ℝ) - 1) := fun x hx => hval x (by rw [polyOfSystem_cons] at hx; exact hx.1)
      have hΔ' : polyOfSystem (intNeg qL :: Δ) =
          polyOfSystem (q' :: Γ) ∩ halfspaceOfIneq (intNeg q) := by
        rw [polyOfSystem_cons, polyOfSystem_cons, ← hFeq, hΔ]
        ext x; simp [and_left_comm, and_comm]
      have hsubR : ∀ I ∈ q :: Γ, I ∈ q :: q' :: Γ := fun I hI => by
        rcases List.mem_cons.1 hI with rfl | hI
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hI)
      obtain ⟨T_next, hnext_ref, hnext_path, hnext_len⟩ :=
        ihl hval' hΔ' hLref.1 hLpath.2.1 (hRref.mono hsubR)
          (hRpath.mono (polyOfSystem_mono hsubR))
      refine ⟨.branch q' .leaf T_next, ⟨hfar', hnext_ref⟩,
        ⟨Or.inl hq'empty, trivial, hnext_path⟩, ?_⟩
      have hrpos : 1 ≤ rL.leafCount := rL.leafCount_pos
      simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch] at hnext_len ⊢
      omega

/-- **Lemma `lem:SPtopSP` (`ConversionToLinSP.tex:116-143`)**: every Facelike Stabbing Planes
refutation of `Γ` converts to a Pathlike Stabbing Planes refutation of `Γ` with at most the
same number of leaves. -/
theorem facelikeSP_to_pathlikeSP {n : ℕ} {Γ : List (Ineq (Fin n))} {T : SPTree n}
    (href : T.IsRefutation Γ) (hface : T.IsFacelike Γ) :
    ∃ T' : SPTree n, T'.IsRefutation Γ ∧ T'.IsPathlike Γ ∧ T'.leafCount ≤ T.leafCount := by
  induction T generalizing Γ with
  | leaf => exact ⟨.leaf, href, trivial, le_rfl⟩
  | branch q l r ihl ihr =>
    obtain ⟨T_L, hLref, hLpath, hLlen⟩ := ihl href.1 hface.2.1
    obtain ⟨T_R, hRref, hRpath, hRlen⟩ := ihr href.2 hface.2.2
    rcases hface.1 with hLface | hRface
    · by_cases hRne : (polyOfSystem Γ ∩ halfspaceOfIneq q).Nonempty
      · have hval := valid_pred_of_face_inter_intNeg hLface hRne
        obtain ⟨T', hT'ref, hT'path, hT'len⟩ := pathlikeSP_lift_from_face T_L hval
          (polyOfSystem_cons (intNeg q) Γ) hLref hLpath hRref hRpath
        exact ⟨T', hT'ref, hT'path, hT'len.trans (Nat.add_le_add hLlen hRlen)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hRne
        have hfarR : IsFarkasRefutation (q :: Γ) := by
          rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
          exact hRne
        have hrpos : 1 ≤ r.leafCount := r.leafCount_pos
        exact ⟨.branch q T_L .leaf, ⟨hLref, hfarR⟩, ⟨Or.inr hRne, hLpath, trivial⟩,
          by simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch]; omega⟩
    · by_cases hLne : (polyOfSystem Γ ∩ halfspaceOfIneq (intNeg q)).Nonempty
      · have hRface' : IsFace (polyOfSystem Γ)
            (polyOfSystem Γ ∩ halfspaceOfIneq (intNeg (intNeg q))) := by
          rwa [intNeg_intNeg]
        have hval := valid_pred_of_face_inter_intNeg hRface' hLne
        obtain ⟨T', hT'ref, hT'path, hT'len⟩ := pathlikeSP_lift_from_face T_R hval
          (by rw [intNeg_intNeg]; exact polyOfSystem_cons q Γ) hRref hRpath hLref hLpath
        exact ⟨T', hT'ref, hT'path, hT'len.trans (by
          simp only [SPTree.leafCount_branch]; omega)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hLne
        have hfarL : IsFarkasRefutation (intNeg q :: Γ) := by
          rw [isFarkasRefutation_iff_polyOfSystem_eq_empty, polyOfSystem_cons]
          exact hLne
        have hlpos : 1 ≤ l.leafCount := l.leafCount_pos
        exact ⟨.branch q .leaf T_R, ⟨hfarL, hRref⟩, ⟨Or.inl hLne, trivial, hRpath⟩,
          by simp only [SPTree.leafCount_leaf, SPTree.leafCount_branch]; omega⟩

/-- **Theorem 1 (`thm:main`, `intro.tex:152-153`)**: Cutting Planes and Facelike Stabbing Planes
polynomially simulate each other on every finite integer inequality system in `ℝ^n`:
1. Every CP refutation of size `s` yields a Facelike SP refutation with at most `s + 1` leaves.
2. Every Facelike SP refutation with `s` leaves yields a CP refutation of size at most
   `(3 * n + 4) * s`. -/
theorem cp_equiv_facelikeSP {n : ℕ} (Γ : List (Ineq (Fin n))) :
    (∀ s, CPRefutableInSize Γ s →
      ∃ T : SPTree n, T.IsRefutation Γ ∧ T.IsFacelike Γ ∧ T.leafCount ≤ s + 1) ∧
    (∀ T : SPTree n, T.IsRefutation Γ → T.IsFacelike Γ →
      CPRefutableInSize Γ ((3 * n + 4) * T.leafCount)) := by
  refine ⟨fun s h => ?_, fun T href hface => ?_⟩
  · obtain ⟨T, hTref, hTpath, hTlen⟩ := cp_to_pathlikeSP h
    exact ⟨T, hTref, hTpath.isFacelike, hTlen⟩
  · obtain ⟨T', hT'ref, hT'path, hT'len⟩ := facelikeSP_to_pathlikeSP href hface
    exact cpDerivableInSize_mono (pathlikeSP_to_cp hT'ref hT'path)
      (Nat.mul_le_mul_left _ hT'len)

/-- **Theorem 1 (`thm:main`, CNF form)**: polynomial equivalence of `Cslib.Logic.PL.CuttingPlanes`
and Facelike Stabbing Planes on CNF formulas. -/
theorem cp_equiv_facelikeSP_cnf {n : ℕ} (φ : CNF (Fin n)) :
    (∀ s, CuttingPlanes.RefutableInSize φ.toIneqs s →
      ∃ T : SPTree n, T.IsRefutation (cnfSystem φ) ∧ T.IsFacelike (cnfSystem φ) ∧
        T.leafCount ≤ s + 1) ∧
    (∀ T : SPTree n, T.IsRefutation (cnfSystem φ) → T.IsFacelike (cnfSystem φ) →
      CuttingPlanes.RefutableInSize φ.toIneqs ((3 * n + 4) * T.leafCount)) := by
  have h := cp_equiv_facelikeSP (cnfSystem φ)
  refine ⟨fun s hs => h.1 s (cpRefutableInSize_cnfSystem_iff.2 hs),
    fun T href hface => cpRefutableInSize_cnfSystem_iff.1 (h.2 T href hface)⟩

end Papers.arxiv_2102_05019
