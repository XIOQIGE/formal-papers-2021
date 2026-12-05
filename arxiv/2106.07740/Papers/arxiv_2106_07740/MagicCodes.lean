module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2106_07740.MagicStates
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Magic Code States and Theorem 4 (`code bound thm`)

This module formalizes the "Magic code states" section of Qassim–Pashayan–Gosset (2021),
`main.tex` lines 237–294:

* Basic properties of `|L̂⟩ = 2^{-k/2} ∑_{x ∈ L} |x̂⟩`, recovery of `|cat_m⟩` from the `m`-bit
  repetition code, Pauli-projection bound `χ(L̂) ≤ χ(T^{⊗ m})` (Eq. (244)), and Clifford-`A`
  projection bound `χ(L̂) ≤ 2^{m - k}` (Eq. (281)).
* Code contraction via an information set (`TauCeti.exists_isInformationSet`):
  `χ(T^{⊗ (m - k)}) ≤ χ(T^{⊗ k}) χ(L̂)` (Eqs. (265)–(267)) and parallel `ℓ`-fold contraction
  `χ(T^{⊗ ℓ(m - k)}) ≤ χ(T^{⊗ ℓk}) χ(L̂)^ℓ` (Eq. (269)).
* **Theorem 4** (`code bound thm`, `main.tex:247-256`): asymptotic exponent bound
  `γ ≤ log₂(χ(L̂)) / (m - 2k)` for any `[m, k]` binary linear code with `k < m / 2`.
* Exact computational-basis Fourier formula `|L̂⟩ = 2^{-(m-k)/2} ∑_{y ∈ L^⊥} e^{iπ|y|/4} |y⟩`
  (Eq. (287)), binary Reed–Muller Euclidean duality `R_{a,b}^⊥ = R_{b-a-1,b}`, Ax's weight
  divisibility theorem for binary Reed–Muller codes, stabilizer-state criterion when
  `⌈b / (b - a - 1)⌉ ≥ 4`, and the exact rank `χ(R̂_{1,3}) = 2` (Eqs. (289)–(292)).
-/

public section

noncomputable section

open Asymptotics Complex Finset InformationTheory.Coding Matrix Polynomial
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_mc (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sqrt_two_pow_mc (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- Cardinality of a finite binary linear code `L` equals `2 ^ finrank L`. -/
theorem card_linearCode {ι : Type*} [Finite ι]
    (L : TauCeti.LinearCode (ZMod 2) ι) :
    (Set.toFinite (L : Set (ι → ZMod 2))).toFinset.card = 2 ^ Module.finrank (ZMod 2) L := by
  let inst : Fintype L := Fintype.ofFinite L
  have hcard : Nat.card L = 2 ^ Module.finrank (ZMod 2) L := by
    have h := @Module.card_eq_pow_finrank (ZMod 2) L _ _ _ _ inst
    rw [ZMod.card] at h
    rw [Nat.card_eq_fintype_card (α := L)]
    exact h
  rw [← hcard, ← Set.ncard_eq_toFinset_card (L : Set (ι → ZMod 2)) (Set.toFinite _),
    ← Nat.card_coe_set_eq]
  rfl

/-! ### 1. Magic-basis properties, Eq. (244), and Eq. (281) -/

section MagicCodeBasics

/-- `|0̂⟩ = |T⟩^{⊗ m}` on `Fin m`. -/
theorem magicBasisState_zero (m : ℕ) :
    magicBasisState (0 : Fin m → ZMod 2) = tensorPow magicT m := by
  ext y; simp [magicBasisState_apply, tensorPow_apply]

/-- Orthonormality of the magic basis `{ |x̂⟩ }`. -/
theorem inner_magicBasisState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ZMod 2) :
    ⟪magicBasisState x, magicBasisState y⟫_ℂ = if x = y then 1 else 0 := by
  simp only [PiLp.inner_apply, magicBasisState_apply, RCLike.inner_apply]
  have hprod : ∀ z : ι → ZMod 2,
      (∏ i : ι, (if y i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ z i)) *
          star (∏ i : ι, (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ z i)) =
        ∏ i : ι, ((if y i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ z i) *
          star ((if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ z i))) := fun z ↦ by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [← Complex.star_def, hprod]
  rw [← Fintype.prod_sum (fun (i : ι) (b : ZMod 2) ↦
    (if y i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ b) *
      star ((if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ b)))]
  have hfac : ∀ i : ι,
      (∑ b : ZMod 2, (if y i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ b) *
        star ((if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ b))) =
      if x i = y i then 1 else 0 := fun i ↦ by
    have hinner : ∀ u v : QubitHilbert (Fin 1),
        (∑ b : ZMod 2, v.ofLp (fun _ ↦ b) * star (u.ofLp (fun _ ↦ b))) = ⟪u, v⟫_ℂ := fun u v ↦ by
      rw [PiLp.inner_apply]
      symm
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ fun w ↦ ?_
      have hw : (fun _ : Fin 1 ↦ w 0) = w := funext fun j ↦ by fin_cases j; rfl
      simp only [Equiv.funUnique_apply, RCLike.inner_apply, ← Complex.star_def]
      change v.ofLp w * star (u.ofLp w) = v.ofLp (fun _ ↦ w 0) * star (u.ofLp (fun _ ↦ w 0))
      rw [hw]
    rw [hinner]
    have hTpT : ⟪magicTPerp, magicT⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_magicT_perp, map_zero]
    rcases zmod2_cases_mc (x i) with hx | hx <;> rcases zmod2_cases_mc (y i) with hy | hy <;>
      simp [hx, hy, inner_magicT_perp, hTpT]
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

/-- Every magic code state `|L̂⟩` is normalized (`‖|L̂⟩‖ = 1`). -/
@[simp]
theorem norm_magicCodeState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : TauCeti.LinearCode (ZMod 2) ι) :
    ‖magicCodeState L‖ = 1 := by
  have hsq : ‖magicCodeState L‖ ^ 2 = 1 := by
    have hin : ⟪magicCodeState L, magicCodeState L⟫_ℂ = 1 := by
      rw [magicCodeState_eq, inner_smul_left, inner_smul_right, sum_inner]
      simp_rw [inner_sum, inner_magicBasisState]
      have hsum : (∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
          ∑ y ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
            if x = y then (1 : ℂ) else 0) =
          ((2 : ℂ) ^ Module.finrank (ZMod 2) L) := by
        have h1 : ∀ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
            (∑ y ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset,
              if x = y then (1 : ℂ) else 0) = 1 := fun x hx ↦ by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact (h hx).elim
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_linearCode]
        push_cast; rfl
      rw [hsum]
      simp only [map_inv₀, Complex.conj_ofReal]
      rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    rw [inner_self_eq_norm_sq_to_K] at hin
    have hre : ((‖magicCodeState L‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using hin
    exact Complex.ofReal_injective hre
  nlinarith [norm_nonneg (magicCodeState L)]

/-- `Z(v)` shifts magic-basis states: `Z(v) |x̂⟩ = |x + v̂⟩`. -/
theorem pauliZ_toLin_magicBasisState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : ι → ZMod 2) :
    (PauliOp.pauliZ v).toLin (magicBasisState x) = magicBasisState (x + v) := by
  ext y
  rw [pauliOp_toLin_apply, magicBasisState_apply, magicBasisState_apply]
  simp only [PauliOp.phase_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_pauliZ, ZMod.val_zero,
    pow_zero, one_mul, Pi.zero_apply, add_zero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases_mc (x i) with hx | hx <;> rcases zmod2_cases_mc (v i) with hv | hv <;>
    rcases zmod2_cases_mc (y i) with hy | hy <;>
    simp [hx, hv, hy, h11, magicT_eq, magicTPerp_eq, ZMod.val_one]

/-- **Eq. (244)** (`main.tex:244`): `χ(L̂) ≤ χ(T^{⊗ m})` for every binary linear code `L ⊆ 𝔽_2^m`.
-/
theorem stabilizerRank_magicCodeState_le_magicT {m : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin m)) :
    stabilizerRank (magicCodeState L) ≤ stabilizerRank (tensorPow magicT m) := by
  let k := Module.finrank (ZMod 2) L
  let b : Module.Basis (Fin k) (ZMod 2) L := Module.finBasis (ZMod 2) L
  let proj : ℕ → QubitHilbert (Fin m) := fun j ↦
    Nat.recOn j (tensorPow magicT m) fun r prev ↦
      if h : r < k then pauliProj (PauliOp.pauliZ (b ⟨r, h⟩ : Fin m → ZMod 2)) prev else prev
  have hrank : ∀ j, stabilizerRank (proj j) ≤ stabilizerRank (tensorPow magicT m) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ r ih =>
      simp only [proj]
      split_ifs with h
      · have hsq : PauliOp.pauliZ (b ⟨r, h⟩ : Fin m → ZMod 2) *
            PauliOp.pauliZ (b ⟨r, h⟩ : Fin m → ZMod 2) = 1 := by
          rw [PauliOp.pauliZ_mul_pauliZ]
          have h0 : (b ⟨r, h⟩ : Fin m → ZMod 2) + (b ⟨r, h⟩ : Fin m → ZMod 2) = 0 := by
            ext i; simp only [Pi.add_apply, Pi.zero_apply]
            rcases zmod2_cases_mc ((b ⟨r, h⟩ : Fin m → ZMod 2) i) with hi | hi <;>
              (rw [hi]; decide)
          rw [h0, PauliOp.pauliZ_zero]
        exact (stabilizerRank_pauliProj_le hsq _).trans ih
      · exact ih
  have hformula : ∀ j (hj : j ≤ k),
      proj j = ((2 : ℂ)⁻¹) ^ j •
        ∑ c : Fin j → ZMod 2,
          magicBasisState (∑ i : Fin j, c i • (b ⟨i.val, by omega⟩ : Fin m → ZMod 2)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [proj, pow_zero, one_smul]
      rw [Finset.sum_eq_single (0 : Fin 0 → ZMod 2)]
      · simp [magicBasisState_zero]
      · intro c _ hc; exact (hc (Subsingleton.elim _ _)).elim
      · intro h; exact (h (mem_univ _)).elim
    | succ r ih =>
      intro hr
      have hlt : r < k := by omega
      have hproj_succ : proj (r + 1) =
          pauliProj (PauliOp.pauliZ (b ⟨r, hlt⟩ : Fin m → ZMod 2)) (proj r) := by
        change (if h : r < k then
            pauliProj (PauliOp.pauliZ (b ⟨r, h⟩ : Fin m → ZMod 2)) (proj r) else proj r) = _
        simp [hlt]
      rw [hproj_succ, ih (by omega), pauliProj_apply, map_smul, map_sum, ← smul_add,
        smul_smul, pow_succ']
      congr 1
      simp_rw [pauliZ_toLin_magicBasisState]
      have hsplit : (∑ c : Fin (r + 1) → ZMod 2,
            magicBasisState (∑ i : Fin (r + 1), c i • (b ⟨i.val, by omega⟩ : Fin m → ZMod 2))) =
          (∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) → ZMod 2 ↦ c (Fin.last r) = 0),
            magicBasisState (∑ i : Fin (r + 1), c i • (b ⟨i.val, by omega⟩ : Fin m → ZMod 2))) +
          (∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) → ZMod 2 ↦ c (Fin.last r) ≠ 0),
            magicBasisState (∑ i : Fin (r + 1), c i • (b ⟨i.val, by omega⟩ : Fin m → ZMod 2))) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun (c : Fin r → ZMod 2) _ ↦ Fin.snoc c 0) ?_ ?_ ?_ ?_
        · intro c _; simp [Fin.snoc_last]
        · intro c₁ _ c₂ _ h; ext i
          have := congrFun h i.castSucc
          simpa [Fin.snoc_castSucc] using this
        · intro c hc
          have hlast : c (Fin.last r) = 0 := (Finset.mem_filter.mp hc).2
          refine ⟨fun i ↦ c i.castSucc, mem_univ _, funext fun i ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.snoc_last, hlast]
          · simp [Fin.snoc_castSucc]
        · intro c _
          congr 1; rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
      · refine Finset.sum_bij (fun (c : Fin r → ZMod 2) _ ↦ Fin.snoc c 1) ?_ ?_ ?_ ?_
        · intro c _; simp [Fin.snoc_last]
        · intro c₁ _ c₂ _ h; ext i
          have := congrFun h i.castSucc
          simpa [Fin.snoc_castSucc] using this
        · intro c hc
          have hlast : c (Fin.last r) = 1 :=
            (zmod2_cases_mc (c (Fin.last r))).resolve_left (Finset.mem_filter.mp hc).2
          refine ⟨fun i ↦ c i.castSucc, mem_univ _, funext fun i ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [Fin.snoc_last, hlast]
          · simp [Fin.snoc_castSucc]
        · intro c _
          congr 1; rw [Fin.sum_univ_castSucc, Fin.snoc_last, one_smul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
  have hprojk : proj k = ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) • magicCodeState L := by
    rw [hformula k le_rfl, magicCodeState_eq, smul_smul]
    have hsum_eq : (∑ c : Fin k → ZMod 2,
          magicBasisState (∑ i : Fin k, c i • (b i : Fin m → ZMod 2))) =
        ∑ x ∈ (Set.toFinite (L : Set (Fin m → ZMod 2))).toFinset, magicBasisState x := by
      refine Finset.sum_bij
        (fun (c : Fin k → ZMod 2) _ ↦ ∑ i : Fin k, c i • (b i : Fin m → ZMod 2)) ?_ ?_ ?_
        (fun _ _ ↦ rfl)
      · intro c _
        rw [Set.Finite.mem_toFinset]
        exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L _ (b i).2
      · intro c₁ _ c₂ _ h
        have heq : (∑ i : Fin k, c₁ i • b i) = ∑ i : Fin k, c₂ i • b i := by
          apply Subtype.ext; simpa using h
        have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent (c₁ - c₂)
          (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heq)
        ext i; exact sub_eq_zero.mp (hlin i)
      · intro x hx
        have hxL : x ∈ L := (Set.Finite.mem_toFinset _).mp hx
        refine ⟨b.repr ⟨x, hxL⟩, mem_univ _, ?_⟩
        have hsum : (∑ i : Fin k, b.repr ⟨x, hxL⟩ i • b i : L).val = x :=
          congrArg Subtype.val (b.sum_repr ⟨x, hxL⟩)
        rw [Submodule.coe_sum] at hsum
        exact hsum
    rw [hsum_eq]
    congr 1
    have hsq : ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) =
        ((2 : ℂ)⁻¹) ^ k := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), inv_pow]
      push_cast; rfl
    exact hsq.symm
  have hne : ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
  calc
    stabilizerRank (magicCodeState L)
      = stabilizerRank (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) • magicCodeState L) :=
        (stabilizerRank_smul hne _).symm
    _ = stabilizerRank (proj k) := by rw [hprojk]
    _ ≤ stabilizerRank (tensorPow magicT m) := hrank k

private def singleA {m : ℕ} (q : Fin m) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  Complex.exp (-(Complex.I * Real.pi / 4)) •
    (singleS q * (PauliOp.pauliX (Pi.single q 1)).toMatrix)

private lemma isCliffordUnitary_singleA {m : ℕ} (q : Fin m) :
    IsCliffordUnitary (singleA q) := by
  refine isCliffordUnitary_smul
    (isCliffordUnitary_mul (isCliffordUnitary_singleS q) (isCliffordUnitary_pauli _)) ?_
  have h : -(Complex.I * Real.pi / 4) = (-(Real.pi / 4) : ℝ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma singleA_magicBasisState {m : ℕ} (q : Fin m) (x : Fin m → ZMod 2) :
    Matrix.toEuclideanLin (singleA q) (magicBasisState x) =
      (-1 : ℂ) ^ (x q).val • magicBasisState x := by
  ext y
  rw [singleA, map_smul, LinearMap.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, toEuclideanLin_mul_apply, singleS_apply_ofLp, ← PauliOp.toLin_def,
    pauliOp_toLin_apply, magicBasisState_apply, magicBasisState_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
  rw [← Finset.mul_prod_erase _ _ (mem_univ q), ← Finset.mul_prod_erase _ _ (mem_univ q)]
  have hrest : (∏ i ∈ Finset.univ.erase q,
        (if x i = 0 then magicT else magicTPerp).ofLp
          (fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) i)) =
      ∏ i ∈ Finset.univ.erase q,
        (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ q := Finset.ne_of_mem_erase hi
    simp [hne]
  rw [hrest]
  have hsingle : Complex.exp (-(Complex.I * Real.pi / 4)) *
      (Complex.I ^ (y q).val *
        (if x q = 0 then magicT else magicTPerp).ofLp
          (fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) q)) =
      (-1 : ℂ) ^ (x q).val * (if x q = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y q) := by
    have hA_on : ∀ ψ : QubitHilbert (Fin 1),
        (Matrix.toEuclideanLin cliffordA ψ).ofLp (fun _ ↦ y q) =
          Complex.exp (-(Complex.I * Real.pi / 4)) *
            (Complex.I ^ (y q).val *
              ψ.ofLp (fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) q)) :=
      fun ψ ↦ by
      rw [cliffordA_eq, map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_mul_apply, singleS_apply_ofLp, ← PauliOp.toLin_def, pauliOp_toLin_apply]
      simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
        pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
      have harg : ((fun _ : Fin 1 ↦ y q) + fun _ ↦ (1 : ZMod 2)) =
          fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) q :=
        funext fun _ ↦ by simp
      rw [harg]
    rcases zmod2_cases_mc (x q) with h0 | h1
    · simp only [h0, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul]
      rw [← hA_on magicT, cliffordA_magicT]
    · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, ZMod.val_one, pow_one]
      rw [← hA_on magicTPerp, cliffordA_magicTPerp, PiLp.neg_apply]; ring
  calc
    Complex.exp (-(Complex.I * Real.pi / 4)) *
        (Complex.I ^ (y q).val *
          ((if x q = 0 then magicT else magicTPerp).ofLp
              (fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) q) *
            ∏ i ∈ Finset.univ.erase q,
              (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i)))
      = (Complex.exp (-(Complex.I * Real.pi / 4)) *
          (Complex.I ^ (y q).val *
            (if x q = 0 then magicT else magicTPerp).ofLp
              (fun _ ↦ (y + (Pi.single q 1 : Fin m → ZMod 2)) q))) *
          ∏ i ∈ Finset.univ.erase q,
            (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i) := by ring
    _ = _ := by rw [hsingle]; ring

/-- **Eq. (281)** (`main.tex:281`): `χ(L̂) ≤ 2^{m - k}` for any `[m, k]` binary linear code `L`. -/
theorem stabilizerRank_magicCodeState_le_two_pow_codim {m : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin m)) :
    stabilizerRank (magicCodeState L) ≤ 2 ^ (m - Module.finrank (ZMod 2) L) := by
  have hAu : ∀ u : Fin m → ZMod 2,
      ∃ U : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ, IsCliffordUnitary U ∧
        ∀ x : Fin m → ZMod 2, Matrix.toEuclideanLin U (magicBasisState x) =
          (-1 : ℂ) ^ (u ⬝ᵥ x).val • magicBasisState x := by
    intro u
    have hS : ∀ S : Finset (Fin m),
        ∃ U : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ, IsCliffordUnitary U ∧
          ∀ x : Fin m → ZMod 2, Matrix.toEuclideanLin U (magicBasisState x) =
            (-1 : ℂ) ^ (∑ j ∈ S, u j * x j).val • magicBasisState x := by
      intro S
      induction S using Finset.induction with
      | empty =>
        refine ⟨1, isCliffordUnitary_one, fun x ↦ ?_⟩
        simp
      | @insert q S hq ih =>
        obtain ⟨U, hU, hUact⟩ := ih
        rcases zmod2_cases_mc (u q) with h0 | h1
        · refine ⟨U, hU, fun x ↦ ?_⟩
          rw [hUact, Finset.sum_insert hq, h0, zero_mul, zero_add]
        · refine ⟨singleA q * U, isCliffordUnitary_mul (isCliffordUnitary_singleA q) hU,
            fun x ↦ ?_⟩
          rw [toEuclideanLin_mul_apply, hUact, map_smul, singleA_magicBasisState, smul_smul,
            Finset.sum_insert hq, h1, one_mul]
          congr 1
          have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
          rcases zmod2_cases_mc (x q) with hx | hx <;>
            rcases zmod2_cases_mc (∑ j ∈ S, u j * x j) with hs | hs <;>
            simp [hx, hs, ZMod.val_one, h11]
    exact hS Finset.univ
  have hket0 : ket (0 : Fin m → ZMod 2) =
      ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) • ∑ x : Fin m → ZMod 2, magicBasisState x := by
    ext y
    rw [ket_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [magicBasisState_apply]
    rw [← Fintype.prod_sum (fun (i : Fin m) (b : ZMod 2) ↦
      (if b = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i))]
    have hfac : ∀ i : Fin m,
        (∑ b : ZMod 2, (if b = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i)) =
          if y i = 0 then (Real.sqrt 2 : ℂ) else 0 := fun i ↦ by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      rcases zmod2_cases_mc (y i) with h0 | h1
      · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, magicT_eq, magicTPerp_eq,
          mkQubit_apply, h0]
        have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp
        have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
        field_simp [hne]; rw [sq, hsq]; norm_num
      · simp [h1, show (1 : ZMod 2) ≠ 0 by decide, magicT_eq, magicTPerp_eq]
    simp_rw [hfac]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [↓reduceIte, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Complex.ofReal_pow, ← sqrt_two_pow_mc]
      exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (by positivity)))).symm
    · simp only [hy0, ↓reduceIte]
      have hex : ∃ i : Fin m, y i ≠ 0 := by
        by_contra hall; push Not at hall; exact hy0 (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
  let d := Module.finrank (ZMod 2) L.euclideanDual
  have hd_eq : d = m - Module.finrank (ZMod 2) L := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual L
    rw [Fintype.card_fin] at hsum; omega
  let b : Module.Basis (Fin d) (ZMod 2) L.euclideanDual := Module.finBasis (ZMod 2) L.euclideanDual
  have hstep_all : ∀ j (hj : j ≤ d),
      ∃ ψ : QubitHilbert (Fin m), stabilizerRank ψ ≤ 2 ^ j ∧
        ψ = ((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) • ((2 : ℂ) ^ j •
          ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 ↦
            ∀ i : Fin j, (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0),
            magicBasisState x) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨ket (0 : Fin m → ZMod 2), ?_, ?_⟩
      · rw [stabilizerRank_eq_one_of_isStabilizerState (isStabilizerState_ket _), pow_zero]
      · rw [hket0, pow_zero, one_smul]
        congr 1; simp
    | succ r ih =>
      intro hr
      obtain ⟨ψ, hψ_rank, hψ_eq⟩ := ih (by omega)
      obtain ⟨U, hU, hUact⟩ := hAu (b ⟨r, by omega⟩ : Fin m → ZMod 2)
      refine ⟨ψ + Matrix.toEuclideanLin U ψ, ?_, ?_⟩
      · calc
          stabilizerRank (ψ + Matrix.toEuclideanLin U ψ)
            ≤ stabilizerRank ψ + stabilizerRank (Matrix.toEuclideanLin U ψ) :=
              stabilizerRank_add_le _ _
          _ = stabilizerRank ψ + stabilizerRank ψ := by rw [stabilizerRank_clifford hU]
          _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add hψ_rank hψ_rank
          _ = 2 ^ (r + 1) := by ring
      · rw [hψ_eq, map_smul, map_smul, map_sum, ← smul_add, ← smul_add, pow_succ,
          ← smul_smul ((2 : ℂ) ^ r) (2 : ℂ)]
        congr 2
        simp_rw [hUact]
        rw [← Finset.sum_add_distrib]
        have hpart := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun x : Fin m → ZMod 2 ↦
            ∀ i : Fin r, (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0)
          (fun x : Fin m → ZMod 2 ↦ (b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0)
          (fun x ↦ magicBasisState x +
            (-1 : ℂ) ^ ((b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x).val • magicBasisState x)).symm
        rw [hpart]
        have hkill : ∑ x ∈ (Finset.univ.filter fun x : Fin m → ZMod 2 ↦
              ∀ i : Fin r, (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0).filter
              (fun x ↦ ¬ (b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0),
              (magicBasisState x +
                (-1 : ℂ) ^ ((b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x).val •
                  magicBasisState x) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have h1 := (zmod2_cases_mc _).resolve_left (Finset.mem_filter.mp hx).2
            rw [h1, ZMod.val_one, pow_one, neg_one_smul, add_neg_cancel]
        rw [hkill, add_zero]
        have hkeep : ∑ x ∈ (Finset.univ.filter fun x : Fin m → ZMod 2 ↦
              ∀ i : Fin r, (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0).filter
              (fun x ↦ (b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0),
              (magicBasisState x +
                (-1 : ℂ) ^ ((b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x).val •
                  magicBasisState x) =
            (2 : ℂ) • ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 2 ↦
              ∀ i : Fin (r + 1), (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0),
              magicBasisState x := by
          rw [Finset.smul_sum, Finset.filter_filter]
          have hfil_eq : Finset.univ.filter (fun x : Fin m → ZMod 2 ↦
              (∀ i : Fin r, (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0) ∧
                (b ⟨r, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0) =
              Finset.univ.filter (fun x : Fin m → ZMod 2 ↦
                ∀ i : Fin (r + 1), (b ⟨i.val, by omega⟩ : Fin m → ZMod 2) ⬝ᵥ x = 0) := by
            ext x
            simp only [Finset.mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩ i
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
              · exact h1 ⟨i.val, hlt⟩
              · simpa [heq] using h2
            · intro h
              exact ⟨fun i ↦ h ⟨i.val, by omega⟩, h ⟨r, by omega⟩⟩
          rw [hfil_eq]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have h0 := (Finset.mem_filter.mp hx).2 ⟨r, by omega⟩
          rw [h0, ZMod.val_zero, pow_zero, one_smul, two_smul]
        exact hkeep
  obtain ⟨ψ, hψ_rank, hψ_eq⟩ := hstep_all d le_rfl
  have hfil_L : Finset.univ.filter (fun x : Fin m → ZMod 2 ↦
        ∀ i : Fin d, (b i : Fin m → ZMod 2) ⬝ᵥ x = 0) =
      (Set.toFinite (L : Set (Fin m → ZMod 2))).toFinset := by
    ext x
    simp only [Finset.mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset]
    conv_rhs => rw [← Submodule.euclideanDual_euclideanDual L]
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual]
    constructor
    · intro h y hy
      have hrepr : (∑ i : Fin d, b.repr ⟨y, hy⟩ i • b i : L.euclideanDual).val = y :=
        congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at hrepr
      rw [← hrepr]
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi := congrArg (b.repr ⟨y, hy⟩ i * ·) (h i)
        simpa [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hi
    · intro h i; exact h (b i) (b i).2
  have hψ_code : ψ = (((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) * (2 : ℂ) ^ d *
      (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)) • magicCodeState L := by
    rw [hψ_eq, hfil_L, magicCodeState_eq, smul_smul, smul_smul, mul_assoc, mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))),
      mul_one]
  have hcoef_ne : (((Real.sqrt ((2 : ℝ) ^ m) : ℂ)⁻¹) * (2 : ℂ) ^ d *
      (Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))) ?_
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [← hd_eq]
  calc
    stabilizerRank (magicCodeState L)
      = stabilizerRank ψ := by rw [hψ_code, stabilizerRank_smul hcoef_ne]
    _ ≤ 2 ^ d := hψ_rank

end MagicCodeBasics

/-! ### 2. Code contraction (Eqs. (265)–(269)) and Theorem 4 (`code bound thm`) -/

section Theorem4

/-- **Eqs. (265)–(267)** (`main.tex:265-267`): contracting `⟨T|^{⊗ k}` on an information set of a
binary linear code `L ⊆ 𝔽_2^m` of dimension `k` yields `|T⟩^{⊗ (m - k)}`, hence
`χ(T^{⊗ (m - k)}) ≤ χ(T^{⊗ k}) χ(L̂)`. -/
theorem stabilizerRank_magicT_sub_le_mul_magicCodeState {m : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin m)) :
    stabilizerRank (tensorPow magicT (m - Module.finrank (ZMod 2) L)) ≤
      stabilizerRank (tensorPow magicT (Module.finrank (ZMod 2) L)) *
        stabilizerRank (magicCodeState L) := by
  let k := Module.finrank (ZMod 2) L
  obtain ⟨s, hs_fin, hs_info⟩ := TauCeti.exists_isInformationSet L
  let sFin : Finset (Fin m) := hs_fin.toFinset
  have hcard_s : sFin.card = k := by
    have hnc := hs_info.ncard_eq_finrank
    rw [Set.ncard_eq_toFinset_card s hs_fin] at hnc
    exact hnc
  have hcard_sc : sFinᶜ.card = m - k := by
    rw [Finset.card_compl, Fintype.card_fin, hcard_s]
  let e1 : Fin k ≃ { i : Fin m // i ∈ sFin } := (Finset.equivFinOfCardEq hcard_s).symm
  let e2 : Fin (m - k) ≃ { i : Fin m // i ∉ sFin } :=
    (Finset.equivFinOfCardEq hcard_sc).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let e : Fin k ⊕ Fin (m - k) ≃ Fin m :=
    (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ sFin))
  have hreidx : ∀ x : Fin m → ZMod 2,
      reindexState e.symm (magicBasisState x) =
        tensorProd (magicBasisState (x ∘ e ∘ Sum.inl))
          (magicBasisState (x ∘ e ∘ Sum.inr)) := fun x ↦ by
    ext y
    rw [reindexState_apply, tensorProd_apply, magicBasisState_apply, magicBasisState_apply,
      magicBasisState_apply]
    refine (Fintype.prod_equiv e.symm _
      (fun j : Fin k ⊕ Fin (m - k) ↦
        (if x (e j) = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y j))
      (fun i ↦ by
        simp only [Function.comp_apply, Equiv.apply_symm_apply])).trans ?_
    rw [Fintype.prod_sum_type]; rfl
  have hctr : contractLeft (tensorPow magicT k) (reindexState e.symm (magicCodeState L)) =
      ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) • tensorPow magicT (m - k) := by
    rw [magicCodeState_eq, reindexState_smul, reindexState_sum, contractLeft_smul_right,
      contractLeft_sum_right]
    simp_rw [hreidx, contractLeft_tensorProd, ← magicBasisState_zero k, inner_magicBasisState]
    rw [Finset.sum_eq_single (0 : Fin m → ZMod 2)]
    · have h0l : (0 : Fin m → ZMod 2) ∘ e ∘ Sum.inl = 0 := rfl
      have h0r : (0 : Fin m → ZMod 2) ∘ e ∘ Sum.inr = 0 := rfl
      rw [h0l, h0r, magicBasisState_zero]
      simp only [↓reduceIte, one_smul]
      rfl
    · intro x hx hx0
      have hne : (0 : Fin k → ZMod 2) ≠ x ∘ e ∘ Sum.inl := by
        intro h
        apply hx0
        have hxL : x ∈ L := (Set.Finite.mem_toFinset _).mp hx
        have heq : (⟨x, hxL⟩ : L) = (0 : L) := hs_info.ext fun ⟨i, hi⟩ ↦ by
          have hiFin : i ∈ sFin := (Set.Finite.mem_toFinset hs_fin).mpr hi
          let j : Fin k := e1.symm ⟨i, hiFin⟩
          have hej : e (Sum.inl j) = i := by
            simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.sumCompl_apply_inl, j, Equiv.apply_symm_apply]
          have h0j := congrFun h j
          simpa [Function.comp_apply, hej] using h0j.symm
        exact congrArg Subtype.val heq
      simp [hne]
    · intro hmem
      exact (hmem ((Set.Finite.mem_toFinset _).mpr L.zero_mem)).elim
  have hne : ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
  calc
    stabilizerRank (tensorPow magicT (m - k))
      = stabilizerRank (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) • tensorPow magicT (m - k)) :=
        (stabilizerRank_smul hne _).symm
    _ = stabilizerRank (contractLeft (tensorPow magicT k)
          (reindexState e.symm (magicCodeState L))) := by rw [hctr]
    _ ≤ stabilizerRank (tensorPow magicT k) *
          stabilizerRank (reindexState e.symm (magicCodeState L)) :=
        stabilizerRank_contractLeft_le _ _
    _ = stabilizerRank (tensorPow magicT k) * stabilizerRank (magicCodeState L) := by
        rw [stabilizerRank_reindex]

/-- `ℓ`-fold block direct sum of a binary linear code `L ⊆ 𝔽_2^m`, living in `𝔽_2^{ℓ m}`. -/
private def blockDirectSumCode {m : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin m)) (ℓ : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin (ℓ * m)) where
  carrier := { x | ∀ j : Fin ℓ, (fun r : Fin m ↦ x (finProdFinEquiv (j, r))) ∈ L }
  add_mem' := fun hx hy j ↦ L.add_mem (hx j) (hy j)
  zero_mem' := fun _ ↦ L.zero_mem
  smul_mem' := fun c _ hx j ↦ L.smul_mem c (hx j)

private lemma finrank_blockDirectSumCode {m : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin m))
    (ℓ : ℕ) :
    Module.finrank (ZMod 2) (blockDirectSumCode L ℓ) = ℓ * Module.finrank (ZMod 2) L := by
  let e : blockDirectSumCode L ℓ ≃ₗ[ZMod 2] (Fin ℓ → L) :=
    { toFun := fun x j ↦ ⟨fun r ↦ x.1 (finProdFinEquiv (j, r)), x.2 j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ (f (finProdFinEquiv.symm i).1).1 (finProdFinEquiv.symm i).2, fun j ↦ by
          have : (fun r : Fin m ↦ (f (finProdFinEquiv.symm (finProdFinEquiv (j, r))).1).1
              (finProdFinEquiv.symm (finProdFinEquiv (j, r))).2) = (f j).1 := by
            ext r; simp
          rw [this]; exact (f j).2⟩
      left_inv := fun x ↦ by
        ext i
        change x.1 (finProdFinEquiv (finProdFinEquiv.symm i)) = x.1 i
        rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun f ↦ by ext j r; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma stabilizerRank_magicCodeState_blockDirectSum_le {m : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin m)) (ℓ : ℕ) :
    stabilizerRank (magicCodeState (blockDirectSumCode L ℓ)) ≤
      stabilizerRank (magicCodeState L) ^ ℓ := by
  induction ℓ with
  | zero =>
    have h0 : magicCodeState (blockDirectSumCode L 0) = ket (0 : Fin (0 * m) → ZMod 2) := by
      have hfr0 : Module.finrank (ZMod 2) (blockDirectSumCode L 0) = 0 := by
        rw [finrank_blockDirectSumCode, zero_mul]
      have hzero : ∀ z : Fin (0 * m) → ZMod 2, z = 0 :=
        fun z ↦ funext fun i ↦ absurd i.isLt (by simp)
      ext y
      rw [magicCodeState_eq, hfr0, pow_zero, Real.sqrt_one]
      have hset : (Set.toFinite (blockDirectSumCode L 0 : Set (Fin (0 * m) → ZMod 2))).toFinset =
          {0} := by
        ext x; simp [hzero x]
      rw [hset, Finset.sum_singleton]
      simp [ket_apply, magicBasisState_apply, hzero y]
    rw [h0, pow_zero, stabilizerRank_eq_one_of_isStabilizerState (isStabilizerState_ket _)]
  | succ r ih =>
    let e : Fin m ⊕ Fin (r * m) ≃ Fin ((r + 1) * m) :=
      finSumFinEquiv.trans (finCongr (by ring : m + r * m = (r + 1) * m))
    have hsplit : reindexState e.symm (magicCodeState (blockDirectSumCode L (r + 1))) =
        tensorProd (magicCodeState L) (magicCodeState (blockDirectSumCode L r)) := by
      let eIdx : Fin m ⊕ Fin (r * m) ≃ Fin (r + 1) × Fin m :=
        e.trans finProdFinEquiv.symm
      have heq : magicCodeState (blockDirectSumCode L (r + 1)) =
          reindexState e
            (tensorProd (magicCodeState L) (magicCodeState (blockDirectSumCode L r))) := by
        rw [magicCodeState_eq, magicCodeState_eq, magicCodeState_eq, tensorProd_smul_left,
          tensorProd_smul_right, smul_smul, reindexState_smul]
        have hcoef : ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2)
              (blockDirectSumCode L (r + 1))) : ℂ)⁻¹) =
            ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)⁻¹) *
              ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) (blockDirectSumCode L r)) : ℂ)⁻¹) := by
          rw [finrank_blockDirectSumCode, finrank_blockDirectSumCode, ← mul_inv,
            ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), ← pow_add]
          congr 3; ring
        rw [hcoef]
        congr 1
        rw [tensorProd_sum_left, reindexState_sum]
        simp_rw [tensorProd_sum_right, reindexState_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun (x : Fin ((r + 1) * m) → ZMod 2) _ ↦ (x ∘ e ∘ Sum.inl, x ∘ e ∘ Sum.inr))
          ?_ ?_ ?_ ?_
        · intro x hx
          have hx' := (Set.Finite.mem_toFinset _).mp hx
          rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
          constructor
          · have h0 : x ∘ e ∘ Sum.inl = fun t : Fin m ↦ x (finProdFinEquiv (0, t)) := by
              ext t
              change x (finCongr (by ring) (finSumFinEquiv (Sum.inl t))) =
                x (finProdFinEquiv (0, t))
              congr 1
            rw [h0]; exact hx' 0
          · intro j
            have hj : (fun t : Fin m ↦ (x ∘ e ∘ Sum.inr) (finProdFinEquiv (j, t))) =
                fun t : Fin m ↦ x (finProdFinEquiv (j.succ, t)) := by
              ext t
              change x (finCongr (by ring) (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, t))))) =
                x (finProdFinEquiv (j.succ, t))
              congr 1; apply Fin.ext
              simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
                finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd, Fin.val_succ]
              ring
            rw [hj]; exact hx' j.succ
        · intro x₁ _ x₂ _ h
          have hl := congrArg Prod.fst h
          have hr := congrArg Prod.snd h
          ext i
          cases h' : e.symm i with
          | inl a =>
            have hi : i = e (Sum.inl a) := by rw [← h', Equiv.apply_symm_apply]
            rw [hi]; exact congrFun hl a
          | inr b =>
            have hi : i = e (Sum.inr b) := by rw [← h', Equiv.apply_symm_apply]
            rw [hi]; exact congrFun hr b
        · intro ⟨u, v⟩ huv
          rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at huv
          refine ⟨Sum.elim u v ∘ e.symm, ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]
            intro j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · have h0 :
                  (fun t : Fin m ↦ (Sum.elim u v ∘ e.symm) (finProdFinEquiv (0, t))) = u := by
                ext t
                have hpt : finProdFinEquiv (0, t) = e (Sum.inl t) := by
                  apply Fin.ext; simp [e, finProdFinEquiv]
                simp [hpt]
              rw [h0]; exact huv.1
            · have hj :
                  (fun t : Fin m ↦ (Sum.elim u v ∘ e.symm) (finProdFinEquiv (j'.succ, t))) =
                  fun t : Fin m ↦ v (finProdFinEquiv (j', t)) := by
                ext t
                have hpt :
                    finProdFinEquiv (j'.succ, t) = e (Sum.inr (finProdFinEquiv (j', t))) := by
                  apply Fin.ext
                  simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
                    finSumFinEquiv_apply_right, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_natAdd,
                    Fin.val_succ]
                  ring
                simp [hpt]
              rw [hj]; exact huv.2 j'
          · ext t <;> simp
        · intro x _
          ext y
          rw [reindexState_apply, tensorProd_apply, magicBasisState_apply, magicBasisState_apply,
            magicBasisState_apply]
          refine (Fintype.prod_equiv e.symm _
            (fun s : Fin m ⊕ Fin (r * m) ↦
              (if x (e s) = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y (e s)))
            (fun i ↦ by simp)).trans ?_
          rw [Fintype.prod_sum_type]; rfl
      rw [heq, reindexState_symm_apply]
    calc
      stabilizerRank (magicCodeState (blockDirectSumCode L (r + 1)))
        = stabilizerRank (reindexState e.symm (magicCodeState (blockDirectSumCode L (r + 1)))) :=
          (stabilizerRank_reindex _ _).symm
      _ = stabilizerRank (tensorProd (magicCodeState L)
            (magicCodeState (blockDirectSumCode L r))) := by rw [hsplit]
      _ ≤ stabilizerRank (magicCodeState L) *
            stabilizerRank (magicCodeState (blockDirectSumCode L r)) :=
          stabilizerRank_tensorProd_le _ _
      _ ≤ stabilizerRank (magicCodeState L) * stabilizerRank (magicCodeState L) ^ r :=
          Nat.mul_le_mul_left _ ih
      _ = stabilizerRank (magicCodeState L) ^ (r + 1) := by rw [pow_succ']

/-- **Eq. (269)** (`main.tex:269`): parallel `ℓ`-fold code contraction
`χ(T^{⊗ ℓ(m - k)}) ≤ χ(T^{⊗ ℓk}) χ(L̂)^ℓ`. -/
theorem stabilizerRank_magicT_mul_sub_le {m : ℕ}
    (L : TauCeti.LinearCode (ZMod 2) (Fin m)) (ℓ : ℕ) :
    stabilizerRank (tensorPow magicT (ℓ * (m - Module.finrank (ZMod 2) L))) ≤
      stabilizerRank (tensorPow magicT (ℓ * Module.finrank (ZMod 2) L)) *
        stabilizerRank (magicCodeState L) ^ ℓ := by
  have hctr := stabilizerRank_magicT_sub_le_mul_magicCodeState (blockDirectSumCode L ℓ)
  rw [finrank_blockDirectSumCode, ← Nat.mul_sub_left_distrib] at hctr
  exact hctr.trans (Nat.mul_le_mul_left _ (stabilizerRank_magicCodeState_blockDirectSum_le L ℓ))

private lemma polynomial_abs_eval_le (f : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |f.eval x| ≤ C * (x + 1) ^ f.natDegree := by
  refine ⟨(∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) + 1, by positivity, fun x hx ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * x ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg hx]
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * (x + 1) ^ f.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          x ^ i ≤ (x + 1) ^ i := pow_le_pow_left₀ hx (by linarith) i
          _ ≤ (x + 1) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hle
    _ = (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (x + 1) ^ f.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ ((∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) + 1) * (x + 1) ^ f.natDegree := by
        have hpow : (0 : ℝ) ≤ (x + 1) ^ f.natDegree := by positivity
        nlinarith

/-- **Theorem 4** (`code bound thm`, `main.tex:247-256`):
If `Ω(2^{γ n} / p(n)) ≤ χ(T^{⊗ n}) ≤ O(q(n) 2^{γ n})` for polynomials `p, q` (with `p(n) > 0`
eventually) and `γ : ℝ` (in particular any `γ > 0`), then for every binary linear code
`L ⊆ 𝔽_2^m` of dimension `k < m / 2`, `γ ≤ log₂(χ(L̂)) / (m - 2k)`. -/
theorem theorem_code_bound {p q : Polynomial ℝ} {γ : ℝ}
    (hp_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < p.eval (n : ℝ))
    (hlower : (fun n : ℕ ↦ (2 : ℝ) ^ (γ * (n : ℝ)) / p.eval (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (stabilizerRank (tensorPow magicT n) : ℝ)))
    (hupper : (fun n : ℕ ↦ (stabilizerRank (tensorPow magicT n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ q.eval (n : ℝ) * (2 : ℝ) ^ (γ * (n : ℝ))))
    {m : ℕ} (L : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hk : 2 * Module.finrank (ZMod 2) L < m) :
    γ ≤ Real.logb 2 (stabilizerRank (magicCodeState L) : ℝ) /
      ((m - 2 * Module.finrank (ZMod 2) L : ℕ) : ℝ) := by
  let k := Module.finrank (ZMod 2) L
  have hm_sub_pos : 0 < m - 2 * k := by omega
  have hmk_pos : 0 < m - k := by omega
  have hchi_pos_nat : 0 < stabilizerRank (magicCodeState L) := by
    refine stabilizerRank_pos_of_ne_zero ?_
    intro h; have := norm_magicCodeState L; rw [h, norm_zero] at this; norm_num at this
  have hchi_pos : (0 : ℝ) < (stabilizerRank (magicCodeState L) : ℝ) := by
    exact_mod_cast hchi_pos_nat
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m - 2 * k : ℕ) : ℝ))]
  by_contra hlt
  push Not at hlt
  set δ : ℝ := γ * ((m - 2 * k : ℕ) : ℝ) - Real.logb 2 (stabilizerRank (magicCodeState L) : ℝ)
  have hδ : 0 < δ := by linarith
  rw [Asymptotics.isBigO_iff] at hlower hupper
  obtain ⟨C₁, hC₁⟩ := hlower
  obtain ⟨C₂, hC₂⟩ := hupper
  rw [Filter.eventually_atTop] at hp_pos hC₁ hC₂
  obtain ⟨N₀, hN₀⟩ := hp_pos
  obtain ⟨N₁, hN₁⟩ := hC₁
  obtain ⟨N₂, hN₂⟩ := hC₂
  obtain ⟨Cp, hCp_pos, hCp⟩ := polynomial_abs_eval_le p
  obtain ⟨Cq, hCq_pos, hCq⟩ := polynomial_abs_eval_le q
  have hC₁_pos : 0 < max C₁ 1 := by positivity
  have hC₂_pos : 0 < max C₂ 1 := by positivity
  -- Derive an eventual polynomial upper bound on `2 ^ (δ * ℓ)`.
  let D : ℕ := p.natDegree + q.natDegree
  let K : ℝ := (max C₁ 1) * (max C₂ 1 + 1) * Cp * (Cq + 1) *
    (((m : ℝ) + 1) ^ p.natDegree) * (((m : ℝ) + 1) ^ q.natDegree)
  have hK_pos : 0 < K := by positivity
  have hpoly_bound : ∀ᶠ ℓ : ℕ in Filter.atTop,
      (2 : ℝ) ^ (δ * (ℓ : ℝ)) ≤ K * ((ℓ : ℝ) + 1) ^ D := by
    rw [Filter.eventually_atTop]
    refine ⟨max (max N₀ N₁) (N₂ + 1), fun ℓ hℓ ↦ ?_⟩
    have hℓ_pos : 1 ≤ ℓ := by omega
    have h_mk_ge : max N₀ N₁ ≤ ℓ * (m - k) := by
      have : ℓ ≤ ℓ * (m - k) := Nat.le_mul_of_pos_right ℓ hmk_pos
      omega
    have hp_val_pos : 0 < p.eval ((ℓ * (m - k) : ℕ) : ℝ) := hN₀ _ (by omega)
    have hlow_ℓ := hN₁ (ℓ * (m - k)) (by omega)
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (le_of_lt hp_val_pos)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hlow_ℓ
    have hlow_le : (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ)) ≤
        (max C₁ 1) * p.eval ((ℓ * (m - k) : ℕ) : ℝ) *
          (stabilizerRank (tensorPow magicT (ℓ * (m - k))) : ℝ) := by
      have h1 : (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ)) / p.eval ((ℓ * (m - k) : ℕ) : ℝ) ≤
          (max C₁ 1) * (stabilizerRank (tensorPow magicT (ℓ * (m - k))) : ℝ) :=
        hlow_ℓ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have h2 := (div_le_iff₀ hp_val_pos).mp h1
      linarith
    have hctr : (stabilizerRank (tensorPow magicT (ℓ * (m - k))) : ℝ) ≤
        (stabilizerRank (tensorPow magicT (ℓ * k)) : ℝ) *
          (stabilizerRank (magicCodeState L) : ℝ) ^ ℓ := by
      exact_mod_cast stabilizerRank_magicT_mul_sub_le L ℓ
    have hup_ℓ : (stabilizerRank (tensorPow magicT (ℓ * k)) : ℝ) ≤
        (max C₂ 1 + 1) * (Cq + 1) * (((m : ℝ) + 1) ^ q.natDegree) *
          ((ℓ : ℝ) + 1) ^ q.natDegree * (2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ)) := by
      by_cases hk0 : k = 0
      · have h0 : ℓ * k = 0 := by simp [hk0]
        rw [h0]
        have hT0 : stabilizerRank (tensorPow magicT 0) = 1 := by
          have : tensorPow magicT 0 = ket (0 : Fin 0 → ZMod 2) := by
            ext x; simp [ket_apply, tensorPow_apply, Subsingleton.elim x 0]
          rw [this, stabilizerRank_eq_one_of_isStabilizerState (isStabilizerState_ket _)]
        rw [hT0]; simp only [Nat.cast_one, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
        have h1 : (1 : ℝ) ≤ max C₂ 1 + 1 := by linarith [le_max_right C₂ 1]
        have h2 : (1 : ℝ) ≤ Cq + 1 := by linarith
        have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ q.natDegree :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
        have h4 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ q.natDegree :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (ℓ : ℝ) from Nat.cast_nonneg ℓ])
        nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity),
          mul_le_mul h3 h4 (by positivity) (by positivity)]
      · have hℓk_ge : N₂ ≤ ℓ * k := by
          have : ℓ ≤ ℓ * k := Nat.le_mul_of_pos_right ℓ (Nat.pos_of_ne_zero hk0)
          omega
        have hu := hN₂ (ℓ * k) hℓk_ge
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ)))] at hu
        have hq_b := hCq ((ℓ * k : ℕ) : ℝ) (Nat.cast_nonneg _)
        have hlk_le : ((ℓ * k : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((ℓ : ℝ) + 1) := by
          have : ℓ * k ≤ ℓ * m := Nat.mul_le_mul_left ℓ (by omega)
          have h1 : ((ℓ * k : ℕ) : ℝ) ≤ (ℓ : ℝ) * (m : ℝ) := by exact_mod_cast this
          nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) from Nat.cast_nonneg _,
            show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg _]
        have hq_b2 : |q.eval ((ℓ * k : ℕ) : ℝ)| ≤
            (Cq + 1) * (((m : ℝ) + 1) ^ q.natDegree) * ((ℓ : ℝ) + 1) ^ q.natDegree := by
          calc
            |q.eval ((ℓ * k : ℕ) : ℝ)| ≤ Cq * (((ℓ * k : ℕ) : ℝ) + 1) ^ q.natDegree := hq_b
            _ ≤ (Cq + 1) * (((m : ℝ) + 1) * ((ℓ : ℝ) + 1)) ^ q.natDegree :=
                mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hlk_le _)
                  (by positivity) (by positivity)
            _ = _ := by rw [mul_pow]; ring
        calc
          (stabilizerRank (tensorPow magicT (ℓ * k)) : ℝ)
            ≤ C₂ * (|q.eval ((ℓ * k : ℕ) : ℝ)| * (2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ))) := hu
          _ ≤ (max C₂ 1 + 1) *
                (((Cq + 1) * (((m : ℝ) + 1) ^ q.natDegree) * ((ℓ : ℝ) + 1) ^ q.natDegree) *
                  (2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ))) :=
              mul_le_mul (by linarith [le_max_left C₂ 1])
                (mul_le_mul_of_nonneg_right hq_b2 (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
    have hp_b2 : p.eval ((ℓ * (m - k) : ℕ) : ℝ) ≤
        Cp * (((m : ℝ) + 1) ^ p.natDegree) * ((ℓ : ℝ) + 1) ^ p.natDegree := by
      have hp_b := hCp ((ℓ * (m - k) : ℕ) : ℝ) (Nat.cast_nonneg _)
      rw [abs_of_pos hp_val_pos] at hp_b
      have hlmk_le : ((ℓ * (m - k) : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 1) * ((ℓ : ℝ) + 1) := by
        have : ℓ * (m - k) ≤ ℓ * m := Nat.mul_le_mul_left ℓ (Nat.sub_le m k)
        have h1 : ((ℓ * (m - k) : ℕ) : ℝ) ≤ (ℓ : ℝ) * (m : ℝ) := by exact_mod_cast this
        nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg _]
      calc
        p.eval ((ℓ * (m - k) : ℕ) : ℝ)
          ≤ Cp * (((ℓ * (m - k) : ℕ) : ℝ) + 1) ^ p.natDegree := hp_b
        _ ≤ Cp * (((m : ℝ) + 1) * ((ℓ : ℝ) + 1)) ^ p.natDegree :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hlmk_le _) (le_of_lt hCp_pos)
        _ = _ := by rw [mul_pow]; ring
    have hchi_rpow : (stabilizerRank (magicCodeState L) : ℝ) ^ ℓ =
        (2 : ℝ) ^ (Real.logb 2 (stabilizerRank (magicCodeState L) : ℝ) * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hchi_pos]
    have hcomb : (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ)) ≤
        K * ((ℓ : ℝ) + 1) ^ D *
          ((2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ)) *
            (2 : ℝ) ^ (Real.logb 2 (stabilizerRank (magicCodeState L) : ℝ) * (ℓ : ℝ))) := by
      have hstep1 : (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ)) ≤
          (max C₁ 1) * (Cp * (((m : ℝ) + 1) ^ p.natDegree) * ((ℓ : ℝ) + 1) ^ p.natDegree) *
            (((max C₂ 1 + 1) * (Cq + 1) * (((m : ℝ) + 1) ^ q.natDegree) *
                ((ℓ : ℝ) + 1) ^ q.natDegree * (2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ))) *
              (stabilizerRank (magicCodeState L) : ℝ) ^ ℓ) := by
        calc
          (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ))
            ≤ (max C₁ 1) * p.eval ((ℓ * (m - k) : ℕ) : ℝ) *
                (stabilizerRank (tensorPow magicT (ℓ * (m - k))) : ℝ) := hlow_le
          _ ≤ (max C₁ 1) * (Cp * (((m : ℝ) + 1) ^ p.natDegree) * ((ℓ : ℝ) + 1) ^ p.natDegree) *
                ((stabilizerRank (tensorPow magicT (ℓ * k)) : ℝ) *
                  (stabilizerRank (magicCodeState L) : ℝ) ^ ℓ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp_b2 (le_of_lt hC₁_pos)) hctr
                (Nat.cast_nonneg _) (by positivity)
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hup_ℓ (by positivity)) (by positivity)
      rw [hchi_rpow] at hstep1
      refine hstep1.trans (le_of_eq ?_)
      simp only [K, D, pow_add]; ring
    have hexp_eq : (2 : ℝ) ^ (γ * ((ℓ * (m - k) : ℕ) : ℝ)) =
        (2 : ℝ) ^ (δ * (ℓ : ℝ)) *
          ((2 : ℝ) ^ (γ * ((ℓ * k : ℕ) : ℝ)) *
            (2 : ℝ) ^ (Real.logb 2 (stabilizerRank (magicCodeState L) : ℝ) * (ℓ : ℝ))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hcast1 : ((ℓ * (m - k) : ℕ) : ℝ) = (ℓ : ℝ) * ((m : ℝ) - (k : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      have hcast2 : ((m - 2 * k : ℕ) : ℝ) = (m : ℝ) - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hcast3 : ((ℓ * k : ℕ) : ℝ) = (ℓ : ℝ) * (k : ℝ) := by rw [Nat.cast_mul]
      simp only [δ, hcast1, hcast2, hcast3]; ring
    rw [hexp_eq] at hcomb
    exact le_of_mul_le_mul_right hcomb (by positivity)
  -- Contradict exponential growth `2 ^ (δ * ℓ) ≤ K * (ℓ + 1) ^ D`.
  have hlog2_pos : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos (by norm_num))
  have htend : Filter.Tendsto
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
    have h2 : Filter.Tendsto (fun ℓ : ℕ ↦ (δ * Real.log 2) * ((ℓ : ℝ) + 1)) Filter.atTop
        Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hlog2_pos
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have h3 := h1.comp h2
    have hscale : Filter.Tendsto (fun ℓ : ℕ ↦
        (((δ * Real.log 2) ^ D)⁻¹ * Real.exp (δ * Real.log 2)) *
          (((δ * Real.log 2) * ((ℓ : ℝ) + 1)) ^ D *
            Real.exp (-((δ * Real.log 2) * ((ℓ : ℝ) + 1))))) Filter.atTop (nhds 0) := by
      simpa using h3.const_mul (((δ * Real.log 2) ^ D)⁻¹ * Real.exp (δ * Real.log 2))
    refine hscale.congr fun ℓ ↦ ?_
    rw [mul_pow (δ * Real.log 2) ((ℓ : ℝ) + 1),
      show -((δ * Real.log 2) * ((ℓ : ℝ) + 1)) =
        -(δ * Real.log 2) + -(δ * Real.log 2) * (ℓ : ℝ) by ring,
      Real.exp_add]
    have hne1 : (δ * Real.log 2) ^ D ≠ 0 := pow_ne_zero D (ne_of_gt hlog2_pos)
    have hne2 : Real.exp (δ * Real.log 2) * Real.exp (-(δ * Real.log 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      ((δ * Real.log 2) ^ D)⁻¹ * Real.exp (δ * Real.log 2) *
          ((δ * Real.log 2) ^ D * ((ℓ : ℝ) + 1) ^ D *
            (Real.exp (-(δ * Real.log 2)) * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ))))
        = (((δ * Real.log 2) ^ D)⁻¹ * (δ * Real.log 2) ^ D) *
            (Real.exp (δ * Real.log 2) * Real.exp (-(δ * Real.log 2))) *
            (((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ))) := by ring
      _ = ((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ)) := by
          rw [inv_mul_cancel₀ hne1, hne2, one_mul, one_mul]
  have hsmall : ∀ᶠ ℓ : ℕ in Filter.atTop,
      ((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ)) < K⁻¹ := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend K⁻¹ (inv_pos.mpr hK_pos)
    refine ⟨N, fun ℓ hℓ ↦ ?_⟩
    have h := hN ℓ hℓ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  obtain ⟨ℓ, hge_poly, hlt_small⟩ := (hpoly_bound.and hsmall).exists
  have hexp_eq : (2 : ℝ) ^ (δ * (ℓ : ℝ)) = Real.exp ((δ * Real.log 2) * (ℓ : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hmul_pos : 0 < Real.exp (-(δ * Real.log 2) * (ℓ : ℝ)) := Real.exp_pos _
  have h1 : (1 : ℝ) ≤ K * (((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hge_poly (le_of_lt hmul_pos)
    rw [hexp_eq, ← Real.exp_add, show (δ * Real.log 2) * (ℓ : ℝ) + -(δ * Real.log 2) * (ℓ : ℝ) = 0
      by ring, Real.exp_zero] at hmul
    linarith
  have h2 : K * (((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ))) < 1 := by
    calc
      K * (((ℓ : ℝ) + 1) ^ D * Real.exp (-(δ * Real.log 2) * (ℓ : ℝ)))
        < K * K⁻¹ := mul_lt_mul_of_pos_left hlt_small hK_pos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hK_pos)
  linarith

end Theorem4

end Papers.arxiv_2106_07740
