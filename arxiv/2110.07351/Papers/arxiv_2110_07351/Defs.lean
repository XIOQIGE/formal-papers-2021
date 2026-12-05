module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, "Shortened Polarization
   Kernels", arXiv:2110.07351 (v1), https://arxiv.org/abs/2110.07351. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Polarization Kernels, Kernel Codes, Partial Distances, and Equivalent Additions

Foundational definitions and algebraic invariants for binary polarization kernels over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$:

- **Polarization kernels and Arikan transforms**: `IsPolarizationKernel`, `arikanKernel`,
  `arikanMatrix`, `digitReversalPerm`, `kroneckerPower`, and `polarTransformMatrix`.
- **Kernel codes and partial distances**: `kernelCode`, `partialDist`, `partialDistProfile`,
  `kernelErrorExponent`, including the row-weight bound `partialDist_le_hammingNorm`
  (Lemma 3 / `\label{lemmaWT}`).
- **Equivalent row additions and upper-unitriangular reductions**: `addRowAbove`,
  `IsUpperUnitriangular`, invariance of kernel codes, partial distances, and error exponents
  (Proposition 1 / `\label{pAddRow}`), and existence of a minimum-weight reduced kernel
  `exists_reducedKernel`.

## Main declarations

- `Papers.arxiv_2110_07351.IsPolarizationKernel`, `Papers.arxiv_2110_07351.arikanKernel`,
  `Papers.arxiv_2110_07351.arikanMatrix`, `Papers.arxiv_2110_07351.digitReversalPerm`,
  `Papers.arxiv_2110_07351.kroneckerPower`, `Papers.arxiv_2110_07351.polarTransformMatrix`.
- `Papers.arxiv_2110_07351.kernelCode`, `Papers.arxiv_2110_07351.partialDist`,
  `Papers.arxiv_2110_07351.partialDistProfile`, `Papers.arxiv_2110_07351.kernelErrorExponent`,
  `Papers.arxiv_2110_07351.partialDist_le_hammingNorm`.
- `Papers.arxiv_2110_07351.addRowAbove`, `Papers.arxiv_2110_07351.IsUpperUnitriangular`,
  `Papers.arxiv_2110_07351.kernelCode_addRowAbove`,
  `Papers.arxiv_2110_07351.partialDist_addRowAbove`,
  `Papers.arxiv_2110_07351.kernelErrorExponent_addRowAbove`,
  `Papers.arxiv_2110_07351.exists_reducedKernel`.

## Source correspondence

From `arXiv:2110.07351v1`:

- `background.tex` §II-A–II-C: `IsPolarizationKernel`,
  `arikanKernel`, `arikanMatrix`, `digitReversalPerm`, `kroneckerPower`, `polarTransformMatrix`,
  `partialDist`, `partialDistProfile`, `kernelErrorExponent`.
- `shortening.tex` §II-A: `kernelCode`, `addRowAbove`,
  `kernelCode_addRowAbove`, `partialDist_addRowAbove`, `kernelErrorExponent_addRowAbove`.
- `shortening.tex` §III-A: `partialDist_le_hammingNorm`.
- `shortening.tex` §III-B (`\label{find_optimal_shortening}` line 2): `exists_reducedKernel`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`) for notes on `shortening.tex`
§II-B (Eqs. (12)–(13)).
-/

public section

open scoped Matrix BigOperators Kronecker
open Finset Function Matrix

namespace Papers.arxiv_2110_07351

private lemma hammingDist_eq_hammingNorm_sub {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x - y) := by
  simp [hammingDist, hammingNorm, sub_eq_zero]

/-! ### Polarization kernels and Arikan transforms -/

section Kernels

/-- A binary $l \times l$ matrix $K$ over $\mathbb{F}_2$ is a **polarization kernel** if it is
invertible (`IsUnit K`) and not upper-triangular under any column permutation. -/
@[expose] def IsPolarizationKernel {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) : Prop :=
  IsUnit K ∧ ¬ ∃ π : Equiv.Perm (Fin l), ∀ i j : Fin l, j < i → K i (π j) = 0

/-- Definitional unfolding of `IsPolarizationKernel`. -/
theorem isPolarizationKernel_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    IsPolarizationKernel K =
      (IsUnit K ∧ ¬ ∃ π : Equiv.Perm (Fin l), ∀ i j : Fin l, j < i → K i (π j) = 0) :=
  rfl

/-- Characterization of `IsPolarizationKernel`. -/
@[simp, grind =]
theorem isPolarizationKernel_iff {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} :
    IsPolarizationKernel K ↔
      IsUnit K ∧ ¬ ∃ π : Equiv.Perm (Fin l), ∀ i j : Fin l, j < i → K i (π j) = 0 :=
  Iff.rfl

/-- Every polarization kernel is invertible. -/
theorem IsPolarizationKernel.isUnit {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsPolarizationKernel K) : IsUnit K :=
  hK.1

/-- Any polarization kernel has dimension $l \ge 2$. -/
theorem IsPolarizationKernel.two_le {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsPolarizationKernel K) : 2 ≤ l := by
  by_contra! hlt
  apply hK.2
  refine ⟨Equiv.refl (Fin l), fun i j hij ↦ ?_⟩
  omega

/-- The standard $2 \times 2$ Arıkan polarization kernel
$F_1 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{F}_2$. -/
@[expose] def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1

/-- Entrywise evaluation of `arikanKernel`. -/
@[simp, grind =]
theorem arikanKernel_apply (i j : Fin 2) :
    arikanKernel i j = if i = 0 ∧ j = 1 then 0 else 1 :=
  rfl

/-- `arikanKernel` is invertible over $\mathbb{F}_2$ (it is self-inverse). -/
theorem isUnit_arikanKernel : IsUnit arikanKernel := by
  refine ⟨⟨arikanKernel, arikanKernel, ?_, ?_⟩, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `arikanKernel` is a genuine $2 \times 2$ polarization kernel. -/
theorem isPolarizationKernel_arikanKernel : IsPolarizationKernel arikanKernel := by
  refine ⟨isUnit_arikanKernel, ?_⟩
  rintro ⟨π, hπ⟩
  have h1 := hπ 1 0 (by decide)
  fin_cases π <;> simp at h1

/-- The $2^t \times 2^t$ Arıkan matrix $F_t = F_1^{\otimes t}$. -/
@[expose] def arikanMatrix : (t : ℕ) → Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2)
  | 0 => 1
  | t + 1 =>
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (arikanMatrix t ⊗ₖ arikanKernel)).submatrix
      (finCongr (by rw [pow_succ])) (finCongr (by rw [pow_succ]))

/-- Base case `arikanMatrix 0 = 1`. -/
@[simp, grind =]
theorem arikanMatrix_zero : arikanMatrix 0 = 1 :=
  rfl

/-- Low-digit-first base-$l$ reversal on `Fin (l ^ m)`. -/
@[expose] def digitReversalFun (l : ℕ) : (m : ℕ) → Fin (l ^ m) → Fin (l ^ m)
  | 0, x => x
  | m + 1, x =>
    ⟨(x.1 % l) * l ^ m + (digitReversalFun l m ⟨x.1 / l,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩).1, by
      rcases eq_or_ne l 0 with rfl | hl
      · exact absurd x.2 (by simp)
      · have hhl : 0 < l := Nat.pos_of_ne_zero hl
        have hrem : x.1 % l ≤ l - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hhl)
        have hrec := (digitReversalFun l m ⟨x.1 / l,
          Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩).2
        calc (x.1 % l) * l ^ m + _ < (x.1 % l) * l ^ m + l ^ m := Nat.add_lt_add_left hrec _
          _ = (x.1 % l + 1) * l ^ m := by ring
          _ ≤ l * l ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = l ^ (m + 1) := (pow_succ' l m).symm⟩

private def digitReversalHigh (l : ℕ) : (m : ℕ) → Fin (l ^ m) → Fin (l ^ m)
  | 0, x => x
  | m + 1, x =>
    ⟨(digitReversalFun l m ⟨x.1 % l ^ m,
        Nat.mod_lt _ (by
          rcases eq_or_ne l 0 with rfl | hl
          · exact absurd x.2 (by simp)
          · exact Nat.pow_pos (Nat.pos_of_ne_zero hl))⟩).1 * l + x.1 / l ^ m, by
      rcases eq_or_ne l 0 with rfl | hl
      · exact absurd x.2 (by simp)
      · have hlm : 0 < l ^ m := Nat.pow_pos (Nat.pos_of_ne_zero hl)
        have hdiv : x.1 / l ^ m < l :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact x.2)
        have hrec := (digitReversalFun l m ⟨x.1 % l ^ m, Nat.mod_lt _ hlm⟩).2
        calc _ * l + x.1 / l ^ m < _ * l + l := Nat.add_lt_add_left hdiv _
          _ = (_ + 1) * l := by ring
          _ ≤ l ^ m * l := Nat.mul_le_mul_right _ hrec
          _ = l ^ (m + 1) := (pow_succ l m).symm⟩

private lemma digitReversalFun_eq_high (l m : ℕ) (x : Fin (l ^ m)) :
    digitReversalFun l m x = digitReversalHigh l m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases eq_or_ne l 0 with rfl | hl
    · exact absurd x.2 (by simp)
    · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
      have hlm : 0 < l ^ m := Nat.pow_pos hlpos
      cases m with
      | zero =>
        ext
        simp only [digitReversalFun, digitReversalHigh, pow_zero, Nat.div_one, Nat.mod_one,
          zero_mul, zero_add, mul_one]
        have hx : x.1 < l := by simpa using x.2
        rw [Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, add_zero]
      | succ m =>
        ext
        change (x.1 % l) * l ^ (m + 1) +
            (digitReversalFun l (m + 1) ⟨x.1 / l,
              Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩).1 =
          (digitReversalFun l (m + 1) ⟨x.1 % l ^ (m + 1), Nat.mod_lt _ hlm⟩).1 * l +
            x.1 / l ^ (m + 1)
        rw [ih ⟨x.1 / l, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)⟩]
        simp only [digitReversalHigh, digitReversalFun]
        have hp : l ^ (m + 1) = l * l ^ m := pow_succ' l m
        have h1 : (⟨(x.1 / l) % l ^ m, Nat.mod_lt _ (Nat.pow_pos hlpos)⟩ : Fin (l ^ m)) =
            ⟨(x.1 % l ^ (m + 1)) / l, Nat.div_lt_of_lt_mul (by
              rw [← pow_succ']; exact Nat.mod_lt _ hlm)⟩ := by
          ext; dsimp only; rw [hp, Nat.mod_mul_right_div_self]
        have h2 : (x.1 / l) / l ^ m = x.1 / l ^ (m + 1) := by
          rw [Nat.div_div_eq_div_mul, ← hp]
        have h3 : (x.1 % l ^ (m + 1)) % l = x.1 % l := by
          rw [hp, Nat.mod_mul_right_mod]
        rw [h1, h2, h3]
        ring

/-- `digitReversalFun l m` is an involution. -/
theorem digitReversalFun_involutive (l m : ℕ) :
    Function.Involutive (digitReversalFun l m) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rcases eq_or_ne l 0 with rfl | hl
    · exact absurd x.2 (by simp)
    · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
      have hlm : 0 < l ^ m := Nat.pow_pos hlpos
      have hdiv_lt : x.1 / l ^ m < l :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact x.2)
      have houter :
          digitReversalFun l (m + 1) (digitReversalFun l (m + 1) x) =
          digitReversalFun l (m + 1) (digitReversalHigh l (m + 1) x) :=
        congrArg _ (digitReversalFun_eq_high l (m + 1) x)
      rw [houter]
      ext
      simp only [digitReversalFun, digitReversalHigh]
      have hmod :
          ((digitReversalFun l m ⟨x.1 % l ^ m, Nat.mod_lt _ hlm⟩).1 * l + x.1 / l ^ m) % l =
          x.1 / l ^ m := by
        rw [mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv_lt]
      have hdiv :
          (⟨((digitReversalFun l m ⟨x.1 % l ^ m, Nat.mod_lt _ hlm⟩).1 * l + x.1 / l ^ m) / l,
            Nat.div_lt_of_lt_mul (by
              rw [← pow_succ']
              exact (digitReversalHigh l (m + 1) x).2)⟩ : Fin (l ^ m)) =
          digitReversalFun l m ⟨x.1 % l ^ m, Nat.mod_lt _ hlm⟩ := by
        ext
        simp only
        rw [mul_comm _ l, Nat.mul_add_div hlpos, Nat.div_eq_of_lt hdiv_lt, add_zero]
      rw [hmod, hdiv, ih]
      simp only
      rw [mul_comm (x.1 / l ^ m) (l ^ m), add_comm]
      exact Nat.mod_add_div x.1 (l ^ m)

/-- The digit-reversal permutation $M^{(m)}$ on $\mathrm{Fin}(l^m)$ reversing the base-$l$
digits $\sum_{i=0}^{m-1} t_i l^i \mapsto \sum_{i=0}^{m-1} t_{m-1-i} l^i$. -/
@[expose] def digitReversalPerm (l m : ℕ) : Equiv.Perm (Fin (l ^ m)) :=
  (digitReversalFun_involutive l m).toPerm (digitReversalFun l m)

/-- Evaluation of `digitReversalPerm`. -/
@[simp, grind =]
theorem digitReversalPerm_apply (l m : ℕ) (x : Fin (l ^ m)) :
    digitReversalPerm l m x = digitReversalFun l m x :=
  rfl

/-- `digitReversalPerm l m` is an involution. -/
theorem digitReversalPerm_symm (l m : ℕ) :
    (digitReversalPerm l m).symm = digitReversalPerm l m :=
  (digitReversalFun_involutive l m).toPerm_symm

/-- The $m$-fold Kronecker power $K^{\otimes m}$ indexed by `Fin (l ^ m)`. -/
@[expose] def kroneckerPower {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    (m : ℕ) → Matrix (Fin (l ^ m)) (Fin (l ^ m)) (ZMod 2)
  | 0 => 1
  | m + 1 =>
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (K ⊗ₖ kroneckerPower K m)).submatrix
      (finCongr (pow_succ' l m)) (finCongr (pow_succ' l m))

/-- Base case `kroneckerPower K 0 = 1`. -/
@[simp, grind =]
theorem kroneckerPower_zero {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    kroneckerPower K 0 = 1 :=
  rfl

/-- The polarizing transform matrix $G_m = M^{(m)} K^{\otimes m}$ obtained by permuting the
rows of $K^{\otimes m}$ by the digit-reversal permutation. -/
@[expose] def polarTransformMatrix {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ) :
    Matrix (Fin (l ^ m)) (Fin (l ^ m)) (ZMod 2) :=
  (kroneckerPower K m).submatrix (digitReversalPerm l m) id

/-- Definitional unfolding of `polarTransformMatrix`. -/
theorem polarTransformMatrix_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ) :
    polarTransformMatrix K m = (kroneckerPower K m).submatrix (digitReversalPerm l m) id :=
  rfl

/-- Entrywise evaluation of `polarTransformMatrix`. -/
@[simp, grind =]
theorem polarTransformMatrix_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (m : ℕ)
    (i j : Fin (l ^ m)) :
    polarTransformMatrix K m i j = kroneckerPower K m (digitReversalPerm l m i) j :=
  rfl

end Kernels

/-! ### Kernel codes, partial distances, and error exponent -/

section KernelCodesAndPartialDistances

/-- The $\phi$-th **kernel code** $\mathcal{C}_K^{(\phi)} = \langle K[\phi], \dots, K[l-1] \rangle$
of an $l \times l$ binary matrix $K$ (`⊥` when $\phi \ge l$). -/
@[expose] def kernelCode {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (phi : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin l) :=
  Submodule.span (ZMod 2) {v : Fin l → ZMod 2 | ∃ r : Fin l, phi ≤ r.1 ∧ K.row r = v}

/-- Definitional unfolding of `kernelCode`. -/
theorem kernelCode_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (phi : ℕ) :
    kernelCode K phi =
      Submodule.span (ZMod 2) {v : Fin l → ZMod 2 | ∃ r : Fin l, phi ≤ r.1 ∧ K.row r = v} :=
  rfl

/-- Row `r` belongs to `kernelCode K phi` whenever `phi ≤ r.1`. -/
theorem row_mem_kernelCode {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {phi : ℕ} {r : Fin l}
    (hr : phi ≤ r.1) : K.row r ∈ kernelCode K phi :=
  Submodule.subset_span ⟨r, hr, rfl⟩

/-- Explicit row-combination characterization of membership in `kernelCode K phi`. -/
theorem mem_kernelCode_iff {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} {phi : ℕ}
    {x : Fin l → ZMod 2} :
    x ∈ kernelCode K phi ↔
      ∃ a : Fin l → ZMod 2, (∀ r : Fin l, r.1 < phi → a r = 0) ∧ a ᵥ* K = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨r, hr, rfl⟩
      refine ⟨Pi.single r 1, fun s hs ↦ ?_, ?_⟩
      · rw [Pi.single_apply, ite_eq_right]
        intro hsr
        omega
      · ext j
        simp only [vecMul, dotProduct]
        rw [Finset.sum_eq_single r]
        · simp [Matrix.row_apply]
        · intro s _ hsr
          simp [hsr]
        · intro hr'
          exact absurd (Finset.mem_univ r) hr'
    | zero =>
      exact ⟨0, fun _ _ ↦ rfl, zero_vecMul K⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨a, ha0, ha⟩
      rcases hv with ⟨b, hb0, hb⟩
      refine ⟨a + b, fun r hr ↦ by simp [ha0 r hr, hb0 r hr], ?_⟩
      rw [add_vecMul, ha, hb]
    | smul c u _ hu =>
      rcases hu with ⟨a, ha0, ha⟩
      refine ⟨c • a, fun r hr ↦ by simp [ha0 r hr], ?_⟩
      rw [smul_vecMul, ha]
  · rintro ⟨a, ha0, rfl⟩
    have hsum : a ᵥ* K = ∑ r : Fin l, a r • K.row r := by
      ext j
      simp [vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : phi ≤ r.1
    · exact Submodule.smul_mem _ (a r) (row_mem_kernelCode K hr)
    · have hlt : r.1 < phi := Nat.lt_of_not_le hr
      rw [ha0 r hlt, zero_smul]
      exact Submodule.zero_mem _

/-- For `l ≤ phi`, `kernelCode K phi` contains only the zero codeword. -/
@[simp, grind =]
theorem kernelCode_of_le {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {phi : ℕ}
    (hphi : l ≤ phi) : kernelCode K phi = ⊥ := by
  rw [kernelCode_def, Submodule.span_eq_bot]
  rintro v ⟨r, hr, _⟩
  omega

/-- `kernelCode K` is antitone in `phi`. -/
theorem kernelCode_antitone {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {phi₁ phi₂ : ℕ}
    (h : phi₁ ≤ phi₂) : kernelCode K phi₂ ≤ kernelCode K phi₁ := by
  refine Submodule.span_mono ?_
  rintro v ⟨r, hr, rfl⟩
  exact ⟨r, h.trans hr, rfl⟩

/-- Decomposition of `kernelCode K phi` by peeling off row `phi`. -/
theorem kernelCode_eq_sup_succ {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {phi : ℕ}
    (hphi : phi < l) :
    kernelCode K phi =
      Submodule.span (ZMod 2) {K.row ⟨phi, hphi⟩} ⊔ kernelCode K (phi + 1) := by
  apply le_antisymm
  · rw [kernelCode_def, Submodule.span_le]
    rintro v ⟨r, hr, rfl⟩
    rcases Nat.eq_or_lt_of_le hr with heq | hlt
    · have hr' : r = ⟨phi, hphi⟩ := Fin.ext heq.symm
      rw [hr']
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_right (row_mem_kernelCode K hlt)
  · refine sup_le ?_ (kernelCode_antitone K (Nat.le_succ phi))
    rw [Submodule.span_singleton_le_iff_mem]
    exact row_mem_kernelCode K le_rfl

/-- At `phi = 0`, `kernelCode K 0` is the entire space `⊤` when `K` is invertible. -/
theorem kernelCode_zero_of_isUnit {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsUnit K) : kernelCode K 0 = ⊤ := by
  have hgen : K.generatedBy = ⊤ := by
    have hmul := Matrix.generatedBy_mul_eq_of_isUnit K (1 : Matrix (Fin l) (Fin l) (ZMod 2)) hK
    rw [Matrix.mul_one] at hmul
    rw [hmul, Matrix.generatedBy_def]
    ext x
    simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
    exact ⟨x, Matrix.vecMul_one x⟩
  rw [eq_top_iff, ← hgen, Matrix.generatedBy_eq_span_rows, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact row_mem_kernelCode K (Nat.zero_le _)

/-- The $i$-th **partial distance** $\mathcal{D}_i(K) = d_H(K[i], \mathcal{C}_K^{(i+1)})$ of an
$l \times l$ binary matrix $K$. -/
@[expose] noncomputable def partialDist {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    ℕ :=
  sInf {d : ℕ | ∃ c ∈ kernelCode K (i.1 + 1), hammingDist (K.row i) c = d}

/-- Definitional unfolding of `partialDist`. -/
theorem partialDist_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    partialDist K i = sInf {d : ℕ | ∃ c ∈ kernelCode K (i.1 + 1), hammingDist (K.row i) c = d} :=
  rfl

/-- For any `c ∈ kernelCode K (i.1 + 1)`, `partialDist K i ≤ hammingDist (K.row i) c`. -/
theorem partialDist_le {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l)
    {c : Fin l → ZMod 2} (hc : c ∈ kernelCode K (i.1 + 1)) :
    partialDist K i ≤ hammingDist (K.row i) c :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- `partialDist K i` is attained by some codeword `c ∈ kernelCode K (i.1 + 1)`. -/
theorem exists_partialDist_eq {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    ∃ c ∈ kernelCode K (i.1 + 1), hammingDist (K.row i) c = partialDist K i := by
  have hne : {d : ℕ | ∃ c ∈ kernelCode K (i.1 + 1), hammingDist (K.row i) c = d}.Nonempty :=
    ⟨hammingDist (K.row i) 0, 0, Submodule.zero_mem _, rfl⟩
  exact Nat.sInf_mem hne

/-- Threshold characterization of `partialDist K i`. -/
theorem le_partialDist_iff {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)} {i : Fin l} {d : ℕ} :
    d ≤ partialDist K i ↔ ∀ c ∈ kernelCode K (i.1 + 1), d ≤ hammingDist (K.row i) c := by
  constructor
  · intro hd c hc
    exact hd.trans (partialDist_le K i hc)
  · intro h
    obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K i
    rw [← hceq]
    exact h c hc

/-- **Lemma 3**: every partial distance is bounded above by the Hamming
weight of the corresponding row, $\mathcal{D}_i(K) \le \mathrm{wt}(K[i])$. -/
theorem partialDist_le_hammingNorm {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    partialDist K i ≤ hammingNorm (K.row i) := by
  rw [← hammingDist_zero_right]
  exact partialDist_le K i (Submodule.zero_mem _)

/-- For the last row `l - 1`, `partialDist K ⟨l - 1, hl⟩` equals the Hamming weight of row
`l - 1`. -/
theorem partialDist_last_eq_hammingNorm {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hl : l - 1 < l) :
    partialDist K ⟨l - 1, hl⟩ = hammingNorm (K.row ⟨l - 1, hl⟩) := by
  have hbot : kernelCode K ((l - 1) + 1) = ⊥ := kernelCode_of_le K (by omega)
  apply le_antisymm (partialDist_le_hammingNorm K ⟨l - 1, hl⟩)
  obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K ⟨l - 1, hl⟩
  rw [hbot, Submodule.mem_bot] at hc
  rw [← hceq, hc, hammingDist_zero_right]

/-- For an invertible kernel `K`, every partial distance is at least `1`. -/
theorem one_le_partialDist_of_isUnit {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hK : IsUnit K) (i : Fin l) : 1 ≤ partialDist K i := by
  obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K i
  rw [← hceq]
  by_contra! hlt
  have hd0 : hammingDist (K.row i) c = 0 := by omega
  have hKc : K.row i = c := hammingDist_eq_zero.mp hd0
  obtain ⟨a, ha0, haeq⟩ := mem_kernelCode_iff.mp (hKc ▸ hc)
  have hrow : K.row i = Pi.single i (1 : ZMod 2) ᵥ* K := by
    ext j
    simp only [Matrix.row_apply, vecMul, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hsi; simp [hsi]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hlin : (Pi.single i (1 : ZMod 2) - a) ᵥ* K = 0 := by
    rw [sub_vecMul, ← hrow, haeq, sub_self]
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hvec_zero : Pi.single i (1 : ZMod 2) - a = 0 := by
    have hmul := congrArg (· ᵥ* K⁻¹) hlin
    rw [vecMul_vecMul, Matrix.mul_nonsing_inv K hdet, vecMul_one, zero_vecMul] at hmul
    exact hmul
  have hi : ((Pi.single i (1 : ZMod 2) : Fin l → ZMod 2) - a) i = 0 := congrFun hvec_zero i
  have ha0i : a i = 0 := ha0 i (Nat.lt_succ_self i.1)
  simp only [Pi.sub_apply, Pi.single_eq_same, ha0i, sub_zero, one_ne_zero] at hi

/-- The **partial distances profile** (PDP)
$\mathcal{D} = (\mathcal{D}_0, \dots, \mathcal{D}_{l-1})$ of an $l \times l$ binary matrix $K$. -/
@[expose] noncomputable def partialDistProfile {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    Fin l → ℕ :=
  partialDist K

/-- Entrywise evaluation of `partialDistProfile`. -/
@[simp, grind =]
theorem partialDistProfile_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    partialDistProfile K i = partialDist K i :=
  rfl

/-- The **error exponent** $E(K) = \frac{1}{l} \sum_{i=0}^{l-1} \log_l \mathcal{D}_i(K)$ of an
$l \times l$ binary matrix $K$. -/
@[expose] noncomputable def kernelErrorExponent {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    ℝ :=
  (∑ i : Fin l, Real.logb (l : ℝ) (partialDist K i : ℝ)) / (l : ℝ)

/-- Definitional unfolding of `kernelErrorExponent`. -/
theorem kernelErrorExponent_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    kernelErrorExponent K =
      (∑ i : Fin l, Real.logb (l : ℝ) (partialDist K i : ℝ)) / (l : ℝ) :=
  rfl

/-- `kernelErrorExponent K` is nonnegative when `2 ≤ l` and `IsUnit K`. -/
theorem kernelErrorExponent_nonneg_of_isUnit {l : ℕ} (hl : 2 ≤ l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) :
    0 ≤ kernelErrorExponent K := by
  rw [kernelErrorExponent_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg l)
  have hl1 : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
  have hd1 : (1 : ℝ) ≤ (partialDist K i : ℝ) := by
    exact_mod_cast one_le_partialDist_of_isUnit hK i
  exact Real.logb_nonneg hl1 hd1

end KernelCodesAndPartialDistances

/-! ### Equivalent row additions and upper-unitriangular reductions -/

section RowOperations

/-- **Equivalent row addition**: add row `a` to row `b` in binary matrix `K`. -/
@[expose] def addRowAbove {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (a b : Fin l) :
    Matrix (Fin l) (Fin l) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = b then K b j + K a j else K i j

/-- Definitional unfolding of `addRowAbove`. -/
theorem addRowAbove_def {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (a b : Fin l) :
    addRowAbove K a b = Matrix.of fun i j ↦ if i = b then K b j + K a j else K i j :=
  rfl

/-- Entrywise evaluation of `addRowAbove`. -/
@[simp, grind =]
theorem addRowAbove_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (a b i j : Fin l) :
    addRowAbove K a b i j = if i = b then K b j + K a j else K i j :=
  rfl

/-- Row evaluation of `addRowAbove`. -/
theorem row_addRowAbove {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) (a b i : Fin l) :
    (addRowAbove K a b).row i = if i = b then K.row b + K.row a else K.row i := by
  ext j
  simp only [Matrix.row_apply, addRowAbove_apply]
  split_ifs <;> rfl

/-- **Proposition 1 (`\label{pAddRow}`, kernel-code invariance)**: adding row `a` to row `b` with
`b < a` leaves every kernel code $\mathcal{C}_K^{(\phi)}$ invariant. -/
theorem kernelCode_addRowAbove {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {a b : Fin l}
    (hba : b < a) (phi : ℕ) :
    kernelCode (addRowAbove K a b) phi = kernelCode K phi := by
  have hab : a ≠ b := ne_of_gt hba
  apply le_antisymm
  · rw [kernelCode_def, Submodule.span_le]
    rintro v ⟨r, hr, rfl⟩
    rw [row_addRowAbove]
    split_ifs with hrb
    · subst hrb
      exact Submodule.add_mem _ (row_mem_kernelCode K hr)
        (row_mem_kernelCode K (hr.trans hba.le))
    · exact row_mem_kernelCode K hr
  · rw [kernelCode_def, Submodule.span_le]
    rintro v ⟨r, hr, rfl⟩
    by_cases hrb : r = b
    · subst hrb
      have h1 : (addRowAbove K a r).row r ∈ kernelCode (addRowAbove K a r) phi :=
        row_mem_kernelCode _ hr
      have h2 : (addRowAbove K a r).row a ∈ kernelCode (addRowAbove K a r) phi :=
        row_mem_kernelCode _ (hr.trans hba.le)
      rw [row_addRowAbove, ite_eq_left rfl] at h1
      rw [row_addRowAbove, ite_eq_right hab] at h2
      have hsub := Submodule.sub_mem _ h1 h2
      simpa using hsub
    · have h1 : (addRowAbove K a b).row r ∈ kernelCode (addRowAbove K a b) phi :=
        row_mem_kernelCode _ hr
      rwa [row_addRowAbove, ite_eq_right hrb] at h1

/-- **Proposition 1 (`\label{pAddRow}`, partial-distance invariance)**: adding row `a` to row `b`
with `b < a` leaves every partial distance $\mathcal{D}_i(K)$ invariant. -/
theorem partialDist_addRowAbove {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {a b : Fin l}
    (hba : b < a) (i : Fin l) :
    partialDist (addRowAbove K a b) i = partialDist K i := by
  rw [partialDist_def, partialDist_def, kernelCode_addRowAbove K hba (i.1 + 1)]
  congr 1
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    by_cases hib : i = b
    · subst hib
      rw [row_addRowAbove, ite_eq_left rfl]
      refine ⟨c - K.row a, Submodule.sub_mem _ hc (row_mem_kernelCode K hba), ?_⟩
      rw [hammingDist_eq_hammingNorm_sub, hammingDist_eq_hammingNorm_sub]
      congr 1
      ext j
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    · rw [row_addRowAbove, ite_eq_right hib]
      exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    by_cases hib : i = b
    · subst hib
      refine ⟨c + K.row a, Submodule.add_mem _ hc (row_mem_kernelCode K hba), ?_⟩
      rw [row_addRowAbove, ite_eq_left rfl, hammingDist_eq_hammingNorm_sub,
        hammingDist_eq_hammingNorm_sub]
      congr 1
      ext j
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    · refine ⟨c, hc, ?_⟩
      rw [row_addRowAbove, ite_eq_right hib]

/-- **Proposition 1 (`\label{pAddRow}`, error-exponent invariance)**: adding row `a` to row `b`
with `b < a` preserves the error exponent $E(\widehat{K}) = E(K)$. -/
theorem kernelErrorExponent_addRowAbove {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) {a b : Fin l}
    (hba : b < a) :
    kernelErrorExponent (addRowAbove K a b) = kernelErrorExponent K := by
  simp only [kernelErrorExponent_def, partialDist_addRowAbove K hba]

/-- A square matrix `U` over $\mathbb{F}_2$ is **upper unitriangular** if `U i j = 0` for `j < i`
and `U i i = 1` for all `i`. -/
@[expose] def IsUpperUnitriangular {l : ℕ} (U : Matrix (Fin l) (Fin l) (ZMod 2)) : Prop :=
  (∀ i j : Fin l, j < i → U i j = 0) ∧ (∀ i : Fin l, U i i = 1)

/-- Definitional unfolding of `IsUpperUnitriangular`. -/
theorem isUpperUnitriangular_def {l : ℕ} (U : Matrix (Fin l) (Fin l) (ZMod 2)) :
    IsUpperUnitriangular U =
      ((∀ i j : Fin l, j < i → U i j = 0) ∧ (∀ i : Fin l, U i i = 1)) :=
  rfl

/-- Characterization of `IsUpperUnitriangular`. -/
@[simp, grind =]
theorem isUpperUnitriangular_iff {l : ℕ} {U : Matrix (Fin l) (Fin l) (ZMod 2)} :
    IsUpperUnitriangular U ↔
      (∀ i j : Fin l, j < i → U i j = 0) ∧ (∀ i : Fin l, U i i = 1) :=
  Iff.rfl

/-- Left multiplication by an upper-unitriangular matrix `U` preserves all kernel codes. -/
theorem kernelCode_upperUnitriangular_mul {l : ℕ} {U : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hU : IsUpperUnitriangular U) (K : Matrix (Fin l) (Fin l) (ZMod 2)) (phi : ℕ) :
    kernelCode (U * K) phi = kernelCode K phi := by
  apply le_antisymm
  · rw [kernelCode_def, Submodule.span_le]
    rintro v ⟨r, hr, rfl⟩
    refine mem_kernelCode_iff.mpr ⟨U.row r, fun s hs ↦ hU.1 r s (hs.trans_le hr), ?_⟩
    ext j
    simp [vecMul, dotProduct, Matrix.mul_apply, Matrix.row_apply]
  · have hstep : ∀ k : ℕ, k ≤ l → kernelCode K (l - k) ≤ kernelCode (U * K) (l - k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, kernelCode_of_le K le_rfl]
        exact bot_le
      | succ k ih =>
        intro hk
        have hlt : l - (k + 1) < l := by omega
        have heq : l - (k + 1) + 1 = l - k := by omega
        rw [kernelCode_eq_sup_succ K hlt, heq]
        refine sup_le ?_ ((ih (by omega)).trans (kernelCode_antitone _ (by omega)))
        rw [Submodule.span_singleton_le_iff_mem]
        let r₀ : Fin l := ⟨l - (k + 1), hlt⟩
        have hrow : (U * K).row r₀ ∈ kernelCode (U * K) (l - (k + 1)) :=
          row_mem_kernelCode _ le_rfl
        have hdiff : (U * K).row r₀ - K.row r₀ ∈ kernelCode (U * K) (l - (k + 1)) := by
          have hdecomp : (U * K).row r₀ - K.row r₀ =
              ∑ s ∈ Finset.univ.filter (fun s : Fin l ↦ l - k ≤ s.1), U r₀ s • K.row s := by
            ext j
            simp only [Pi.sub_apply, Matrix.row_apply, Matrix.mul_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hU.2 r₀, one_mul,
              add_sub_cancel_left]
            symm
            refine Finset.sum_subset
              (fun s hs ↦ Finset.mem_erase.mpr ⟨fun hsr ↦ ?_, Finset.mem_univ s⟩)
              fun s hs_er hsnot ↦ ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
              have hval : s.1 = r₀.1 := congrArg Fin.val hsr
              change s.1 = l - (k + 1) at hval
              omega
            · have hsne : s ≠ r₀ := (Finset.mem_erase.mp hs_er).1
              have hsnot_le : ¬ l - k ≤ s.1 := by
                intro hle
                exact hsnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩)
              have hne_val : s.1 ≠ l - (k + 1) := fun h ↦ hsne (Fin.ext h)
              have hslt : s < r₀ := Fin.lt_def.mpr (by change s.1 < l - (k + 1); omega)
              rw [hU.1 r₀ s hslt, zero_mul]
          rw [hdecomp]
          refine Submodule.sum_mem _ fun s hs ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact Submodule.smul_mem _ (U r₀ s)
            (kernelCode_antitone _ (by omega) (ih (by omega) (row_mem_kernelCode K hs)))
        simpa using Submodule.sub_mem _ hrow hdiff
    have hfull := hstep (l - phi) (by omega)
    by_cases hphi : phi ≤ l
    · have hsub : l - (l - phi) = phi := by omega
      rwa [hsub] at hfull
    · rw [kernelCode_of_le K (by omega)]
      exact bot_le

/-- Left multiplication by an upper-unitriangular matrix `U` preserves all partial distances. -/
theorem partialDist_upperUnitriangular_mul {l : ℕ} {U : Matrix (Fin l) (Fin l) (ZMod 2)}
    (hU : IsUpperUnitriangular U) (K : Matrix (Fin l) (Fin l) (ZMod 2)) (i : Fin l) :
    partialDist (U * K) i = partialDist K i := by
  have hdiff_mem : (U * K).row i - K.row i ∈ kernelCode K (i.1 + 1) := by
    refine mem_kernelCode_iff.mpr
      ⟨fun s ↦ U i s - (Pi.single i (1 : ZMod 2) : Fin l → ZMod 2) s, fun s hs ↦ ?_, ?_⟩
    · dsimp only
      by_cases hsi : s = i
      · subst hsi; simp [hU.2 s]
      · have hne_val : s.1 ≠ i.1 := fun h ↦ hsi (Fin.ext h)
        rw [Pi.single_apply, ite_eq_right hsi, sub_zero]
        exact hU.1 i s (Fin.lt_def.mpr (by omega))
    · ext j
      simp only [vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hsi; simp [hsi]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [partialDist_def, partialDist_def, kernelCode_upperUnitriangular_mul hU K (i.1 + 1)]
  congr 1
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c - ((U * K).row i - K.row i), Submodule.sub_mem _ hc hdiff_mem, ?_⟩
    rw [hammingDist_eq_hammingNorm_sub, hammingDist_eq_hammingNorm_sub]
    congr 1
    ext j
    simp only [Pi.sub_apply]
    ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + ((U * K).row i - K.row i), Submodule.add_mem _ hc hdiff_mem, ?_⟩
    rw [hammingDist_eq_hammingNorm_sub, hammingDist_eq_hammingNorm_sub]
    congr 1
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- Left multiplication by an upper-unitriangular matrix `U` preserves the error exponent. -/
theorem kernelErrorExponent_upperUnitriangular_mul {l : ℕ}
    {U : Matrix (Fin l) (Fin l) (ZMod 2)} (hU : IsUpperUnitriangular U)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    kernelErrorExponent (U * K) = kernelErrorExponent K := by
  simp only [kernelErrorExponent_def, partialDist_upperUnitriangular_mul hU K]

/-- Every binary $l \times l$ kernel $K$ admits an upper-unitriangular transformation $K' = U K$
whose row weights equal the partial distances of $K$: $\mathrm{wt}(K'[i]) = \mathcal{D}_i(K)$
(used in Algorithm 2 / `\label{find_optimal_shortening}`). -/
theorem exists_reducedKernel {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    ∃ U : Matrix (Fin l) (Fin l) (ZMod 2),
      IsUpperUnitriangular U ∧ ∀ i : Fin l, hammingNorm ((U * K).row i) = partialDist K i := by
  have hex : ∀ i : Fin l, ∃ a : Fin l → ZMod 2,
      (∀ r : Fin l, r.1 < i.1 + 1 → a r = 0) ∧
        hammingNorm (K.row i + a ᵥ* K) = partialDist K i := by
    intro i
    obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K i
    obtain ⟨a, ha0, haeq⟩ := mem_kernelCode_iff.mp hc
    refine ⟨a, ha0, ?_⟩
    rw [haeq, ← hceq, hammingDist_eq_hammingNorm_sub]
    have hplus : K.row i + c = K.row i - c := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply]
      have h2 : c j + c j = 0 := CharTwo.add_self_eq_zero (c j)
      calc K.row i j + c j = K.row i j + c j - (c j + c j) := by rw [h2, sub_zero]
        _ = K.row i j - c j := by ring
    rw [hplus]
  choose a ha0 haweight using hex
  let U : Matrix (Fin l) (Fin l) (ZMod 2) := Matrix.of fun i j ↦ (if i = j then 1 else 0) + a i j
  refine ⟨U, ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp [U, ne_of_gt hij, ha0 i j (by omega)]
  · simp [U, ha0 i i (Nat.lt_succ_self i.1)]
  · have hrow : (U * K).row i = K.row i + a i ᵥ* K := by
      ext j
      simp only [U, Matrix.row_apply, Matrix.mul_apply, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib, Pi.add_apply]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hsi; simp [hsi.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hrow, haweight i]

end RowOperations

end Papers.arxiv_2110_07351
