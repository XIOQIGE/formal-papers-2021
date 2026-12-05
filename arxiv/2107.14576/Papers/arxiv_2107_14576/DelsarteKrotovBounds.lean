module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "On weight spectrum of
   linear codes", arXiv:2107.14576 (v1), https://arxiv.org/abs/2107.14576, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2107_14576.WeightSpectrumIdentity
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Delsarte and Krotov Bounds for Few-Weight Linear and Affine Codes

This module formalizes the $t$-weight code definition from Section 1 and the second half of
Section 3 of Vladimir N. Potapov, *On weight spectrum of linear codes* (`arXiv:2107.14576v1`),
under standard Lean axioms: Delsarte's Fourier-support lower bound and its consequence for
few-weight linear codes in terms of canonical `TauCeti.hammingBallVolume`, the minimum
Fourier-support functional $L(n, q, S)$ and cardinality bounds for affine codes with restricted
weights, Krotov's exact formula $L(n, 2, \{k\}) = 2^{(n + |n - 2k|) / 2}$ over the binary
alphabet, and the resulting sharp upper bound $2^{(n - |n - 2k|) / 2}$ for single-weight binary
affine codes together with explicit extremal affine codes attaining it.

## Main declarations

* `Papers.arxiv_2107_14576.IsFewWeight`,
  `Papers.arxiv_2107_14576.isFewWeight_iff_ncard_nonempty_inter`: $t$-weight code predicate
  requiring $|\mathcal{A}_i(C)| \neq 0$ for exactly $t$ distinct Hamming weights.
* `Papers.arxiv_2107_14576.card_biUnion_weightShell_eq_hammingBallVolume`: identification of
  $|\mathcal{A}_0 \cup \dots \cup \mathcal{A}_k|$ with `TauCeti.hammingBallVolume`.
* `Papers.arxiv_2107_14576.delsarte_support_bound`,
  `Papers.arxiv_2107_14576.delsarte_support_bound_div`,
  `Papers.arxiv_2107_14576.delsarte_support_bound_of_erase_zero`: Delsarte's lower bound on
  $|\mathrm{supp}(f)|$ when $\widehat{f}(0) \neq 0$ and $\mathrm{supp}(\widehat{f})$ is supported
  on at most $k$ Hamming weight shells.
* `Papers.arxiv_2107_14576.delsarte_linearCode_card_le`,
  `Papers.arxiv_2107_14576.delsarte_linearCode_card_le_of_subset_zero_union`,
  `Papers.arxiv_2107_14576.delsarte_linearCode_card_le_of_ncard_nonzero_weights`,
  `Papers.arxiv_2107_14576.delsarte_linearCode_card_le_of_isFewWeight`:
  upper bounds $|C| \le b(n, q, k)$ for linear codes with restricted nonzero weights.
* `Papers.arxiv_2107_14576.minFourierSupportCard`,
  `Papers.arxiv_2107_14576.minFourierSupportCard_eq_sInf_on_space`,
  `Papers.arxiv_2107_14576.affineCode_card_le_div_minFourierSupportCard`,
  `Papers.arxiv_2107_14576.affineCode_card_le_real_div_minFourierSupportCard`:
  the minimum support size $L(n, q, S)$ under spectral weight constraints and the bounds
  $|C| \cdot L(n, q, S) \le q^n$ and $|C| \le q^n / L(n, q, S)$ for affine codes.
* `Papers.arxiv_2107_14576.binaryFourierTransformComplex`,
  `Papers.arxiv_2107_14576.krotov_minFourierSupportCard_lower`,
  `Papers.arxiv_2107_14576.krotov_minFourierSupportCard_eq`:
  Krotov's theorem $L(n, 2, \{k\}) = 2^{(n + |n - 2k|) / 2}$ for $k \le n$.
* `Papers.arxiv_2107_14576.binary_affineCode_card_le_of_subset_weightShell`,
  `Papers.arxiv_2107_14576.extremalBinaryAffineCode`,
  `Papers.arxiv_2107_14576.isFewWeight_extremalBinaryAffineCode`:
  sharp cardinality bound $|C| \le 2^{(n - |n - 2k|) / 2}$ for binary affine codes inside
  $\mathcal{A}_k$ and explicit $1$-weight affine codes achieving equality.

## Source correspondence

Corresponds to Section 1 (lines 95--98, 114--117) and Section 3 (lines 314--364) of
`main.tex` (`arXiv:2107.14576v1`):
* $t$-weight code definition (`main.tex:95--97`, `main.tex:114--117`): `IsFewWeight`,
  `isFewWeight_iff_ncard_nonempty_inter`, `delsarte_linearCode_card_le_of_ncard_nonzero_weights`,
  `delsarte_linearCode_card_le_of_isFewWeight`.
* ``: `delsarte_support_bound`, `delsarte_support_bound_div`,
  `delsarte_support_bound_of_erase_zero`.
* ``: `delsarte_linearCode_card_le`,
  `delsarte_linearCode_card_le_of_subset_zero_union`,
  `delsarte_linearCode_card_le_of_ncard_nonzero_weights`.
* Functional $L(n, q, i_1, \dots, i_k)$ (`main.tex:337`): `minFourierSupportCard`,
  `minFourierSupportCard_eq_sInf_on_space`.
* ``: `affineCode_card_le_div_minFourierSupportCard`,
  `affineCode_card_le_real_div_minFourierSupportCard`.
* Krotov's formula $L(n, 2, k) = 2^{(n + |\theta_k|) / 2}$ (`main.tex:343`):
  `krotov_minFourierSupportCard_lower`, `krotov_minFourierSupportCard_eq`.
* `` and extremal codes $M_{n, i}$ (`main.tex:357--364`):
  `binary_affineCode_card_le_of_subset_weightShell`, `extremalBinaryAffineCode`,
  `natCard_extremalBinaryAffineCode`, `extremalBinaryAffineCode_subset_weightShell`.

## Formalization Notes

In `main.tex:337`, $L(n, q, i_1, \dots, i_k) = \min |\mathrm{supp}(f)|$ tacitly ranges over
nonzero functions $f \neq 0$ (the zero function has empty support, which would make $L = 0$ and
contradict $L(n, 2, k) = 2^{(n + |\theta_k|) / 2}$ in `main.tex:343`); `minFourierSupportCard`
includes `f ≠ 0` explicitly. In `main.tex:363`, the formula
$M_{n, i} = \{(x, x \oplus \bar{1}, \bar{0})\}$ with $i = n - 2k$ applies directly when
$2k \le n$ ($i \ge 0$); for $n / 2 < k \le n$, padding the remaining $2k - n$ coordinates with
$\bar{1}$ instead of $\bar{0}$ yields the complementary single-weight affine code achieving
equality (`extremalBinaryAffineCode`).
-/

public section

namespace Papers.arxiv_2107_14576

open Finset Polynomial

/-! ### Few-Weight Codes and Hamming Ball Volume -/

/-- A code $C \subseteq (\iota \to R)$ is called $t$-weight if its weight distribution is nonzero
for exactly $t$ distinct Hamming weights. -/
def IsFewWeight {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (t : ℕ) : Prop :=
  {i : ℕ | C.weightDistribution i ≠ 0}.ncard = t

/-- Definitional unfolding of `IsFewWeight`. -/
theorem isFewWeight_def {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (t : ℕ) :
    IsFewWeight C t = ({i : ℕ | C.weightDistribution i ≠ 0}.ncard = t) := by
  rfl

/-- Characterization iff for `IsFewWeight`. -/
@[simp, grind =]
theorem isFewWeight_iff {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    {C : Set (ι → R)} {t : ℕ} :
    IsFewWeight C t ↔ {i : ℕ | C.weightDistribution i ≠ 0}.ncard = t := by
  rfl

/-- Over a finite alphabet, `IsFewWeight C t` holds iff $\mathcal{A}_i(C) = C \cap \mathcal{A}_i$
is nonempty for exactly $t$ distinct weights $i$. -/
theorem isFewWeight_iff_ncard_nonempty_inter {ι R : Type*} [Fintype ι] [Fintype R] [Zero R]
    [DecidableEq R] {C : Set (ι → R)} {t : ℕ} :
    IsFewWeight C t ↔
      {i : ℕ | (C ∩ (TauCeti.weightShell ι R i : Set (ι → R))).Nonempty}.ncard = t := by
  rw [isFewWeight_iff]
  have hset : {i : ℕ | C.weightDistribution i ≠ 0} =
      {i : ℕ | (C ∩ (TauCeti.weightShell ι R i : Set (ι → R))).Nonempty} := by
    ext i
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.weightDistribution_ne_zero_iff (Set.toFinite C)]
    simp [Set.Nonempty, TauCeti.mem_weightShell]
  rw [hset]

/-- The union $\mathcal{A}_0 \cup \dots \cup \mathcal{A}_k$ of Hamming weight shells up to `k` in
`ι → F` has cardinality `TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k`. -/
theorem card_biUnion_weightShell_eq_hammingBallVolume (ι F : Type*) [Fintype ι] [Fintype F]
    [Zero F] [DecidableEq F] (k : ℕ) :
    ((Finset.range (k + 1)).biUnion (TauCeti.weightShell ι F)).card =
      TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k := by
  have hfun : TauCeti.weightShell ι F = TauCeti.hammingSphere (0 : ι → F) :=
    funext (TauCeti.weightShell_def ι F)
  rw [hfun, ← TauCeti.hammingBall_eq_biUnion_hammingSphere, TauCeti.card_hammingBall]

/-! ### Krawtchouk Polynomial Basis and Delsarte's Bound -/

private lemma mul_natDegree_le_and_coeff {A B : Polynomial ℚ} {a b : ℕ}
    (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b) :
    (A * B).natDegree ≤ a + b ∧ (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb), ?_⟩
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ (by simp)
  intro p hp hne
  rw [Finset.mem_antidiagonal] at hp
  by_cases hpa : a < p.1
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt hpa)]
  · rcases p with ⟨p₁, p₂⟩
    have hneq : p₁ ≠ a ∨ p₂ ≠ b := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    have hpb : b < p₂ := by simp only at hp hpa; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hpb)]

private lemma descPochhammer_comp_C_sub_X (c : ℚ) (t : ℕ) :
    ((descPochhammer ℚ t).comp (Polynomial.C c - Polynomial.X)).natDegree ≤ t ∧
      ((descPochhammer ℚ t).comp (Polynomial.C c - Polynomial.X)).coeff t = (-1 : ℚ) ^ t := by
  induction t with
  | zero => simp [descPochhammer_zero]
  | succ t ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp]
    have hlin_eq : Polynomial.C c - Polynomial.X - (t : Polynomial ℚ) =
        Polynomial.C (c - t) + Polynomial.C (-1 : ℚ) * Polynomial.X := by
      rw [← Polynomial.C_eq_natCast, Polynomial.C_sub]
      ext i; simp; ring
    rw [hlin_eq]
    have hlin_deg :
        (Polynomial.C (c - t) + Polynomial.C (-1 : ℚ) * Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    obtain ⟨hdeg, hcoeff⟩ := mul_natDegree_le_and_coeff ih.1 hlin_deg
    exact ⟨hdeg, by rw [hcoeff, ih.2]; simp [pow_succ]⟩

private noncomputable def krawtchoukPoly (q n r : ℕ) : Polynomial ℚ :=
  ∑ s ∈ range (r + 1),
    Polynomial.C ((-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) /
      ((s.factorial : ℚ) * ((r - s).factorial : ℚ))) *
      (descPochhammer ℚ s *
        (descPochhammer ℚ (r - s)).comp (Polynomial.C (n : ℚ) - Polynomial.X))

private lemma krawtchoukPoly_natDegree_le_and_coeff_ne_zero {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    (krawtchoukPoly q n r).natDegree ≤ r ∧ (krawtchoukPoly q n r).coeff r ≠ 0 := by
  have hterm : ∀ s ∈ range (r + 1),
      (descPochhammer ℚ s *
        (descPochhammer ℚ (r - s)).comp (Polynomial.C (n : ℚ) - Polynomial.X)).natDegree ≤ r ∧
      (descPochhammer ℚ s *
        (descPochhammer ℚ (r - s)).comp (Polynomial.C (n : ℚ) - Polynomial.X)).coeff r =
        (-1 : ℚ) ^ (r - s) := by
    intro s hs
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hd1 : (descPochhammer ℚ s).natDegree ≤ s := (descPochhammer_natDegree (R := ℚ) s).le
    have hc1 : (descPochhammer ℚ s).coeff s = 1 := by
      have hm := (monic_descPochhammer (R := ℚ) s).leadingCoeff
      rwa [Polynomial.leadingCoeff, descPochhammer_natDegree (R := ℚ) s] at hm
    obtain ⟨hd2, hc2⟩ := descPochhammer_comp_C_sub_X (n : ℚ) (r - s)
    obtain ⟨hdm, hcm⟩ := mul_natDegree_le_and_coeff hd1 hd2
    rw [Nat.add_sub_of_le hsr] at hdm hcm
    exact ⟨hdm, by rw [hcm, hc1, hc2, one_mul]⟩
  refine ⟨(Polynomial.natDegree_sum_le _ _).trans ?_, ?_⟩
  · exact Finset.sup_le fun s hs ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hterm s hs).1
  · rw [krawtchoukPoly, Polynomial.finsetSum_coeff]
    have hsum : (∑ s ∈ range (r + 1),
        (Polynomial.C ((-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) /
          ((s.factorial : ℚ) * ((r - s).factorial : ℚ))) *
          (descPochhammer ℚ s *
            (descPochhammer ℚ (r - s)).comp (Polynomial.C (n : ℚ) - Polynomial.X))).coeff r) =
        ((-1 : ℚ) ^ r / (r.factorial : ℚ)) *
          ∑ s ∈ range (r + 1), (1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) * (r.choose s : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [Polynomial.coeff_C_mul, (hterm s hs).2]
      have hfact : (r.choose s : ℚ) * ((s.factorial : ℚ) * ((r - s).factorial : ℚ)) =
          (r.factorial : ℚ) := by
        exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hsr)
      have hsf : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hrsf : ((r - s).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - s))
      have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hsign : (-1 : ℚ) ^ s * (-1 : ℚ) ^ (r - s) = (-1 : ℚ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hsr]
      rw [one_pow, one_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero hsf hrsf) hrf]
      calc (-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) * (-1 : ℚ) ^ (r - s) * (r.factorial : ℚ)
          = ((-1 : ℚ) ^ s * (-1 : ℚ) ^ (r - s)) * ((q : ℚ) - 1) ^ (r - s) * (r.factorial : ℚ) := by
            ring
        _ = (-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (r - s) *
              ((r.choose s : ℚ) * ((s.factorial : ℚ) * ((r - s).factorial : ℚ)))) := by
            rw [hsign, ← hfact]; ring
        _ = (-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (r - s) * (r.choose s : ℚ)) *
              ((s.factorial : ℚ) * ((r - s).factorial : ℚ)) := by ring
    rw [hsum, ← add_pow (1 : ℚ) ((q : ℚ) - 1) r, add_sub_cancel]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    exact mul_ne_zero (div_ne_zero (pow_ne_zero r (by norm_num)) hrf) (pow_ne_zero r hq0)

private lemma krawtchoukPoly_eval_nat {q n : ℕ} (r : ℕ) {m : ℕ} (hm : m ≤ n) :
    (krawtchoukPoly q n r).eval (m : ℚ) = (TauCeti.krawtchouk q n r m : ℚ) := by
  rw [krawtchoukPoly, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
    TauCeti.krawtchouk_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, ← Nat.cast_sub hm]
  have h1 := (Nat.cast_choose_eq_descPochhammer_div (K := ℚ) m s).symm
  have h2 := (Nat.cast_choose_eq_descPochhammer_div (K := ℚ) (n - m) (r - s)).symm
  push_cast
  calc (-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) /
          ((s.factorial : ℚ) * ((r - s).factorial : ℚ)) *
        ((descPochhammer ℚ s).eval (m : ℚ) * (descPochhammer ℚ (r - s)).eval ↑(n - m))
      = (-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) *
          ((descPochhammer ℚ s).eval (m : ℚ) / (s.factorial : ℚ)) *
          ((descPochhammer ℚ (r - s)).eval ↑(n - m) / ((r - s).factorial : ℚ)) := by ring
    _ = (-1 : ℚ) ^ s * ((q : ℚ) - 1) ^ (r - s) * (m.choose s : ℚ) *
          ((n - m).choose (r - s) : ℚ) := by rw [h1, h2]

private lemma exists_eq_sum_krawtchoukPoly {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    ∀ P : Polynomial ℚ, P.natDegree ≤ d →
      ∃ c : ℕ → ℚ, P = ∑ r ∈ range (d + 1), Polynomial.C (c r) * krawtchoukPoly q n r := by
  induction d with
  | zero =>
    intro P hP
    refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    have hK0 : krawtchoukPoly q n 0 = 1 := by simp [krawtchoukPoly]
    rw [Finset.sum_range_one, hK0, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
  | succ d ih =>
    intro P hP
    obtain ⟨hKdeg, hKcoeff⟩ := krawtchoukPoly_natDegree_le_and_coeff_ne_zero hq n (d + 1)
    let a : ℚ := P.coeff (d + 1) / (krawtchoukPoly q n (d + 1)).coeff (d + 1)
    let P' : Polynomial ℚ := P - Polynomial.C a * krawtchoukPoly q n (d + 1)
    have hP'deg : P'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      simp only [P', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hid : i = d + 1
      · subst hid; simp [a, div_mul_cancel₀ _ hKcoeff]
      · have hilt : d + 1 < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hilt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hKdeg.trans_lt hilt)]; ring
    obtain ⟨c', hc'⟩ := ih P' hP'deg
    refine ⟨fun r ↦ if r = d + 1 then a else c' r, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun r hr ↦ by
      change Polynomial.C (if r = d + 1 then a else c' r) * krawtchoukPoly q n r =
        Polynomial.C (c' r) * krawtchoukPoly q n r
      simp [ne_of_lt (mem_range.mp hr)], ← hc']
    simp [P', sub_add_cancel]

/-- General complex-valued form of Delsarte's support bound: if $\widehat{f}(0) \neq 0$ and
$\mathrm{supp}(\widehat{f}) \subseteq \bigcup_{j \in S} \mathcal{A}_j$ with at most $k$ nonzero
weights in $S$, then $|F|^{|\iota|} \le |\mathrm{supp}(f)| \cdot b(|\iota|, |F|, k)$. -/
theorem delsarte_support_bound_of_erase_zero {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (ι → F) → ℂ) {S : Finset ℕ} {k : ℕ} (hS : (S.erase 0).card ≤ k)
    (hf0 : fourierTransform ψ f 0 ≠ 0)
    (hsupp : Function.support (fourierTransform ψ f) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    Fintype.card F ^ Fintype.card ι ≤
      (Function.support f).ncard *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k := by
  set n := Fintype.card ι
  set q := Fintype.card F
  let S' := S.erase 0
  let Λ : Polynomial ℚ := ∏ j ∈ S', (1 - Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X)
  have hΛ_deg : Λ.natDegree ≤ k := by
    refine (Polynomial.natDegree_prod_le S' _).trans ?_
    have hle : ∑ j ∈ S', (1 - Polynomial.C ((j : ℚ)⁻¹) * Polynomial.X).natDegree ≤
        ∑ _j ∈ S', 1 := Finset.sum_le_sum fun j _ ↦ by compute_degree!
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hle; exact hle.trans hS
  have hΛ_zero : Λ.eval 0 = 1 := by simp [Λ, Polynomial.eval_prod]
  have hΛ_mem : ∀ {j : ℕ}, j ∈ S' → Λ.eval (j : ℚ) = 0 := fun {j} hj ↦ by
    rw [Polynomial.eval_prod]; refine Finset.prod_eq_zero hj ?_
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_erase.mp hj).1
    simp [inv_mul_cancel₀ hj0]
  obtain ⟨c, hc⟩ := exists_eq_sum_krawtchoukPoly (Fintype.card_pos (α := F)) n k Λ hΛ_deg
  have hΛ_expand : ∀ m ≤ n, ((Λ.eval (m : ℚ) : ℚ) : ℂ) =
      ∑ r ∈ range (k + 1), (c r : ℂ) * (TauCeti.krawtchouk q n r m : ℂ) := fun m hm ↦ by
    have hev := congrArg (fun P : Polynomial ℚ ↦ ((P.eval (m : ℚ) : ℚ) : ℂ)) hc
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom] at hev
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, krawtchoukPoly_eval_nat _ hm,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hev
  let B : Finset (ι → F) := (range (k + 1)).biUnion (TauCeti.weightShell ι F)
  have hcover : ∀ y : ι → F, ∃ w ∈ B, y - w ∈ Function.support f := fun y ↦ by
    have hlhs : (∑ z : ι → F, fourierTransform ψ f z *
        ((Λ.eval (hammingNorm z : ℚ) : ℚ) : ℂ) * ψ ((-y) ⬝ᵥ z)) = fourierTransform ψ f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [hΛ_zero]
      · intro z _ hz0
        by_cases hfz : fourierTransform ψ f z = 0
        · simp [hfz]
        · have hz_mem := hsupp (Function.mem_support.mpr hfz)
          simp only [Set.mem_iUnion, Finset.mem_coe, TauCeti.mem_weightShell] at hz_mem
          obtain ⟨j, hjS, rfl⟩ := hz_mem
          simp [hΛ_mem (Finset.mem_erase.mpr ⟨mt hammingNorm_eq_zero.mp hz0, hjS⟩)]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    have hrhs : (∑ z : ι → F, fourierTransform ψ f z *
        ((Λ.eval (hammingNorm z : ℚ) : ℚ) : ℂ) * ψ ((-y) ⬝ᵥ z)) =
        ∑ r ∈ range (k + 1), (c r : ℂ) *
          ∑ w ∈ TauCeti.weightShell ι F r, fourierScale ι F * f (y - w) := by
      have hexp : ∀ z : ι → F, fourierTransform ψ f z *
          ((Λ.eval (hammingNorm z : ℚ) : ℚ) : ℂ) * ψ ((-y) ⬝ᵥ z) =
          ∑ r ∈ range (k + 1), (c r : ℂ) *
            ∑ w ∈ TauCeti.weightShell ι F r, fourierTransform ψ f z * ψ (z ⬝ᵥ (w - y)) := fun z ↦ by
        rw [hΛ_expand (hammingNorm z) hammingNorm_le_card_fintype, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← sum_addChar_dotProduct_weightShell hψ z r]
        have hmul : fourierTransform ψ f z *
            ((c r : ℂ) * ∑ w ∈ TauCeti.weightShell ι F r, ψ (z ⬝ᵥ w)) * ψ ((-y) ⬝ᵥ z) =
            (c r : ℂ) * ((∑ w ∈ TauCeti.weightShell ι F r, ψ (z ⬝ᵥ w)) *
              (fourierTransform ψ f z * ψ ((-y) ⬝ᵥ z))) := by ring
        rw [hmul]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hdot : z ⬝ᵥ w + (-y) ⬝ᵥ z = z ⬝ᵥ (w - y) := by
          rw [dotProduct_comm (-y) z, ← dotProduct_add, sub_eq_add_neg]
        rw [mul_left_comm, ← AddChar.map_add_eq_mul, hdot]
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hinv := fourierTransform_fourierTransform_apply hψ f (w - y)
      rw [fourierTransform_apply, neg_sub] at hinv
      simpa [← mul_assoc, mul_inv_cancel₀ (fourierScale_ne_zero (ι := ι) (R := F))] using
        congrArg (fourierScale ι F * ·) hinv
    have hsum_ne : (∑ r ∈ range (k + 1), (c r : ℂ) *
        ∑ w ∈ TauCeti.weightShell ι F r, fourierScale ι F * f (y - w)) ≠ 0 := by rwa [← hrhs, hlhs]
    by_contra! hall; apply hsum_ne
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    suffices ∑ w ∈ TauCeti.weightShell ι F r, fourierScale ι F * f (y - w) = 0 by simp [this]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hzero : f (y - w) = 0 := by
      simpa [Function.mem_support] using hall w (Finset.mem_biUnion.mpr ⟨r, hr, hw⟩)
    simp [hzero]
  let suppF : Finset (ι → F) := (Set.toFinite (Function.support f)).toFinset
  have huniv : (Finset.univ : Finset (ι → F)) ⊆
      (suppF ×ˢ B).image (fun p ↦ p.1 + p.2) := fun y _ ↦ by
    obtain ⟨w, hwB, hyw⟩ := hcover y
    exact Finset.mem_image.mpr
      ⟨(y - w, w), Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hyw, hwB⟩,
        sub_add_cancel y w⟩
  calc q ^ n = (Finset.univ : Finset (ι → F)).card := by simp [n, q]
    _ ≤ ((suppF ×ˢ B).image (fun p ↦ p.1 + p.2)).card := Finset.card_le_card huniv
    _ ≤ (suppF ×ˢ B).card := Finset.card_image_le
    _ = suppF.card * B.card := Finset.card_product suppF B
    _ = (Function.support f).ncard * TauCeti.hammingBallVolume q n k := by
      rw [Set.ncard_eq_toFinset_card (Function.support f) (Set.toFinite _),
        card_biUnion_weightShell_eq_hammingBallVolume ι F k]

/-- Delsarte's Fourier-support lower bound (multiplicative form): for any real-valued function $f$
on $\iota \to F$ over a finite field $F$ with primitive additive character $\psi$, if
$\widehat{f}(0) \neq 0$ and $\mathrm{supp}(\widehat{f})$ is contained in a union of at most $k$
Hamming weight shells, then $|F|^{|\iota|} \le |\mathrm{supp}(f)| \cdot b(|\iota|, |F|, k)$. -/
theorem delsarte_support_bound {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (ι → F) → ℝ) {S : Finset ℕ} {k : ℕ} (hS : S.card ≤ k)
    (hf0 : fourierTransform ψ (fun x ↦ (f x : ℂ)) 0 ≠ 0)
    (hsupp : Function.support (fourierTransform ψ (fun x ↦ (f x : ℂ))) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    Fintype.card F ^ Fintype.card ι ≤
      (Function.support f).ncard *
        TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k := by
  have hsupp_eq : Function.support (fun x ↦ (f x : ℂ)) = Function.support f := by ext x; simp
  rw [← hsupp_eq]
  exact delsarte_support_bound_of_erase_zero hψ (fun x ↦ (f x : ℂ))
    (Finset.card_erase_le.trans hS) hf0 hsupp

/-- Delsarte's Fourier-support lower bound (real-division form): for any real-valued function $f$
on $\iota \to F$ over a finite field $F$ with primitive additive character $\psi$, if
$\widehat{f}(0) \neq 0$ and $\mathrm{supp}(\widehat{f})$ is contained in a union of at most $k$
Hamming weight shells, then $|F|^{|\iota|} / b(|\iota|, |F|, k) \le |\mathrm{supp}(f)|$. -/
theorem delsarte_support_bound_div {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (f : (ι → F) → ℝ) {S : Finset ℕ} {k : ℕ} (hS : S.card ≤ k)
    (hf0 : fourierTransform ψ (fun x ↦ (f x : ℂ)) 0 ≠ 0)
    (hsupp : Function.support (fourierTransform ψ (fun x ↦ (f x : ℂ))) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    ((Fintype.card F : ℝ) ^ Fintype.card ι) /
      (TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k : ℝ) ≤
        ((Function.support f).ncard : ℝ) := by
  have hpos : (0 : ℝ) < TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos _ _ _)
  rw [div_le_iff₀ hpos]
  exact_mod_cast delsarte_support_bound hψ f hS hf0 hsupp

/-- Delsarte's cardinality bound for linear codes with restricted nonzero weights: if a linear code
$C \le (\iota \to F)$ is contained in $\mathcal{A}_0 \cup \bigcup_{j \in S} \mathcal{A}_j$ with
$|S| \le k$, then $|C| \le b(|\iota|, |F|, k)$. -/
theorem delsarte_linearCode_card_le_of_subset_zero_union {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) {S : Finset ℕ} {k : ℕ}
    (hS : S.card ≤ k)
    (hC : (C : Set (ι → F)) ⊆ (TauCeti.weightShell ι F 0 : Set (ι → F)) ∪
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    Nat.card C ≤ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let D := Submodule.euclideanDual C
  let f : (ι → F) → ℂ := (D : Set (ι → F)).indicator 1
  have hf_ft : ∀ z : ι → F, fourierTransform ψ f z =
      (Nat.card D : ℂ) * (fourierScale ι F)⁻¹ *
        ((C : Set (ι → F)).indicator (1 : (ι → F) → ℂ)) z := fun z ↦ by
    simpa [f, D, Submodule.euclideanDual_euclideanDual] using
      fourierTransform_indicator_linearCode hψ D z
  have hD_pos : 0 < Nat.card D := Nat.card_pos
  have hf0 : fourierTransform ψ f 0 ≠ 0 := by
    rw [hf_ft 0, Set.indicator_of_mem C.zero_mem]
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') (inv_ne_zero fourierScale_ne_zero)
  let S₀ : Finset ℕ := insert 0 S
  have hS₀ : (S₀.erase 0).card ≤ k := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans hS
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hj) with rfl | hjS
    · exact absurd rfl (Finset.mem_erase.mp hj).1
    · exact hjS
  have hsupp_ft : Function.support (fourierTransform ψ f) ⊆
      ⋃ j ∈ S₀, (TauCeti.weightShell ι F j : Set (ι → F)) := fun z hz ↦ by
    rw [Function.mem_support, hf_ft z] at hz
    have hzC : z ∈ (C : Set (ι → F)) :=
      by_contra fun hznot ↦ hz (by simp [Set.indicator_of_notMem hznot])
    rcases hC hzC with hz0 | hzS
    · exact Set.mem_biUnion (Finset.mem_insert_self 0 S) hz0
    · obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzS
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hj) hzj
  have hsupp_f : (Function.support f).ncard = Nat.card D := by
    have hset : Function.support f = (D : Set (ι → F)) := by
      ext x; by_cases hx : x ∈ D <;> simp [f, hx]
    rw [hset]; exact Nat.card_coe_set_eq (D : Set (ι → F))
  have hbound := delsarte_support_bound_of_erase_zero hψ f hS₀ hf0 hsupp_ft
  have hprod : Nat.card C * Nat.card D = Fintype.card F ^ Fintype.card ι := by
    simpa [D, Nat.card_eq_fintype_card] using Submodule.natCard_mul_natCard_euclideanDual C
  rw [hsupp_f, ← hprod, mul_comm (Nat.card C)] at hbound
  exact Nat.le_of_mul_le_mul_left hbound hD_pos

/-- If a linear code $C \le (\iota \to F)$ is contained in a union of at most $k$ Hamming weight
shells, then $|C| \le b(|\iota|, |F|, k)$. -/
theorem delsarte_linearCode_card_le {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) {S : Finset ℕ} {k : ℕ}
    (hS : S.card ≤ k)
    (hC : (C : Set (ι → F)) ⊆ ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    Nat.card C ≤ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k :=
  delsarte_linearCode_card_le_of_subset_zero_union C hS (hC.trans Set.subset_union_right)

/-- Delsarte's bound for linear codes with at most $k$ nonzero occurring weights: if
$|\{i \neq 0 \mid |\mathcal{A}_i(C)| \neq 0\}| \le k$, then $|C| \le b(|\iota|, |F|, k)$. -/
theorem delsarte_linearCode_card_le_of_ncard_nonzero_weights {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) {k : ℕ}
    (hC : {i : ℕ | i ≠ 0 ∧ (C : Set (ι → F)).weightDistribution i ≠ 0}.ncard ≤ k) :
    Nat.card C ≤ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) k := by
  have hfin : {i : ℕ | i ≠ 0 ∧ (C : Set (ι → F)).weightDistribution i ≠ 0}.Finite :=
    (Set.finite_le_nat (Fintype.card ι)).subset fun i hi ↦
      not_lt.mp fun hlt ↦ hi.2 (Set.weightDistribution_eq_zero_of_card_lt hlt)
  have hScard : hfin.toFinset.card ≤ k := by rwa [← Set.ncard_eq_toFinset_card _ hfin]
  refine delsarte_linearCode_card_le_of_subset_zero_union C hScard fun x hxC ↦ ?_
  by_cases hx0 : hammingNorm x = 0
  · exact Or.inl (Finset.mem_coe.mpr ((TauCeti.mem_weightShell ι F).mpr hx0))
  · refine Or.inr (Set.mem_biUnion ?_ (Finset.mem_coe.mpr ((TauCeti.mem_weightShell ι F).mpr rfl)))
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨hx0, (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hxC, rfl⟩⟩

/-- If a linear code $C \le (\iota \to F)$ is a $t$-weight code under `IsFewWeight` (counting
weight $0$), then $C$ has $t - 1$ nonzero weights and $|C| \le b(|\iota|, |F|, t - 1)$. -/
theorem delsarte_linearCode_card_le_of_isFewWeight {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] (C : TauCeti.LinearCode F ι) {t : ℕ}
    (hC : IsFewWeight (C : Set (ι → F)) t) :
    Nat.card C ≤ TauCeti.hammingBallVolume (Fintype.card F) (Fintype.card ι) (t - 1) := by
  refine delsarte_linearCode_card_le_of_ncard_nonzero_weights C ?_
  have h0 : 0 ∈ {i : ℕ | (C : Set (ι → F)).weightDistribution i ≠ 0} := by
    simp [Set.weightDistribution_zero C.zero_mem]
  have hdiff : {i : ℕ | i ≠ 0 ∧ (C : Set (ι → F)).weightDistribution i ≠ 0} =
      {i : ℕ | (C : Set (ι → F)).weightDistribution i ≠ 0} \ {0} := by
    ext i; simp [and_comm]
  rw [isFewWeight_iff] at hC
  rw [hdiff, Set.ncard_sdiff_singleton_of_mem h0, hC]

/-! ### Minimum Fourier Support Functional $L(n, q, S)$ and Affine Code Bound -/

/-- Minimum support cardinality $L(n, q, S) = \min |\mathrm{supp}(f)|$ over all nonzero functions
$f : (\mathrm{Fin}\,n \to F) \to \mathbb{C}$ on a finite field $F$ of size $q$ (with a primitive
additive character $\psi$) whose Fourier transform $\widehat{f}$ is supported in
$\bigcup_{j \in S} \mathcal{A}_j$. -/
noncomputable def minFourierSupportCard (n q : ℕ) (S : Finset ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
    (ψ : AddChar F ℂ), Fintype.card F = q ∧ ψ.IsPrimitive ∧
    ∃ f : (Fin n → F) → ℂ, f ≠ 0 ∧
      Function.support (fourierTransform ψ f) ⊆
        ⋃ j ∈ S, (TauCeti.weightShell (Fin n) F j : Set (Fin n → F)) ∧
      (Function.support f).ncard = m}

/-- Definitional unfolding of `minFourierSupportCard`. -/
theorem minFourierSupportCard_def (n q : ℕ) (S : Finset ℕ) :
    minFourierSupportCard n q S =
      sInf {m : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (ψ : AddChar F ℂ), Fintype.card F = q ∧ ψ.IsPrimitive ∧
        ∃ f : (Fin n → F) → ℂ, f ≠ 0 ∧
          Function.support (fourierTransform ψ f) ⊆
            ⋃ j ∈ S, (TauCeti.weightShell (Fin n) F j : Set (Fin n → F)) ∧
          (Function.support f).ncard = m} := by
  rfl

private lemma transport_fourier {ι κ F F' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Field F] [Fintype F] [DecidableEq F]
    [Field F'] [Fintype F'] [DecidableEq F'] (σ : κ ≃ ι) (e : F ≃+* F')
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f : (ι → F) → ℂ) {S : Finset ℕ}
    (hf : f ≠ 0)
    (hsupp : Function.support (fourierTransform ψ f) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    let ψ' : AddChar F' ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
    let f' : (κ → F') → ℂ := fun x ↦ f (fun i ↦ e.symm (x (σ.symm i)))
    ψ'.IsPrimitive ∧ f' ≠ 0 ∧
      Function.support (fourierTransform ψ' f') ⊆
        ⋃ j ∈ S, (TauCeti.weightShell κ F' j : Set (κ → F')) ∧
      (Function.support f').ncard = (Function.support f).ncard := by
  let ψ' : AddChar F' ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  let Φ : (κ → F') ≃ (ι → F) :=
    { toFun x i := e.symm (x (σ.symm i)), invFun y j := e (y (σ j)),
      left_inv x := by ext j; simp, right_inv y := by ext i; simp }
  let f' : (κ → F') → ℂ := f ∘ Φ
  have hψ' : ψ'.IsPrimitive := by
    refine AddChar.IsPrimitive.of_ne_one fun h1 ↦ ?_
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ one_ne_zero)
    simp only [AddChar.mulShift_apply, one_mul] at ha
    have hev : ψ' (e a) = 1 := by rw [h1]; rfl
    exact ha (by simpa [ψ'] using hev)
  have hf' : f' ≠ 0 := fun h0 ↦ hf <| funext fun y ↦ by simpa [f', Φ] using congrFun h0 (Φ.symm y)
  have hscale : fourierScale κ F' = fourierScale ι F := by
    rw [fourierScale_def, fourierScale_def, Fintype.card_congr σ, Fintype.card_congr e.toEquiv]
  have hft : ∀ z : κ → F', fourierTransform ψ' f' z = fourierTransform ψ f (Φ z) := fun z ↦ by
    rw [fourierTransform_apply, fourierTransform_apply, hscale]; congr 1
    rw [← Φ.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; change ψ (e.symm (x ⬝ᵥ z)) = ψ (Φ x ⬝ᵥ Φ z); congr 1
    simp only [dotProduct, Φ, Equiv.coe_fn_mk, map_sum, map_mul]
    exact (σ.symm.sum_comp (fun j ↦ e.symm (x j) * e.symm (z j))).symm
  have hwt : ∀ z : κ → F', hammingNorm (Φ z) = hammingNorm z := fun z ↦ by
    change (Finset.univ.filter fun i : ι ↦ e.symm (z (σ.symm i)) ≠ 0).card =
      (Finset.univ.filter fun j : κ ↦ z j ≠ 0).card
    refine Finset.card_bij (fun i _ ↦ σ.symm i)
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, fun hz0 ↦ hi.2 (by simp [hz0])⟩)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_filter] at hj; simpa using hj.2⟩, σ.symm_apply_apply j⟩)
  have hsupp_ft : Function.support (fourierTransform ψ' f') ⊆
      ⋃ j ∈ S, (TauCeti.weightShell κ F' j : Set (κ → F')) := fun z hz ↦ by
    rw [Function.mem_support, hft z] at hz
    simpa [Set.mem_iUnion, TauCeti.mem_weightShell, hwt z] using
      hsupp (Function.mem_support.mpr hz)
  have hsupp_pre : Function.support f' = Φ ⁻¹' Function.support f := rfl
  have hncard : (Function.support f').ncard = (Function.support f).ncard := by
    rw [hsupp_pre]; exact Set.ncard_preimage_of_injective_subset_range Φ.injective (by simp)
  exact ⟨hψ', hf', hsupp_ft, hncard⟩

private lemma mem_minFourierSupportCard_set_of_witness {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {f : (ι → F) → ℂ} {S : Finset ℕ} (hf : f ≠ 0)
    (hsupp : Function.support (fourierTransform ψ f) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    (Function.support f).ncard ∈
      {m : ℕ | ∃ (F₀ : Type) (_ : Field F₀) (_ : Fintype F₀) (_ : DecidableEq F₀)
        (ψ₀ : AddChar F₀ ℂ), Fintype.card F₀ = Fintype.card F ∧ ψ₀.IsPrimitive ∧
        ∃ f₀ : (Fin (Fintype.card ι) → F₀) → ℂ, f₀ ≠ 0 ∧
          Function.support (fourierTransform ψ₀ f₀) ⊆
            ⋃ j ∈ S, (TauCeti.weightShell (Fin (Fintype.card ι)) F₀ j :
              Set (Fin (Fintype.card ι) → F₀)) ∧
          (Function.support f₀).ncard = m} := by
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨d, hp, hcardF⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p d) := Fintype.ofFinite (GaloisField p d)
  let _ : DecidableEq (GaloisField p d) := Classical.decEq (GaloisField p d)
  have hcard_gal : Fintype.card (GaloisField p d) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d d.ne_zero, hcardF]
  let e : F ≃+* GaloisField p d := FiniteField.ringEquivOfCardEq hcard_gal.symm
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨hψ', hf', hsupp', hncard⟩ := transport_fourier σ e hψ f hf hsupp
  rw [Set.mem_ofPred_eq]
  exact ⟨GaloisField p d, inferInstance, inferInstance, inferInstance,
    ψ.compAddMonoidHom e.symm.toAddMonoidHom, hcard_gal, hψ',
    fun x ↦ f (fun i ↦ e.symm (x (σ.symm i))), hf', hsupp', hncard⟩

/-- Concrete space representation of `minFourierSupportCard`: for any finite index type `ι`,
finite field `F`, and primitive additive character `ψ : AddChar F ℂ`,
$L(|\iota|, |F|, S)$ equals the infimum of $|\mathrm{supp}(f)|$ directly over nonzero functions
$f : (\iota \to F) \to \mathbb{C}$ whose `ψ`-Fourier transform is supported in
$\bigcup_{j \in S} \mathcal{A}_j$. -/
theorem minFourierSupportCard_eq_sInf_on_space {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (S : Finset ℕ) :
    minFourierSupportCard (Fintype.card ι) (Fintype.card F) S =
      sInf {m : ℕ | ∃ f : (ι → F) → ℂ, f ≠ 0 ∧
        Function.support (fourierTransform ψ f) ⊆
          (⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) ∧
        (Function.support f).ncard = m} := by
  rw [minFourierSupportCard_def]
  congr 1
  ext m
  constructor
  · rintro ⟨F₀, _, _, _, ψ₀, hcardF₀, hψ₀, f₀, hf₀, hsupp₀, rfl⟩
    let e : F₀ ≃+* F := FiniteField.ringEquivOfCardEq hcardF₀
    let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    obtain ⟨hψ₁, hf₁, hsupp₁, hncard₁⟩ := transport_fourier σ e hψ₀ f₀ hf₀ hsupp₀
    set ψ₁ := ψ₀.compAddMonoidHom e.symm.toAddMonoidHom
    set f₁ : (ι → F) → ℂ := fun x ↦ f₀ (fun i ↦ e.symm (x (σ.symm i)))
    let χ : AddChar (Unit → F) ℂ :=
      { toFun u := ψ (u ())
        map_zero_eq_one' := by simp
        map_add_eq_mul' u v := by simp [AddChar.map_add_eq_mul] }
    let b : F := (dotCharEquiv (ι := Unit) hψ₁).symm χ ()
    have hψ_eq : ∀ y : F, ψ y = ψ₁ (b * y) := fun y ↦ by
      have h := DFunLike.congr_fun ((dotCharEquiv (ι := Unit) hψ₁).apply_symm_apply χ)
        (fun _ ↦ y)
      rw [dotCharEquiv_apply, dotChar_apply] at h
      simpa [χ, b, dotProduct, mul_comm] using h.symm
    have hb_ne : b ≠ 0 := by
      intro hb0
      obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (hψ one_ne_zero)
      simp only [AddChar.mulShift_apply, one_mul] at hy
      exact hy (by simp [hψ_eq y, hb0])
    refine ⟨f₁, hf₁, ?_, hncard₁⟩
    intro z hz
    have hft : fourierTransform ψ f₁ z = fourierTransform ψ₁ f₁ (b • z) := by
      rw [fourierTransform_apply, fourierTransform_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hdot : b * (x ⬝ᵥ z) = x ⬝ᵥ (b • z) := by
        simp [dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hψ_eq (x ⬝ᵥ z), hdot]
    rw [Function.mem_support, hft] at hz
    have hmem := hsupp₁ (Function.mem_support.mpr hz)
    have hwt : hammingNorm (b • z) = hammingNorm z := by
      simp [hammingNorm, hb_ne]
    simpa [Set.mem_iUnion, TauCeti.mem_weightShell, hwt] using hmem
  · rintro ⟨f, hf, hsupp, rfl⟩
    exact mem_minFourierSupportCard_set_of_witness hψ hf hsupp

private lemma exists_affineCode_fourier_witness {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {C : AffineSubspace F (ι → F)}
    (hC : (C : Set (ι → F)).Nonempty) {S : Finset ℕ}
    (hCS : (C : Set (ι → F)) ⊆ ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
    ∃ g : (ι → F) → ℂ, g ≠ 0 ∧
      Nat.card C * (Function.support g).ncard = Fintype.card F ^ Fintype.card ι ∧
      Function.support (fourierTransform ψ g) ⊆
        ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F)) := by
  obtain ⟨c₀, hc₀⟩ := hC
  let H : AddSubgroup (ι → F) := C.direction.toAddSubgroup
  let u : (ι → F) → ℂ := AddChar.modulatedCosetIndicator H (-c₀) 0
  have hu_mem : ∀ x : ι → F, x - (-c₀) ∈ H ↔ -x ∈ (C : Set (ι → F)) := by
    intro x
    have hsub : x - (-c₀) = -((-x) -ᵥ c₀) := by simp [vsub_eq_sub, sub_eq_add_neg, add_comm]
    rw [hsub, H.neg_mem_iff]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem hc₀ (-x)
  have hu_apply : ∀ x : ι → F, u x = (C : Set (ι → F)).indicator (1 : (ι → F) → ℂ) (-x) := by
    intro x
    simp only [u, AddChar.modulatedCosetIndicator_apply, AddChar.zero_apply, one_mul]
    by_cases hx : -x ∈ (C : Set (ι → F))
    · have hxH : x ∈ {y : ι → F | y - (-c₀) ∈ H} := (hu_mem x).mpr hx
      rw [Set.indicator_of_mem hxH, Set.indicator_of_mem hx]; rfl
    · have hxH : x ∉ {y : ι → F | y - (-c₀) ∈ H} := mt (hu_mem x).mp hx
      rw [Set.indicator_of_notMem hxH, Set.indicator_of_notMem hx]
  have hcard_C : Nat.card C = Nat.card H := by
    have h1 : (C : Set (ι → F)).ncard = Nat.card C := Nat.card_coe_set_eq (C : Set (ι → F))
    rw [← h1]
    have hsupp_u := AddChar.ncard_support_modulatedCosetIndicator H (-c₀) 0
    have hset : {y : ι → F | y - (-c₀) ∈ H} = (Equiv.neg (ι → F)) ⁻¹' (C : Set (ι → F)) :=
      Set.ext hu_mem
    rw [AddChar.support_modulatedCosetIndicator, hset,
      Set.ncard_preimage_of_injective_subset_range (Equiv.neg (ι → F)).injective (by simp)]
      at hsupp_u
    exact hsupp_u
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let g : (ι → F) → ℂ := fourierTransform ψ u
  have hprod : Nat.card C * (Function.support g).ncard = Fintype.card F ^ Fintype.card ι := by
    rw [hcard_C, ← AddChar.ncard_support_modulatedCosetIndicator H (-c₀) 0]
    change (Function.support u).ncard * (Function.support (fourierTransform ψ u)).ncard = _
    rw [ncard_support_fourierTransform_eq_dft hψ u,
      AddChar.ncard_support_mul_ncard_support_dft_modulatedCosetIndicator H (-c₀) 0,
      Fintype.card_fun]
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hpos : 0 < Fintype.card F ^ Fintype.card ι := pow_pos Fintype.card_pos _
    rw [← hprod, hg0] at hpos; simp at hpos
  have hsupp_ft : Function.support (fourierTransform ψ g) ⊆
      ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F)) := fun x hx ↦ by
    rw [Function.mem_support, fourierTransform_fourierTransform_apply hψ u x, hu_apply (-x),
      neg_neg] at hx
    exact hCS (by_contra fun hxnot ↦ hx (Set.indicator_of_notMem hxnot _))
  exact ⟨g, hg_ne, hprod, hsupp_ft⟩

/-- Multiplicative cardinality bound for affine codes with restricted weights: for any affine code
$C \subseteq (\iota \to F)$ over a finite field $F$ whose codewords all have weights in $S$,
$|C| \cdot L(|\iota|, |F|, S) \le |F|^{|\iota|}$. -/
theorem affineCode_card_le_div_minFourierSupportCard {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] {C : AffineSubspace F (ι → F)} {S : Finset ℕ}
    (hCS : (C : Set (ι → F)) ⊆ ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    Nat.card C * minFourierSupportCard (Fintype.card ι) (Fintype.card F) S ≤
      Fintype.card F ^ Fintype.card ι := by
  classical
  by_cases hC : (C : Set (ι → F)).Nonempty
  · obtain ⟨g, hg_ne, hprod, hsupp_ft⟩ := exists_affineCode_fourier_witness hC hCS
    have hmem := mem_minFourierSupportCard_set_of_witness
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) hg_ne hsupp_ft
    rw [minFourierSupportCard_def]
    exact (Nat.mul_le_mul_left (Nat.card C) (Nat.sInf_le hmem)).trans_eq hprod
  · have : IsEmpty C := ⟨fun x ↦ hC ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty, zero_mul]; exact Nat.zero_le _

/-- Positivity of `minFourierSupportCard` whenever a nonempty affine code has weights in `S`,
confirming that `sInf` attains a genuine positive minimum rather than `0`. -/
theorem minFourierSupportCard_pos_of_affineCode {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] {C : AffineSubspace F (ι → F)}
    (hC : (C : Set (ι → F)).Nonempty) {S : Finset ℕ}
    (hCS : (C : Set (ι → F)) ⊆ ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    0 < minFourierSupportCard (Fintype.card ι) (Fintype.card F) S := by
  classical
  obtain ⟨g, hg_ne, -, hsupp_ft⟩ := exists_affineCode_fourier_witness hC hCS
  have hmem := mem_minFourierSupportCard_set_of_witness
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) hg_ne hsupp_ft
  rw [minFourierSupportCard_def]
  refine Nat.lt_of_lt_of_le (Nat.succ_pos 0) (le_csInf ⟨_, hmem⟩ ?_)
  rintro m ⟨F₀, _, _, _, _, -, -, f₀, hf₀, -, rfl⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf₀
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩

/-- Whenever `S` contains at least one valid weight `j ≤ n`, `minFourierSupportCard n |F| S` is
strictly positive. -/
theorem minFourierSupportCard_pos (F : Type*) [Field F] [Fintype F]
    {n : ℕ} {S : Finset ℕ} (hS : ∃ j ∈ S, j ≤ n) :
    0 < minFourierSupportCard n (Fintype.card F) S := by
  classical
  obtain ⟨j, hjS, hjn⟩ := hS
  have hcard : 0 < (TauCeti.weightShell (Fin n) F j).card := by
    rw [TauCeti.card_weightShell, Fintype.card_fin]
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    exact Nat.mul_pos (Nat.choose_pos hjn) (pow_pos (by omega) _)
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard
  let C₀ : AffineSubspace F (Fin n → F) := AffineSubspace.mk' z₀ ⊥
  have hC₀_sub : (C₀ : Set (Fin n → F)) ⊆
      ⋃ i ∈ S, (TauCeti.weightShell (Fin n) F i : Set (Fin n → F)) := fun y hy ↦ by
    rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub,
      sub_eq_zero] at hy
    exact hy ▸ Set.mem_biUnion hjS hz₀
  simpa using minFourierSupportCard_pos_of_affineCode
    (C := C₀) ⟨z₀, AffineSubspace.self_mem_mk' z₀ ⊥⟩ hC₀_sub

/-- Real-division cardinality bound for affine codes with restricted weights: for any affine code
$C \subseteq (\iota \to F)$ over a finite field $F$ whose codewords all have weights in $S$,
$|C| \le |F|^{|\iota|} / L(|\iota|, |F|, S)$. -/
theorem affineCode_card_le_real_div_minFourierSupportCard {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F] {C : AffineSubspace F (ι → F)} {S : Finset ℕ}
    (hCS : (C : Set (ι → F)) ⊆ ⋃ j ∈ S, (TauCeti.weightShell ι F j : Set (ι → F))) :
    (Nat.card C : ℝ) ≤
      ((Fintype.card F : ℝ) ^ Fintype.card ι) /
        (minFourierSupportCard (Fintype.card ι) (Fintype.card F) S : ℝ) := by
  by_cases hC : (C : Set (ι → F)).Nonempty
  · have hpos : (0 : ℝ) < minFourierSupportCard (Fintype.card ι) (Fintype.card F) S :=
      Nat.cast_pos.mpr (minFourierSupportCard_pos_of_affineCode hC hCS)
    rw [le_div_iff₀ hpos]
    exact_mod_cast affineCode_card_le_div_minFourierSupportCard hCS
  · have : IsEmpty C := ⟨fun x ↦ hC ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)

/-! ### Krotov's Theorem and Sharp Binary Affine Code Bound -/

/-- Complex-valued normalized binary Fourier transform on `ι → ZMod 2`, specializing
`fourierTransform` to `ZMod.stdAddChar`. -/
noncomputable def binaryFourierTransformComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℂ) : (ι → ZMod 2) → ℂ :=
  fourierTransform ZMod.stdAddChar f

/-- Definitional unfolding of `binaryFourierTransformComplex`. -/
theorem binaryFourierTransformComplex_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℂ) :
    binaryFourierTransformComplex f = fourierTransform ZMod.stdAddChar f := by rfl

/-- Pointwise evaluation formula for `binaryFourierTransformComplex`. -/
@[simp, grind =]
theorem binaryFourierTransformComplex_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → ℂ) (z : ι → ZMod 2) :
    binaryFourierTransformComplex f z = fourierTransform ZMod.stdAddChar f z := by rfl

private lemma zmodTwo_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma binaryFourierTransformComplex_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ZMod 2) → ℂ} :
    binaryFourierTransformComplex f ≠ 0 ↔ f ≠ 0 := by
  refine ⟨fun h hf0 ↦ h (by ext z; simp [fourierTransform_apply, hf0]), fun hf h0 ↦ hf ?_⟩
  ext x
  have hinv := fourierTransform_fourierTransform_apply (ZMod.isPrimitive_stdAddChar 2) f (-x)
  rw [neg_neg] at hinv
  change fourierTransform ZMod.stdAddChar (binaryFourierTransformComplex f) (-x) = f x at hinv
  rw [h0] at hinv; simpa [fourierTransform_apply] using hinv.symm

private lemma binaryFourierTransformComplex_cons {n : ℕ} (f : (Fin (n + 1) → ZMod 2) → ℂ)
    (z' : Fin n → ZMod 2) :
    binaryFourierTransformComplex f (Fin.cons 0 z') =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        binaryFourierTransformComplex (fun x' ↦ f (Fin.cons 0 x') + f (Fin.cons 1 x')) z' ∧
    binaryFourierTransformComplex f (Fin.cons 1 z') =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        binaryFourierTransformComplex (fun x' ↦ f (Fin.cons 0 x') - f (Fin.cons 1 x')) z' := by
  have hscale : fourierScale (Fin (n + 1)) (ZMod 2) =
      ((Real.sqrt 2 : ℝ) : ℂ) * fourierScale (Fin n) (ZMod 2) := by
    rw [fourierScale_def, fourierScale_def, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      pow_succ', Real.sqrt_mul (by positivity), Complex.ofReal_mul]; norm_num
  let e : ZMod 2 × (Fin n → ZMod 2) ≃ (Fin (n + 1) → ZMod 2) :=
    { toFun p := Fin.cons p.1 p.2, invFun x := (x 0, Fin.tail x),
      left_inv p := by ext <;> simp [Fin.tail], right_inv x := Fin.cons_self_tail x }
  have hsplit : ∀ b : ZMod 2,
      (∑ x : Fin (n + 1) → ZMod 2,
          f x * ZMod.stdAddChar (x ⬝ᵥ (Fin.cons b z' : Fin (n + 1) → ZMod 2))) =
        ∑ x' : Fin n → ZMod 2,
          (f (Fin.cons 0 x') + ZMod.stdAddChar b * f (Fin.cons 1 x')) *
            ZMod.stdAddChar (x' ⬝ᵥ z') := fun b ↦ by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hzmod : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hzmod, Finset.sum_pair (by decide), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hd0 : (Fin.cons (0 : ZMod 2) x' : Fin (n + 1) → ZMod 2) ⬝ᵥ
        (Fin.cons b z' : Fin (n + 1) → ZMod 2) = x' ⬝ᵥ z' := by simp [dotProduct, Fin.sum_univ_succ]
    have hd1 : (Fin.cons (1 : ZMod 2) x' : Fin (n + 1) → ZMod 2) ⬝ᵥ
        (Fin.cons b z' : Fin (n + 1) → ZMod 2) = b + x' ⬝ᵥ z' := by
      simp [dotProduct, Fin.sum_univ_succ]
    simp only [e, Equiv.coe_fn_mk, hd0, hd1, AddChar.map_add_eq_mul]; ring
  have hchar0 : ZMod.stdAddChar (0 : ZMod 2) = 1 := by simp
  have hchar1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simp [zmodTwo_stdAddChar_eq, h1]
  exact ⟨by simp only [binaryFourierTransformComplex_def, fourierTransform_apply, hscale,
      mul_inv_rev, hsplit 0, hchar0, one_mul]; ring,
    by simp only [binaryFourierTransformComplex_def, fourierTransform_apply, hscale,
      mul_inv_rev, hsplit 1, hchar1, neg_one_mul, ← sub_eq_add_neg]; ring⟩

private lemma hammingNorm_cons_zmodTwo {n : ℕ} (b : ZMod 2) (z' : Fin n → ZMod 2) :
    hammingNorm (Fin.cons b z' : Fin (n + 1) → ZMod 2) =
      (if b = 0 then 0 else 1) + hammingNorm z' := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ]
  by_cases hb : b = 0 <;> simp [hb]

private lemma ncard_support_cons_split {n : ℕ} (f : (Fin (n + 1) → ZMod 2) → ℂ) :
    (Function.support f).ncard =
      (Function.support fun x' ↦ f (Fin.cons 0 x')).ncard +
        (Function.support fun x' ↦ f (Fin.cons 1 x')).ncard := by
  let consFn (b : ZMod 2) : (Fin n → ZMod 2) → Fin (n + 1) → ZMod 2 := fun x' ↦ Fin.cons b x'
  let S₀ : Set (Fin (n + 1) → ZMod 2) := consFn 0 '' Function.support (fun x' ↦ f (Fin.cons 0 x'))
  let S₁ : Set (Fin (n + 1) → ZMod 2) := consFn 1 '' Function.support (fun x' ↦ f (Fin.cons 1 x'))
  have hunion : Function.support f = S₀ ∪ S₁ := by
    ext x; constructor
    · intro hx
      rcases zmodTwo_cases (x 0) with hx0 | hx1
      · exact Or.inl ⟨Fin.tail x, by simpa [Function.mem_support, ← hx0] using hx,
          by simp [consFn, ← hx0]⟩
      · exact Or.inr ⟨Fin.tail x, by simpa [Function.mem_support, ← hx1] using hx,
          by simp [consFn, ← hx1]⟩
    · rintro (⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩) <;> exact hx'
  have hdisj : Disjoint S₀ S₁ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, heq⟩
    have h0 := congrFun heq 0; simp [consFn] at h0
  have hinj : ∀ b : ZMod 2, Function.Injective (consFn b) := fun b _ _ h ↦ by
    ext j; simpa [consFn] using congrFun h j.succ
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (hinj 0), Set.ncard_image_of_injective _ (hinj 1)]

/-- Krotov's lower bound: for any nonzero $f : (\mathrm{Fin}\,n \to \mathbb{Z}_2) \to \mathbb{C}$
with $\mathrm{supp}(\widehat{f}) \subseteq \mathcal{A}_k$,
$2^{(n + |n - 2k|) / 2} \le |\mathrm{supp}(f)|$. -/
theorem krotov_minFourierSupportCard_lower {n k : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : f ≠ 0)
    (hsupp : Function.support (binaryFourierTransformComplex f) ⊆
      (TauCeti.weightShell (Fin n) (ZMod 2) k : Set (Fin n → ZMod 2))) :
    2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) ≤ (Function.support f).ncard := by
  induction n generalizing k with
  | zero =>
    obtain ⟨z, hz⟩ := Function.ne_iff.mp (binaryFourierTransformComplex_ne_zero_iff.mpr hf)
    have hzk := hsupp hz
    rw [Finset.mem_coe, TauCeti.mem_weightShell] at hzk
    have hk0 : k = 0 :=
      Nat.eq_zero_of_le_zero (hzk ▸ hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin 0))
    subst hk0
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have hpos : 0 < (Function.support f).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
    change 2 ^ 0 ≤ (Function.support f).ncard; omega
  | succ n ih =>
    let g₀ : (Fin n → ZMod 2) → ℂ := fun x' ↦ f (Fin.cons 0 x')
    let g₁ : (Fin n → ZMod 2) → ℂ := fun x' ↦ f (Fin.cons 1 x')
    let hPlus : (Fin n → ZMod 2) → ℂ := fun x' ↦ g₀ x' + g₁ x'
    let hMinus : (Fin n → ZMod 2) → ℂ := fun x' ↦ g₀ x' - g₁ x'
    have hsqrt_ne : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hsupp_plus : Function.support (binaryFourierTransformComplex hPlus) ⊆
        (TauCeti.weightShell (Fin n) (ZMod 2) k : Set (Fin n → ZMod 2)) := fun z' hz' ↦ by
      have hcons : (Fin.cons (0 : ZMod 2) z' : Fin (n + 1) → ZMod 2) ∈
          Function.support (binaryFourierTransformComplex f) := by
        rw [Function.mem_support, (binaryFourierTransformComplex_cons f z').1]
        exact mul_ne_zero hsqrt_ne hz'
      have hmem := hsupp hcons
      rw [Finset.mem_coe, TauCeti.mem_weightShell] at hmem ⊢
      simpa [hammingNorm_cons_zmodTwo] using hmem
    have hminus_k : hMinus ≠ 0 → 1 ≤ k ∧
        Function.support (binaryFourierTransformComplex hMinus) ⊆
          (TauCeti.weightShell (Fin n) (ZMod 2) (k - 1) : Set (Fin n → ZMod 2)) := by
      intro hhMinus
      obtain ⟨z₀, hz₀⟩ :=
        Function.ne_iff.mp (binaryFourierTransformComplex_ne_zero_iff.mpr hhMinus)
      have hc₀ : (Fin.cons (1 : ZMod 2) z₀ : Fin (n + 1) → ZMod 2) ∈
          Function.support (binaryFourierTransformComplex f) := by
        rw [Function.mem_support, (binaryFourierTransformComplex_cons f z₀).2]
        exact mul_ne_zero hsqrt_ne hz₀
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hk_pos : 1 ≤ k := by
        have hm := hsupp hc₀
        rw [Finset.mem_coe, TauCeti.mem_weightShell, hammingNorm_cons_zmodTwo] at hm
        simp only [h10, ↓reduceIte] at hm; omega
      refine ⟨hk_pos, fun z' hz' ↦ ?_⟩
      have hcons : (Fin.cons (1 : ZMod 2) z' : Fin (n + 1) → ZMod 2) ∈
          Function.support (binaryFourierTransformComplex f) := by
        rw [Function.mem_support, (binaryFourierTransformComplex_cons f z').2]
        exact mul_ne_zero hsqrt_ne hz'
      have hm := hsupp hcons
      rw [Finset.mem_coe, TauCeti.mem_weightShell] at hm ⊢
      rw [hammingNorm_cons_zmodTwo] at hm
      simp only [h10, ↓reduceIte] at hm; omega
    have hsplit_card : (Function.support f).ncard =
        (Function.support g₀).ncard + (Function.support g₁).ncard := ncard_support_cons_split f
    have hnot_both_zero : ¬ (hPlus = 0 ∧ hMinus = 0) := by
      rintro ⟨hp0, hm0⟩; apply hf; ext x
      have hp := congrFun hp0 (Fin.tail x); have hm := congrFun hm0 (Fin.tail x)
      simp only [hPlus, hMinus, g₀, g₁, Pi.zero_apply] at hp hm
      have hx0 : f (Fin.cons 0 (Fin.tail x)) = 0 := by linear_combination (hp + hm) / 2
      have hx1 : f (Fin.cons 1 (Fin.tail x)) = 0 := by linear_combination (hp - hm) / 2
      rcases zmodTwo_cases (x 0) with h0 | h1
      · simpa [← h0] using hx0
      · simpa [← h1] using hx1
    by_cases hp0 : hPlus = 0
    · have hm_ne : hMinus ≠ 0 := fun hm0 ↦ hnot_both_zero ⟨hp0, hm0⟩
      obtain ⟨hk1, hsupp_minus⟩ := hminus_k hm_ne
      have hg_eq : ∀ x', g₁ x' = -g₀ x' := fun x' ↦ by
        have := congrFun hp0 x'; simp only [hPlus, Pi.zero_apply] at this; linear_combination this
      have hsupp_eq₀ : Function.support hMinus = Function.support g₀ := by
        ext x'; simp [Function.mem_support, hMinus, hg_eq x', sub_neg_eq_add, ← two_mul]
      have hsupp_eq₁ : Function.support g₁ = Function.support g₀ := by
        ext x'; simp [Function.mem_support, hg_eq x']
      have hcard2 : (Function.support f).ncard = 2 * (Function.support hMinus).ncard := by
        rw [hsplit_card, hsupp_eq₁, ← hsupp_eq₀, two_mul]
      have hexp : (n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2 ≤
          1 + (n + Int.natAbs ((n : ℤ) - 2 * ↑(k - 1))) / 2 := by omega
      calc 2 ^ ((n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2)
          ≤ 2 ^ (1 + (n + Int.natAbs ((n : ℤ) - 2 * ↑(k - 1))) / 2) :=
            Nat.pow_le_pow_right (by omega) hexp
        _ = 2 * 2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * ↑(k - 1))) / 2) := by rw [pow_add, pow_one]
        _ ≤ 2 * (Function.support hMinus).ncard := Nat.mul_le_mul_left 2 (ih hm_ne hsupp_minus)
        _ = (Function.support f).ncard := hcard2.symm
    · by_cases hm0 : hMinus = 0
      · have hg_eq : ∀ x', g₁ x' = g₀ x' := fun x' ↦ by
          have := congrFun hm0 x'; simp only [hMinus, Pi.zero_apply] at this
          linear_combination -this
        have hsupp_eq₀ : Function.support hPlus = Function.support g₀ := by
          ext x'; simp [Function.mem_support, hPlus, hg_eq x', ← two_mul]
        have hsupp_eq₁ : Function.support g₁ = Function.support g₀ := by
          ext x'; simp [Function.mem_support, hg_eq x']
        have hcard2 : (Function.support f).ncard = 2 * (Function.support hPlus).ncard := by
          rw [hsplit_card, hsupp_eq₁, ← hsupp_eq₀, two_mul]
        have hexp : (n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2 ≤
            1 + (n + Int.natAbs ((n : ℤ) - 2 * k)) / 2 := by omega
        calc 2 ^ ((n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2)
            ≤ 2 ^ (1 + (n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) :=
              Nat.pow_le_pow_right (by omega) hexp
          _ = 2 * 2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by rw [pow_add, pow_one]
          _ ≤ 2 * (Function.support hPlus).ncard := Nat.mul_le_mul_left 2 (ih hp0 hsupp_plus)
          _ = (Function.support f).ncard := hcard2.symm
      · obtain ⟨hk1, hsupp_minus⟩ := hminus_k hm0
        have hle_plus : (Function.support hPlus).ncard ≤ (Function.support f).ncard := by
          have hsub : Function.support hPlus ⊆ Function.support g₀ ∪ Function.support g₁ := by
            intro x' hx'; by_contra hnot
            simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
            exact hx' (by simp [hPlus, hnot.1, hnot.2])
          exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (Set.ncard_union_le _ _)).trans_eq hsplit_card.symm
        have hle_minus : (Function.support hMinus).ncard ≤ (Function.support f).ncard := by
          have hsub : Function.support hMinus ⊆ Function.support g₀ ∪ Function.support g₁ := by
            intro x' hx'; by_contra hnot
            simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
            exact hx' (by simp [hMinus, hnot.1, hnot.2])
          exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (Set.ncard_union_le _ _)).trans_eq hsplit_card.symm
        have hexp : (n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2 ≤
              (n + Int.natAbs ((n : ℤ) - 2 * k)) / 2 ∨
            (n + 1 + Int.natAbs ((n + 1 : ℤ) - 2 * k)) / 2 ≤
              (n + Int.natAbs ((n : ℤ) - 2 * ↑(k - 1))) / 2 := by omega
        rcases hexp with h1 | h2
        · exact (Nat.pow_le_pow_right (by omega) h1).trans ((ih hp0 hsupp_plus).trans hle_plus)
        · exact (Nat.pow_le_pow_right (by omega) h2).trans ((ih hm0 hsupp_minus).trans hle_minus)

/-- Linear embedding $x \mapsto (x, x, 0)$ from $\mathbb{Z}_2^{\min(k, n - k)}$ into
$\mathbb{Z}_2^n$ spanning the direction of `extremalBinaryAffineCode n k`. -/
def extremalLinearMap (n k : ℕ) :
    (Fin (min k (n - k)) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x j :=
    if h₁ : (j : ℕ) < min k (n - k) then x ⟨j, h₁⟩
    else if h₂ : (j : ℕ) < 2 * min k (n - k) then x ⟨(j : ℕ) - min k (n - k), by omega⟩
    else 0
  map_add' x y := by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Coset shift vector $(0, \bar{1}, \bar{0})$ (for $2k \le n$) or $(0, \bar{1}, \bar{1})$
(for $2k > n$) defining `extremalBinaryAffineCode n k`. -/
def extremalBinaryShift (n k : ℕ) : Fin n → ZMod 2 := fun j ↦
  if (j : ℕ) < min k (n - k) then 0
  else if (j : ℕ) < 2 * min k (n - k) then 1
  else if 2 * k ≤ n then 0
  else 1

/-- Extremal single-weight binary affine code in `Fin n → ZMod 2` for $k \le n$, coinciding with
$M_{n, n - 2k} = \{(x, x \oplus \bar{1}, \bar{0}) : x \in \mathbb{Z}_2^k\}$ when $2k \le n$ and
with its complementary-tail counterpart $\{(x, x \oplus \bar{1}, \bar{1}) :
x \in \mathbb{Z}_2^{n - k}\}$ when $n < 2k \le 2n$. -/
noncomputable def extremalBinaryAffineCode (n k : ℕ) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  AffineSubspace.mk' (extremalBinaryShift n k) (LinearMap.range (extremalLinearMap n k))

/-- Definitional unfolding of `extremalBinaryAffineCode`. -/
theorem extremalBinaryAffineCode_def (n k : ℕ) :
    extremalBinaryAffineCode n k =
      AffineSubspace.mk' (extremalBinaryShift n k)
        (LinearMap.range (extremalLinearMap n k)) := by
  rfl

/-- Membership characterization for `extremalBinaryAffineCode n k` in terms of its affine
parametrization. -/
@[simp, grind =]
theorem mem_extremalBinaryAffineCode_iff {n k : ℕ} {y : Fin n → ZMod 2} :
    y ∈ extremalBinaryAffineCode n k ↔
      ∃ x : Fin (min k (n - k)) → ZMod 2,
        y = extremalLinearMap n k x + extremalBinaryShift n k := by
  rw [extremalBinaryAffineCode_def, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, eq_add_of_sub_eq hx.symm⟩,
    fun ⟨x, hy⟩ ↦ ⟨x, hy ▸ (add_sub_cancel_right _ _).symm⟩⟩

/-- `extremalBinaryAffineCode n k` is always nonempty. -/
theorem extremalBinaryAffineCode_nonempty (n k : ℕ) :
    (extremalBinaryAffineCode n k : Set (Fin n → ZMod 2)).Nonempty :=
  ⟨extremalBinaryShift n k, mem_extremalBinaryAffineCode_iff.mpr ⟨0, by simp⟩⟩

/-- Every codeword of `extremalBinaryAffineCode n k` (`k ≤ n`) has exact Hamming weight `k`. -/
theorem extremalBinaryAffineCode_subset_weightShell {n k : ℕ} (hk : k ≤ n) :
    (extremalBinaryAffineCode n k : Set (Fin n → ZMod 2)) ⊆
      (TauCeti.weightShell (Fin n) (ZMod 2) k : Set (Fin n → ZMod 2)) := by
  intro y hy
  rw [AffineSubspace.mem_coe, mem_extremalBinaryAffineCode_iff] at hy
  obtain ⟨x, rfl⟩ := hy
  rw [Finset.mem_coe, TauCeti.mem_weightShell]
  let m := min k (n - k)
  have hm2 : 2 * m ≤ n := by omega
  let w : ℕ → ZMod 2 := fun j ↦
    if h₁ : j < m then x ⟨j, h₁⟩
    else if h₂ : j < 2 * m then x ⟨j - m, by omega⟩ + 1
    else if 2 * k ≤ n then 0 else 1
  have hyw : ∀ j : Fin n,
      (extremalLinearMap n k x + extremalBinaryShift n k) j = w (j : ℕ) := fun j ↦ by
    dsimp only [Pi.add_apply, extremalLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      extremalBinaryShift, w, m]
    split_ifs <;> simp
  have hnorm : hammingNorm (extremalLinearMap n k x + extremalBinaryShift n k) =
      ∑ j ∈ range n, if w j ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter,
      Finset.sum_congr rfl fun i (_ : i ∈ univ) ↦ by rw [hyw i],
      Fin.sum_univ_eq_sum_range (fun j ↦ if w j ≠ 0 then 1 else 0)]
  rw [hnorm, show n = m + m + (n - 2 * m) by omega, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib]
  have hpair : (∑ t ∈ range m, ((if w t ≠ 0 then 1 else 0) + (if w (m + t) ≠ 0 then 1 else 0))) =
      m := by
    have h1 : ∀ t ∈ range m,
        (if w t ≠ 0 then 1 else 0) + (if w (m + t) ≠ 0 then 1 else 0) = 1 := fun t ht ↦ by
      have htm : t < m := mem_range.mp ht
      have hmt1 : ¬ m + t < m := by omega
      have hmt2 : m + t < 2 * m := by omega
      have hw1 : w t = x ⟨t, htm⟩ := by simp [w, htm]
      have hw2 : w (m + t) = x ⟨t, htm⟩ + 1 := by simp [w, hmt1, hmt2]
      rw [hw1, hw2]
      rcases zmodTwo_cases (x ⟨t, htm⟩) with ha | ha <;> rw [ha] <;> decide
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have htail : (∑ t ∈ range (n - 2 * m), if w (m + m + t) ≠ 0 then 1 else 0) =
      if 2 * k ≤ n then 0 else n - 2 * m := by
    have hconst : ∀ t ∈ range (n - 2 * m),
        (if w (m + m + t) ≠ 0 then 1 else 0) = if 2 * k ≤ n then 0 else 1 := fun t _ ↦ by
      have h1 : ¬ m + m + t < m := by omega
      have h2 : ¬ m + m + t < 2 * m := by omega
      have hw3 : w (m + m + t) = if 2 * k ≤ n then 0 else 1 := by simp [w, h1, h2]
      rw [hw3]; by_cases h2k : 2 * k ≤ n <;> simp [h2k]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    by_cases h2k : 2 * k ≤ n <;> simp [h2k]
  rw [hpair, htail]
  by_cases h2k : 2 * k ≤ n <;> simp only [h2k, ↓reduceIte] <;> omega

/-- For $k \le n$, `extremalBinaryAffineCode n k` is a $1$-weight affine code. -/
theorem isFewWeight_extremalBinaryAffineCode {n k : ℕ} (hk : k ≤ n) :
    IsFewWeight (extremalBinaryAffineCode n k : Set (Fin n → ZMod 2)) 1 := by
  rw [isFewWeight_iff_ncard_nonempty_inter]
  have heq : {i : ℕ | ((extremalBinaryAffineCode n k : Set (Fin n → ZMod 2)) ∩
      (TauCeti.weightShell (Fin n) (ZMod 2) i : Set (Fin n → ZMod 2))).Nonempty} = {k} := by
    ext i
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨y, hyC, hyi⟩ ↦ ?_, fun hik ↦ ?_⟩
    · have hyk := extremalBinaryAffineCode_subset_weightShell hk hyC
      rw [Finset.mem_coe, TauCeti.mem_weightShell] at hyi hyk
      exact hyi.symm.trans hyk
    · rw [hik]
      obtain ⟨y, hyC⟩ := extremalBinaryAffineCode_nonempty n k
      exact ⟨y, hyC, extremalBinaryAffineCode_subset_weightShell hk hyC⟩
  rw [heq, Set.ncard_singleton]

/-- Exact cardinality $2^{(n - |n - 2k|) / 2}$ of `extremalBinaryAffineCode n k` for $k \le n$. -/
theorem natCard_extremalBinaryAffineCode {n k : ℕ} (hk : k ≤ n) :
    Nat.card (extremalBinaryAffineCode n k) =
      2 ^ ((n - Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by
  let m := min k (n - k)
  have hm2 : 2 * m ≤ n := by omega
  have hinj : Function.Injective (extremalLinearMap n k) := fun x₁ x₂ h ↦ by
    ext ⟨t, ht⟩
    have hj := congrFun h ⟨t, by omega⟩
    have ht' : t < k ∧ t < n - k := Nat.lt_min.mp ht
    simpa [extremalLinearMap, ht'.1, ht'.2] using hj
  have he : (Fin m → ZMod 2) ≃ extremalBinaryAffineCode n k :=
    Equiv.ofBijective
      (fun x ↦ ⟨extremalLinearMap n k x + extremalBinaryShift n k,
        mem_extremalBinaryAffineCode_iff.mpr ⟨x, rfl⟩⟩)
      ⟨fun x₁ x₂ h ↦ hinj (add_right_cancel (congrArg Subtype.val h)),
       fun y ↦ by
        obtain ⟨x, hx⟩ := mem_extremalBinaryAffineCode_iff.mp y.2
        exact ⟨x, Subtype.ext hx.symm⟩⟩
  rw [← Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  congr 1; omega

/-- Krotov's exact formula for the minimum Fourier support size over the binary alphabet:
for $k \le n$, $L(n, 2, \{k\}) = 2^{(n + |n - 2k|) / 2}$. -/
theorem krotov_minFourierSupportCard_eq {n k : ℕ} (hk : k ≤ n) :
    minFourierSupportCard n 2 {k} = 2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by
  have hupper : minFourierSupportCard n 2 {k} ≤ 2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by
    have hcard := affineCode_card_le_div_minFourierSupportCard
      (C := extremalBinaryAffineCode n k) (S := {k})
      (by simpa using extremalBinaryAffineCode_subset_weightShell hk)
    simp only [Fintype.card_fin, ZMod.card, natCard_extremalBinaryAffineCode hk] at hcard
    have hexp : (n - Int.natAbs ((n : ℤ) - 2 * k)) / 2 +
        (n + Int.natAbs ((n : ℤ) - 2 * k)) / 2 = n := by omega
    have hpow : 2 ^ n = 2 ^ ((n - Int.natAbs ((n : ℤ) - 2 * k)) / 2) *
        2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by rw [← pow_add, hexp]
    rw [hpow] at hcard
    exact Nat.le_of_mul_le_mul_left hcard (pow_pos (by omega) _)
  refine le_antisymm hupper ?_
  have hpos := minFourierSupportCard_pos_of_affineCode
    (extremalBinaryAffineCode_nonempty n k)
    (S := {k}) (by simpa using extremalBinaryAffineCode_subset_weightShell hk)
  have heq := minFourierSupportCard_eq_sInf_on_space (ι := Fin n)
    (ZMod.isPrimitive_stdAddChar 2) ({k} : Finset ℕ)
  simp only [Fintype.card_fin, ZMod.card] at hpos heq
  rw [heq] at hpos ⊢
  refine le_csInf (Nat.nonempty_of_pos_sInf hpos) ?_
  rintro m ⟨f, hf, hsupp, rfl⟩
  exact krotov_minFourierSupportCard_lower hf
    (by simpa [binaryFourierTransformComplex_def] using hsupp)

/-- Sharp cardinality bound for single-weight binary affine codes: if an affine code
$C \subseteq (\iota \to \mathbb{Z}_2)$ is contained in the Hamming weight shell $\mathcal{A}_k$,
then $|C| \le 2^{(|\iota| - ||\iota| - 2k|) / 2}$. -/
theorem binary_affineCode_card_le_of_subset_weightShell {ι : Type*} [Fintype ι]
    {C : AffineSubspace (ZMod 2) (ι → ZMod 2)} {k : ℕ}
    (hCS : (C : Set (ι → ZMod 2)) ⊆ (TauCeti.weightShell ι (ZMod 2) k : Set (ι → ZMod 2))) :
    Nat.card C ≤ 2 ^ ((Fintype.card ι - Int.natAbs ((Fintype.card ι : ℤ) - 2 * k)) / 2) := by
  by_cases hC : (C : Set (ι → ZMod 2)).Nonempty
  · set n := Fintype.card ι
    obtain ⟨c₀, hc₀⟩ := hC
    have hk : k ≤ n := by
      have hm := (TauCeti.mem_weightShell ι (ZMod 2)).mp (hCS hc₀)
      exact hm ▸ hammingNorm_le_card_fintype
    have hbound := affineCode_card_le_div_minFourierSupportCard
      (C := C) (S := {k}) (by simpa using hCS)
    simp only [ZMod.card] at hbound
    change Nat.card C * minFourierSupportCard n 2 {k} ≤ 2 ^ n at hbound
    rw [krotov_minFourierSupportCard_eq hk] at hbound
    have hexp : (n - Int.natAbs ((n : ℤ) - 2 * k)) / 2 +
        (n + Int.natAbs ((n : ℤ) - 2 * k)) / 2 = n := by omega
    have hpow : 2 ^ n = 2 ^ ((n - Int.natAbs ((n : ℤ) - 2 * k)) / 2) *
        2 ^ ((n + Int.natAbs ((n : ℤ) - 2 * k)) / 2) := by rw [← pow_add, hexp]
    rw [hpow] at hbound
    exact Nat.le_of_mul_le_mul_right hbound (pow_pos (by omega) _)
  · have : IsEmpty C := ⟨fun x ↦ hC ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end Papers.arxiv_2107_14576
