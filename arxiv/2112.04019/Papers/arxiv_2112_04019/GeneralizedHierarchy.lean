module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight hierarchy of the Kasami codes", arXiv:2112.04019 (v1),
   https://arxiv.org/abs/2112.04019, DOI: https://doi.org/10.1016/j.disc.2023.113774.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol.Hierarchy
public import Papers.arxiv_2112_04019.Basic
public import Papers.arxiv_2112_04019.Invariants

/-!
# Kasami Codes: Generalized Hamming Weight Hierarchy, Lemma 3, and Theorem 4

Proves `sum_Icc_sub_mul_two_pow_int`, `griesmerBound_kasamiCode_small`,
`griesmerBound_kasamiCode_middle`, Theorem 1 (`genHammingWeight_le_bSymbolMinDist_kasamiCode`),
Theorem 2 (`genHammingWeight_kasamiCode`), Lemma 3 (`sum_hammingNorm_span_leftCyclicShift_repaired`,
`sum_hammingNorm_span_leftCyclicShift_kasamiWord`, `exists_kasamiWord_lemma3_unweighted_ne`), and
Theorem 4 (`two_pow_pred_mul_bSymbolNorm_kasamiWord_eq_sum_hammingNorm`,
`two_pow_mul_bSymbolNorm_kasamiWord`).

## Main declarations

* `Papers.arxiv_2112_04019.sum_Icc_sub_mul_two_pow_int`,
  `Papers.arxiv_2112_04019.griesmerBound_kasamiCode_small`,
  `Papers.arxiv_2112_04019.griesmerBound_kasamiCode_middle`.
* `Papers.arxiv_2112_04019.genHammingWeight_le_bSymbolMinDist_kasamiCode`,
  `Papers.arxiv_2112_04019.genHammingWeight_kasamiCode`.
* `Papers.arxiv_2112_04019.sum_hammingNorm_span_leftCyclicShift_repaired`,
  `Papers.arxiv_2112_04019.sum_hammingNorm_span_leftCyclicShift_kasamiWord`,
  `Papers.arxiv_2112_04019.exists_kasamiWord_lemma3_unweighted_ne`.
* `Papers.arxiv_2112_04019.kasamiCharSum_mul_theta_eta_pow`,
  `Papers.arxiv_2112_04019.two_pow_pred_mul_bSymbolNorm_kasamiWord_eq_sum_hammingNorm`,
  `Papers.arxiv_2112_04019.two_pow_mul_bSymbolNorm_kasamiWord`.

## Source correspondence

* `main.tex` (`arXiv:2112.04019v1`): Section 1, Theorems 1 & 2; Section 3, Lemma 3 & Theorem 4
  (`\label{thm4}`,
  Eqs. `\label{K2}`).
-/

public section
namespace Papers.arxiv_2112_04019
open Finset TauCeti

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod_two_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp
private lemma zmod_two_smul_sq {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (a : ZMod 2) (x : E) : (a • x) ^ 2 = a • x ^ 2 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp
private lemma exists_trace_eq_one (E : Type*) [Field E] [Finite E] [Algebra (ZMod 2) E] :
    ∃ y : E, Algebra.trace (ZMod 2) E y = 1 := by
  have _ : Fintype E := Fintype.ofFinite E
  by_contra hnot; push Not at hnot; apply Algebra.trace_ne_zero (ZMod 2) E; ext y
  by_contra hne; exact hnot y ((zmod_two_ne_zero_iff _).mp hne)

/-! ### Weighted geometric sum over `ℤ` and Griesmer bound on Kasami parameters -/

/-- Weighted binary geometric sum identity over `ℤ`:
`∑_{j=1}^M (b - j) * 2^(j - 1) = (b - M + 1) * 2^M - b - 1`. -/
theorem sum_Icc_sub_mul_two_pow_int (b M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ((b : ℤ) - (j : ℤ)) * (2 : ℤ) ^ (j - 1) =
      ((b : ℤ) - (M : ℤ) + 1) * (2 : ℤ) ^ M - (b : ℤ) - 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring

private lemma sum_range_two_pow_sub {a b : ℕ} (hba : b ≤ a) :
    ∑ i ∈ Finset.range b, 2 ^ (a - 1 - i) = (2 ^ b - 1) * 2 ^ (a - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih (by omega), show 2 ^ (a - b) = 2 * 2 ^ (a - (b + 1)) by
      rw [show a - b = (a - (b + 1)) + 1 by omega, pow_succ, mul_comm],
      show a - 1 - b = a - (b + 1) by omega]
    zify [Nat.one_le_pow b 2 (by omega), Nat.one_le_pow (b + 1) 2 (by omega)]; rw [pow_succ]; ring

/-- Evaluation of the binary Griesmer bound on Kasami parameters for `b ≤ m`. -/
theorem griesmerBound_kasamiCode_small {m b : ℕ} (hm : 1 ≤ m) (hbm : b ≤ m) :
    TauCeti.griesmerBound 2 b (2 ^ (2 * m - 1) - 2 ^ (m - 1)) =
      (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) := by
  rw [TauCeti.griesmerBound_def, Finset.sum_congr rfl fun i hi ↦ ?_]
  · have hle := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m - b ≤ 2 * m - b)
    exact_mod_cast (show ((∑ i ∈ Finset.range b, (2 ^ (2 * m - 1 - i) - 2 ^ (m - 1 - i)) : ℕ) : ℤ) =
        (((2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) : ℕ) : ℤ) by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i hi ↦
        Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)),
        Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        sum_range_two_pow_sub (a := 2 * m) (b := b) (by omega), sum_range_two_pow_sub hbm]
      zify [Nat.one_le_pow b 2 (by omega), hle]; ring)
  · have hib := Finset.mem_range.mp hi; have h1i := Nat.one_le_pow i 2 (by omega)
    rw [show 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 2 ^ i - 1 =
        2 ^ i * (2 ^ (2 * m - 1 - i) - 2 ^ (m - 1 - i)) + (2 ^ i - 1) by
      rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add,
        show i + (2 * m - 1 - i) = 2 * m - 1 by omega, show i + (m - 1 - i) = m - 1 by omega]
      omega, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (by omega), add_zero]

/-- Evaluation of the binary Griesmer bound on Kasami parameters for `m < b ≤ 2 * m`. -/
theorem griesmerBound_kasamiCode_middle {m b : ℕ} (hm : 1 ≤ m) (hmb : m < b) (hb2m : b ≤ 2 * m) :
    TauCeti.griesmerBound 2 b (2 ^ (2 * m - 1) - 2 ^ (m - 1)) =
      2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 := by
  rw [TauCeti.griesmerBound_def]
  conv_lhs => rw [show b = m + (b - m) by omega, Finset.sum_range_add]
  rw [show ∑ i ∈ Finset.range m, (2 ^ (2 * m - 1) - 2 ^ (m - 1) + 2 ^ i - 1) / 2 ^ i =
      (2 ^ m - 1) * (2 ^ m - 1) by
    simpa [TauCeti.griesmerBound_def, show 2 * m - m = m by omega] using
      griesmerBound_kasamiCode_small hm le_rfl,
    Finset.sum_congr rfl fun t ht ↦ show
      (2 ^ (2 * m - 1) - 2 ^ (m - 1) + 2 ^ (m + t) - 1) / 2 ^ (m + t) = 2 ^ (m - 1 - t) by
    have htb := Finset.mem_range.mp ht
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : m - 1 < m + t)
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m - 1 ≤ 2 * m - 1)
    have := Nat.pow_pos (a := 2) (n := m - 1) (by omega)
    rw [show 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 2 ^ (m + t) - 1 =
        2 ^ (2 * m - 1) + (2 ^ (m + t) - 2 ^ (m - 1) - 1) by omega,
      show 2 ^ (2 * m - 1) = 2 ^ (m + t) * 2 ^ (m - 1 - t) by
        rw [← pow_add, show m + t + (m - 1 - t) = 2 * m - 1 by omega],
      Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt (by omega), add_zero],
    sum_range_two_pow_sub (a := m) (b := b - m) (by omega), show m - (b - m) = 2 * m - b by omega]
  have hpow_2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  have hpow_prod : 2 ^ (b - m) * 2 ^ (2 * m - b) = 2 ^ m := by
    rw [← pow_add, show b - m + (2 * m - b) = m by omega]
  have hle1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m ≤ 2 * m)
  have hle2 : 2 ^ (2 * m - b) ≤ 2 ^ (2 * m) - 2 ^ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 * m - b ≤ m)
    have : 2 ≤ 2 ^ m := (Nat.pow_le_pow_right (by omega) hm).trans_eq' (by norm_num)
    exact Nat.le_sub_of_add_le (by nlinarith [hpow_2m])
  exact_mod_cast (show (((2 ^ m - 1) * (2 ^ m - 1) +
      (2 ^ (b - m) - 1) * 2 ^ (2 * m - b) : ℕ) : ℤ) =
      ((2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 : ℕ) : ℤ) by
    zify [Nat.one_le_pow m 2 (by omega), Nat.one_le_pow (b - m) 2 (by omega), hle1, hle2]
    nlinarith [show (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ m * (2 : ℤ) ^ m from mod_cast hpow_2m,
      show (2 : ℤ) ^ (b - m) * (2 : ℤ) ^ (2 * m - b) = (2 : ℤ) ^ m from mod_cast hpow_prod])

/-! ### Theorem 1 and Theorem 2 -/

section Theorem1And2

variable {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K]

/-- **Theorem 1**: For the Kasami code `C = kasamiCode m θ` and `1 ≤ b ≤ 3 * m`,
the `b`-th generalized Hamming weight lower-bounds the minimum `b`-symbol distance. -/
theorem genHammingWeight_le_bSymbolMinDist_kasamiCode
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (hb3m : b ≤ 3 * m) :
    generalizedHammingWeight (kasamiCode m (F := F) θ) b ≤
      bSymbolMinDist b (kasamiCode m (F := F) θ : Set (Fin (kasamiLength m) → ZMod 2)) :=
  InformationTheory.generalizedHammingWeight_le_bSymbolMinDist_of_isCyclicCode
    (isCyclicCode_kasamiCode hm hF hK hθ) hb1 (by rwa [finrank_kasamiCode hm hF hK hθ])

private lemma exists_submodule_le_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (W : Submodule (ZMod 2) V) (r : ℕ)
    (hr : r ≤ Module.finrank (ZMod 2) W) :
    ∃ W₀ : Submodule (ZMod 2) V, W₀ ≤ W ∧ Module.finrank (ZMod 2) W₀ = r := by
  let bW := Module.finBasis (ZMod 2) W
  have hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (bW (Fin.castLE hr i) : V)) :=
    (bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)).comp _ (Fin.castLE_injective hr)
  exact ⟨Submodule.span (ZMod 2) (Set.range fun i : Fin r ↦ (bW (Fin.castLE hr i) : V)),
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bW _).2),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
omit [Fintype F] [Fintype K] in
private lemma algebraMap_smul_zmod (a : ZMod 2) (z : F) :
    algebraMap F K (a • z) = a • algebraMap F K z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
omit [Fintype F] [Fintype K] in
private lemma trace_smul_zmod (a : ZMod 2) (x : K) :
    Algebra.trace F K (a • x) = a • Algebra.trace F K x := by
  rw [← IsScalarTower.algebraMap_smul F a x, map_smul, IsScalarTower.algebraMap_smul]
omit [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) F K] in
private lemma norm_algebraMap_eq_sq (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) (z : F) :
    Algebra.norm F (algebraMap F K z) = z ^ 2 :=
  (algebraMap F K).injective (by
    rw [algebraMap_norm_eq_pow_succ hm hF hK, pow_add, pow_one, ← map_pow, ← hF,
      FiniteField.pow_card, map_pow, sq])
private lemma trace_sq_eq_trace (hF : Fintype.card F = 2 ^ m) (w : F) :
    Algebra.trace (ZMod 2) F (w ^ 2) = Algebra.trace (ZMod 2) F w := by
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := F) (w ^ 2),
    FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := F) w,
    show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card],
    finrank_zmod_two_eq hF, show ∑ i ∈ Finset.range m, (w ^ 2) ^ 2 ^ i =
      ∑ i ∈ Finset.range m, w ^ 2 ^ (i + 1) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, pow_succ']]
  have hshift := (Finset.sum_range_succ' (fun i ↦ w ^ 2 ^ i) m).symm.trans
    (Finset.sum_range_succ (fun i ↦ w ^ 2 ^ i) m)
  rw [show w ^ 2 ^ m = w ^ 2 ^ 0 by rw [pow_zero, pow_one, ← hF, FiniteField.pow_card]] at hshift
  exact add_right_cancel hshift
omit [Fintype K] [Algebra (ZMod 2) K] in
private lemma pow_theta_injective (hm : 1 ≤ m) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) :
    Function.Injective (fun i : Fin (kasamiLength m) ↦ θ ^ ((i : ℕ) + 1)) := fun i j hij ↦ by
  dsimp only at hij; rw [pow_succ, pow_succ] at hij
  exact Fin.ext (hθ.pow_inj i.2 j.2 (mul_right_cancel₀ (hθ.ne_zero (kasamiLength_pos hm).ne') hij))
omit [Algebra (ZMod 2) K] in
private lemma card_finsetCoordSupport_add_le (hm : 1 ≤ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (D : Submodule (ZMod 2) (Fin (kasamiLength m) → ZMod 2)) (A : Finset K) (h0A : (0 : K) ∉ A)
    (hvanish : ∀ i : Fin (kasamiLength m), θ ^ ((i : ℕ) + 1) ∈ A → ∀ y ∈ D, y i = 0) :
    D.finsetCoordSupport.card + A.card + 1 ≤ 2 ^ (2 * m) := by
  classical
  let S : Finset K := D.finsetCoordSupport.image fun i : Fin (kasamiLength m) ↦ θ ^ ((i : ℕ) + 1)
  have hdisj : Disjoint S A := Finset.disjoint_left.mpr fun _ hxS hxA ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨y, hyD, hyi⟩ := Submodule.mem_finsetCoordSupport_iff.mp hi
    exact hyi (hvanish i hxA y hyD)
  have h0U : (0 : K) ∉ S ∪ A := by
    simp only [Finset.mem_union, not_or]; refine ⟨fun h0 ↦ ?_, h0A⟩
    obtain ⟨i, -, hi0⟩ := Finset.mem_image.mp h0
    exact pow_ne_zero _ (hθ.ne_zero (kasamiLength_pos hm).ne') hi0
  have hle : (insert (0 : K) (S ∪ A)).card ≤ 2 ^ (2 * m) := hK ▸ Finset.card_le_univ _
  rwa [Finset.card_insert_of_notMem h0U, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (pow_theta_injective hm hθ)] at hle
omit [Fintype K] in
private lemma exists_subcode_traceSq_ker {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Module.Finite (ZMod 2) U] (hF : Fintype.card F = 2 ^ m) (r : ℕ) (hr : r ≤ m)
    (hU : b + r ≤ Module.finrank (ZMod 2) U) (aF : U →ₗ[ZMod 2] K) (bF : U →ₗ[ZMod 2] F) :
    ∃ (V : Submodule (ZMod 2) F) (W₀ : Submodule (ZMod 2) U),
      Module.finrank (ZMod 2) V = r ∧ Module.finrank (ZMod 2) W₀ = b ∧
        ∀ u ∈ W₀, ∀ v : V, Algebra.trace (ZMod 2) K (aF u * algebraMap F K v.1) +
          Algebra.trace (ZMod 2) F (bF u * v.1 ^ 2) = 0 := by
  obtain ⟨V, -, hVdim⟩ := exists_submodule_le_finrank_eq (⊤ : Submodule (ZMod 2) F) r
    (by rw [finrank_top, finrank_zmod_two_eq hF]; exact hr)
  let bV := Module.finBasis (ZMod 2) V
  let Ψ : U →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) V) → ZMod 2) := LinearMap.pi fun k ↦
    ((Algebra.trace (ZMod 2) K).comp
      ((LinearMap.mulRight (ZMod 2) (algebraMap F K (bV k).1)).comp aF)) +
    ((Algebra.trace (ZMod 2) F).comp ((LinearMap.mulRight (ZMod 2) ((bV k).1 ^ 2)).comp bF))
  have := Ψ.finrank_range_add_finrank_ker
  have := (Submodule.finrank_le (LinearMap.range Ψ)).trans_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hVdim])
  obtain ⟨W₀, hW₀ker, hW₀dim⟩ := exists_submodule_le_finrank_eq (LinearMap.ker Ψ) b (by omega)
  refine ⟨V, W₀, hVdim, hW₀dim, fun u hu v ↦ ?_⟩
  let φ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ Algebra.trace (ZMod 2) K (aF u * algebraMap F K x.1) +
        Algebra.trace (ZMod 2) F (bF u * x.1 ^ 2)
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, map_add, mul_add, show (x.1 + y.1) ^ 2 = x.1 ^ 2 + y.1 ^ 2 by
          simpa only [pow_one] using add_pow_two_pow 1 x.1 y.1]; ring
      map_smul' := fun a x ↦ by
        simp only [SetLike.val_smul, algebraMap_smul_zmod, Algebra.mul_smul_comm, zmod_two_smul_sq,
          map_smul, smul_add, RingHom.id_apply] }
  exact DFunLike.congr_fun
    (bV.ext fun k ↦ congrFun (LinearMap.mem_ker.mp (hW₀ker hu)) k : φ = 0) v

private lemma genHammingWeight_kasamiCode_small (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    generalizedHammingWeight (kasamiCode m (F := F) θ) b =
      (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, hγ⟩ := exists_trace_eq_one F
    have hγ0 : γ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hγ; exact zero_ne_one hγ
    let ψ : F →ₗ[ZMod 2] K × F :=
      { toFun := fun z ↦ (algebraMap F K z, γ⁻¹ * z ^ 2)
        map_add' := fun x y ↦ Prod.ext (map_add _ x y) (by
          simpa only [Prod.snd_add, pow_one, mul_add] using congrArg (γ⁻¹ * ·)
            (add_pow_two_pow 1 x y))
        map_smul' := fun a z ↦ Prod.ext (algebraMap_smul_zmod a z) (by
          simp only [Prod.smul_snd, RingHom.id_apply, zmod_two_smul_sq, Algebra.mul_smul_comm]) }
    let f : F →ₗ[ZMod 2] (Fin (kasamiLength m) → ZMod 2) := (kasamiWord m θ).comp ψ
    obtain ⟨V, -, hVdim⟩ := exists_submodule_le_finrank_eq (⊤ : Submodule (ZMod 2) F) b
      (by rw [finrank_top, finrank_zmod_two_eq hF]; exact hbm)
    let D : Submodule (ZMod 2) (Fin (kasamiLength m) → ZMod 2) := V.map f
    have hDC : D ≤ kasamiCode m (F := F) θ := by
      rintro _ ⟨z, -, rfl⟩; exact kasamiWord_mem_kasamiCode m θ _ _
    have hDdim : Module.finrank (ZMod 2) D = b := by
      rw [← (Submodule.equivMapOfInjective f ((kasamiWord_injective hm hF hK hθ).comp
        (fun _ _ h ↦ (algebraMap F K).injective (congrArg Prod.fst h))) V).finrank_eq, hVdim]
    have hwt_const : ∀ d : D, d.1 ≠ 0 → hammingNorm d.1 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) := by
      intro d hd0; obtain ⟨z, -, hz⟩ := d.2
      have hz0 : z ≠ 0 := fun h0 ↦ hd0 (by rw [← hz, h0, map_zero])
      have hβ0 : γ⁻¹ * z ^ 2 ≠ 0 := mul_ne_zero (inv_ne_zero hγ0) (pow_ne_zero 2 hz0)
      have hS := two_mul_hammingNorm_kasamiWord hm hK hθ (algebraMap F K z) (γ⁻¹ * z ^ 2)
      have hSval := kasamiCharSum_eq F K hm hF hK (algebraMap F K z) (γ⁻¹ * z ^ 2)
      simp only [hβ0, ↓reduceIte, show Algebra.norm F (algebraMap F K z) / (γ⁻¹ * z ^ 2) = γ by
        rw [norm_algebraMap_eq_sq hm hF hK z]; field_simp [hγ0, hz0], hγ, one_ne_zero] at hSval
      have : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add, pow_one, mul_comm]
      have : (2 : ℤ) ^ (2 * m) = 2 * (2 : ℤ) ^ (2 * m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_add, pow_one, mul_comm]
      rw [← hz]; change hammingNorm (kasamiWord m θ (algebraMap F K z, γ⁻¹ * z ^ 2)) = _
      zify [Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m - 1 ≤ 2 * m - 1)]; omega
    have hconst : ∀ i ∈ D.finsetCoordSupport,
        (Finset.univ.filter fun d : D ↦ d.1 i ≠ 0).card = 2 ^ (b - 1) := fun i hi ↦ by
      obtain ⟨y, hyD, hyi⟩ := Submodule.mem_finsetCoordSupport_iff.mp hi
      let φ : D →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj (R := ZMod 2) i).domRestrict D
      have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ φ) :=
        Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
          have hev := DFunLike.congr_fun hc ⟨y, hyD⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, φ,
            LinearMap.domRestrict_apply, LinearMap.proj_apply] at hev
          simpa only [Subsingleton.elim k 0] using (mul_eq_zero.mp hev).resolve_right hyi
      have hfib := (LinearMap.card_filter_pi_eq hli (fun _ : Fin 1 ↦ (1 : ZMod 2))).2
      rw [ZMod.card, hDdim, Fintype.card_fin] at hfib
      convert hfib using 2; ext d; simp [φ, zmod_two_ne_zero_iff]
    have hdouble : D.finsetCoordSupport.card * 2 ^ (b - 1) =
        (2 ^ b - 1) * (2 ^ (2 * m - 1) - 2 ^ (m - 1)) := by
      calc D.finsetCoordSupport.card * 2 ^ (b - 1)
        _ = ∑ i ∈ D.finsetCoordSupport, (Finset.univ.filter fun d : D ↦ d.1 i ≠ 0).card := by
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        _ = ∑ d : D, hammingNorm d.1 := by
            rw [Finset.sum_subset (Finset.subset_univ D.finsetCoordSupport) fun i _ hi ↦
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun d _ hd ↦
                hi (Submodule.mem_finsetCoordSupport_iff.mpr ⟨d.1, d.2, hd⟩))]
            simp_rw [hammingNorm, Finset.card_filter]; exact Finset.sum_comm
        _ = _ := by
            rw [← Finset.add_sum_erase Finset.univ (fun d : D ↦ hammingNorm d.1)
              (Finset.mem_univ (0 : D)), show hammingNorm ((0 : D).1) = 0 from hammingNorm_zero,
              zero_add, Finset.sum_congr rfl fun d hd ↦ hwt_const d (fun h ↦
                (Finset.mem_erase.mp hd).1 (Subtype.ext h)), Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card, hDdim]
    have hcard_eq : D.finsetCoordSupport.card = (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b)) :=
      Nat.mul_right_cancel (Nat.pow_pos (by omega : 0 < 2) (n := b - 1)) (by
        rw [hdouble, show 2 ^ (2 * m - 1) - 2 ^ (m - 1) =
          (2 ^ (2 * m - b) - 2 ^ (m - b)) * 2 ^ (b - 1) by
          rw [Nat.mul_sub_right_distrib, ← pow_add, ← pow_add,
            show 2 * m - b + (b - 1) = 2 * m - 1 by omega,
            show m - b + (b - 1) = m - 1 by omega], mul_assoc])
    exact hcard_eq ▸
      TauCeti.LinearCode.generalizedHammingWeight_le_card_finsetCoordSupport hDC hDdim
  · have hgb := TauCeti.LinearCode.griesmerBound_le_generalizedHammingWeight
      (C := kasamiCode m (F := F) θ) (r := b) hb1 (by rw [finrank_kasamiCode hm hF hK hθ]; omega)
    rwa [ZMod.card, hammingMinDist_kasamiCode hm hF hK hθ,
      griesmerBound_kasamiCode_small hm hbm] at hgb
private lemma genHammingWeight_kasamiCode_middle (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (hmb : m < b) (hb2m : b ≤ 2 * m) :
    generalizedHammingWeight (kasamiCode m (F := F) θ) b =
      2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · let Φ : K →ₗ[ZMod 2] K × F :=
      { toFun := fun α ↦ (α, (Algebra.trace F K α) ^ 2)
        map_add' := fun x y ↦ Prod.ext rfl (by
          rw [Prod.snd_add, map_add]
          simpa only [pow_one] using add_pow_two_pow 1 (Algebra.trace F K x) (Algebra.trace F K y))
        map_smul' := fun a x ↦ Prod.ext rfl (by
          rw [Prod.smul_snd, RingHom.id_apply, trace_smul_zmod, zmod_two_smul_sq]) }
    obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Set.range (algebraMap F K) := by
      by_contra hnot; push Not at hnot; have := Fintype.card_le_of_surjective _ hnot
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : m < 2 * m); omega
    have hu0 : u ≠ 0 := fun h0 ↦ hu ⟨0, by rw [h0, map_zero]⟩
    obtain ⟨V, W₀, hVdim, hW₀dim, hvan⟩ := exists_subcode_traceSq_ker (b := b) hF (2 * m - b)
      (by omega) (by rw [finrank_zmod_two_eq hK]; omega)
      ((LinearMap.mulRight (ZMod 2) u).comp ((LinearMap.fst (ZMod 2) K F).comp Φ))
      ((LinearMap.mulRight (ZMod 2) (Algebra.norm F u)).comp
        ((LinearMap.snd (ZMod 2) K F).comp Φ))
    let f : K →ₗ[ZMod 2] (Fin (kasamiLength m) → ZMod 2) := (kasamiWord m θ).comp Φ
    let D : Submodule (ZMod 2) (Fin (kasamiLength m) → ZMod 2) := W₀.map f
    have hDC : D ≤ kasamiCode m (F := F) θ := by
      rintro _ ⟨α, -, rfl⟩; exact kasamiWord_mem_kasamiCode m θ _ _
    have hDdim : Module.finrank (ZMod 2) D = b := by
      rw [← (Submodule.equivMapOfInjective f ((kasamiWord_injective hm hF hK hθ).comp
        (fun _ _ h ↦ congrArg Prod.fst h)) W₀).finrank_eq, hW₀dim]
    let A₁ : Finset K := (Finset.univ.erase (0 : F)).image (algebraMap F K)
    let A₂ : Finset K := (Finset.univ.erase (0 : V)).image fun v : V ↦ u * algebraMap F K v.1
    have hdisj12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp hx2
      have hv0 : v.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h0)
      exact hu ⟨z * v.1⁻¹, by rw [map_mul, map_inv₀, ← hxv, mul_assoc,
        mul_inv_cancel₀ ((map_ne_zero _).mpr hv0), mul_one]⟩
    have h0A : (0 : K) ∉ A₁ ∪ A₂ := by
      simp only [Finset.mem_union, not_or]; refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · obtain ⟨z, hz, hz0⟩ := Finset.mem_image.mp h0
        exact (Finset.mem_erase.mp hz).1 ((map_eq_zero _).mp hz0)
      · obtain ⟨v, hv, hv0⟩ := Finset.mem_image.mp h0
        exact (Finset.mem_erase.mp hv).1
          (Subtype.ext ((map_eq_zero _).mp ((mul_eq_zero.mp hv0).resolve_left hu0)))
    have hle := card_finsetCoordSupport_add_le hm hK hθ D (A₁ ∪ A₂) h0A fun i hi y hyD ↦ by
      obtain ⟨α, hα, rfl⟩ := hyD; change kasamiWord m θ (Φ α) i = 0
      rw [kasamiWord_apply, kasamiEta_def, ← map_pow]
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · obtain ⟨z, -, hiz⟩ := Finset.mem_image.mp hi1
        rw [← hiz, norm_algebraMap_eq_sq hm hF hK z]
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := K), mul_comm α, ← Algebra.smul_def,
          LinearMap.map_smul, smul_eq_mul,
          show (Algebra.trace F K α) ^ 2 * z ^ 2 = (z * Algebra.trace F K α) ^ 2 by ring,
          trace_sq_eq_trace hF]; exact CharTwo.add_self_eq_zero _
      · obtain ⟨v, -, hiv⟩ := Finset.mem_image.mp hi2
        have hnm : Algebra.norm F (u * algebraMap F K v.1) = Algebra.norm F u * v.1 ^ 2 := by
          rw [map_mul, norm_algebraMap_eq_sq hm hF hK v.1]
        rw [← hiv, hnm, ← mul_assoc, ← mul_assoc]; exact hvan α hα v
    rw [Finset.card_union_of_disjoint hdisj12,
      Finset.card_image_of_injective _ (algebraMap F K).injective,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext
        ((algebraMap F K).injective (mul_left_cancel₀ hu0 h))),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, hF, Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
      ZMod.card, hVdim] at hle
    have := Nat.one_le_pow m 2 (by omega); have := Nat.one_le_pow (2 * m - b) 2 (by omega)
    exact (TauCeti.LinearCode.generalizedHammingWeight_le_card_finsetCoordSupport hDC hDdim).trans
      (by omega)
  · have hgb := TauCeti.LinearCode.griesmerBound_le_generalizedHammingWeight
      (C := kasamiCode m (F := F) θ) (r := b) (by omega)
      (by rw [finrank_kasamiCode hm hF hK hθ]; omega)
    rwa [ZMod.card, hammingMinDist_kasamiCode hm hF hK hθ,
      griesmerBound_kasamiCode_middle hm hmb hb2m] at hgb
private lemma genHammingWeight_kasamiCode_upper (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m)
    (hK : Fintype.card K = 2 ^ (2 * m)) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m))
    (h2mb : 2 * m < b) (hb3m : b ≤ 3 * m) :
    generalizedHammingWeight (kasamiCode m (F := F) θ) b = 2 ^ (2 * m) - 2 ^ (3 * m - b) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨V, W₀, hVdim, hW₀dim, hvan⟩ := exists_subcode_traceSq_ker (b := b) hF (3 * m - b)
      (by omega) (by
        rw [Module.finrank_prod, finrank_zmod_two_eq hK, finrank_zmod_two_eq hF]; omega)
      (LinearMap.fst (ZMod 2) K F) (LinearMap.snd (ZMod 2) K F)
    let D : Submodule (ZMod 2) (Fin (kasamiLength m) → ZMod 2) := W₀.map (kasamiWord m θ)
    have hDC : D ≤ kasamiCode m (F := F) θ := by
      rintro _ ⟨p, -, rfl⟩; exact kasamiWord_mem_kasamiCode m θ p.1 p.2
    have hDdim : Module.finrank (ZMod 2) D = b := by
      rw [← (Submodule.equivMapOfInjective (kasamiWord m θ)
        (kasamiWord_injective hm hF hK hθ) W₀).finrank_eq, hW₀dim]
    let A : Finset K := (Finset.univ.erase (0 : V)).image fun v : V ↦ algebraMap F K v.1
    have h0A : (0 : K) ∉ A := fun h0 ↦ by
      obtain ⟨v, hv, hv0⟩ := Finset.mem_image.mp h0
      exact (Finset.mem_erase.mp hv).1 (Subtype.ext ((map_eq_zero _).mp hv0))
    have hle := card_finsetCoordSupport_add_le hm hK hθ D A h0A fun i hi y hyD ↦ by
      obtain ⟨p, hp, rfl⟩ := hyD; obtain ⟨v, -, hiv⟩ := Finset.mem_image.mp hi
      rw [← Prod.mk.eta (p := p), kasamiWord_apply, kasamiEta_def, ← map_pow, ← hiv,
        norm_algebraMap_eq_sq hm hF hK v.1]; exact hvan p hp v
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext ((algebraMap F K).injective h)),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card, hVdim] at hle
    have := Nat.one_le_pow (3 * m - b) 2 (by omega)
    exact (TauCeti.LinearCode.generalizedHammingWeight_le_card_finsetCoordSupport hDC hDdim).trans
      (by omega)
  · rw [TauCeti.LinearCode.le_generalizedHammingWeight_iff_card_finsetCoordSupport
      (by rw [finrank_kasamiCode hm hF hK hθ]; omega)]
    intro D hDC hDdim
    let W : Submodule (ZMod 2) (K × F) := D.comap (kasamiWord m θ)
    have hWdim : Module.finrank (ZMod 2) W = b := by
      rw [(Submodule.equivMapOfInjective (kasamiWord m θ)
        (kasamiWord_injective hm hF hK hθ) W).finrank_eq,
        Submodule.map_comap_eq_self (kasamiCode_def m (F := F) θ ▸ hDC), hDdim]
    let B : LinearMap.BilinForm (ZMod 2) (K × F) := LinearMap.mk₂ (ZMod 2)
      (fun p q : K × F ↦ Algebra.trace (ZMod 2) K (p.1 * q.1) +
        Algebra.trace (ZMod 2) F (p.2 * q.2))
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Algebra.smul_mul_assoc, map_smul,
        smul_add])
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Algebra.mul_smul_comm, map_smul,
        smul_add])
    have hBsep : B.SeparatingRight := fun q hq ↦ Prod.ext
      (by_contra fun hne ↦ by
        obtain ⟨y, hy⟩ := exists_trace_eq_one K; have h0 := hq (y * q.1⁻¹, 0)
        simp only [B, LinearMap.mk₂_apply, zero_mul, map_zero, add_zero, mul_assoc,
          inv_mul_cancel₀ hne, mul_one, hy] at h0; exact one_ne_zero h0)
      (by_contra fun hne ↦ by
        obtain ⟨y, hy⟩ := exists_trace_eq_one F; have h0 := hq (0, y * q.2⁻¹)
        simp only [B, LinearMap.mk₂_apply, zero_mul, map_zero, zero_add, mul_assoc,
          inv_mul_cancel₀ hne, mul_one, hy] at h0; exact one_ne_zero h0)
    let bW := Module.finBasis (ZMod 2) W
    have hfib := (LinearMap.BilinForm.card_filter_eq_of_separatingRight hBsep
      (bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)) 0).2
    rw [ZMod.card, Module.finrank_prod, finrank_zmod_two_eq hK, finrank_zmod_two_eq hF,
      Fintype.card_fin] at hfib; simp only [Pi.zero_apply] at hfib
    conv_rhs at hfib => rw [hWdim, show 2 * m + m = 3 * m by ring]
    let hpair : Fin (kasamiLength m) → K × F :=
      fun i ↦ (θ ^ ((i : ℕ) + 1), (kasamiEta F θ) ^ ((i : ℕ) + 1))
    have hsub : insert (0 : K × F) ((Finset.univ \ D.finsetCoordSupport).image hpair) ⊆
        Finset.univ.filter fun x : K × F ↦ ∀ k, B x (bW k : K × F) = 0 := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hximg
        · simp
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hximg
          have hzero : kasamiWord m θ (bW k : K × F) i = 0 := by_contra fun hne ↦
            (Finset.mem_sdiff.mp hi).2 (Submodule.mem_finsetCoordSupport_iff.mpr ⟨_, (bW k).2, hne⟩)
          rw [← Prod.mk.eta (p := (bW k : K × F)), kasamiWord_apply] at hzero
          simpa [B, hpair, mul_comm] using hzero⟩
    have h0not : (0 : K × F) ∉ (Finset.univ \ D.finsetCoordSupport).image hpair := fun h0 ↦ by
      obtain ⟨i, -, hi0⟩ := Finset.mem_image.mp h0
      exact pow_ne_zero _ (hθ.ne_zero (kasamiLength_pos hm).ne') (congrArg Prod.fst hi0)
    have hcard_le := (Finset.card_le_card hsub).trans_eq hfib
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ (fun _ _ h ↦
        pow_theta_injective hm hθ (congrArg Prod.fst h)), Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin] at hcard_le
    have : D.finsetCoordSupport.card ≤ kasamiLength m := by
      simpa using Finset.card_le_univ D.finsetCoordSupport
    have := kasamiLength_def m; have := Nat.one_le_pow (2 * m) 2 (by omega); omega

/-- **Theorem 2 (`\label{thm0}`, Helleseth–Kumar)**: Complete generalized Hamming weight hierarchy
of the `[2^(2m) - 1, 3m, 2^(2m - 1) - 2^(m - 1)]` binary Kasami code across all `1 ≤ b ≤ 3 * m`. -/
theorem genHammingWeight_kasamiCode
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (hb3m : b ≤ 3 * m) :
    generalizedHammingWeight (kasamiCode m (F := F) θ) b =
      if b ≤ m then (2 ^ b - 1) * (2 ^ (2 * m - b) - 2 ^ (m - b))
      else if b ≤ 2 * m then 2 ^ (2 * m) - 2 ^ m - 2 ^ (2 * m - b) + 1
      else 2 ^ (2 * m) - 2 ^ (3 * m - b) := by
  split_ifs with hbm hb2m
  · exact genHammingWeight_kasamiCode_small hm hF hK hθ hb1 hbm
  · exact genHammingWeight_kasamiCode_middle hm hF hK hθ (by omega) hb2m
  · exact genHammingWeight_kasamiCode_upper hm hF hK hθ (by omega) hb3m

end Theorem1And2

/-! ### Lemma 3: Repaired identity and genuine Kasami counterexample -/

/-- **Lemma 3 (`\label{lem3}`, repaired general form)**: Over any finite field `E`, for `1 ≤ b` and
`V_b(c) = span_E {c, L(c), ..., L^(b-1)(c)}`, states the unconditional scaled shift-sum identity
and the exact linear-independence criterion for the unscaled identity. -/
theorem sum_hammingNorm_span_leftCyclicShift_repaired
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] {n b : ℕ} (hb : 1 ≤ b) (c : Fin n → E) :
    Fintype.card E ^ (b - Module.finrank E (Submodule.span E
        (Set.range fun j : Fin b ↦ ((cyclicShiftEquiv E n).symm ^ (j : ℕ)) c))) *
      (∑ c' ∈ (Set.toFinite (Submodule.span E (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv E n).symm ^ (j : ℕ)) c) : Set (Fin n → E))).toFinset,
        hammingNorm c') =
      Fintype.card E ^ (b - 1) * (Fintype.card E - 1) * bSymbolWeight b c ∧
    (((∑ c' ∈ (Set.toFinite (Submodule.span E (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv E n).symm ^ (j : ℕ)) c) : Set (Fin n → E))).toFinset,
        hammingNorm c') =
      Fintype.card E ^ (b - 1) * (Fintype.card E - 1) * bSymbolWeight b c) ↔
      (c = 0 ∨
        LinearIndependent E (fun j : Fin b ↦ ((cyclicShiftEquiv E n).symm ^ (j : ℕ)) c))) :=
  ⟨InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq hb c,
   InformationTheory.sum_hammingNorm_span_leftCyclicShift_eq_iff hb c⟩

/-- **Lemma 3 (`\label{lem3}`, repaired Kasami specialization)**: Specialization of the repaired
shift-sum identity and linear-independence criterion to `c = kasamiWord m θ (α, β)`. -/
theorem sum_hammingNorm_span_leftCyclicShift_kasamiWord
    {m b : ℕ} {F K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
    [Algebra F K] (hb : 1 ≤ b) (θ : K) (α : K) (β : F) :
    let c := kasamiWord m (F := F) θ (α, β)
    2 ^ (b - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ (j : ℕ)) c))) *
      (∑ c' ∈ (Set.toFinite (Submodule.span (ZMod 2) (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ (j : ℕ)) c) :
          Set (Fin (kasamiLength m) → ZMod 2))).toFinset, hammingNorm c') =
      2 ^ (b - 1) * bSymbolWeight b c ∧
    (((∑ c' ∈ (Set.toFinite (Submodule.span (ZMod 2) (Set.range fun j : Fin b ↦
          ((cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ (j : ℕ)) c) :
          Set (Fin (kasamiLength m) → ZMod 2))).toFinset, hammingNorm c') =
      2 ^ (b - 1) * bSymbolWeight b c) ↔
      (c = 0 ∨ LinearIndependent (ZMod 2)
        (fun j : Fin b ↦ ((cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ (j : ℕ)) c))) := by
  intro c; simpa [ZMod.card] using sum_hammingNorm_span_leftCyclicShift_repaired hb c

/-- **Counterexample to the unscaled printed Lemma 3 on `kasamiCode`**: For `m = 1` and `b = 2`,
`c = kasamiWord 1 θ (0, 1) ∈ kasamiCode 1 θ` satisfies `∑_{c' ∈ V_2(c)} w_1(c') = 3 ≠ 6`. -/
theorem exists_kasamiWord_lemma3_unweighted_ne :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : Algebra (ZMod 2) F)
      (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
      (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K) (θ : K),
      Fintype.card F = 2 ^ 1 ∧ Fintype.card K = 2 ^ (2 * 1) ∧ IsPrimitiveRoot θ (kasamiLength 1) ∧
        let c : Fin (kasamiLength 1) → ZMod 2 := kasamiWord 1 (F := F) θ (0, 1)
        c ∈ kasamiCode 1 (F := F) θ ∧ c ≠ 0 ∧
          (∑ c' ∈ (Set.toFinite (Submodule.span (ZMod 2) (Set.range fun j : Fin 2 ↦
              ((cyclicShiftEquiv (ZMod 2) (kasamiLength 1)).symm ^ (j : ℕ)) c) :
              Set (Fin (kasamiLength 1) → ZMod 2))).toFinset, hammingNorm c') = 3 ∧
          2 ^ (2 - 1) * (2 - 1) * bSymbolWeight 2 c = 6 ∧
          (∑ c' ∈ (Set.toFinite (Submodule.span (ZMod 2) (Set.range fun j : Fin 2 ↦
              ((cyclicShiftEquiv (ZMod 2) (kasamiLength 1)).symm ^ (j : ℕ)) c) :
              Set (Fin (kasamiLength 1) → ZMod 2))).toFinset, hammingNorm c') ≠
            2 ^ (2 - 1) * (2 - 1) * bSymbolWeight 2 c := by
  obtain ⟨F, _, _, _, _, K, _, _, _, _, _, _, θ, hF, hK, hθ⟩ := exists_kasamiFields (m := 1) le_rfl
  have hlen1 : kasamiLength 1 = 3 := by rw [kasamiLength_def]; norm_num
  have hη1 : kasamiEta F θ = 1 := by
    simpa using (isPrimitiveRoot_kasamiEta le_rfl hF hK hθ).pow_eq_one
  have htr1 : Algebra.trace (ZMod 2) F (1 : F) = 1 := (algebraMap (ZMod 2) F).injective (by
    rw [FiniteField.algebraMap_trace_eq_sum_pow (K := ZMod 2) (L := F) (1 : F),
      show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card],
      finrank_zmod_two_eq hF]; simp)
  let c : Fin (kasamiLength 1) → ZMod 2 := kasamiWord 1 (F := F) θ (0, 1)
  have hc_one : ∀ i : Fin (kasamiLength 1), c i = 1 := fun i ↦ by
    simp only [c, kasamiWord_apply, zero_mul, map_zero, zero_add, hη1, one_pow, mul_one, htr1]
  have hc0 : c ≠ 0 := fun h0 ↦
    one_ne_zero ((hc_one ⟨0, by omega⟩).symm.trans (congrFun h0 ⟨0, by omega⟩))
  have hshift : (cyclicShiftEquiv (ZMod 2) (kasamiLength 1)).symm c = c :=
    funext fun _ ↦ by rw [cyclicShiftEquiv_symm_apply, hc_one, hc_one]
  let V : Submodule (ZMod 2) (Fin (kasamiLength 1) → ZMod 2) := Submodule.span (ZMod 2)
    (Set.range fun j : Fin 2 ↦ ((cyclicShiftEquiv (ZMod 2) (kasamiLength 1)).symm ^ (j : ℕ)) c)
  have hV : V = Submodule.span (ZMod 2) {c} := le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [hshift]))
    (Submodule.span_le.mpr (by rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩))
  have hVfin : (Set.toFinite (V : Set (Fin (kasamiLength 1) → ZMod 2))).toFinset = {0, c} := by
    ext x; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hV, Submodule.mem_span_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp [← ha],
      fun hx ↦ hx.elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩
  have hlhs : ∑ c' ∈ (Set.toFinite (V : Set (Fin (kasamiLength 1) → ZMod 2))).toFinset,
      hammingNorm c' = 3 := by
    rw [hVfin, Finset.sum_pair hc0.symm, hammingNorm_zero, zero_add, hammingNorm,
      show (Finset.univ.filter fun i : Fin (kasamiLength 1) ↦ c i ≠ 0) = Finset.univ from
        Finset.filter_true_of_mem fun i _ ↦ by rw [hc_one]; exact one_ne_zero,
      Finset.card_univ, Fintype.card_fin, hlen1]
  have hrhs : 2 ^ (2 - 1) * (2 - 1) * bSymbolWeight 2 c = 6 := by
    rw [← InformationTheory.card_bSymbolSupport, show InformationTheory.bSymbolSupport 2 c =
        Finset.univ from Finset.eq_univ_iff_forall.mpr fun i ↦
        InformationTheory.mem_bSymbolSupport_iff.mpr ⟨0, by simp [hc_one]⟩,
      Finset.card_univ, Fintype.card_fin, hlen1]; norm_num
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    θ, hF, hK, hθ, kasamiWord_mem_kasamiCode 1 θ 0 1, hc0, hlhs, hrhs, by omega⟩

/-! ### Theorem 4 (`\label{thm4}`, Eqs. `\label{K2}` and `\label{33}`) -/

/-- Iterated shift invariance of `kasamiCharSum`: `S(α * θ ^ t, β * η ^ t) = S(α, β)`. -/
theorem kasamiCharSum_mul_theta_eta_pow {m : ℕ} {F K : Type*} [Field F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (t : ℕ) (α : K) (β : F) :
    kasamiCharSum F K (α * θ ^ t) (β * (kasamiEta F θ) ^ t) = kasamiCharSum F K α β := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, kasamiCharSum_mul_theta_eta F K hm hθ, ih]

/-- **Theorem 4, Eq. `\label{K2}`**: `2 ^ (b - 1) * w_b(c(α, β))` equals the sum of Hamming weights
of `kasamiWord m θ (α * ∑ u_i θ^i, β * ∑ u_i η^i)` over all `u : Fin b → ZMod 2`. -/
theorem two_pow_pred_mul_bSymbolNorm_kasamiWord_eq_sum_hammingNorm
    {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (α : K) (β : F) :
    2 ^ (b - 1) * bSymbolWeight b (kasamiWord m θ (α, β)) =
      ∑ u : Fin b → ZMod 2, hammingNorm (kasamiWord m θ
        (α * ∑ i : Fin b, algebraMap (ZMod 2) K (u i) * θ ^ (i : ℕ),
         β * ∑ i : Fin b, algebraMap (ZMod 2) F (u i) * (kasamiEta F θ) ^ (i : ℕ))) := by
  have hsum := InformationTheory.sum_hammingNorm_eval_leftCyclicShift_eq hb1 (kasamiWord m θ (α, β))
  rw [ZMod.card] at hsum; simp only [show 2 - 1 = 1 from rfl, mul_one] at hsum
  rw [← hsum]; refine Finset.sum_congr rfl fun u _ ↦ congrArg hammingNorm ?_
  simp_rw [show ∀ i : Fin b,
      u i • (((cyclicShiftEquiv (ZMod 2) (kasamiLength m)).symm ^ (i : ℕ))
        (kasamiWord m θ (α, β))) =
      kasamiWord m θ (α * (algebraMap (ZMod 2) K (u i) * θ ^ (i : ℕ)),
        β * (algebraMap (ZMod 2) F (u i) * (kasamiEta F θ) ^ (i : ℕ))) from fun i ↦ by
    rw [leftCyclicShift_pow_kasamiWord hm hF hK hθ, ← map_smul]
    exact congrArg (kasamiWord m θ) (Prod.ext (by rw [Prod.smul_fst, Algebra.smul_def]; ring)
      (by rw [Prod.smul_snd, Algebra.smul_def]; ring)), ← map_sum]
  congr 1; rw [Prod.ext_iff]; simp only [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, and_self]

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    ∑ a : ZMod 2, g a = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by ext a; simp [zmod_two_eq_zero_or_one a],
    Finset.sum_pair zero_ne_one]
private lemma sum_cons_zero_mul_pow {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    {b : ℕ} (v : Fin b → ZMod 2) (γ : E) :
    ∑ i : Fin (b + 1), algebraMap (ZMod 2) E (Fin.cons (α := fun _ ↦ ZMod 2) 0 v i) * γ ^ (i : ℕ) =
      (∑ i : Fin b, algebraMap (ZMod 2) E (v i) * γ ^ (i : ℕ)) * γ := by
  rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, map_zero, zero_mul, zero_add, Fin.cons_succ,
    Fin.val_succ, pow_succ, ← mul_assoc, Finset.sum_mul]
private lemma sum_one_add_kasamiCharSum {F K : Type*} [Field F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (θ : K) (α : K) (β : F) (n : ℕ) :
    ∑ v : Fin n → ZMod 2, kasamiCharSum F K
        (α * (1 + ∑ k : Fin n, algebraMap (ZMod 2) K (v k) * θ ^ ((k : ℕ) + 1)))
        (β * (1 + ∑ k : Fin n, algebraMap (ZMod 2) F (v k) * (kasamiEta F θ) ^ ((k : ℕ) + 1))) =
      kasamiCharSum F K α β + ∑ j ∈ Finset.Icc 1 n, ∑ w : Fin (j - 1) → ZMod 2,
        kasamiCharSum F K (α * kasamiTheta θ j w) (β * kasamiOmega F θ j w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ((Fin n → ZMod 2) × ZMod 2) ≃ (Fin (n + 1) → ZMod 2) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ZMod 2) p.1 p.2
        invFun := fun v ↦ (Fin.init v, v (Fin.last n))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp [Fin.init]) (by simp)
        right_inv := fun v ↦ funext (Fin.lastCases (by simp) fun _ ↦ by simp [Fin.init]) }
    have h0 : ∑ w : Fin n → ZMod 2, kasamiCharSum F K
          (α * (1 + ∑ k : Fin (n + 1), algebraMap (ZMod 2) K (e (w, 0) k) * θ ^ ((k : ℕ) + 1)))
          (β * (1 + ∑ k : Fin (n + 1),
            algebraMap (ZMod 2) F (e (w, 0) k) * (kasamiEta F θ) ^ ((k : ℕ) + 1))) = _ :=
      (Finset.sum_congr rfl fun _ _ ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, map_zero, zero_mul, add_zero, Fin.val_castSucc]).trans ih
    have h1 : ∑ w : Fin n → ZMod 2, kasamiCharSum F K
          (α * (1 + ∑ k : Fin (n + 1), algebraMap (ZMod 2) K (e (w, 1) k) * θ ^ ((k : ℕ) + 1)))
          (β * (1 + ∑ k : Fin (n + 1),
            algebraMap (ZMod 2) F (e (w, 1) k) * (kasamiEta F θ) ^ ((k : ℕ) + 1))) =
        ∑ w : Fin ((n + 1) - 1) → ZMod 2,
          kasamiCharSum F K (α * kasamiTheta θ (n + 1) w) (β * kasamiOmega F θ (n + 1) w) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          map_one, one_mul, Fin.val_castSucc, Fin.val_last, kasamiTheta_def, kasamiOmega_def,
          add_assoc]; rfl
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type_right, sum_zmod_two, h0, h1,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), add_assoc]
private lemma sum_all_kasamiCharSum {m : ℕ} {F K : Type*} [Field F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (α : K) (β : F) (b : ℕ) :
    ∑ u : Fin b → ZMod 2, kasamiCharSum F K
        (α * ∑ i : Fin b, algebraMap (ZMod 2) K (u i) * θ ^ (i : ℕ))
        (β * ∑ i : Fin b, algebraMap (ZMod 2) F (u i) * (kasamiEta F θ) ^ (i : ℕ)) =
      kasamiCharSum F K 0 0 + (b : ℤ) * kasamiCharSum F K α β +
        ∑ j ∈ Finset.Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * ∑ w : Fin (j - 1) → ZMod 2,
          kasamiCharSum F K (α * kasamiTheta θ j w) (β * kasamiOmega F θ j w) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let e0 : (ZMod 2 × (Fin b → ZMod 2)) ≃ (Fin (b + 1) → ZMod 2) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ZMod 2) p.1 p.2, invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp [Fin.tail])
        right_inv := Fin.cons_self_tail }
    have h0 : ∑ v : Fin b → ZMod 2, kasamiCharSum F K
          (α * ∑ i : Fin (b + 1), algebraMap (ZMod 2) K (e0 (0, v) i) * θ ^ (i : ℕ))
          (β * ∑ i : Fin (b + 1),
            algebraMap (ZMod 2) F (e0 (0, v) i) * (kasamiEta F θ) ^ (i : ℕ)) = _ :=
      (Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [e0, Equiv.coe_fn_mk]
        rw [sum_cons_zero_mul_pow v θ, sum_cons_zero_mul_pow v (kasamiEta F θ), ← mul_assoc,
          ← mul_assoc, kasamiCharSum_mul_theta_eta F K hm hθ]).trans ih
    have h1 : ∑ v : Fin b → ZMod 2, kasamiCharSum F K
          (α * ∑ i : Fin (b + 1), algebraMap (ZMod 2) K (e0 (1, v) i) * θ ^ (i : ℕ))
          (β * ∑ i : Fin (b + 1),
            algebraMap (ZMod 2) F (e0 (1, v) i) * (kasamiEta F θ) ^ (i : ℕ)) = _ :=
      (Finset.sum_congr rfl fun _ _ ↦ by
        simp only [e0, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, map_one,
          pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]).trans (sum_one_add_kasamiCharSum θ α β b)
    rw [← Fintype.sum_equiv e0 _ _ fun _ ↦ rfl, Fintype.sum_prod_type, sum_zmod_two, h0, h1,
      Nat.add_sub_cancel]
    let f : ℕ → ℤ := fun j ↦ ∑ w : Fin (j - 1) → ZMod 2,
      kasamiCharSum F K (α * kasamiTheta θ j w) (β * kasamiOmega F θ j w)
    change kasamiCharSum F K 0 0 + (b : ℤ) * kasamiCharSum F K α β +
        (∑ j ∈ Finset.Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * f j) +
        (kasamiCharSum F K α β + ∑ j ∈ Finset.Icc 1 b, f j) =
      kasamiCharSum F K 0 0 + ((b + 1 : ℕ) : ℤ) * kasamiCharSum F K α β +
        ∑ j ∈ Finset.Icc 1 b, (((b + 1 : ℕ) : ℤ) - (j : ℤ)) * f j
    cases b with
    | zero => simp
    | succ k =>
      have hcongr : ∑ j ∈ Finset.Icc 1 k, ((((k + 1 : ℕ) : ℤ) - (j : ℤ)) * f j + f j) =
          ∑ j ∈ Finset.Icc 1 k, ((((k + 1 + 1 : ℕ) : ℤ) - (j : ℤ)) * f j) :=
        Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
      have hsum_eq : (∑ j ∈ Finset.Icc 1 k, (((k + 1 : ℕ) : ℤ) - (j : ℤ)) * f j) +
          ∑ j ∈ Finset.Icc 1 (k + 1), f j =
          ∑ j ∈ Finset.Icc 1 (k + 1), (((k + 1 + 1 : ℕ) : ℤ) - (j : ℤ)) * f j := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ← Finset.sum_add_distrib,
          hcongr]; push_cast; ring
      rw [Nat.add_sub_cancel]; push_cast at hsum_eq ⊢; linarith

/-- **Theorem 4, Eq. `\label{33}`**: Exact expression of `2 ^ b * w_b(c(α, β))` in terms of
`S(α, β)` and the grouped exponential sums `S(α * Θ_j(u), β * Ω_j(u))` for `1 ≤ j ≤ b - 1`. -/
theorem two_pow_mul_bSymbolNorm_kasamiWord
    {m b : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) F] [Algebra (ZMod 2) K] [Algebra F K]
    (hm : 1 ≤ m) (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    {θ : K} (hθ : IsPrimitiveRoot θ (kasamiLength m)) (hb1 : 1 ≤ b) (α : K) (β : F) :
    (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ) =
      (2 ^ b - 1 : ℤ) * (2 ^ (2 * m) - 1 : ℤ) - (b : ℤ) * kasamiCharSum F K α β -
        ∑ j ∈ Finset.Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) *
          ∑ u : Fin (j - 1) → ZMod 2,
            kasamiCharSum F K (α * kasamiTheta θ j u) (β * kasamiOmega F θ j u) := by
  let Pθ (u : Fin b → ZMod 2) : K := ∑ i : Fin b, algebraMap (ZMod 2) K (u i) * θ ^ (i : ℕ)
  let Pη (u : Fin b → ZMod 2) : F :=
    ∑ i : Fin b, algebraMap (ZMod 2) F (u i) * (kasamiEta F θ) ^ (i : ℕ)
  have hint : (2 : ℤ) ^ (b - 1) * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ) =
      ∑ u : Fin b → ZMod 2, (hammingNorm (kasamiWord m θ (α * Pθ u, β * Pη u)) : ℤ) := by
    exact_mod_cast two_pow_pred_mul_bSymbolNorm_kasamiWord_eq_sum_hammingNorm hm hF hK hθ hb1 α β
  have hK3 : (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ) =
      (2 ^ b - 1 : ℤ) * (2 ^ (2 * m) - 1 : ℤ) -
        ∑ u ∈ Finset.univ.erase (0 : Fin b → ZMod 2), kasamiCharSum F K (α * Pθ u) (β * Pη u) := by
    calc (2 : ℤ) ^ b * (bSymbolWeight b (kasamiWord m θ (α, β)) : ℤ)
      _ = ∑ u : Fin b → ZMod 2, (2 * (hammingNorm (kasamiWord m θ (α * Pθ u, β * Pη u)) : ℤ)) := by
          rw [show (2 : ℤ) ^ b = 2 * (2 : ℤ) ^ (b - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_add, pow_one, mul_comm],
            mul_assoc, hint, Finset.mul_sum]
      _ = _ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin b → ZMod 2)),
            show Pθ 0 = 0 by simp [Pθ], show Pη 0 = 0 by simp [Pη], mul_zero, mul_zero,
            show ((0 : K), (0 : F)) = 0 from rfl, map_zero, hammingNorm_zero, Nat.cast_zero,
            mul_zero, zero_add, Finset.sum_congr rfl fun u _ ↦
              two_mul_hammingNorm_kasamiWord hm hK hθ (α * Pθ u) (β * Pη u),
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
            ZMod.card, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow b 2 (by omega)),
            Nat.cast_pow]; rfl
  have hall := sum_all_kasamiCharSum hm hθ α β b
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin b → ZMod 2))] at hall
  change kasamiCharSum F K (α * Pθ 0) (β * Pη 0) +
      ∑ u ∈ Finset.univ.erase (0 : Fin b → ZMod 2), kasamiCharSum F K (α * Pθ u) (β * Pη u) =
    _ at hall
  rw [show kasamiCharSum F K (α * Pθ 0) (β * Pη 0) = kasamiCharSum F K 0 0 by simp [Pθ, Pη]] at hall
  linarith

end Papers.arxiv_2112_04019
