module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicBCHCode
public import PaperLib.InformationTheory.Coding.SingletonDefect
public import PaperLib.InformationTheory.Coding.SubfieldTrace
public import PaperLib.InformationTheory.Coding.SupportDesignExt
public import Papers.arxiv_2106_10903.Defs

/-!
# Trace Codes on $U_{q+1}$, BCH Duality, Zero Sets, and $\mathrm{Stab}_{U_{q+1}}$ Invariance

Subsections 5.1–5.2 of Yan–Zhou (`arXiv:2106.10903`, lines 735–792 and 850–927).
-/

public section
namespace Papers.arxiv_2106_10903
open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise
open Finset InformationTheory PaperLib.InformationTheory Polynomial TauCeti
/-! ### 1. Reindexed Narrow-Sense BCH Code and Trace-Code Carriers on $U_{q+1}$ -/
section BCHCarriers
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
  (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
  {β : rootsOfUnity (Fintype.card F + 1) E}
  (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1))
/-- Narrow-sense BCH code $\mathcal{C}_{(q, q+1, \delta, 1)}$ on $U_{q+1}(E)$ (Lemma 4.2). -/
noncomputable def unitCircleBCHCode (δ : ℕ) :
    LinearCode F (rootsOfUnity (Fintype.card F + 1) E) :=
  (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) δ).map
    (LinearEquiv.funCongrLeft F F (bchCoordEquiv hF hE hβ).symm).toLinearMap
theorem unitCircleBCHCode_def (δ : ℕ) : unitCircleBCHCode hF hE hβ δ =
    (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) δ).map
      (LinearEquiv.funCongrLeft F F (bchCoordEquiv hF hE hβ).symm).toLinearMap := by rfl
@[simp] theorem mem_unitCircleBCHCode_iff {δ : ℕ}
    {c : rootsOfUnity (Fintype.card F + 1) E → F} : c ∈ unitCircleBCHCode hF hE hβ δ ↔
      (c ∘ bchCoordEquiv hF hE hβ) ∈
        narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) δ := by
  rw [unitCircleBCHCode_def, Submodule.mem_map]; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by
    convert hx using 1; ext i; exact congrArg x ((bchCoordEquiv hF hE hβ).symm_apply_apply i),
    fun hc ↦ ⟨_, hc, funext fun u ↦ by simp⟩⟩
theorem mem_unitCircleBCHCode_iff_sum_eq_zero {δ : ℕ}
    {c : rootsOfUnity (Fintype.card F + 1) E → F} : c ∈ unitCircleBCHCode hF hE hβ δ ↔
      ∀ s : ℕ, 1 ≤ s → s < δ → ∑ u : rootsOfUnity (Fintype.card F + 1) E,
        algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s = 0 := by
  rw [mem_unitCircleBCHCode_iff, mem_narrowSenseCyclicBCHCode_iff]
  refine forall₃_congr fun s _ _ ↦ Eq.congr_left ?_
  rw [← (bchCoordEquiv hF hE hβ).sum_comp (fun u ↦ algebraMap F E (c u) * (((u : Eˣ) : E)) ^ s)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [bchCoordEquiv_apply, mul_comm s, pow_mul]
theorem coe_unitCircleBCHCode_eq_image (δ : ℕ) :
    (unitCircleBCHCode hF hE hβ δ : Set (rootsOfUnity (Fintype.card F + 1) E → F)) =
      (· ∘ (bchCoordEquiv hF hE hβ).symm) '' (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
        (((β : Eˣ) : E)) δ : Set (Fin (Fintype.card F + 1) → F)) := by
  ext c; rw [SetLike.mem_coe, unitCircleBCHCode_def, Submodule.mem_map]; rfl
/-- Design isomorphism from `narrowSenseCyclicBCHCode` on `Fin (q + 1)` to `unitCircleBCHCode`. -/
noncomputable def narrowSenseBCHSupportIso (δ w : ℕ) :
    SteinerTriple.Iso (weightSupportBlocks (narrowSenseCyclicBCHCode F (Fintype.card F + 1)
      (((β : Eˣ) : E)) δ : Set (Fin (Fintype.card F + 1) → F)) w) (weightSupportBlocks
      (unitCircleBCHCode hF hE hβ δ : Set (rootsOfUnity (Fintype.card F + 1) E → F)) w) :=
  coe_unitCircleBCHCode_eq_image hF hE hβ δ ▸
    weightSupportBlocksIsoEquiv (bchCoordEquiv hF hE hβ) _ w
end BCHCarriers
/-- Length-$(q+1)$ code $\mathcal{C}_{\{3,5\}}$ over $E = \mathrm{GF}(q^2)$ (line 745). -/
def cyclicCode35 (F : Type*) [Fintype F] (E : Type*) [Field E] :
    LinearCode E (rootsOfUnity (Fintype.card F + 1) E) where
  carrier := {c | ∃ a₃ a₅ b₃ b₅ : E, ∀ u : rootsOfUnity (Fintype.card F + 1) E,
    c u = a₃ * (((u : Eˣ) : E)) ^ 3 + b₃ * (((u : Eˣ) : E)) ^ (Fintype.card F - 2) +
      a₅ * (((u : Eˣ) : E)) ^ 5 + b₅ * (((u : Eˣ) : E)) ^ (Fintype.card F - 4)}
  add_mem' := fun ⟨a, b, c, d, h₁⟩ ⟨a', b', c', d', h₂⟩ ↦
    ⟨a + a', b + b', c + c', d + d', fun u ↦ by simp [h₁ u, h₂ u]; ring⟩
  zero_mem' := ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
  smul_mem' := fun r _ ⟨a, b, c, d, h⟩ ↦ ⟨r * a, r * b, r * c, r * d, fun u ↦ by simp [h u]; ring⟩
@[simp] theorem mem_cyclicCode35_iff {F E : Type*} [Fintype F] [Field E]
    {c : rootsOfUnity (Fintype.card F + 1) E → E} : c ∈ cyclicCode35 F E ↔ ∃ a₃ a₅ b₃ b₅ : E,
      ∀ u : rootsOfUnity (Fintype.card F + 1) E, c u = a₃ * (((u : Eˣ) : E)) ^ 3 + b₃ *
        (((u : Eˣ) : E)) ^ (Fintype.card F - 2) + a₅ * (((u : Eˣ) : E)) ^ 5 + b₅ *
        (((u : Eˣ) : E)) ^ (Fintype.card F - 4) := by rfl
/-- Trace codeword $\mathrm{Tr}_{E/F}(a u^3 + b u^5)$ for $\mathcal{C}_{\{3,5\}}$ (line 747). -/
noncomputable def traceWord35 (F : Type*) [CommRing F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (a b : E) (u : rootsOfUnity (Fintype.card F + 1) E) : F :=
  Algebra.trace F E (a * (((u : Eˣ) : E)) ^ 3 + b * (((u : Eˣ) : E)) ^ 5)
@[simp] theorem traceWord35_apply (F : Type*) [CommRing F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (a b : E) (u : rootsOfUnity (Fintype.card F + 1) E) : traceWord35 F a b u =
      Algebra.trace F E (a * (((u : Eˣ) : E)) ^ 3 + b * (((u : Eˣ) : E)) ^ 5) := by rfl
/-- Length-$(q+1)$ code $\mathcal{C}_{\{1,2,3\}}$ over $E = \mathrm{GF}(q^2)$ (line 751). -/
def cyclicCode123 (F : Type*) [Fintype F] (E : Type*) [Field E] :
    LinearCode E (rootsOfUnity (Fintype.card F + 1) E) where
  carrier := {c | ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E, ∀ u : rootsOfUnity (Fintype.card F + 1) E,
    c u = a₁ * ((u : Eˣ) : E) + b₁ * (((u : Eˣ) : E)) ^ Fintype.card F +
      a₂ * (((u : Eˣ) : E)) ^ 2 + b₂ * (((u : Eˣ) : E)) ^ (Fintype.card F - 1) +
      a₃ * (((u : Eˣ) : E)) ^ 3 + b₃ * (((u : Eˣ) : E)) ^ (Fintype.card F - 2)}
  add_mem' := fun ⟨a, b, c, d, e, f, h₁⟩ ⟨a', b', c', d', e', f', h₂⟩ ↦ ⟨a + a', b + b', c + c',
    d + d', e + e', f + f', fun u ↦ by simp [h₁ u, h₂ u]; ring⟩
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, fun _ ↦ by simp⟩
  smul_mem' := fun r _ ⟨a, b, c, d, e, f, h⟩ ↦
    ⟨r * a, r * b, r * c, r * d, r * e, r * f, fun u ↦ by simp [h u]; ring⟩
@[simp] theorem mem_cyclicCode123_iff {F E : Type*} [Fintype F] [Field E]
    {c : rootsOfUnity (Fintype.card F + 1) E → E} : c ∈ cyclicCode123 F E ↔
      ∃ a₁ a₂ a₃ b₁ b₂ b₃ : E, ∀ u : rootsOfUnity (Fintype.card F + 1) E, c u =
        a₁ * ((u : Eˣ) : E) + b₁ * (((u : Eˣ) : E)) ^ Fintype.card F + a₂ * (((u : Eˣ) : E)) ^ 2 +
        b₂ * (((u : Eˣ) : E)) ^ (Fintype.card F - 1) + a₃ * (((u : Eˣ) : E)) ^ 3 +
        b₃ * (((u : Eˣ) : E)) ^ (Fintype.card F - 2) := by rfl
/-- Trace codeword $\mathbf{c}(a, b, c)$ (Eq. ``, Lemma 5.1). -/
noncomputable def traceWord123 (F : Type*) [CommRing F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (a b c : E) (u : rootsOfUnity (Fintype.card F + 1) E) : F :=
  Algebra.trace F E (a * ((u : Eˣ) : E) + b * (((u : Eˣ) : E)) ^ 2 + c * (((u : Eˣ) : E)) ^ 3)
@[simp] theorem traceWord123_apply (F : Type*) [CommRing F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (a b c : E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    traceWord123 F a b c u = Algebra.trace F E (a * ((u : Eˣ) : E) +
      b * (((u : Eˣ) : E)) ^ 2 + c * (((u : Eˣ) : E)) ^ 3) := by rfl
/-- Zero locus $\mathrm{zero}(f) = \{u \in U_n(E) : f(u) = 0\}$ (Lemma 5.1). -/
noncomputable def zeroSet {n : ℕ} {E α : Type*} [Field E] [Fintype E] [Zero α]
    (f : rootsOfUnity n E → α) : Finset (rootsOfUnity n E) := by
  classical exact Finset.univ.filter fun u ↦ f u = 0
@[simp] theorem mem_zeroSet_iff {n : ℕ} {E α : Type*} [Field E] [Fintype E] [Zero α]
    {f : rootsOfUnity n E → α} {u : rootsOfUnity n E} : u ∈ zeroSet f ↔ f u = 0 := by
  classical exact Finset.mem_filter.trans ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
theorem zeroSet_def {n : ℕ} {E α : Type*} [Field E] [Fintype E] [Zero α] [DecidableEq α]
    (f : rootsOfUnity n E → α) : zeroSet f = Finset.univ.filter fun u ↦ f u = 0 := by
  ext u; simp [mem_zeroSet_iff]
/-! ### 2. Characteristic-$2$ Square Root, Polynomials, and Quadratic Trace Formula -/
section CharTwoSqrt
variable {K : Type*} [Field K] [Fintype K] {m : ℕ}
/-- Characteristic-$2$ square root $x^{|K|/2}$ in a finite field $K$. -/
def charTwoSqrt123 (x : K) : K := x ^ (Fintype.card K / 2)
theorem charTwoSqrt123_def (x : K) : charTwoSqrt123 x = x ^ (Fintype.card K / 2) := by rfl
private lemma two_dvd_sq (hK : Fintype.card K = (2 ^ m) ^ 2) : 2 ∣ Fintype.card K := by
  have _ := one_le_of_card_eq_two_pow (K := K) (k := m * 2) (by rwa [pow_mul])
  rw [hK, ← pow_mul]; exact dvd_pow_self 2 (by omega)
theorem charTwoSqrt123_sq (hK : Fintype.card K = (2 ^ m) ^ 2) (x : K) :
    (charTwoSqrt123 x) ^ 2 = x := by
  rw [charTwoSqrt123_def, ← pow_mul, mul_comm, Nat.mul_div_cancel' (two_dvd_sq hK),
    FiniteField.pow_card]
theorem charTwoSqrt123_sq_self (hK : Fintype.card K = (2 ^ m) ^ 2) (x : K) :
    charTwoSqrt123 (x ^ 2) = x := by
  rw [charTwoSqrt123_def, ← pow_mul, Nat.mul_div_cancel' (two_dvd_sq hK), FiniteField.pow_card]
theorem charTwoSqrt123_ne_zero (hK : Fintype.card K = (2 ^ m) ^ 2) {x : K} (hx : x ≠ 0) :
    charTwoSqrt123 x ≠ 0 := fun h0 ↦ hx (by rw [← charTwoSqrt123_sq hK x, h0, zero_pow (by decide)])
theorem charTwoSqrt123_pow_eq_one {n : ℕ} (hK : Fintype.card K = (2 ^ m) ^ 2) {w : K}
    (hw : w ^ n = 1) : (charTwoSqrt123 w) ^ n = 1 := by
  simpa [charTwoSqrt123_sq_self hK, charTwoSqrt123_def] using congrArg charTwoSqrt123 (show
    ((charTwoSqrt123 w) ^ n) ^ 2 = 1 ^ 2 by
      rw [← pow_mul, mul_comm _ 2, pow_mul, charTwoSqrt123_sq hK, hw, one_pow])
end CharTwoSqrt
private abbrev uval {n : ℕ} {K : Type*} [CommMonoid K] (u : rootsOfUnity n K) : K := ((u : Kˣ) : K)
/-- Shift identity $\sigma_{5,3}(B - x) = \sigma_{5,3}(B) + x \sigma_{5,2}(B)$ (``). -/
theorem espShiftEval_three_of_card_five_eq {n : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    {B : Finset (rootsOfUnity n K)} (hB : B.card = 5) (x : K) :
    espShiftEval 3 B x = espEval 3 B + x * espEval 2 B := by
  have hc (k r : ℕ) : ((Nat.choose k r : ℕ) : K) = ((Nat.choose k r % 2 : ℕ) : K) := by
    conv_lhs => rw [← Nat.div_add_mod (Nat.choose k r) 2, Nat.cast_add, Nat.cast_mul,
      CharP.cast_eq_zero K 2, zero_mul, zero_add]
  rw [espShiftEval_eq_sum, hB]; simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, CharTwo.neg_eq, hc]; norm_num [Nat.choose]; ring
private noncomputable def unitBlockPoly {n : ℕ} {K : Type*} [CommRing K]
    (B : Finset (rootsOfUnity n K)) : K[X] := ∏ u ∈ B, (X + C (uval u))
private lemma unitBlockPoly_coeff {n : ℕ} {K : Type*} [CommRing K] (B : Finset (rootsOfUnity n K))
    {k : ℕ} (hk : k ≤ B.card) : (unitBlockPoly B).coeff k = espEval (B.card - k) B := by
  rw [unitBlockPoly, Finset.prod_X_add_C_coeff _ _ hk, espEval_eq_sum_powersetCard]
private noncomputable def tracePoly123 (q : ℕ) {K : Type*} [Semiring K] (a b c : K) : K[X] :=
  C c * X ^ 6 + C b * X ^ 5 + C a * X ^ 4 + C (a ^ q) * X ^ 2 + C (b ^ q) * X + C (c ^ q)
private lemma card_zeroSet_le_natDegree {n : ℕ} {K α : Type*} [Field K] [Fintype K] [Zero α]
    {f : rootsOfUnity n K → α} {P : K[X]} (hP0 : P ≠ 0)
    (hroot : ∀ u ∈ zeroSet f, P.eval (uval u) = 0) : #(zeroSet f) ≤ P.natDegree := by
  classical
  refine (Finset.card_image_of_injective _ unitVal_injective).symm.trans_le ((Finset.card_le_card
    fun _ hx ↦ ?_).trans ((Multiset.toFinset_card_le _).trans P.card_roots'))
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hroot u hu))
private abbrev UCircle (F E : Type*) [Fintype F] [Field E] := rootsOfUnity (Fintype.card F + 1) E
section QuadTraceAndDualityBody
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E] {m : ℕ}
omit [Fintype E] in
private lemma add_pow_card (hF : Fintype.card F = 2 ^ m) (a b : E) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF; rw [hF, add_pow_two_pow]
omit [Fintype E] in
private lemma mem_range_algebraMap_iff_pow_card_eq [Finite E] (y : E) :
    y ∈ Set.range (algebraMap F E) ↔ y ^ Fintype.card F = y := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hσ : ∀ x : E, σ x = x ^ Fintype.card F :=
    congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E)
  refine ⟨fun h ↦ hσ y ▸ h σ, fun hy f ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 f
  change (σ ^ k.1) y = y
  induction k.1 with | zero => rfl | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσ, hy]
omit [Field F] [Fintype E] [Algebra F E] in
private lemma unit_pow_card (u : UCircle F E) (s t : ℕ) (h : s + t = Fintype.card F + 1) :
    (((u : Eˣ) : E) ^ s) ^ Fintype.card F = ((u : Eˣ) : E) ^ t :=
  mul_right_cancel₀ (pow_ne_zero s (unitVal_ne_zero u)) <| by
    have h1 := unitVal_pow_eq_one u
    rw [← pow_mul, ← pow_add, show s * Fintype.card F + s = (Fintype.card F + 1) * s by ring,
      pow_mul, h1, one_pow, ← pow_add, add_comm t s, h, h1]
omit [Field F] [Algebra F E] in
private lemma pow_sq_card_eq_self (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
    (x : E) : (x ^ Fintype.card F) ^ Fintype.card F = x := by
  rw [← pow_mul, ← sq, hF, ← hE]; exact FiniteField.pow_card x
private lemma univ_aut_quad_ext (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) :
    ∃ σ : E ≃ₐ[F] E, σ ≠ AlgEquiv.refl ∧ (∀ x, σ x = x ^ Fintype.card F) ∧
      ∀ τ : E ≃ₐ[F] E, τ = AlgEquiv.refl ∨ τ = σ := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have h1 := Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE, ← hF] at h1
  have hfd : Module.finrank F E = 2 := Nat.pow_right_injective Fintype.one_lt_card h1.symm
  have hne : σ ≠ AlgEquiv.refl := fun h ↦ by
    have ho := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E
    change orderOf σ = Module.finrank F E at ho
    rw [h, show (AlgEquiv.refl : E ≃ₐ[F] E) = 1 from rfl, orderOf_one, hfd] at ho; omega
  have hu : ({AlgEquiv.refl, σ} : Finset (E ≃ₐ[F] E)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hfd, Finset.card_pair hne.symm])
  exact ⟨σ, hne, congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F E), fun τ ↦
    (Finset.mem_insert.mp (hu ▸ Finset.mem_univ τ)).imp_right Finset.mem_singleton.mp⟩
private lemma tracePoly123_natDegree_le (q : ℕ) {K : Type*} [Field K] (a b c : K) :
    (tracePoly123 q a b c).natDegree ≤ 6 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦
  by simp only [tracePoly123, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
     split_ifs <;> first | omega | simp
private lemma mobius_char2_expand {K : Type*} [CommRing K] [CharP K 2] (a b d aq bq dq c k w : K) :
    ((a * (w + k) * (c * w + 1) ^ 2 + b * (w + k) ^ 2 * (c * w + 1) + d * (w + k) ^ 3) *
        (w + k) ^ 3 + (aq * (w + k) ^ 2 * (c * w + 1) + bq * (w + k) * (c * w + 1) ^ 2 +
        dq * (c * w + 1) ^ 3) * (c * w + 1) ^ 3) =
      (a * c ^ 2 + b * c + d + aq * c ^ 4 + bq * c ^ 5 + dq * c ^ 6) * w ^ 6 +
        (b * (c * k + 1) + bq * (c ^ 4 + c ^ 5 * k)) * w ^ 5 +
        (a + b * k + d * k ^ 2 + aq * k ^ 2 * c ^ 4 + bq * k * c ^ 4 + dq * c ^ 4) * w ^ 4 +
        (aq + bq * c + dq * c ^ 2 + a * c ^ 2 * k ^ 4 + b * c * k ^ 4 + d * k ^ 4) * w ^ 2 +
        (bq * (c * k + 1) + b * (k ^ 4 + c * k ^ 5)) * w +
        (aq * k ^ 2 + bq * k + dq + a * k ^ 4 + b * k ^ 5 + d * k ^ 6) := by
  have p2 (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_two_pow 1 x y
  have p4 (x y : K) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := add_pow_two_pow 2 x y
  calc _ = a * (w + k) ^ 4 * (c * w + 1) ^ 2 + b * (w + k) ^ 4 * (w + k) * (c * w + 1) +
        d * (w + k) ^ 4 * (w + k) ^ 2 + aq * (w + k) ^ 2 * (c * w + 1) ^ 4 +
        bq * (w + k) * (c * w + 1) ^ 4 * (c * w + 1) + dq * (c * w + 1) ^ 4 * (c * w + 1) ^ 2 := by
        ring
    _ = _ := by rw [p4 w k, p2 (c * w) 1, p2 w k, p4 (c * w) 1]; ring
section SharedFE
variable (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
include hF hE
theorem finrank_quad_ext : Module.finrank F E = 2 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE, ← hF] at h
  exact Nat.pow_right_injective Fintype.one_lt_card h.symm
/-- Quadratic trace expansion $\mathrm{Tr}_{E/F}(z) = z + z^q$ in $E$. -/
theorem algebraMap_trace_eq_add_pow_card (z : E) :
    algebraMap F E (Algebra.trace F E z) = z + z ^ Fintype.card F := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  obtain ⟨σ, hne, hσ, hu⟩ := univ_aut_quad_ext hF hE
  have hU : (Finset.univ : Finset (E ≃ₐ[F] E)) = {AlgEquiv.refl, σ} :=
    (Finset.eq_univ_iff_forall.mpr fun τ ↦ by rcases hu τ with hτ | hτ <;> simp [hτ]).symm
  rw [trace_eq_sum_automorphisms, hU, Finset.sum_pair hne.symm, AlgEquiv.coe_refl, id, hσ]
theorem trace_pow_card_eq (z : E) :
    Algebra.trace F E (z ^ Fintype.card F) = Algebra.trace F E z :=
  (algebraMap F E).injective <| by rw [algebraMap_trace_eq_add_pow_card hF hE,
    algebraMap_trace_eq_add_pow_card hF hE, pow_sq_card_eq_self hF hE, add_comm]
/-! ### 3. Eqs. ``, ``, and BCH–Trace Euclidean Duality -/
private lemma isGaloisClosedCode_of_pow_card_mem {ι : Type*} {C : LinearCode E ι}
    (hpow : ∀ c ∈ C, (fun i ↦ (c i) ^ Fintype.card F) ∈ C) : IsGaloisClosedCode F C := by
  obtain ⟨_, _, hσ, hu⟩ := univ_aut_quad_ext hF hE; intro τ c hc
  rcases hu τ with rfl | rfl; exacts [hc, by simpa [hσ] using hpow c hc]
private lemma trace_mul_unit_pow (u : UCircle F E) (b : E) (s t : ℕ)
    (h : s + t = Fintype.card F + 1) : Algebra.trace F E (b * ((u : Eˣ) : E) ^ t) =
      Algebra.trace F E (b ^ Fintype.card F * ((u : Eˣ) : E) ^ s) := by
  rw [← trace_pow_card_eq hF hE, mul_pow, unit_pow_card u t s (add_comm s t ▸ h)]
theorem pow_card_mem_cyclicCode123 {c : rootsOfUnity (Fintype.card F + 1) E → E}
    (hc : c ∈ cyclicCode123 F E) : (fun u ↦ (c u) ^ Fintype.card F) ∈ cyclicCode123 F E := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hcu⟩ := mem_cyclicCode123_iff.mp hc
  refine mem_cyclicCode123_iff.mpr ⟨b₁ ^ Fintype.card F, b₂ ^ Fintype.card F, b₃ ^ Fintype.card F,
    a₁ ^ Fintype.card F, a₂ ^ Fintype.card F, a₃ ^ Fintype.card F, fun u ↦ ?_⟩
  rw [hcu u]; simp only [add_pow_card hF, mul_pow, pow_sq_card_eq_self hF hE]
  rw [unit_pow_card u 2 (Fintype.card F - 1) (by omega), unit_pow_card u (Fintype.card F - 1) 2
    (by omega), unit_pow_card u 3 (Fintype.card F - 2) (by omega),
    unit_pow_card u (Fintype.card F - 2) 3 (by omega)]; ring
theorem isGaloisClosedCode_cyclicCode123 : IsGaloisClosedCode F (cyclicCode123 F E) :=
  isGaloisClosedCode_of_pow_card_mem hF hE fun _ ↦ pow_card_mem_cyclicCode123 hF hE
theorem pow_card_mem_cyclicCode35 (hm : 2 ≤ m) {c : rootsOfUnity (Fintype.card F + 1) E → E}
    (hc : c ∈ cyclicCode35 F E) : (fun u ↦ (c u) ^ Fintype.card F) ∈ cyclicCode35 F E := by
  have _ := hE; have hq4 : 4 ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm
  obtain ⟨a₃, a₅, b₃, b₅, hcu⟩ := mem_cyclicCode35_iff.mp hc
  refine mem_cyclicCode35_iff.mpr ⟨b₃ ^ Fintype.card F, b₅ ^ Fintype.card F,
    a₃ ^ Fintype.card F, a₅ ^ Fintype.card F, fun u ↦ ?_⟩
  rw [hcu u]; simp only [add_pow_card hF, mul_pow]
  rw [unit_pow_card u 3 (Fintype.card F - 2) (by omega), unit_pow_card u (Fintype.card F - 2) 3
    (by omega), unit_pow_card u 5 (Fintype.card F - 4) (by omega),
    unit_pow_card u (Fintype.card F - 4) 5 (by omega)]; ring
theorem isGaloisClosedCode_cyclicCode35 (hm : 2 ≤ m) : IsGaloisClosedCode F (cyclicCode35 F E) :=
  isGaloisClosedCode_of_pow_card_mem hF hE fun _ ↦ pow_card_mem_cyclicCode35 hF hE hm
/-- Eq. `` (`main.tex`, line 761): trace code equals subfield subcode. -/
theorem traceCode_cyclicCode123_eq_subfieldSubcode :
    traceCode F (cyclicCode123 F E) = subfieldSubcode F (cyclicCode123 F E) :=
  traceCode_eq_subfieldSubcode_of_finite (isGaloisClosedCode_cyclicCode123 hF hE)
theorem traceCode_euclideanDual_cyclicCode123_eq_subfieldSubcode :
    traceCode F (cyclicCode123 F E).euclideanDual =
      subfieldSubcode F (cyclicCode123 F E).euclideanDual :=
  traceCode_euclideanDual_eq_subfieldSubcode_of_finite (isGaloisClosedCode_cyclicCode123 hF hE)
theorem traceCode_cyclicCode35_eq_subfieldSubcode (hm : 2 ≤ m) :
    traceCode F (cyclicCode35 F E) = subfieldSubcode F (cyclicCode35 F E) :=
  traceCode_eq_subfieldSubcode_of_finite (isGaloisClosedCode_cyclicCode35 hF hE hm)
theorem traceCode_euclideanDual_cyclicCode35_eq_subfieldSubcode (hm : 2 ≤ m) :
    traceCode F (cyclicCode35 F E).euclideanDual =
      subfieldSubcode F (cyclicCode35 F E).euclideanDual :=
  traceCode_euclideanDual_eq_subfieldSubcode_of_finite (isGaloisClosedCode_cyclicCode35 hF hE hm)
/-- Eq. `` (`main.tex`, line 757): trace form of `traceCode F (cyclicCode123 F E)`. -/
theorem mem_traceCode_cyclicCode123_iff {x : rootsOfUnity (Fintype.card F + 1) E → F} :
    x ∈ traceCode F (cyclicCode123 F E) ↔ ∃ a b d : E, x = traceWord123 F a b d := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine mem_traceCode.trans ⟨?_, fun ⟨a, b, d, h⟩ ↦ ⟨_, mem_cyclicCode123_iff.mpr
    ⟨a, b, d, 0, 0, 0, fun _ ↦ by ring⟩, h.symm⟩⟩
  rintro ⟨c, hc, rfl⟩; obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hcu⟩ := mem_cyclicCode123_iff.mp hc
  refine ⟨a₁ + b₁ ^ Fintype.card F, a₂ + b₂ ^ Fintype.card F, a₃ + b₃ ^ Fintype.card F,
    funext fun u ↦ ?_⟩
  rw [hcu u]; simp only [map_add, traceWord123_apply]
  rw [show Algebra.trace F E (b₁ * uval u ^ Fintype.card F) = Algebra.trace F E (b₁ ^
      Fintype.card F * uval u) by rw [← trace_pow_card_eq hF hE, mul_pow, pow_sq_card_eq_self
      hF hE], trace_mul_unit_pow hF hE u b₂ 2 (Fintype.card F - 1) (by omega),
    trace_mul_unit_pow hF hE u b₃ 3 (Fintype.card F - 2) (by omega)]
  simp only [← map_add]; congr 1; ring
theorem mem_traceCode_cyclicCode35_iff (hm : 2 ≤ m)
    {x : rootsOfUnity (Fintype.card F + 1) E → F} :
    x ∈ traceCode F (cyclicCode35 F E) ↔ ∃ a b : E, x = traceWord35 F a b := by
  have hq4 : 4 ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm
  refine mem_traceCode.trans ⟨?_, fun ⟨a, b, h⟩ ↦ ⟨_, mem_cyclicCode35_iff.mpr
    ⟨a, b, 0, 0, fun _ ↦ by ring⟩, h.symm⟩⟩
  rintro ⟨c, hc, rfl⟩; obtain ⟨a₃, a₅, b₃, b₅, hcu⟩ := mem_cyclicCode35_iff.mp hc
  refine ⟨a₃ + b₃ ^ Fintype.card F, a₅ + b₅ ^ Fintype.card F, funext fun u ↦ ?_⟩
  rw [hcu u]; simp only [map_add, traceWord35_apply]
  rw [trace_mul_unit_pow hF hE u b₃ 3 (Fintype.card F - 2) (by omega),
    trace_mul_unit_pow hF hE u b₅ 5 (Fintype.card F - 4) (by omega)]
  simp only [← map_add]; congr 1; ring
/-- BCH–trace Euclidean duality (`main.tex`, line 766). -/
theorem unitCircleBCHCode_four_eq_euclideanDual_traceCode
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    unitCircleBCHCode hF hE hβ 4 = (traceCode F (cyclicCode123 F E)).euclideanDual := by
  obtain ⟨γ, hγ⟩ := trace_surjective_of_finite F E 1
  ext x; rw [mem_unitCircleBCHCode_iff_sum_eq_zero hF hE hβ, Submodule.mem_euclideanDual]
  have hdot (a b d : E) : traceWord123 F a b d ⬝ᵥ x = Algebra.trace F E (a * (∑ u, algebraMap F E
      (x u) * uval u) + b * (∑ u, algebraMap F E (x u) * (uval u) ^ 2) + d * (∑ u, algebraMap F E
      (x u) * (uval u) ^ 3)) := by
    have ht (u : UCircle F E) : Algebra.trace F E (a * uval u + b * (uval u) ^ 2 + d *
        (uval u) ^ 3) * x u = Algebra.trace F E (algebraMap F E (x u) * (a * uval u + b *
          (uval u) ^ 2 + d * (uval u) ^ 3)) := by
      rw [mul_comm _ (x u), ← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
    simp only [dotProduct, traceWord123_apply, uval, ht, ← map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htr0 {S : E} (hS : ∀ r : E, Algebra.trace F E (r * S) = 0) : S = 0 :=
    by_contra fun hne ↦ (one_ne_zero : (1 : F) ≠ 0) <| by
      simpa [mul_assoc, inv_mul_cancel₀ hne, hγ] using hS (γ * S⁻¹)
  refine ⟨fun hx y hy ↦ ?_, fun hx s hs1 hs4 ↦ ?_⟩
  · obtain ⟨a, b, d, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hy
    rw [hdot, show ∑ u, algebraMap F E (x u) * uval u = 0 by simpa using hx 1 le_rfl (by decide),
      hx 2 (by decide) (by decide), hx 3 (by decide) (by decide)]; simp
  · have hmem (a b d : E) := hx _ ((mem_traceCode_cyclicCode123_iff hF hE).mpr ⟨a, b, d, rfl⟩)
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl <;> exact htr0 fun r ↦ by
      first | simpa [hdot, uval] using hmem r 0 0 | simpa [hdot, uval] using hmem 0 r 0 |
        simpa [hdot, uval] using hmem 0 0 r
theorem euclideanDual_unitCircleBCHCode_four_eq_traceCode
    {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    (unitCircleBCHCode hF hE hβ 4).euclideanDual = traceCode F (cyclicCode123 F E) := by
  rw [unitCircleBCHCode_four_eq_euclideanDual_traceCode hF hE hβ,
    Submodule.euclideanDual_euclideanDual]
/-! ### 4. Lemma 5.1 (``), Code Dimensions, and Repaired Converse -/
/-- Eq. `` (`main.tex`, line 781). -/
theorem unitVal_pow_three_mul_traceWord123 (a b c : E)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    (((u : Eˣ) : E)) ^ 3 * algebraMap F E (traceWord123 F a b c u) = c * (((u : Eˣ) : E)) ^ 6 +
      b * (((u : Eˣ) : E)) ^ 5 + a * (((u : Eˣ) : E)) ^ 4 + a ^ Fintype.card F *
      (((u : Eˣ) : E)) ^ 2 + b ^ Fintype.card F * ((u : Eˣ) : E) + c ^ Fintype.card F := by
  let z : E := uval u; let q := Fintype.card F
  have hz : z * z ^ q - 1 = 0 := sub_eq_zero.mpr (by rw [← pow_succ', unitVal_pow_eq_one])
  rw [traceWord123_apply, algebraMap_trace_eq_add_pow_card hF hE]; simp only [add_pow_card hF,
    mul_pow]; linear_combination (a ^ q * z ^ 2 + b ^ q * z * (z * z ^ q + 1) +
    c ^ q * (z ^ 2 * (z ^ q) ^ 2 + z * z ^ q + 1)) * hz
theorem mem_zeroSet_traceWord123_iff {a b c : E} {u : rootsOfUnity (Fintype.card F + 1) E} :
    u ∈ zeroSet (traceWord123 F a b c) ↔ c * (((u : Eˣ) : E)) ^ 6 + b * (((u : Eˣ) : E)) ^ 5 +
      a * (((u : Eˣ) : E)) ^ 4 + a ^ Fintype.card F * (((u : Eˣ) : E)) ^ 2 +
      b ^ Fintype.card F * ((u : Eˣ) : E) + c ^ Fintype.card F = 0 := by
  rw [mem_zeroSet_iff, ← (algebraMap F E).injective.eq_iff, map_zero, ← mul_eq_zero_iff_left
    (pow_ne_zero 3 (unitVal_ne_zero u)), unitVal_pow_three_mul_traceWord123 hF hE]
theorem card_zeroSet_traceWord123_le_four_of_eq_zero {a b : E} (hab : (a, b) ≠ (0, 0)) :
    #(zeroSet (traceWord123 F a b 0)) ≤ 4 := by
  let P : E[X] := C b * X ^ 4 + C a * X ^ 3 + C (a ^ Fintype.card F) * X + C (b ^ Fintype.card F)
  have hP0 : P ≠ 0 := fun h0 ↦ hab <| Prod.ext
    (by simpa [P, -map_pow, coeff_C] using congrArg (·.coeff 3) h0)
    (by simpa [P, -map_pow, coeff_C] using congrArg (·.coeff 4) h0)
  refine (card_zeroSet_le_natDegree hP0 fun u hu ↦ (mul_eq_zero.mp ?_).resolve_left
    (unitVal_ne_zero u)).trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ _ ↦ by
      simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      split_ifs <;> first | omega | simp)
  have hz := (mem_zeroSet_traceWord123_iff hF hE).mp hu; rw [zero_pow Fintype.card_ne_zero] at hz
  dsimp [P, uval]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; linear_combination hz
/-- Lemma 5.1 degree bound (``, `main.tex`, line 769). -/
theorem card_zeroSet_traceWord123_le_six {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0)) :
    #(zeroSet (traceWord123 F a b c)) ≤ 6 := by
  let P := tracePoly123 (Fintype.card F) a b c
  have hP0 : P ≠ 0 := fun h0 ↦ hne <| Prod.ext
    (by simpa [P, tracePoly123, -map_pow, coeff_C] using congrArg (·.coeff 4) h0) (Prod.ext
      (by simpa [P, tracePoly123, -map_pow, coeff_C] using congrArg (·.coeff 5) h0)
      (by simpa [P, tracePoly123, -map_pow, coeff_C] using congrArg (·.coeff 6) h0))
  exact (card_zeroSet_le_natDegree hP0 fun u hu ↦ by
    simpa [P, tracePoly123, uval] using (mem_zeroSet_traceWord123_iff hF hE).mp hu).trans
    (tracePoly123_natDegree_le _ a b c)
theorem traceWord123_ne_zero (hm : 4 ≤ m) {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0)) :
    traceWord123 F a b c ≠ 0 := fun h0 ↦ by
  have hle := card_zeroSet_traceWord123_le_six hF hE hne
  have hq16 : 16 ≤ Fintype.card F := hF ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [show zeroSet (traceWord123 F a b c) = Finset.univ by ext u; simp [h0], Finset.card_univ,
    card_rootsOfUnity_card_add_one hF hE] at hle; omega
end SharedFE
theorem card_sub_five_le_hammingNorm_traceWord123 [DecidableEq F] (hF : Fintype.card F = 2 ^ m)
    (hE : Fintype.card E = (2 ^ m) ^ 2) {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0)) :
    Fintype.card F - 5 ≤ hammingNorm (traceWord123 F a b c) := by
  have hle := card_zeroSet_traceWord123_le_six hF hE hne
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (UCircle F E)))
    (fun u ↦ traceWord123 F a b c u ≠ 0)
  rw [show (Finset.univ.filter fun u ↦ ¬ traceWord123 F a b c u ≠ 0) = zeroSet (traceWord123 F a
    b c) by ext u; simp, Finset.card_univ, card_rootsOfUnity_card_add_one hF hE] at hp
  change hammingNorm (traceWord123 F a b c) + #(zeroSet (traceWord123 F a b c)) = _ at hp; omega
omit [Fintype E] in
private lemma pow_card_mul_espEval_five (hF : Fintype.card F = 2 ^ m) {B : Finset (UCircle F E)}
    (hB5 : B.card = 5) (u_i : UCircle F E) (c : E)
    (hcq : c ^ Fintype.card F = c * (uval u_i * espEval 5 B)) {l : ℕ} (hl : l ≤ 5) (h1 : 1 ≤ l) :
    (c * (espEval l B + uval u_i * espEval (l - 1) B)) ^ Fintype.card F =
      c * (espEval (5 - (l - 1)) B + uval u_i * espEval (5 - l) B) := by
  have hαq : uval u_i * (uval u_i) ^ Fintype.card F = 1 := by rw [← pow_succ', unitVal_pow_eq_one]
  have hrec (k : ℕ) (hk : k ≤ 5) : espEval (5 - k) B = espEval 5 B * (espEval k B) ^ Fintype.card F
    := by simpa [hB5] using espEval_card_sub_eq_mul_pow hF (B := B) (l := k) (by omega)
  rw [mul_pow, add_pow_card hF, mul_pow, hcq, hrec l hl, hrec (l - 1) (by omega)]
  linear_combination c * espEval 5 B * (espEval (l - 1) B) ^ Fintype.card F * hαq
section SharedFE2
variable (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
include hF hE
/-- $F$-linear isomorphism $E^3 \simeq_F \mathrm{Tr}_{q^2/q}(\mathcal{C}_{\{1,2,3\}})$. -/
noncomputable def traceWord123LinearEquiv (hm : 4 ≤ m) :
    (E × E × E) ≃ₗ[F] traceCode F (cyclicCode123 F E) :=
  let φ : (E × E × E) →ₗ[F] (UCircle F E → F) :=
    { toFun := fun p ↦ traceWord123 F p.1 p.2.1 p.2.2,
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [traceWord123_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← map_add]
        congr 1; ring,
      map_smul' := fun r p ↦ funext fun u ↦ by
        rw [traceWord123_apply, Pi.smul_apply, traceWord123_apply, ← LinearMap.map_smul]; congr 1
        simp [Algebra.smul_def]; ring }
  (LinearEquiv.ofInjective φ <| (injective_iff_map_eq_zero _).mpr fun _ hp ↦
    not_not.mp fun h0 ↦ traceWord123_ne_zero hF hE hm h0 hp).trans <| LinearEquiv.ofEq _ _ <| by
    ext x; simp [φ, mem_traceCode_cyclicCode123_iff hF hE, eq_comm]
theorem finrank_traceCode_cyclicCode123 (hm : 4 ≤ m) :
    Module.finrank F (traceCode F (cyclicCode123 F E)) = 6 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [← (traceWord123LinearEquiv hF hE hm).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    finrank_quad_ext hF hE]
theorem finrank_unitCircleBCHCode_four (hm : 4 ≤ m) {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    Module.finrank F (unitCircleBCHCode hF hE hβ 4) = Fintype.card F - 5 := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (traceCode F (cyclicCode123 F E))
  rw [← unitCircleBCHCode_four_eq_euclideanDual_traceCode hF hE hβ,
    finrank_traceCode_cyclicCode123 hF hE hm, card_rootsOfUnity_card_add_one hF hE] at hsum; omega
theorem finrank_narrowSenseBCHCode_four (hm : 4 ≤ m) {β : rootsOfUnity (Fintype.card F + 1) E}
    (hβ : IsPrimitiveRoot (((β : Eˣ) : E)) (Fintype.card F + 1)) :
    Module.finrank F (narrowSenseCyclicBCHCode F (Fintype.card F + 1) (((β : Eˣ) : E)) 4) =
      Fintype.card F - 5 := by
  rw [← finrank_unitCircleBCHCode_four hF hE hm hβ, unitCircleBCHCode_def,
    LinearEquiv.finrank_map_eq]
omit hF in
private lemma c_pow_card_of_div_sqrt {w : E} (hw0 : w ≠ 0) (hw1 : w ^ (Fintype.card F + 1) = 1)
    (τ : F) : (algebraMap F E τ / charTwoSqrt123 w) ^ Fintype.card F =
      (algebraMap F E τ / charTwoSqrt123 w) * w := by
  have hs0 := charTwoSqrt123_ne_zero hE hw0
  have hs1 : charTwoSqrt123 w * (charTwoSqrt123 w) ^ Fintype.card F = 1 := by
    rw [← pow_succ', charTwoSqrt123_pow_eq_one hE hw1]
  rw [div_pow, ← map_pow, FiniteField.pow_card, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ hs0) hs0]
  linear_combination algebraMap F E τ * (charTwoSqrt123 w ^ Fintype.card F *
    (charTwoSqrt123_sq hE w) - charTwoSqrt123 w * hs1)
omit hF in
private lemma exists_tau_of_pow_card_eq_mul {c w : E} (hc : c ≠ 0) (hw0 : w ≠ 0)
    (hw1 : w ^ (Fintype.card F + 1) = 1) (hcq : c ^ Fintype.card F = c * w) :
    ∃ τ : F, τ ≠ 0 ∧ c = algebraMap F E τ / charTwoSqrt123 w := by
  have hs0 := charTwoSqrt123_ne_zero hE hw0
  have h1 : charTwoSqrt123 w * (charTwoSqrt123 w) ^ Fintype.card F = 1 := by
    rw [← pow_succ', charTwoSqrt123_pow_eq_one hE hw1]
  obtain ⟨τ, hτ⟩ := (mem_range_algebraMap_iff_pow_card_eq (c * charTwoSqrt123 w)).mpr <| by
    rw [mul_pow, hcq, mul_assoc]; conv_lhs => arg 2; arg 1; rw [← charTwoSqrt123_sq hE w, sq]
    rw [mul_assoc, h1, mul_one]
  exact ⟨τ, fun h0 ↦ mul_ne_zero hc hs0 (by rw [← hτ, h0, map_zero]), (eq_div_iff hs0).mpr hτ.symm⟩
private lemma cofactor_tracePoly123_coeff {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0))
    (h5 : 5 ≤ #(zeroSet (traceWord123 F a b c))) :
    let B := zeroSet (traceWord123 F a b c); c ≠ 0 ∧ ∃ R : E[X], R.natDegree = 6 - B.card ∧
      R.leadingCoeff = c ∧ tracePoly123 (Fintype.card F) a b c = unitBlockPoly B * R := by
  classical have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hc0 : c ≠ 0 := fun hc ↦ by
    subst hc; have := card_zeroSet_traceWord123_le_four_of_eq_zero hF hE
      (fun h ↦ hne (by simpa [Prod.ext_iff] using h)); omega
  let B := zeroSet (traceWord123 F a b c); let P := tracePoly123 (Fintype.card F) a b c
  have hcP : P.coeff 6 = c := by simp [P, tracePoly123, -map_pow]
  have hP0 : P ≠ 0 := fun h0 ↦ hc0 (by simpa [h0] using hcP.symm)
  obtain ⟨R, hPR⟩ : unitBlockPoly B ∣ P := by
    rw [unitBlockPoly, Finset.prod_eq_multiset_prod]
    simpa [CharTwo.sub_eq_add, Multiset.map_map, Function.comp_def] using
      (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 (B.val.map uval)).mpr <|
      (Multiset.le_iff_subset (B.nodup.map unitVal_injective)).mpr fun x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx; exact (Polynomial.mem_roots hP0).mpr <| by
          simpa [P, tracePoly123, uval] using (mem_zeroSet_traceWord123_iff hF hE).mp hu
  change P = unitBlockPoly B * R at hPR
  have hdegP : P.natDegree = 6 := le_antisymm (tracePoly123_natDegree_le _ a b c)
    (Polynomial.le_natDegree_of_ne_zero (hcP.symm ▸ hc0))
  have hmon : (unitBlockPoly B).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _
  have hdeg := Polynomial.natDegree_mul hmon.ne_zero (right_ne_zero_of_mul (hPR ▸ hP0))
  have hdp : (unitBlockPoly B).natDegree = B.card := by
    rw [unitBlockPoly, Polynomial.natDegree_prod _ _ fun _ _ ↦ X_add_C_ne_zero _]; simp
  rw [← hPR, hdegP, hdp] at hdeg; have hlc := congrArg Polynomial.leadingCoeff hPR
  rw [Polynomial.leadingCoeff, hdegP, hcP, Polynomial.leadingCoeff_mul, hmon.leadingCoeff,
    one_mul] at hlc
  exact ⟨hc0, R, by change R.natDegree = 6 - B.card; omega, hlc.symm, hPR⟩
theorem zeroSet_traceWord123_eq_of_mem_espBlocks_six
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    (hB : B ∈ espBlocks F (E := E) 6 3) {τ : F} (hτ : τ ≠ 0) :
    let s := charTwoSqrt123 (espEval 6 B)
    zeroSet (traceWord123 F (algebraMap F E τ * espEval 2 B / s)
      (algebraMap F E τ * espEval 1 B / s) (algebraMap F E τ / s)) = B := by
  dsimp only; have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  obtain ⟨hB6, hB3⟩ := mem_espBlocks_iff.mp hB
  let c := algebraMap F E τ / charTwoSqrt123 (espEval 6 B)
  have hc0 : c ≠ 0 := div_ne_zero ((_root_.map_ne_zero (algebraMap F E)).mpr hτ)
    (charTwoSqrt123_ne_zero hE (hB6 ▸ espEval_card_ne_zero B))
  have hcq := c_pow_card_of_div_sqrt hE (hB6 ▸ espEval_card_ne_zero B)
    (hB6 ▸ espEval_card_pow_eq_one B) τ
  have hrec (l : ℕ) (hl : l ≤ 6) : (c * espEval l B) ^ Fintype.card F = c * espEval (6 - l) B := by
    have hr := espEval_card_sub_eq_mul_pow hF (B := B) (l := l) (hB6 ▸ hl)
    rw [hB6] at hr; rw [mul_pow, hcq, mul_assoc, ← hr]
  ext u; rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div, mem_zeroSet_traceWord123_iff hF hE,
    hrec 2 (by decide), hrec 1 (by decide), hcq]
  have hp := prod_add_eq_sum_espEval (uval u) B; rw [hB6] at hp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, espEval_zero, hB3] at hp
  rw [show c * (uval u) ^ 6 + c * espEval 1 B * (uval u) ^ 5 + c * espEval 2 B * (uval u) ^ 4 +
    c * espEval (6 - 2) B * (uval u) ^ 2 + c * espEval (6 - 1) B * uval u + c * espEval 6 B =
    c * ∏ v ∈ B, (uval u + uval v) by rw [hp]; ring, mul_eq_zero, or_iff_right hc0,
    Finset.prod_eq_zero_iff]
  simp only [uval, CharTwo.add_eq_zero, unitVal_eq_iff, exists_eq_right']
/-- **Lemma 5.1(1)** (``, `main.tex`, line 771). -/
theorem card_zeroSet_traceWord123_eq_six_iff {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0)) :
    #(zeroSet (traceWord123 F a b c)) = 6 ↔ ∃ B ∈ espBlocks F (E := E) 6 3, ∃ τ : F, τ ≠ 0 ∧
      a = algebraMap F E τ * espEval 2 B / charTwoSqrt123 (espEval 6 B) ∧
      b = algebraMap F E τ * espEval 1 B / charTwoSqrt123 (espEval 6 B) ∧
      c = algebraMap F E τ / charTwoSqrt123 (espEval 6 B) := by
  refine ⟨fun hcard ↦ ?_, fun ⟨B, hB, τ, hτ0, ha, hb, hc⟩ ↦ ?_⟩
  · obtain ⟨hc0, R, hdegR, hlc, hPR⟩ := cofactor_tracePoly123_coeff hF hE hne (by omega)
    let B := zeroSet (traceWord123 F a b c); have hBc : B.card = 6 := hcard; rw [hBc] at hdegR
    have hP_eq : tracePoly123 (Fintype.card F) a b c = C c * unitBlockPoly B := by
      rw [hPR, Polynomial.eq_C_of_natDegree_eq_zero hdegR,
        show R.coeff 0 = c by simpa [Polynomial.leadingCoeff, hdegR] using hlc, mul_comm]
    have hcf (k : ℕ) (hk : k ≤ 6) : (tracePoly123 (Fintype.card F) a b c).coeff k =
        c * espEval (6 - k) B := by
      rw [hP_eq, Polynomial.coeff_C_mul, unitBlockPoly_coeff B (hBc ▸ hk), hBc]
    obtain ⟨τ, hτ0, hc_eq⟩ := exists_tau_of_pow_card_eq_mul hE hc0 (hBc ▸ espEval_card_ne_zero B)
      (hBc ▸ espEval_card_pow_eq_one B)
      (by simpa [tracePoly123, -map_pow, -espEval_card, coeff_C] using hcf 0 (by decide))
    refine ⟨B, mem_espBlocks_iff.mpr ⟨hBc, (mul_eq_zero.mp (by simpa [tracePoly123, -map_pow,
      coeff_C] using (hcf 3 (by decide)).symm)).resolve_left hc0⟩, τ, hτ0, ?_, ?_, hc_eq⟩ <;>
      [rw [← div_mul_eq_mul_div, ← hc_eq]; rw [← div_mul_eq_mul_div, ← hc_eq]]
    · simpa [tracePoly123, -map_pow, coeff_C] using hcf 4 (by decide)
    · simpa [tracePoly123, -map_pow, coeff_C] using hcf 5 (by decide)
  · subst ha hb hc; rw [zeroSet_traceWord123_eq_of_mem_espBlocks_six hF hE hB hτ0]
    exact (mem_espBlocks_iff.mp hB).1
theorem unitVal_pow_three_mul_traceWord123_of_card_five
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB5 : B.card = 5)
    (u_i : rootsOfUnity (Fintype.card F + 1) E) (τ : F)
    (u : rootsOfUnity (Fintype.card F + 1) E) :
    let s := charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B); let c := algebraMap F E τ / s
    (((u : Eˣ) : E)) ^ 3 * algebraMap F E (traceWord123 F
        (algebraMap F E τ * (espEval 2 B + ((u_i : Eˣ) : E) * espEval 1 B) / s)
        (algebraMap F E τ * (espEval 1 B + ((u_i : Eˣ) : E)) / s) c u) =
      c * (((u : Eˣ) : E) + ((u_i : Eˣ) : E)) *
          (∏ v ∈ B, (((u : Eˣ) : E) + ((v : Eˣ) : E))) +
        c * espShiftEval 3 B (((u_i : Eˣ) : E)) * (((u : Eˣ) : E)) ^ 3 := by
  dsimp only; have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  let α := uval u_i; let e5 := espEval 5 B; let c := algebraMap F E τ / charTwoSqrt123 (α * e5)
  have hcq := c_pow_card_of_div_sqrt hE (mul_ne_zero (unitVal_ne_zero u_i)
    (hB5 ▸ espEval_card_ne_zero B)) (by rw [mul_pow, unitVal_pow_eq_one, one_mul,
      show e5 ^ (Fintype.card F + 1) = 1 by simpa [e5, hB5] using espEval_card_pow_eq_one B]) τ
  have hbq : (c * (espEval 1 B + α)) ^ Fintype.card F = c * (e5 + α * espEval 4 B) := by
    simpa [espEval_zero] using pow_card_mul_espEval_five hF hB5 u_i c hcq (l := 1) (by decide)
      (by decide)
  have haq := pow_card_mul_espEval_five hF hB5 u_i c hcq (l := 2) (by decide) (by decide)
  rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div, unitVal_pow_three_mul_traceWord123 hF hE]
  change _ * (uval u) ^ 6 + _ * (uval u) ^ 5 + _ * (uval u) ^ 4 + _ ^ _ * (uval u) ^ 2 +
    _ ^ _ * uval u + _ ^ _ = _
  rw [haq, hbq, hcq, espShiftEval_three_of_card_five_eq hB5]
  have hp := prod_add_eq_sum_espEval (uval u) B; rw [hB5] at hp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, espEval_zero] at hp
  rw [show ∏ v ∈ B, (uval u + uval v) = _ from hp]; dsimp [α, e5, uval]
  linear_combination c * (espEval 3 B + ((u_i : Eˣ) : E) * espEval 2 B) *
    (((u : Eˣ) : E)) ^ 3 * (-(CharP.cast_eq_zero E 2))
theorem zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB5 : B.card = 5)
    {u_i : rootsOfUnity (Fintype.card F + 1) E} (hui : u_i ∈ B)
    (hshift : espShiftEval 3 B (((u_i : Eˣ) : E)) = 0) {τ : F} (hτ : τ ≠ 0) :
    let s := charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B)
    zeroSet (traceWord123 F
      (algebraMap F E τ * (espEval 2 B + ((u_i : Eˣ) : E) * espEval 1 B) / s)
      (algebraMap F E τ * (espEval 1 B + ((u_i : Eˣ) : E)) / s)
      (algebraMap F E τ / s)) = B := by
  dsimp only; have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  have hc0 : algebraMap F E τ / charTwoSqrt123 (uval u_i * espEval 5 B) ≠ 0 := div_ne_zero
    ((_root_.map_ne_zero (algebraMap F E)).mpr hτ) (charTwoSqrt123_ne_zero hE
      (mul_ne_zero (unitVal_ne_zero u_i) (hB5 ▸ espEval_card_ne_zero B)))
  ext u; rw [mem_zeroSet_iff, ← (algebraMap F E).injective.eq_iff, map_zero,
    ← mul_eq_zero_iff_left (pow_ne_zero 3 (unitVal_ne_zero u)),
    unitVal_pow_three_mul_traceWord123_of_card_five hF hE hB5 u_i τ u, hshift]
  simp only [mul_zero, zero_mul, add_zero, mul_eq_zero, hc0, false_or, Finset.prod_eq_zero_iff,
    CharTwo.add_eq_zero, unitVal_eq_iff, exists_eq_right']
  exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hui) id, Or.inr⟩
/-- **Lemma 5.1(2), repaired** (``, `main.tex`, lines 773–774, 787–791). -/
theorem card_zeroSet_traceWord123_eq_five_iff {a b c : E} (hne : (a, b, c) ≠ (0, 0, 0)) :
    #(zeroSet (traceWord123 F a b c)) = 5 ↔ ∃ B ∈ espBBlocks F (E := E) 5 3, ∃ u_i ∈ B,
      espShiftEval 3 B (((u_i : Eˣ) : E)) = 0 ∧ ∃ τ : F, τ ≠ 0 ∧
        a = algebraMap F E τ * (espEval 2 B + ((u_i : Eˣ) : E) * espEval 1 B) /
              charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B) ∧
        b = algebraMap F E τ * (espEval 1 B + ((u_i : Eˣ) : E)) /
              charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B) ∧
        c = algebraMap F E τ / charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B) := by
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  refine ⟨fun hcard ↦ ?_, fun ⟨B, hB, u_i, hui, hshift, τ, hτ0, ha, hb, hc⟩ ↦ ?_⟩
  · obtain ⟨hc0, R, hdegR, hlc, hPR⟩ := cofactor_tracePoly123_coeff hF hE hne (by omega)
    let B := zeroSet (traceWord123 F a b c); have hBc : B.card = 5 := hcard; rw [hBc] at hdegR
    let P := tracePoly123 (Fintype.card F) a b c; let α := R.coeff 0 / c
    have hP_eq : P = C c * ((X + C α) * unitBlockPoly B) := by
      change P = unitBlockPoly B * R at hPR; rw [Polynomial.leadingCoeff, hdegR] at hlc
      rw [hPR, Polynomial.eq_X_add_C_of_natDegree_le_one hdegR.le, hlc,
        show C (R.coeff 0) = C c * C α by rw [← map_mul, mul_div_cancel₀ _ hc0]]; ring
    have hcq : c ^ Fintype.card F = c * (α * espEval 5 B) := by
      simpa [P, tracePoly123, -map_pow, -espEval_card, coeff_C, Polynomial.mul_coeff_zero,
        unitBlockPoly_coeff B (by omega : 0 ≤ B.card), hBc] using congrArg (·.coeff 0) hP_eq
    have hw0 : α * espEval 5 B ≠ 0 := right_ne_zero_of_mul (hcq ▸ pow_ne_zero _ hc0)
    have hw1 : (α * espEval 5 B) ^ (Fintype.card F + 1) = 1 := mul_left_cancel₀ (pow_ne_zero _ hc0)
      <| by rw [← mul_pow, ← hcq, ← pow_mul, mul_add, mul_one, pow_add, pow_mul,
        pow_sq_card_eq_self hF hE, ← pow_succ', mul_one]
    have hα1 : α ^ (Fintype.card F + 1) = 1 := by
      rw [mul_pow, ← hBc, espEval_card_pow_eq_one B, mul_one] at hw1; exact hw1
    obtain ⟨u_i, hui_val⟩ := exists_rootsOfUnity_iff.mpr ⟨left_ne_zero_of_mul hw0, hα1⟩
    have hui_mem : u_i ∈ B := (mem_zeroSet_traceWord123_iff hF hE).mpr <| by
      simpa [P, tracePoly123, hui_val, CharTwo.add_self_eq_zero] using congrArg (eval α) hP_eq
    have hcs (j : ℕ) (hj : j + 1 ≤ 5) : P.coeff (j + 1) = c * (espEval (5 - j) B + α *
        espEval (5 - (j + 1)) B) := by rw [hP_eq, Polynomial.coeff_C_mul, add_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      unitBlockPoly_coeff B (by omega), unitBlockPoly_coeff B (by omega), hBc]
    have hshift : espShiftEval 3 B α = 0 := by rw [espShiftEval_three_of_card_five_eq hBc]; exact
      (mul_eq_zero.mp (by simpa [P, tracePoly123, -map_pow, coeff_C] using
        (hcs 2 (by decide)).symm)).resolve_left hc0
    obtain ⟨τ, hτ0, hc_eq⟩ := exists_tau_of_pow_card_eq_mul hE hc0 hw0 hw1 hcq
    rw [← hui_val] at hshift hc_eq; refine ⟨B, mem_espBBlocks_iff.mpr ⟨hBc, u_i, hui_mem, hshift⟩,
      u_i, hui_mem, hshift, τ, hτ0, ?_, ?_, hc_eq⟩ <;> [rw [← div_mul_eq_mul_div, ← hc_eq,
        hui_val]; rw [← div_mul_eq_mul_div, ← hc_eq, hui_val]]
    · simpa [P, tracePoly123, -map_pow, coeff_C] using hcs 3 (by decide)
    · simpa [P, tracePoly123, -map_pow, coeff_C, espEval_zero] using hcs 4 (by decide)
  · subst ha hb hc; have hB5 := (mem_espBBlocks_iff.mp hB).1
    rw [zeroSet_traceWord123_eq_of_espShiftEval_three_eq_zero hF hE hB5 hui hshift hτ0]; exact hB5
end SharedFE2
/-! ### 5. $\mathrm{Stab}_{U_{q+1}}$-Invariance and Support $3$-Designs (Theorem 5.8) -/
omit [Fintype E] in
theorem traceWord123_stabRot_smul (a b d : E) (u₀ u : rootsOfUnity (Fintype.card F + 1) E) :
    traceWord123 F a b d (stabRot u₀ • u) = traceWord123 F (a * ((u₀ : Eˣ) : E))
      (b * (((u₀ : Eˣ) : E)) ^ 2) (d * (((u₀ : Eˣ) : E)) ^ 3) u := by
  simp only [stabRot_smul, traceWord123_apply, Subgroup.coe_mul, Units.val_mul]; congr 1; ring
section SharedFE3
variable (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2)
include hF hE
theorem traceWord123_stabInv_smul (a b d : E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    traceWord123 F a b d ((stabInv : stabUnitCircle F E) • u) =
      traceWord123 F (a ^ Fintype.card F) (b ^ Fintype.card F) (d ^ Fintype.card F) u := by
  rw [stabInv_smul, traceWord123_apply, show (((u⁻¹ : UCircle F E) : Eˣ) : E) = (uval u) ^
    Fintype.card F by simp [uval, unitVal_pow_card_eq_inv], traceWord123_apply,
    ← trace_pow_card_eq hF hE]; congr 1; simp only [add_pow_card hF, mul_pow,
    pow_sq_card_eq_self hF hE, pow_right_comm _ _ (Fintype.card F)]
/-- Möbius identity Eqs. ``–`` (`main.tex`:862–924, $d^q c^6$ in $d'$). -/
theorem algebraMap_traceWord123_stabMobius_smul {c : E} (hc0 : c ≠ 0)
    (hc1 : c ^ (Fintype.card F + 1) ≠ 1) (a b d : E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    let q := Fintype.card F; let A := c * ((u : Eˣ) : E) + 1
    let a' := a + b * c ^ q + d * c ^ (2 * q) +
      a ^ q * c ^ (2 * q + 4) + b ^ q * c ^ (q + 4) + d ^ q * c ^ 4
    let b' := b * (c ^ (q + 1) + 1) + b ^ q * (c ^ 4 + c ^ (q + 5))
    let d' := a * c ^ 2 + b * c + d + a ^ q * c ^ 4 + b ^ q * c ^ 5 + d ^ q * c ^ 6
    A ^ 3 * (A ^ q) ^ 3 * algebraMap F E (traceWord123 F a b d (stabMobius hF hE hc0 hc1 • u)) =
      algebraMap F E (traceWord123 F a' b' d' u) := by
  dsimp only; have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  let q := Fintype.card F; let w : E := uval u; let k : E := c ^ q; let A := c * w + 1
  have hA : A ≠ 0 := stabMobius_denom_ne_zero hF hE hc0 hc1 u
  have hwwq : w * w ^ q = 1 := by dsimp [w, q, uval]; rw [← pow_succ', unitVal_pow_eq_one]
  have hwAq : w * A ^ q = w + k := by
    dsimp [A, k]; rw [add_pow_card hF, mul_pow, one_pow]; linear_combination k * hwwq
  have hwBq : w * (w + k) ^ q = A := by
    dsimp [A, k]; rw [add_pow_card hF, pow_sq_card_eq_self hF hE]; linear_combination hwwq
  let N := a * (w + k) * A ^ 2 + b * (w + k) ^ 2 * A + d * (w + k) ^ 3
  have hlhs : w ^ 3 * (A ^ 3 * (A ^ q) ^ 3 * algebraMap F E (traceWord123 F a b d
      (stabMobius hF hE hc0 hc1 • u))) = N * (w * A ^ q) ^ 3 + (w ^ 3 * N ^ q) * A ^ 3 := by
    rw [traceWord123_apply, coe_stabMobius_smul, algebraMap_trace_eq_add_pow_card hF hE,
      show a * ((w + k) / A) + b * ((w + k) / A) ^ 2 + d * ((w + k) / A) ^ 3 = N / A ^ 3 by
        dsimp [N]; field_simp [hA], div_pow, pow_right_comm A 3 q]
    change w ^ 3 * (A ^ 3 * (A ^ q) ^ 3 * (N / A ^ 3 + N ^ q / (A ^ q) ^ 3)) = _
    field_simp [pow_ne_zero 3 hA, pow_ne_zero 3 (pow_ne_zero q hA)]
  have hNq : w ^ 3 * N ^ q = a ^ q * (w + k) ^ 2 * A + b ^ q * (w + k) * A ^ 2 + d ^ q * A ^ 3 :=
  by
    dsimp only [N, q] at hwAq hwBq ⊢; rw [add_pow_card hF, add_pow_card hF]
    simp only [mul_pow, pow_right_comm _ 2 (Fintype.card F), pow_right_comm _ 3 (Fintype.card F)]
    rw [show w ^ 3 * (a ^ q * (w + k) ^ Fintype.card F * (A ^ Fintype.card F) ^ 2 +
      b ^ q * ((w + k) ^ Fintype.card F) ^ 2 * A ^ Fintype.card F +
      d ^ q * ((w + k) ^ Fintype.card F) ^ 3) = a ^ q * (w * (w + k) ^ Fintype.card F) *
        (w * A ^ Fintype.card F) ^ 2 + b ^ q * (w * (w + k) ^ Fintype.card F) ^ 2 *
        (w * A ^ Fintype.card F) + d ^ q * (w * (w + k) ^ Fintype.card F) ^ 3 by ring,
      hwAq, hwBq]; ring
  apply mul_left_cancel₀ (pow_ne_zero 3 (unitVal_ne_zero u))
  change w ^ 3 * (A ^ 3 * (A ^ q) ^ 3 * algebraMap F E _) = w ^ 3 * algebraMap F E _
  rw [hlhs, hwAq, hNq, unitVal_pow_three_mul_traceWord123 hF hE]
  have hc2q : c ^ (2 * q) = k ^ 2 := by dsimp [k]; rw [mul_comm, pow_mul]
  rw [hc2q, show c ^ (2 * q + 4) = k ^ 2 * c ^ 4 by rw [pow_add, hc2q], pow_add c q 4,
    pow_succ c q, pow_add c q 5, show N = _ from rfl, show A = _ from rfl,
    mobius_char2_expand a b d (a ^ q) (b ^ q) (d ^ q) c k w]
  have hkq : k ^ Fintype.card F = c := pow_sq_card_eq_self hF hE c
  have hadd := add_pow_card (F := F) (E := E) hF; simp only [q, k] at hkq ⊢
  simp only [hadd, mul_pow, one_pow, pow_sq_card_eq_self hF hE,
    pow_right_comm _ _ (Fintype.card F)]; ring
theorem traceWord123_stabMobius_smul_eq_zero_iff {c : E} (hc0 : c ≠ 0)
    (hc1 : c ^ (Fintype.card F + 1) ≠ 1) (a b d : E) (u : rootsOfUnity (Fintype.card F + 1) E) :
    let q := Fintype.card F
    let a' := a + b * c ^ q + d * c ^ (2 * q) +
      a ^ q * c ^ (2 * q + 4) + b ^ q * c ^ (q + 4) + d ^ q * c ^ 4
    let b' := b * (c ^ (q + 1) + 1) + b ^ q * (c ^ 4 + c ^ (q + 5))
    let d' := a * c ^ 2 + b * c + d + a ^ q * c ^ 4 + b ^ q * c ^ 5 + d ^ q * c ^ 6
    traceWord123 F a b d (stabMobius hF hE hc0 hc1 • u) = 0 ↔ traceWord123 F a' b' d' u = 0 := by
  dsimp only; have hA : c * uval u + 1 ≠ 0 := stabMobius_denom_ne_zero hF hE hc0 hc1 u
  rw [← (algebraMap F E).injective.eq_iff, map_zero, ← mul_eq_zero_iff_left (mul_ne_zero
    (pow_ne_zero 3 hA) (pow_ne_zero 3 (pow_ne_zero _ hA))), algebraMap_traceWord123_stabMobius_smul
    hF hE hc0 hc1, ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
end SharedFE3
/-- **Theorem 5.8, part 1** (``, `main.tex`, line 852). -/
theorem mem_weightSupportBlocks_traceCode_cyclicCode123_image_smul
    [DecidableEq (rootsOfUnity (Fintype.card F + 1) E)]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) {k : ℕ}
    (g : stabUnitCircle F E) {B : Finset (rootsOfUnity (Fintype.card F + 1) E)}
    (hB : B ∈ weightSupportBlocks (traceCode F (cyclicCode123 F E) :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)) k) : B.image (g • ·) ∈ weightSupportBlocks
      (traceCode F (cyclicCode123 F E) : Set (rootsOfUnity (Fintype.card F + 1) E → F)) k := by
  let S := weightSupportBlocks (traceCode F (cyclicCode123 F E) : Set (UCircle F E → F)) k
  have hgen {x : stabUnitCircle F E} (hx : x ∈ stabGenerators hF hE) :
      ∀ D ∈ S, D.image (x⁻¹ • ·) ∈ S := fun D hD ↦ by
    obtain ⟨hDc, _, hwC, hs⟩ := mem_weightSupportBlocks_iff.mp hD
    obtain ⟨a, b, d, rfl⟩ := (mem_traceCode_cyclicCode123_iff hF hE).mp hwC
    obtain ⟨a', b', d', hi⟩ : ∃ a' b' d' : E, ∀ u, traceWord123 F a b d (x • u) = 0 ↔
        traceWord123 F a' b' d' u = 0 := by
      rcases (mem_stabGenerators_iff hF hE).mp hx with ⟨u₀, rfl⟩ | rfl | ⟨c, hc0, hc1, rfl⟩
      · exact ⟨_, _, _, fun u ↦ by rw [traceWord123_stabRot_smul]⟩
      · exact ⟨_, _, _, fun u ↦ by rw [traceWord123_stabInv_smul hF hE]⟩
      · exact ⟨_, _, _, fun u ↦ traceWord123_stabMobius_smul_eq_zero_iff hF hE hc0 hc1 a b d u⟩
    refine mem_weightSupportBlocks_iff.mpr ⟨by rw [Finset.card_image_of_injective D
      (MulAction.injective x⁻¹), hDc], traceWord123 F a' b' d', (mem_traceCode_cyclicCode123_iff
        hF hE).mpr ⟨a', b', d', rfl⟩, fun u ↦ Finset.mem_image.trans ⟨fun ⟨v, hv, h⟩ ↦ h ▸
      mt (hi (x⁻¹ • v)).mpr (by simpa [smul_inv_smul] using (hs v).mp hv),
      fun hu ↦ ⟨x • u, (hs (x • u)).mpr (mt (hi u).mp hu), inv_smul_smul x u⟩⟩⟩
  have hcl : ∀ y ∈ Subgroup.closure (stabGenerators hF hE), ∀ D ∈ S, D.image (y⁻¹ • ·) ∈ S :=
    fun _ hy ↦ Subgroup.closure_induction (fun _ hx ↦ hgen hx) (fun _ hD ↦ by simpa using hD)
      (fun _ _ _ _ hx₁ hx₂ D hD ↦ by
        simpa [mul_inv_rev, Finset.image_image, Function.comp_def, mul_smul] using hx₂ _ (hx₁ D hD))
      (fun x _ hx D hD ↦ by
        have hsurj : S.image (fun A ↦ A.image (x⁻¹ • ·)) = S := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hx) (Finset.card_image_of_injective S fun _ _ h ↦ by
            simpa [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id'] using
              congrArg (·.image (x • ·)) h).ge
        obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp (hsurj ▸ hD)
        simpa [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id'] using hAS) hy
  simpa using hcl g⁻¹ (by rw [closure_stabGenerators_eq_top hF hE]; trivial) B hB
/-- **Theorem 5.8, explicit $\lambda$** (``, `main.tex`, line 853). -/
theorem supportsTDesign_traceCode_cyclicCode123 [DecidableEq F]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) {k : ℕ} (hk : 3 ≤ k)
    (hw : 0 < (traceCode F (cyclicCode123 F E) :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).weightDistribution k) :
    let C : Set (rootsOfUnity (Fintype.card F + 1) E → F) := traceCode F (cyclicCode123 F E)
    SupportsTDesign C 3 (Fintype.card F + 1) k
      (#(weightSupportBlocks C k) * k.choose 3 / (Fintype.card F + 1).choose 3) := by
  classical dsimp only; let _ : DecidableEq (UCircle F E) := Classical.decEq _
  have h := supportsTDesign_of_mulAction_homogeneous_of_pos_weightDistribution
    (G := stabUnitCircle F E) (Set.toFinite _) hk hw (fun g _ hB ↦
      mem_weightSupportBlocks_traceCode_cyclicCode123_image_smul hF hE g hB) fun S₁ S₂ hS₁ hS₂ ↦ by
      obtain ⟨g, hg⟩ := exists_stabUnitCircle_image_eq_of_card_three hF hE hS₁ hS₂
      exact ⟨g, by convert hg⟩
  rwa [card_rootsOfUnity_card_add_one hF hE] at h
/-- **Theorem 5.8** (``, `main.tex`, lines 851–853). -/
theorem exists_supportsTDesign_traceCode_cyclicCode123 [DecidableEq F]
    (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) {k : ℕ} (hk : 3 ≤ k)
    (hw : 0 < (traceCode F (cyclicCode123 F E) :
      Set (rootsOfUnity (Fintype.card F + 1) E → F)).weightDistribution k) : ∃ l : ℕ,
    SupportsTDesign (traceCode F (cyclicCode123 F E) : Set (rootsOfUnity (Fintype.card F + 1) E →
      F)) 3 (Fintype.card F + 1) k l := ⟨_, supportsTDesign_traceCode_cyclicCode123 hF hE hk hw⟩
end QuadTraceAndDualityBody
/-! ### 6. Erratum 3 Counterexample to the Unguarded Converse of Lemma 5.1(2) -/
/-- **Erratum 3 counterexample** (``, `main.tex`, lines 773–774, 790) at $m = 5$. -/
theorem lemma5_1_part2_erratum_counterexample :
    ∃ (F E : Type) (_ : Field F) (_ : Fintype F) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card F = 2 ^ 5 ∧ Fintype.card E = (2 ^ 5) ^ 2 ∧ ∃ B ∈ espBBlocks F (E := E) 5 3,
      ∃ u_i ∈ B, ∃ τ : F, τ ≠ 0 ∧ let s := charTwoSqrt123 (((u_i : Eˣ) : E) * espEval 5 B)
        let a := algebraMap F E τ * (espEval 2 B + ((u_i : Eˣ) : E) * espEval 1 B) / s
        let b := algebraMap F E τ * (espEval 1 B + ((u_i : Eˣ) : E)) / s
        let c := algebraMap F E τ / s
        (a, b, c) ≠ (0, 0, 0) ∧ #(zeroSet (traceWord123 F a b c)) ≠ 5 := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 10; let _ : Fintype E := Fintype.ofFinite E
  have hE : Fintype.card E = (2 ^ 5) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 10 (by decide)]; decide
  let F := IntermediateField.fixedField
    (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) E ^ 5))
  let _ : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 ^ 5 := by
    have _ : FiniteDimensional F E := Module.Finite.of_finite
    have h := Module.natCard_eq_pow_finrank (K := F) (V := E)
    have hfd : Module.finrank F E = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_pow,
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank 2 (by decide)]; decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hE, hfd] at h
    nlinarith [Fintype.card_pos (α := F), show 2 ^ 5 * 2 ^ 5 = Fintype.card F ^ 2 by
      rw [← pow_add, ← h]; decide]
  have _ : CharP E 2 := charP_two_ext_of_card_eq_two_pow hF
  let _ : DecidableEq (UCircle F E) := Classical.decEq _
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_card_add_one hF hE
  let z : E := uval β; let y : E := z⁻¹; have hzy : z * y = 1 := mul_inv_cancel₀ (unitVal_ne_zero β)
  have hβ33 : IsPrimitiveRoot z 33 := (show Fintype.card F + 1 = 33 by rw [hF]; decide) ▸ hβ
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2; let idx : List ℕ := [0, 11, 22, 1, 32]
  have hdn : (idx.map (β ^ ·)).Nodup := (by decide : idx.Nodup).map_on fun i hi j hj e ↦
    by_contra fun hne ↦ hne <| hβ33.pow_inj (by simp [idx] at hi; omega)
      (by simp [idx] at hj; omega) (by simpa [z, uval] using congrArg uval e)
  let B : Finset (UCircle F E) := (idx.map (β ^ ·)).toFinset
  have hB5 : B.card = 5 := by simpa [B, idx] using List.toFinset_card_of_nodup hdn
  let ω_u := β ^ 11; let ω : E := uval ω_u; let t : E := z + y
  have hω0 : ω ≠ 0 := unitVal_ne_zero ω_u
  have hω3 : ω ^ 3 = 1 := by simp [ω, ω_u, z, uval, ← pow_mul, hβ33.pow_eq_one]
  have hH : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp (by linear_combination hω3 + (ω ^ 2 + ω + 1) *
    h2E : (ω + 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left fun h ↦ (by decide : ¬ 33 ∣ 11)
    (hβ33.dvd_of_pow_eq_one 11 (by simpa [ω, ω_u, z, uval] using CharTwo.add_eq_zero.mp h))
  have hub : unitBlockPoly B = X ^ 5 + C t * X ^ 4 + X ^ 3 + X ^ 2 + C t * X + 1 := by
    rw [unitBlockPoly, List.prod_toFinset _ hdn]; simp only [idx, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, pow_one, show uval (1 : UCircle F E) = 1
        from rfl, show uval (β ^ 22) = ω ^ 2 by simp [ω, ω_u, uval, ← pow_mul], show uval (β ^ 32)
        = y from (inv_eq_of_mul_eq_one_right (by simpa [z, uval, ← pow_succ'] using
        hβ33.pow_eq_one)).symm, C_1, map_pow]
    have h2P : (2 : E[X]) = 0 := CharP.cast_eq_zero _ 2
    have h1 : (X + 1) * ((X + C ω) * (X + C ω ^ 2)) = (X : E[X]) ^ 3 + 1 := by
      linear_combination (X ^ 2 + X) * (by simpa using congrArg C hH : C ω ^ 2 + C ω + 1 = 0) +
        (X + 1) * (by simpa using congrArg C hω3 : C ω ^ 3 = (1 : E[X]))
    have h2 : (X + C z) * (X + C y) = X ^ 2 + C t * X + 1 := by
      rw [map_add]; linear_combination (by simpa using congrArg C hzy : C z * C y = (1 : E[X]))
    rw [show (X + 1) * ((X + C ω) * ((X + C ω ^ 2) * ((X + C z) * (X + C y)))) =
      ((X + 1) * ((X + C ω) * (X + C ω ^ 2))) * ((X + C z) * (X + C y)) by ring, h1, h2]
    ring
  have he (k : ℕ) (hk : k ≤ 5) : espEval (5 - k) B =
      (X ^ 5 + C t * X ^ 4 + X ^ 3 + X ^ 2 + C t * X + 1).coeff k := by
    simpa [hB5, hub] using (unitBlockPoly_coeff B (hk.trans_eq hB5.symm)).symm
  have he1 : espEval 1 B = t := by simpa [coeff_C, coeff_one] using he 4 (by decide)
  have he2 : espEval 2 B = 1 := by simpa [coeff_C, coeff_one] using he 3 (by decide)
  have he3 : espEval 3 B = 1 := by simpa [coeff_C, coeff_one] using he 2 (by decide)
  have he5 : espEval 5 B = 1 := by simpa [-espEval_card, coeff_C, coeff_one] using he 0 (by decide)
  let s := charTwoSqrt123 (uval ω_u * espEval 5 B)
  let a := algebraMap F E 1 * (espEval 2 B + uval ω_u * espEval 1 B) / s
  let b := algebraMap F E 1 * (espEval 1 B + uval ω_u) / s; let c := algebraMap F E 1 / s
  have hc : c = ω := by
    have hs : s = ω ^ 2 := (congrArg charTwoSqrt123 (by
      dsimp [ω]; rw [he5, mul_one]; linear_combination -ω * hω3 : uval ω_u * espEval 5 B =
      (ω ^ 2) ^ 2)).trans (charTwoSqrt123_sq_self hE _)
    dsimp [c]; rw [hs]; exact (div_eq_iff (pow_ne_zero 2 hω0)).mpr (by linear_combination -hω3)
  have hb : b = ω * (t + ω) := by
    rw [show b = c * (t + ω) by dsimp [b, c, ω]; rw [he1, div_mul_eq_mul_div, mul_comm], hc]
  have ha : a = ω * (1 + ω * t) := by
    rw [show a = c * (1 + ω * t) by dsimp [a, c, ω]; rw [he1, he2, div_mul_eq_mul_div, mul_comm],
      hc]
  refine ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hF, hE,
    B, mem_espBBlocks_iff.mpr ⟨hB5, 1, by simpa [B] using ⟨0, by simp [idx], by simp⟩,
      by rw [espShiftEval_three_of_card_five_eq hB5, he3, he2]; simp [CharTwo.add_self_eq_zero]⟩,
    ω_u, by simpa [B, ω_u] using ⟨11, by simp [idx], rfl⟩, 1, one_ne_zero,
    fun h ↦ hω0 (hc ▸ congrArg (·.2.2) h), fun h5 ↦ ?_⟩
  obtain ⟨hc0, R, hdegR, hlc, hPR⟩ := cofactor_tracePoly123_coeff hF hE
    (fun h ↦ hω0 (hc ▸ congrArg (·.2.2) h)) h5.ge
  let B' := zeroSet (traceWord123 F a b c); have hBc' : B'.card = 5 := h5; rw [hBc'] at hdegR
  let P := tracePoly123 (Fintype.card F) a b c; let w := R.coeff 0 / c
  have hP_eq : P = C c * ((X + C w) * unitBlockPoly B') := by
    change P = unitBlockPoly B' * R at hPR; rw [Polynomial.leadingCoeff, hdegR] at hlc
    rw [hPR, Polynomial.eq_X_add_C_of_natDegree_le_one hdegR.le, hlc,
      show C (R.coeff 0) = C c * C w by rw [← map_mul, mul_div_cancel₀ _ hc0]]; ring
  have hwm : w ∈ (unitBlockPoly B').roots := by
    have hcq : c ^ Fintype.card F = c * (w * espEval 5 B') := by
      simpa [P, tracePoly123, -map_pow, -espEval_card, coeff_C, Polynomial.mul_coeff_zero,
        unitBlockPoly_coeff B' (by omega : 0 ≤ B'.card), hBc'] using congrArg (·.coeff 0) hP_eq
    have hw1 : (w * espEval 5 B') ^ (Fintype.card F + 1) = 1 := mul_left_cancel₀ (pow_ne_zero _ hc0)
      <| by rw [← mul_pow, ← hcq, ← pow_mul, mul_add, mul_one, pow_add, pow_mul,
        pow_sq_card_eq_self hF hE, ← pow_succ', mul_one]
    rw [mul_pow, ← hBc', espEval_card_pow_eq_one B', mul_one] at hw1
    obtain ⟨w_u, hwu⟩ := exists_rootsOfUnity_iff.mpr
      ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (hcq ▸ pow_ne_zero _ hc0)), hw1⟩
    have hmem : w_u ∈ B' := (mem_zeroSet_traceWord123_iff hF hE).mpr <| by
      simpa [P, tracePoly123, hwu, CharTwo.add_self_eq_zero] using congrArg (eval w) hP_eq
    refine (Polynomial.mem_roots (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _).ne_zero).mpr
      ?_
    change eval w (∏ u ∈ B', (X + C (uval u))) = 0; rw [eval_prod]
    exact Finset.prod_eq_zero hmem (by simp [uval, hwu, CharTwo.add_self_eq_zero])
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hwm)
  have hP2 : (X - C w) ^ 2 ∣ P := ⟨C c * Q, by
    rw [hP_eq, hQ, show X + C w = X - C w from (CharTwo.sub_eq_add _ _).symm]; ring⟩
  have hdP : derivative P = C b * X ^ 4 + C (b ^ Fintype.card F) := by
    simp only [P, tracePoly123, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
      derivative_C, Nat.cast_ofNat, add_zero]
    rw [show (6 : E) = 3 * 2 by ring, show (5 : E) = 2 * 2 + 1 by ring,
      show (4 : E) = 2 * 2 by ring, h2E]; simp [mul_zero, zero_mul]
  have hPw : eval w P = 0 :=
    Polynomial.dvd_iff_isRoot.mp ((dvd_pow_self (X - C w) (by decide : 2 ≠ 0)).trans hP2)
  have hdPw : eval w (derivative P) = 0 := by
    rcases hP2 with ⟨T, hT⟩
    simp [hT, derivative_pow]
  have ht_q : t ^ Fintype.card F = t := by
    dsimp [t, y]; rw [add_pow_card hF, inv_pow, unitVal_pow_card_eq_inv β, inv_inv]; ring
  have hω_q : ω ^ Fintype.card F = ω ^ 2 := by rw [unitVal_pow_card_eq_inv ω_u,
    inv_eq_of_mul_eq_one_right (by linear_combination hω3 : ω * ω ^ 2 = 1)]
  have hcq : c ^ Fintype.card F = ω ^ 2 := by rw [hc, hω_q]
  have hbq : b ^ Fintype.card F = ω * (ω * t + 1) := by
    rw [hb, mul_pow, add_pow_card hF, ht_q, hω_q]; linear_combination ω * hω3
  have haq : a ^ Fintype.card F = ω * (ω + t) := by
    rw [ha, mul_pow, add_pow_card hF, one_pow, mul_pow, ht_q, hω_q]; linear_combination t * ω * hω3
  have hD : (t + ω) * w ^ 4 + (ω * t + 1) = 0 := mul_left_cancel₀ hω0 <| by
    rw [mul_zero]; simp only [hdP, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hdPw
    linear_combination hdPw - w ^ 4 * hb - hbq
  have hV : w ^ 6 + (t + ω) * w ^ 5 + (1 + ω * t) * w ^ 4 + (ω + t) * w ^ 2 + (ω * t + 1) * w +
      ω = 0 := mul_left_cancel₀ hω0 <| by
    rw [mul_zero]; simp only [P, tracePoly123, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hPw
    linear_combination hPw - w ^ 6 * hc - w ^ 5 * hb - w ^ 4 * ha - w ^ 2 * haq - w * hbq - hcq
  have hR1 : (t ^ 2 + ω * t + ω) * w ^ 2 + ((ω + 1) * t ^ 2 + ω * t + ω) = 0 := by
    linear_combination (t + ω) * hV - (w ^ 2 + (t + ω) * w + (1 + ω * t)) * hD -
      (t ^ 2 + w ^ 2 + 1) * hH - (-(ω ^ 2 + ω + 1) * t ^ 2 - ω * t - (ω + 1) * w ^ 2 - ω - 1) * h2E
  have hR1s := congrArg (· ^ 2) hR1
  have hp (x y : E) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_two_pow 1 x y
  simp only [hp, mul_pow, ← pow_mul, one_pow, zero_pow (by decide : 2 ≠ 0)] at hR1s
  norm_num at hR1s
  have ht4 : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (t + ω) * hR1s - (t ^ 4 + ω ^ 2 * t ^ 2 + ω ^ 2) * hD - (ω * (t ^ 4 -
      t ^ 3 + t ^ 2 - t + 1) + t ^ 5 - t ^ 4 + 2 * t ^ 3 - 2 * t ^ 2 + 2 * t - 2) * hH -
      (-ω * (t ^ 5 + t ^ 3 + t) - t ^ 3 + t ^ 2 - t + 1) * h2E :
    ω * (t ^ 4 + t ^ 3 + t ^ 2 + t + 1) = 0)).resolve_left hω0
  have ht5 : t ^ 5 = 1 := CharTwo.add_eq_zero.mp (by
    linear_combination (t + 1) * ht4 - (t ^ 4 + t ^ 3 + t ^ 2 + t) * h2E)
  have ht2 : t ^ 2 = t := by
    have ht32 : t ^ 32 = t := by simpa [hF] using ht_q
    rwa [show (32 : ℕ) = 5 * 6 + 2 by rfl, pow_add, pow_mul, ht5, one_pow, one_mul] at ht32
  have ht1 : t = 1 := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp (by linear_combination ht2 + t * h2E :
    t * (t + 1) = 0)).resolve_left fun h ↦ zero_ne_one (by rw [← ht5, h, zero_pow (by decide)]))
  have hz2 : z ^ 2 + z + 1 = 0 := by
    have hty : z + y = 1 := ht1; linear_combination z * hty - hzy + z * h2E
  exact (by decide : ¬ 33 ∣ 3) (hβ33.dvd_of_pow_eq_one 3 (CharTwo.add_eq_zero.mp (by
    linear_combination (z + 1) * hz2 - (z ^ 2 + z) * h2E)))
end Papers.arxiv_2106_10903
