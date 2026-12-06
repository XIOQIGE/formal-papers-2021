module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Thoi Minh Nguyen, "0",
   arXiv:2104.12255, https://arxiv.org/abs/2104.12255. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Prime-Order Bilinear Pairings and BLS Signatures

Core mathematical definitions and Section 2 results for Quan Thoi Minh Nguyen, *"0"*
(`arXiv:2104.12255`, `main.tex`, Sections 2–2.2.1).

## Main definitions

* `Papers.arxiv_2104_12255.BilinearPairing`: a non-degenerate `ZMod r`-bilinear pairing
  `e : G₁ × G₂ → GT` between cyclic additive groups `G₁, G₂` of prime order `r` and a
  multiplicative abelian target group `GT`.
* `Papers.arxiv_2104_12255.BilinearPairing.pair`: multiplicative evaluation `e(P, Q) ∈ GT`.
* `Papers.arxiv_2104_12255.blsSign`, `keyValidate`, `blsAggregate`: BLS signing, coordinate-level
  key validation (`X ≠ 0`), and signature aggregation (`main.tex:70–84, 138–142`).
* `Papers.arxiv_2104_12255.BilinearPairing.publicKey`, `verifyRaw`, `verify`,
  `aggregateVerifyRaw`, `aggregateVerifyPoP`, `aggregateVerifyBasic`, `signAugmented`,
  `aggregateVerifyAugmented`, `popProve`, `popVerifyRaw`, `popVerify`, `fastAggregateVerifyRFC`,
  `fastAggregateVerifyUnchecked`: single and aggregate BLS schemes, rogue-key countermeasures,
  proof-of-possession, and both RFC v4 and unchecked `FastAggregateVerify` variants
  (`main.tex:70–102, 177–185`).

## Main results

* Bilinearity, scalar-moving (`pair_zsmul_zsmul`, `pair_smul_smul_comm`), and non-degeneracy
  (`pair_eq_one_iff`, `pair_gen₁_injective`, `pair_left_injective_of_ne_zero`).
* `verifyRaw_sign`, `verify_sign`, `verifyRaw_unique`, `verify_message_binding`: correctness,
  signature uniqueness, and message binding of key-validated single BLS signatures.
* `aggregateVerifyRaw_aggregate`, `aggregateVerifyPoP_aggregate`, `popVerify_popProve`,
  `fastAggregateVerifyRFC_aggregate`, `fastAggregateVerifyUnchecked_aggregate`: correctness of
  aggregate verification, proof-of-possession, and fast aggregate verification (`main.tex:86–102`).
* `rogue_public_key_attack`, `rogue_public_key_attack_fast`: the rogue public-key attack against
  unprotected BLS aggregation (`main.tex:95`).
-/

public section

namespace Papers.arxiv_2104_12255

universe u₁ u₂ uT uM

/-- `KeyValidate(X)`: coordinate-level non-zero public-key check `X ≠ 0` (`main.tex:112, 138–142`).
-/
def keyValidate {G₁ : Type u₁} [Zero G₁] (X : G₁) : Prop :=
  X ≠ 0

/-- Characterization of `keyValidate`: a public key validates iff it is non-zero. -/
theorem keyValidate_iff {G₁ : Type u₁} [Zero G₁] {X : G₁} :
    keyValidate X ↔ X ≠ 0 :=
  Iff.rfl

/-- BLS signing: `σ = x • H(m) ∈ G₂` (`main.tex:72`). -/
def blsSign {r : ℕ} {G₂ : Type u₂} {M : Type uM} [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (x : ZMod r) (m : M) : G₂ :=
  x • H m

/-- `blsSign` is additive in the secret key: `(x + y) • H(m) = x • H(m) + y • H(m)`. -/
@[simp]
theorem blsSign_add {r : ℕ} {G₂ : Type u₂} {M : Type uM} [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (x y : ZMod r) (m : M) :
    blsSign H (x + y) m = blsSign H x m + blsSign H y m :=
  add_smul x y (H m)

/-- `blsSign` sends secret key `0` to the identity signature `0` (`main.tex:105`). -/
@[simp]
theorem blsSign_zero {r : ℕ} {G₂ : Type u₂} {M : Type uM} [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (m : M) :
    blsSign (r := r) H 0 m = 0 :=
  zero_smul (ZMod r) (H m)

/-- `blsSign` negates with the secret key. -/
@[simp]
theorem blsSign_neg {r : ℕ} {G₂ : Type u₂} {M : Type uM} [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (x : ZMod r) (m : M) :
    blsSign H (-x) m = -blsSign H x m :=
  neg_smul x (H m)

/-- Scaling law for `blsSign` when `H m` is expressed as a multiple of a point `Q`. -/
theorem blsSign_of_hash_smul {r : ℕ} {G₂ : Type u₂} {M : Type uM}
    [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (x a : ZMod r) (m : M) (Q : G₂) (h : H m = a • Q) :
    blsSign H x m = (x * a) • Q := by
  rw [blsSign, h, smul_smul]

/-- For prime order `r`, `blsSign H x m ≠ 0` whenever `x ≠ 0` and `H m ≠ 0`. -/
theorem blsSign_ne_zero {r : ℕ} {G₂ : Type u₂} {M : Type uM}
    [Fact r.Prime] [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) {x : ZMod r} {m : M} (hx : x ≠ 0) (hm : H m ≠ 0) :
    blsSign H x m ≠ 0 := by
  intro h
  have h1 := congrArg (fun u ↦ x⁻¹ • u) h
  simp only [blsSign, smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero] at h1
  exact hm h1

/-- BLS signature aggregation: `σ = σ₁ + ⋯ + σₙ` (`main.tex:83–84`). -/
def blsAggregate {G₂ : Type u₂} [AddCommMonoid G₂] (sigs : List G₂) : G₂ :=
  sigs.sum

/-- Aggregating the empty signature list gives `0`. -/
@[simp]
theorem blsAggregate_nil {G₂ : Type u₂} [AddCommMonoid G₂] :
    blsAggregate ([] : List G₂) = 0 := by
  simp only [blsAggregate, List.sum_nil]

/-- Aggregating `σ :: sigs` adds `σ` to `blsAggregate sigs`. -/
@[simp]
theorem blsAggregate_cons {G₂ : Type u₂} [AddCommMonoid G₂] (σ : G₂) (sigs : List G₂) :
    blsAggregate (σ :: sigs) = σ + blsAggregate sigs := by
  simp only [blsAggregate, List.sum_cons]

/-- Aggregating signatures on the same message `m` equals signing `m` with the sum of secret keys
(`main.tex:101`). -/
theorem blsAggregate_sign_eq {r : ℕ} {G₂ : Type u₂} {M : Type uM}
    [AddCommGroup G₂] [Module (ZMod r) G₂]
    (H : M → G₂) (sks : List (ZMod r)) (m : M) :
    blsAggregate (sks.map fun x ↦ blsSign H x m) = blsSign H sks.sum m := by
  induction sks with
  | nil => simp only [List.map_nil, blsAggregate, List.sum_nil, blsSign_zero]
  | cons x xs ih =>
    simp only [List.map_cons, blsAggregate, List.sum_cons, blsSign_add] at ih ⊢
    rw [ih]

/-- A non-degenerate bilinear pairing `e : G₁ × G₂ → GT` between cyclic additive groups `G₁` and
`G₂` of prime order `r` and a multiplicative abelian target group `GT` (such as `Fˣ` for a finite
field `F`; `main.tex:64–68`). -/
@[ext]
structure BilinearPairing (r : ℕ) (G₁ : Type u₁) (G₂ : Type u₂) (GT : Type uT)
    [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
    [Module (ZMod r) G₁] [Module (ZMod r) G₂] where
  /-- Fixed generator `P₁` of the public-key group `G₁`. -/
  gen₁ : G₁
  /-- Fixed generator `P₂` of the signature/hash group `G₂`. -/
  gen₂ : G₂
  /-- Every element of `G₁` is a `ZMod r`-multiple of `gen₁`. -/
  gen₁_surjective : Function.Surjective fun x : ZMod r ↦ x • gen₁
  /-- Every element of `G₂` is a `ZMod r`-multiple of `gen₂`. -/
  gen₂_surjective : Function.Surjective fun y : ZMod r ↦ y • gen₂
  /-- Underlying biadditive pairing `G₁ →+ G₂ →+ Additive GT`. -/
  bilin : G₁ →+ G₂ →+ Additive GT
  /-- Non-degeneracy: `e(P₁, P₂) ≠ 1` in `GT`. -/
  nondegenerate : Additive.toMul (bilin gen₁ gen₂) ≠ 1

private theorem zmod_smul_eq_zero_iff {r : ℕ} {V : Type*} [Fact r.Prime]
    [AddCommGroup V] [Module (ZMod r) V] {a : ZMod r} {v : V} :
    a • v = 0 ↔ a = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun u ↦ a⁻¹ • u) h
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] using h1
  · rintro (rfl | rfl)
    · exact zero_smul _ _
    · exact smul_zero _

namespace BilinearPairing

variable {r : ℕ} {G₁ : Type u₁} {G₂ : Type u₂} {GT : Type uT}
  [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  [Module (ZMod r) G₁] [Module (ZMod r) G₂]

/-- Evaluate a bilinear pairing `e` multiplicatively in `GT` (`main.tex:66`). -/
def pair (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q : G₂) : GT :=
  Additive.toMul (e.bilin P Q)

/-- Evaluation of `e.pair P Q` via the underlying biadditive map `e.bilin`. -/
theorem pair_eq_toMul_bilin (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q : G₂) :
    e.pair P Q = Additive.toMul (e.bilin P Q) := by rfl

/-- Left additivity: `e(P + Q, R) = e(P, R) * e(Q, R)` (`main.tex:66`). -/
@[simp]
theorem pair_add_left (e : BilinearPairing r G₁ G₂ GT) (P Q : G₁) (R : G₂) :
    e.pair (P + Q) R = e.pair P R * e.pair Q R := by
  simp only [e.pair_eq_toMul_bilin, map_add, AddMonoidHom.add_apply, toMul_add]

/-- Right additivity: `e(P, Q + R) = e(P, Q) * e(P, R)` (`main.tex:66`). -/
@[simp]
theorem pair_add_right (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q R : G₂) :
    e.pair P (Q + R) = e.pair P Q * e.pair P R := by
  simp only [e.pair_eq_toMul_bilin, map_add, toMul_add]

/-- Left zero: `e(0, Q) = 1` (`main.tex:108`). -/
@[simp]
theorem pair_zero_left (e : BilinearPairing r G₁ G₂ GT) (Q : G₂) :
    e.pair 0 Q = 1 := by
  simp only [e.pair_eq_toMul_bilin, map_zero, AddMonoidHom.zero_apply, toMul_zero]

/-- Right zero: `e(P, 0) = 1` (`main.tex:108`). -/
@[simp]
theorem pair_zero_right (e : BilinearPairing r G₁ G₂ GT) (P : G₁) :
    e.pair P 0 = 1 := by
  simp only [e.pair_eq_toMul_bilin, map_zero, toMul_zero]

/-- Left negation: `e(-P, Q) = e(P, Q)⁻¹`. -/
@[simp]
theorem pair_neg_left (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q : G₂) :
    e.pair (-P) Q = (e.pair P Q)⁻¹ := by
  simp only [e.pair_eq_toMul_bilin, map_neg, AddMonoidHom.neg_apply, toMul_neg]

/-- Right negation: `e(P, -Q) = e(P, Q)⁻¹`. -/
@[simp]
theorem pair_neg_right (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q : G₂) :
    e.pair P (-Q) = (e.pair P Q)⁻¹ := by
  simp only [e.pair_eq_toMul_bilin, map_neg, toMul_neg]

/-- Left subtraction: `e(P - Q, R) = e(P, R) / e(Q, R)`. -/
theorem pair_sub_left (e : BilinearPairing r G₁ G₂ GT) (P Q : G₁) (R : G₂) :
    e.pair (P - Q) R = e.pair P R / e.pair Q R := by
  rw [sub_eq_add_neg, e.pair_add_left, e.pair_neg_left, div_eq_mul_inv]

/-- Right subtraction: `e(P, Q - R) = e(P, Q) / e(P, R)`. -/
theorem pair_sub_right (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q R : G₂) :
    e.pair P (Q - R) = e.pair P Q / e.pair P R := by
  rw [sub_eq_add_neg, e.pair_add_right, e.pair_neg_right, div_eq_mul_inv]

/-- Left natural-number scalar: `e(a • P, Q) = e(P, Q) ^ a`. -/
theorem pair_nsmul_left (e : BilinearPairing r G₁ G₂ GT) (a : ℕ) (P : G₁) (Q : G₂) :
    e.pair (a • P) Q = e.pair P Q ^ a := by
  induction a with
  | zero => simp only [zero_smul, e.pair_zero_left, pow_zero]
  | succ n ih => simp only [succ_nsmul, e.pair_add_left, ih, pow_succ]

/-- Right natural-number scalar: `e(P, b • Q) = e(P, Q) ^ b`. -/
theorem pair_nsmul_right (e : BilinearPairing r G₁ G₂ GT) (b : ℕ) (P : G₁) (Q : G₂) :
    e.pair P (b • Q) = e.pair P Q ^ b := by
  simp only [e.pair_eq_toMul_bilin, map_nsmul, toMul_nsmul]

/-- Natural-number scalar bilinearity: `e(a • P, b • Q) = e(P, Q) ^ (a * b)` (`main.tex:66`). -/
theorem pair_nsmul_nsmul (e : BilinearPairing r G₁ G₂ GT) (a b : ℕ) (P : G₁) (Q : G₂) :
    e.pair (a • P) (b • Q) = e.pair P Q ^ (a * b) := by
  rw [e.pair_nsmul_left, e.pair_nsmul_right, ← pow_mul, mul_comm]

/-- Left integer scalar: `e(a • P, Q) = e(P, Q) ^ a`. -/
theorem pair_zsmul_left (e : BilinearPairing r G₁ G₂ GT) (a : ℤ) (P : G₁) (Q : G₂) :
    e.pair (a • P) Q = e.pair P Q ^ a := by
  cases a with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, e.pair_nsmul_left]
  | negSucc n =>
    simp only [negSucc_zsmul, e.pair_neg_left, e.pair_nsmul_left, zpow_negSucc]

/-- Right integer scalar: `e(P, b • Q) = e(P, Q) ^ b`. -/
theorem pair_zsmul_right (e : BilinearPairing r G₁ G₂ GT) (b : ℤ) (P : G₁) (Q : G₂) :
    e.pair P (b • Q) = e.pair P Q ^ b := by
  simp only [e.pair_eq_toMul_bilin, map_zsmul, toMul_zsmul]

/-- Integer scalar bilinearity: `e(a • P, b • Q) = e(P, Q) ^ (a * b)` (`main.tex:66`). -/
theorem pair_zsmul_zsmul (e : BilinearPairing r G₁ G₂ GT) (a b : ℤ) (P : G₁) (Q : G₂) :
    e.pair (a • P) (b • Q) = e.pair P Q ^ (a * b) := by
  rw [e.pair_zsmul_left, e.pair_zsmul_right, ← zpow_mul, mul_comm]

/-- Left `ZMod r`-scalar power law: `e(a • P, Q) = e(P, Q) ^ a.val`. -/
theorem pair_smul_left (e : BilinearPairing r G₁ G₂ GT) (a : ZMod r) (P : G₁) (Q : G₂) :
    e.pair (a • P) Q = e.pair P Q ^ a.val := by
  have ha : a • P = a.val • P := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]
  rw [ha, e.pair_nsmul_left]

/-- Right `ZMod r`-scalar power law: `e(P, b • Q) = e(P, Q) ^ b.val`. -/
theorem pair_smul_right (e : BilinearPairing r G₁ G₂ GT) (b : ZMod r) (P : G₁) (Q : G₂) :
    e.pair P (b • Q) = e.pair P Q ^ b.val := by
  have hb : b • Q = b.val • Q := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]
  rw [hb, e.pair_nsmul_right]

/-- Moving a `ZMod r`-scalar across the pairing: `e(a • P, Q) = e(P, a • Q)` (`main.tex:66`). -/
theorem pair_smul_left_eq_right (e : BilinearPairing r G₁ G₂ GT)
    (a : ZMod r) (P : G₁) (Q : G₂) :
    e.pair (a • P) Q = e.pair P (a • Q) := by
  rw [e.pair_smul_left, e.pair_smul_right]

/-- Scalar-moving bilinearity over `ZMod r`:
`e(a • P, b • Q) = e((a * b) • P, Q) = e(b • P, a • Q) = e(P, (a * b) • Q)` (`main.tex:66`). -/
theorem pair_smul_smul_comm (e : BilinearPairing r G₁ G₂ GT)
    (a b : ZMod r) (P : G₁) (Q : G₂) :
    e.pair (a • P) (b • Q) = e.pair ((a * b) • P) Q ∧
      e.pair (a • P) (b • Q) = e.pair (b • P) (a • Q) ∧
      e.pair (a • P) (b • Q) = e.pair P ((a * b) • Q) := by
  have h1 : e.pair (a • P) (b • Q) = e.pair ((a * b) • P) Q := by
    rw [← e.pair_smul_left_eq_right b (a • P) Q, smul_smul, mul_comm]
  have h2 : e.pair (a • P) (b • Q) = e.pair (b • P) (a • Q) := by
    rw [h1, ← smul_smul, e.pair_smul_left_eq_right a (b • P) Q]
  have h3 : e.pair (a • P) (b • Q) = e.pair P ((a * b) • Q) := by
    rw [h1, e.pair_smul_left_eq_right]
  exact ⟨h1, h2, h3⟩

/-- Pairing a list sum on the left equals the product of pairings. -/
theorem pair_list_sum_left (e : BilinearPairing r G₁ G₂ GT) (ps : List G₁) (Q : G₂) :
    e.pair ps.sum Q = (ps.map (fun P ↦ e.pair P Q)).prod := by
  induction ps with
  | nil => simp only [List.sum_nil, e.pair_zero_left, List.map_nil, List.prod_nil]
  | cons P ps ih => simp only [List.sum_cons, e.pair_add_left, List.map_cons, List.prod_cons, ih]

/-- Pairing a list sum on the right equals the product of pairings (`main.tex:86–93`). -/
theorem pair_list_sum_right (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (qs : List G₂) :
    e.pair P qs.sum = (qs.map (fun Q ↦ e.pair P Q)).prod := by
  induction qs with
  | nil => simp only [List.sum_nil, e.pair_zero_right, List.map_nil, List.prod_nil]
  | cons Q qs ih => simp only [List.sum_cons, e.pair_add_right, List.map_cons, List.prod_cons, ih]

/-- Pairing a finite sum on the left equals the finite product of pairings. -/
theorem pair_finset_sum_left {ι : Type*} (e : BilinearPairing r G₁ G₂ GT)
    (s : Finset ι) (f : ι → G₁) (Q : G₂) :
    e.pair (∑ i ∈ s, f i) Q = ∏ i ∈ s, e.pair (f i) Q := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, e.pair_zero_left, Finset.prod_empty]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, e.pair_add_left, Finset.prod_insert ha, ih]

/-- Pairing a finite sum on the right equals the finite product of pairings. -/
theorem pair_finset_sum_right {ι : Type*} (e : BilinearPairing r G₁ G₂ GT)
    (s : Finset ι) (P : G₁) (g : ι → G₂) :
    e.pair P (∑ i ∈ s, g i) = ∏ i ∈ s, e.pair P (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, e.pair_zero_right, Finset.prod_empty]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, e.pair_add_right, Finset.prod_insert ha, ih]

/-- Non-degeneracy of the generators: `e(P₁, P₂) ≠ 1`. -/
theorem pair_gen₁_gen₂_ne_one (e : BilinearPairing r G₁ G₂ GT) :
    e.pair e.gen₁ e.gen₂ ≠ 1 :=
  e.nondegenerate

/-- `P₁ ≠ 0`, deduced from non-degeneracy `e(P₁, P₂) ≠ 1`. -/
theorem gen₁_ne_zero (e : BilinearPairing r G₁ G₂ GT) : e.gen₁ ≠ 0 := by
  intro h
  apply e.pair_gen₁_gen₂_ne_one
  rw [h, pair_zero_left]

/-- `P₂ ≠ 0`, deduced from non-degeneracy `e(P₁, P₂) ≠ 1`. -/
theorem gen₂_ne_zero (e : BilinearPairing r G₁ G₂ GT) : e.gen₂ ≠ 0 := by
  intro h
  apply e.pair_gen₁_gen₂_ne_one
  rw [h, pair_zero_right]

/-- Scalar multiplication on `gen₁` is injective over the prime field `ZMod r`. -/
theorem smul_gen₁_injective (e : BilinearPairing r G₁ G₂ GT) :
    Function.Injective fun x : ZMod r ↦ x • e.gen₁ := by
  intro x y h
  have hsub : (x - y) • e.gen₁ = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  exact sub_eq_zero.mp ((zmod_smul_eq_zero_iff.mp hsub).resolve_right e.gen₁_ne_zero)

/-- Scalar multiplication on `gen₂` is injective over the prime field `ZMod r`. -/
theorem smul_gen₂_injective (e : BilinearPairing r G₁ G₂ GT) :
    Function.Injective fun y : ZMod r ↦ y • e.gen₂ := by
  intro x y h
  have hsub : (x - y) • e.gen₂ = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  exact sub_eq_zero.mp ((zmod_smul_eq_zero_iff.mp hsub).resolve_right e.gen₂_ne_zero)

/-- `x • P₁ = 0 ↔ x = 0`. -/
theorem smul_gen₁_eq_zero_iff (e : BilinearPairing r G₁ G₂ GT) (x : ZMod r) :
    x • e.gen₁ = 0 ↔ x = 0 := by
  simpa only [zero_smul] using e.smul_gen₁_injective.eq_iff (a := x) (b := 0)

/-- `y • P₂ = 0 ↔ y = 0`. -/
theorem smul_gen₂_eq_zero_iff (e : BilinearPairing r G₁ G₂ GT) (y : ZMod r) :
    y • e.gen₂ = 0 ↔ y = 0 := by
  simpa only [zero_smul] using e.smul_gen₂_injective.eq_iff (a := y) (b := 0)

/-- The public-key group `G₁` has prime order `r` (`main.tex:64`). -/
theorem card_G₁ (e : BilinearPairing r G₁ G₂ GT) : Nat.card G₁ = r := by
  have hbij : Function.Bijective fun x : ZMod r ↦ x • e.gen₁ :=
    ⟨e.smul_gen₁_injective, e.gen₁_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zmod]

/-- The signature/hash group `G₂` has prime order `r` (`main.tex:64`). -/
theorem card_G₂ (e : BilinearPairing r G₁ G₂ GT) : Nat.card G₂ = r := by
  have hbij : Function.Bijective fun y : ZMod r ↦ y • e.gen₂ :=
    ⟨e.smul_gen₂_injective, e.gen₂_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_zmod]

/-- Full bilinearity non-degeneracy: `e(P, Q) = 1 ↔ P = 0 ∨ Q = 0`. -/
theorem pair_eq_one_iff (e : BilinearPairing r G₁ G₂ GT) (P : G₁) (Q : G₂) :
    e.pair P Q = 1 ↔ P = 0 ∨ Q = 0 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := e.gen₁_surjective P
    obtain ⟨b, rfl⟩ := e.gen₂_surjective Q
    dsimp only at h ⊢
    have hmul : e.pair ((a * b) • e.gen₁) e.gen₂ = 1 := by
      rw [← (e.pair_smul_smul_comm a b e.gen₁ e.gen₂).1]
      exact h
    have hab : a * b = 0 := by
      by_contra hne
      apply e.pair_gen₁_gen₂_ne_one
      calc
        e.pair e.gen₁ e.gen₂ = e.pair (((a * b)⁻¹ * (a * b)) • e.gen₁) e.gen₂ := by
          rw [inv_mul_cancel₀ hne, one_smul]
        _ = e.pair ((a * b)⁻¹ • ((a * b) • e.gen₁)) e.gen₂ := by rw [smul_smul]
        _ = e.pair ((a * b) • e.gen₁) e.gen₂ ^ ((a * b)⁻¹).val := e.pair_smul_left _ _ _
        _ = 1 := by rw [hmul, one_pow]
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (zero_smul _ _)
  · rintro (rfl | rfl)
    · exact e.pair_zero_left Q
    · exact e.pair_zero_right P

/-- For any non-zero `P ∈ G₁`, the map `Q ↦ e(P, Q)` is injective. -/
theorem pair_left_injective_of_ne_zero (e : BilinearPairing r G₁ G₂ GT)
    {P : G₁} (hP : P ≠ 0) :
    Function.Injective (fun Q : G₂ ↦ e.pair P Q) := by
  intro Q₁ Q₂ h
  dsimp only at h
  have hsub : e.pair P (Q₁ - Q₂) = 1 := by
    rw [pair_sub_right, h, div_self']
  have hzero : Q₁ - Q₂ = 0 := (e.pair_eq_one_iff P (Q₁ - Q₂)).mp hsub |>.resolve_left hP
  exact sub_eq_zero.mp hzero

/-- Pairing with the generator `P₁` is injective on `G₂`: `e(P₁, σ₁) = e(P₁, σ₂) → σ₁ = σ₂`. -/
theorem pair_gen₁_injective (e : BilinearPairing r G₁ G₂ GT) :
    Function.Injective (fun Q : G₂ ↦ e.pair e.gen₁ Q) :=
  e.pair_left_injective_of_ne_zero e.gen₁_ne_zero

/-! ### Section 2.1–2.2.1: BLS Signatures, Aggregation, PoP, and FastAggregateVerify -/

/-- Derive the BLS public key `X = x • P₁ ∈ G₁` from secret key `x : ZMod r` (`main.tex:71`). -/
def publicKey (e : BilinearPairing r G₁ G₂ GT) (x : ZMod r) : G₁ :=
  x • e.gen₁

/-- `publicKey` is injective over `ZMod r`. -/
theorem publicKey_injective (e : BilinearPairing r G₁ G₂ GT) :
    Function.Injective e.publicKey :=
  e.smul_gen₁_injective

/-- `publicKey x = 0 ↔ x = 0`. -/
theorem publicKey_eq_zero_iff (e : BilinearPairing r G₁ G₂ GT) (x : ZMod r) :
    e.publicKey x = 0 ↔ x = 0 :=
  e.smul_gen₁_eq_zero_iff x

/-- `publicKey` is additive: `(x + y) • P₁ = x • P₁ + y • P₁`. -/
@[simp]
theorem publicKey_add (e : BilinearPairing r G₁ G₂ GT) (x y : ZMod r) :
    e.publicKey (x + y) = e.publicKey x + e.publicKey y :=
  add_smul x y e.gen₁

/-- `publicKey (-x) = -publicKey x`. -/
@[simp]
theorem publicKey_neg (e : BilinearPairing r G₁ G₂ GT) (x : ZMod r) :
    e.publicKey (-x) = -e.publicKey x :=
  neg_smul x e.gen₁

/-- `publicKey 0 = 0`. -/
@[simp]
theorem publicKey_zero (e : BilinearPairing r G₁ G₂ GT) :
    e.publicKey 0 = 0 :=
  zero_smul (ZMod r) e.gen₁

/-- The sum of public keys equals the public key of the sum of secret keys. -/
theorem publicKey_list_sum (e : BilinearPairing r G₁ G₂ GT) (sks : List (ZMod r)) :
    (sks.map e.publicKey).sum = e.publicKey sks.sum := by
  induction sks with
  | nil => simp only [List.map_nil, List.sum_nil, e.publicKey_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, e.publicKey_add]

/-- Raw BLS single-signature verification equation `e(P₁, σ) = e(X, H(m))` without checking
`X ≠ 0` (`main.tex:73`, as in `herumi/bls`, `main.tex:144`). -/
def verifyRaw {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (m : M) (σ : G₂) : Prop :=
  e.pair e.gen₁ σ = e.pair X (H m)

/-- Characterization of `verifyRaw`. -/
theorem verifyRaw_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (m : M) (σ : G₂) :
    e.verifyRaw H X m σ ↔ e.pair e.gen₁ σ = e.pair X (H m) := by rfl

/-- Key-validated BLS single-signature verification: `X ≠ 0 ∧ e(P₁, σ) = e(X, H(m))`
(`main.tex:73, 138–142`). -/
def verify {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (m : M) (σ : G₂) : Prop :=
  keyValidate X ∧ e.verifyRaw H X m σ

/-- Characterization of `verify`. -/
theorem verify_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (m : M) (σ : G₂) :
    e.verify H X m σ ↔ keyValidate X ∧ e.verifyRaw H X m σ := by rfl

/-- Correctness of raw BLS verification (`main.tex:73–74`):
`e(P₁, x • H(m)) = e(x • P₁, H(m))`. -/
theorem verifyRaw_sign {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (x : ZMod r) (m : M) :
    e.verifyRaw H (e.publicKey x) m (blsSign H x m) := by
  simpa only [verifyRaw, publicKey, blsSign] using (e.pair_smul_left_eq_right x e.gen₁ (H m)).symm

/-- Correctness of key-validated BLS verification for any non-zero secret key `x ≠ 0`. -/
theorem verify_sign {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x : ZMod r} (hx : x ≠ 0) (m : M) :
    e.verify H (e.publicKey x) m (blsSign H x m) :=
  ⟨by rwa [keyValidate, ne_eq, e.publicKey_eq_zero_iff], e.verifyRaw_sign H x m⟩

/-- Signature uniqueness for BLS: for any public key `X` and message `m`, at most one `σ ∈ G₂`
satisfies `e(P₁, σ) = e(X, H(m))`. -/
theorem verifyRaw_unique {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (m : M) {σ₁ σ₂ : G₂}
    (h₁ : e.verifyRaw H X m σ₁) (h₂ : e.verifyRaw H X m σ₂) :
    σ₁ = σ₂ :=
  e.pair_gen₁_injective (h₁.trans h₂.symm)

/-- Single-signature message binding under coordinate-level `KeyValidate`: if `verify H X m₁ σ`
and `verify H X m₂ σ` both hold, then `H m₁ = H m₂` (`main.tex:138–142, 148`). -/
theorem verify_message_binding {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {X : G₁} {m₁ m₂ : M} {σ : G₂}
    (h₁ : e.verify H X m₁ σ) (h₂ : e.verify H X m₂ σ) :
    H m₁ = H m₂ :=
  e.pair_left_injective_of_ne_zero h₁.1 (h₁.2.symm.trans h₂.2)

/-- Pairing product `∏ᵢ e(Xᵢ, H(mᵢ))` over paired lists of public keys and messages
(`main.tex:85`). -/
def aggregatePairingProd {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) : GT :=
  ((pks.zip ms).map fun p ↦ e.pair p.1 (H p.2)).prod

/-- Empty left list yields `1` in `aggregatePairingProd`. -/
@[simp]
theorem aggregatePairingProd_nil_left {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (ms : List M) :
    e.aggregatePairingProd H [] ms = 1 := by
  change (([].zip ms).map fun p ↦ e.pair p.1 (H p.2)).prod = 1
  simp only [List.zip_nil_left, List.map_nil, List.prod_nil]

/-- Empty right list yields `1` in `aggregatePairingProd`. -/
@[simp]
theorem aggregatePairingProd_nil_right {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) :
    e.aggregatePairingProd H pks [] = 1 := by
  change ((pks.zip ([] : List M)).map fun p ↦ e.pair p.1 (H p.2)).prod = 1
  simp only [List.zip_nil_right, List.map_nil, List.prod_nil]

/-- Cons equation for `aggregatePairingProd`. -/
@[simp]
theorem aggregatePairingProd_cons_cons {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : G₁) (pks : List G₁) (m : M) (ms : List M) :
    e.aggregatePairingProd H (X :: pks) (m :: ms) =
      e.pair X (H m) * e.aggregatePairingProd H pks ms := by
  change (((X :: pks).zip (m :: ms)).map fun p ↦ e.pair p.1 (H p.2)).prod = _
  simp only [aggregatePairingProd, List.zip_cons_cons, List.map_cons, List.prod_cons]

/-- Raw aggregate verification equation: equal lengths and
`e(P₁, σ) = ∏ᵢ e(Xᵢ, H(mᵢ))` (`main.tex:84–85`). -/
def aggregateVerifyRaw {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) : Prop :=
  pks.length = ms.length ∧ e.pair e.gen₁ σ = e.aggregatePairingProd H pks ms

/-- Characterization of `aggregateVerifyRaw`. -/
theorem aggregateVerifyRaw_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) :
    e.aggregateVerifyRaw H pks ms σ ↔
      pks.length = ms.length ∧ e.pair e.gen₁ σ = e.aggregatePairingProd H pks ms := by rfl

/-- Proof-of-possession aggregate verification (`AggregateVerify` in BLS RFC draft v4 §3.3,
`main.tex:101, 148, 181`): non-empty equal-length lists, every public key passes `KeyValidate`,
and `e(P₁, σ) = ∏ᵢ e(Xᵢ, H(mᵢ))`. -/
def aggregateVerifyPoP {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) : Prop :=
  pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ e.aggregateVerifyRaw H pks ms σ

/-- Characterization of `aggregateVerifyPoP`. -/
theorem aggregateVerifyPoP_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) :
    e.aggregateVerifyPoP H pks ms σ ↔
      pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ e.aggregateVerifyRaw H pks ms σ := by rfl

/-- Basic-scheme aggregate verification (BLS RFC draft v4 §3.1, `main.tex:97`): requires all
messages `m₁, …, mₙ` to be pairwise distinct. -/
def aggregateVerifyBasic {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) : Prop :=
  ms.Nodup ∧ e.aggregateVerifyPoP H pks ms σ

/-- Message-augmentation BLS signing (BLS RFC draft v4 §3.2, `main.tex:99`): hashes `(X, m)`. -/
def signAugmented {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (Haug : G₁ × M → G₂) (x : ZMod r) (m : M) : G₂ :=
  x • Haug (e.publicKey x, m)

/-- Message-augmentation aggregate verification (BLS RFC draft v4 §3.2, `main.tex:99`). -/
def aggregateVerifyAugmented {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (Haug : G₁ × M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) : Prop :=
  pks.length = ms.length ∧ e.aggregateVerifyPoP Haug pks (pks.zip ms) σ

/-- Characterization of `aggregateVerifyAugmented`. -/
theorem aggregateVerifyAugmented_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (Haug : G₁ × M → G₂) (pks : List G₁) (ms : List M) (σ : G₂) :
    e.aggregateVerifyAugmented Haug pks ms σ ↔
      pks.length = ms.length ∧ e.aggregateVerifyPoP Haug pks (pks.zip ms) σ := by rfl

/-- Proof of possession generation: `PopProve(x) = x • H'(x • P₁)` (`main.tex:101`). -/
def popProve (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (x : ZMod r) : G₂ :=
  x • H' (e.publicKey x)

/-- Raw proof-of-possession verification equation `e(X, H'(X)) = e(P₁, Y)` (`main.tex:101, 230`). -/
def popVerifyRaw (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (X : G₁) (Y : G₂) : Prop :=
  e.pair X (H' X) = e.pair e.gen₁ Y

/-- Characterization of `popVerifyRaw`. -/
theorem popVerifyRaw_iff (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (X : G₁) (Y : G₂) :
    e.popVerifyRaw H' X Y ↔ e.pair X (H' X) = e.pair e.gen₁ Y := by rfl

/-- Proof-of-possession verification with key validation: `X ≠ 0 ∧ e(X, H'(X)) = e(P₁, Y)`
(`main.tex:101, 158`). -/
def popVerify (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (X : G₁) (Y : G₂) : Prop :=
  keyValidate X ∧ e.popVerifyRaw H' X Y

/-- Characterization of `popVerify`. -/
theorem popVerify_iff (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (X : G₁) (Y : G₂) :
    e.popVerify H' X Y ↔ keyValidate X ∧ e.popVerifyRaw H' X Y := by rfl

/-- Correctness of `popVerifyRaw` (`main.tex:101`). -/
theorem popVerifyRaw_popProve (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂) (x : ZMod r) :
    e.popVerifyRaw H' (e.publicKey x) (e.popProve H' x) := by
  simpa only [popVerifyRaw, publicKey, popProve] using
    e.pair_smul_left_eq_right x e.gen₁ (H' (x • e.gen₁))

/-- Correctness of `popVerify` for every non-zero secret key `x ≠ 0` (`main.tex:101, 158`). -/
theorem popVerify_popProve (e : BilinearPairing r G₁ G₂ GT) (H' : G₁ → G₂)
    {x : ZMod r} (hx : x ≠ 0) :
    e.popVerify H' (e.publicKey x) (e.popProve H' x) :=
  ⟨by rwa [keyValidate, ne_eq, e.publicKey_eq_zero_iff], e.popVerifyRaw_popProve H' x⟩

/-- `FastAggregateVerify` following BLS RFC draft v4 (e.g. `py_ecc`, `blst`; `main.tex:101, 181`):
validates each individual public key, aggregates `X = ∑ᵢ Xᵢ`, calls `KeyValidate(X)`, and checks
`e(P₁, σ) = e(X, H(m))`. -/
def fastAggregateVerifyRFC {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) : Prop :=
  pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ keyValidate pks.sum ∧
    e.pair e.gen₁ σ = e.pair pks.sum (H m)

/-- Characterization of `fastAggregateVerifyRFC`. -/
theorem fastAggregateVerifyRFC_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) :
    e.fastAggregateVerifyRFC H pks m σ ↔
      pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ keyValidate pks.sum ∧
        e.pair e.gen₁ σ = e.pair pks.sum (H m) := by rfl

/-- `FastAggregateVerify` omitting the aggregated-key `KeyValidate(∑ᵢ Xᵢ)` check (e.g. `herumi`,
`milagro_bls`; `main.tex:182`): validates individual keys and checks `e(P₁, σ) = e(∑ᵢ Xᵢ, H(m))`.
-/
def fastAggregateVerifyUnchecked {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) : Prop :=
  pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ e.pair e.gen₁ σ = e.pair pks.sum (H m)

/-- Characterization of `fastAggregateVerifyUnchecked`. -/
theorem fastAggregateVerifyUnchecked_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) :
    e.fastAggregateVerifyUnchecked H pks m σ ↔
      pks ≠ [] ∧ (∀ X ∈ pks, keyValidate X) ∧ e.pair e.gen₁ σ = e.pair pks.sum (H m) := by rfl

/-- RFC v4 `FastAggregateVerify` implies unchecked `FastAggregateVerify`. -/
theorem fastAggregateVerifyRFC_to_unchecked {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {pks : List G₁} {m : M} {σ : G₂}
    (h : e.fastAggregateVerifyRFC H pks m σ) :
    e.fastAggregateVerifyUnchecked H pks m σ :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- Splitting `aggregatePairingProd` over list concatenation. -/
theorem aggregatePairingProd_append {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {pks₁ pks₂ : List G₁} {ms₁ ms₂ : List M} (h : pks₁.length = ms₁.length) :
    e.aggregatePairingProd H (pks₁ ++ pks₂) (ms₁ ++ ms₂) =
      e.aggregatePairingProd H pks₁ ms₁ * e.aggregatePairingProd H pks₂ ms₂ := by
  change (((pks₁ ++ pks₂).zip (ms₁ ++ ms₂)).map fun p ↦ e.pair p.1 (H p.2)).prod = _
  simp only [aggregatePairingProd, List.zip_append h, List.map_append, List.prod_append]

/-- Evaluating `aggregatePairingProd` on a single common message `m` collapses to `e(∑ᵢ Xᵢ, H(m))`
(`main.tex:101`). -/
theorem aggregatePairingProd_replicate {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) :
    e.aggregatePairingProd H pks (List.replicate pks.length m) = e.pair pks.sum (H m) := by
  induction pks with
  | nil =>
    simp only [aggregatePairingProd, List.length_nil, List.replicate_zero, List.zip_nil_left,
      List.map_nil, List.prod_nil, List.sum_nil, e.pair_zero_left]
  | cons X pks ih =>
    simp only [aggregatePairingProd, List.length_cons, List.replicate_succ, List.zip_cons_cons,
      List.map_cons, List.prod_cons, List.sum_cons, e.pair_add_left] at ih ⊢
    rw [ih]

/-- Equivalence of raw pairing checks for `AggregateVerify` on `(m, …, m)` and
`FastAggregateVerify` on `m` (`main.tex:101`). -/
theorem aggregateVerifyRaw_replicate_iff {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) :
    e.aggregateVerifyRaw H pks (List.replicate pks.length m) σ ↔
      e.pair e.gen₁ σ = e.pair pks.sum (H m) := by
  simp only [aggregateVerifyRaw, List.length_replicate, true_and, e.aggregatePairingProd_replicate]

/-- Equivalence of `aggregateVerifyPoP` on `(m, …, m)` and `fastAggregateVerifyUnchecked` on `m`. -/
theorem aggregateVerifyPoP_replicate_iff_unchecked {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (pks : List G₁) (m : M) (σ : G₂) :
    e.aggregateVerifyPoP H pks (List.replicate pks.length m) σ ↔
      e.fastAggregateVerifyUnchecked H pks m σ := by
  simp only [aggregateVerifyPoP, fastAggregateVerifyUnchecked, e.aggregateVerifyRaw_replicate_iff]

/-- Correctness of raw BLS signature aggregation (`main.tex:86–93`):
for any list of `(xᵢ, mᵢ)` pairs, aggregating `σᵢ = xᵢ • H(mᵢ)` satisfies
`e(P₁, ∑ᵢ σᵢ) = ∏ᵢ e(xᵢ • P₁, H(mᵢ))`. -/
theorem aggregateVerifyRaw_aggregate {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (signers : List (ZMod r × M)) :
    e.aggregateVerifyRaw H
      (signers.map fun s ↦ e.publicKey s.1)
      (signers.map Prod.snd)
      (blsAggregate (signers.map fun s ↦ blsSign H s.1 s.2)) := by
  refine ⟨by simp only [List.length_map], ?_⟩
  induction signers with
  | nil =>
    simp only [List.map_nil, blsAggregate, List.sum_nil, pair_zero_right, aggregatePairingProd,
      List.zip_nil_left, List.prod_nil]
  | cons s signers ih =>
    simp only [List.map_cons, blsAggregate, List.sum_cons, pair_add_right, aggregatePairingProd,
      List.zip_cons_cons, List.prod_cons] at ih ⊢
    rw [ih]
    congr 1
    exact e.verifyRaw_sign H s.1 s.2

/-- Correctness of PoP BLS signature aggregation (`main.tex:86–93, 101`) when the signer list is
non-empty and every secret key is non-zero. -/
theorem aggregateVerifyPoP_aggregate {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (signers : List (ZMod r × M))
    (hne : signers ≠ []) (hkeys : ∀ s ∈ signers, s.1 ≠ 0) :
    e.aggregateVerifyPoP H
      (signers.map fun s ↦ e.publicKey s.1)
      (signers.map Prod.snd)
      (blsAggregate (signers.map fun s ↦ blsSign H s.1 s.2)) := by
  refine ⟨by simpa only [ne_eq, List.map_eq_nil_iff] using hne, ?_,
    e.aggregateVerifyRaw_aggregate H signers⟩
  intro X hX
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hX
  rw [keyValidate, ne_eq, e.publicKey_eq_zero_iff]
  exact hkeys s hs

/-- Correctness of RFC v4 `FastAggregateVerify` for a common message `m` (`main.tex:101`) whenever
individual secret keys and their sum are non-zero. -/
theorem fastAggregateVerifyRFC_aggregate {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (sks : List (ZMod r)) (m : M)
    (hne : sks ≠ []) (hkeys : ∀ x ∈ sks, x ≠ 0) (hsum : sks.sum ≠ 0) :
    e.fastAggregateVerifyRFC H
      (sks.map e.publicKey) m (blsAggregate (sks.map fun x ↦ blsSign H x m)) := by
  refine ⟨by simpa only [ne_eq, List.map_eq_nil_iff] using hne, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hX
    rw [keyValidate, ne_eq, e.publicKey_eq_zero_iff]
    exact hkeys x hx
  · rw [keyValidate, e.publicKey_list_sum, ne_eq, e.publicKey_eq_zero_iff]
    exact hsum
  · rw [e.publicKey_list_sum, blsAggregate_sign_eq]
    exact e.verifyRaw_sign H sks.sum m

/-- Correctness of unchecked `FastAggregateVerify` for a common message `m` (`main.tex:101`). -/
theorem fastAggregateVerifyUnchecked_aggregate {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (sks : List (ZMod r)) (m : M)
    (hne : sks ≠ []) (hkeys : ∀ x ∈ sks, x ≠ 0) :
    e.fastAggregateVerifyUnchecked H
      (sks.map e.publicKey) m (blsAggregate (sks.map fun x ↦ blsSign H x m)) := by
  refine ⟨by simpa only [ne_eq, List.map_eq_nil_iff] using hne, ?_, ?_⟩
  · intro X hX
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hX
    rw [keyValidate, ne_eq, e.publicKey_eq_zero_iff]
    exact hkeys x hx
  · rw [e.publicKey_list_sum, blsAggregate_sign_eq]
    exact e.verifyRaw_sign H sks.sum m

/-- **Rogue public-key attack** (`main.tex:95`, Section 2.2.1): given a victim public key
`X₁ = x₁ • P₁`, an attacker chooses any scalar `x₂`, publishes the rogue key `X₂ = x₂ • P₁ - X₁`
and signature `σ = x₂ • H(m)`, and passes `aggregateVerifyRaw` on `([X₁, X₂], [m, m])` without
the victim ever signing `m`. Moreover, if `x₁ ≠ 0` and `x₂ ≠ x₁`, both keys pass `keyValidate`,
so `aggregateVerifyPoP` also accepts. -/
theorem rogue_public_key_attack {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (x₁ x₂ : ZMod r) (m : M) :
    e.aggregateVerifyRaw H [e.publicKey x₁, e.publicKey x₂ - e.publicKey x₁] [m, m]
        (blsSign H x₂ m) ∧
      (x₁ ≠ 0 → x₂ ≠ x₁ →
        e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey x₂ - e.publicKey x₁] [m, m]
          (blsSign H x₂ m)) := by
  have hsum : e.publicKey x₁ + (e.publicKey x₂ - e.publicKey x₁) = e.publicKey x₂ :=
    add_sub_cancel _ _
  have hraw : e.aggregateVerifyRaw H
      [e.publicKey x₁, e.publicKey x₂ - e.publicKey x₁] [m, m] (blsSign H x₂ m) := by
    refine ⟨rfl, ?_⟩
    simp only [aggregatePairingProd, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← pair_add_left, hsum]
    exact e.verifyRaw_sign H x₂ m
  refine ⟨hraw, fun hx₁ hne ↦ ⟨List.cons_ne_nil _ _, ?_, hraw⟩⟩
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl
  · rwa [keyValidate, ne_eq, e.publicKey_eq_zero_iff]
  · rw [keyValidate, sub_ne_zero]
    exact fun h ↦ hne (e.publicKey_injective h)

/-- The rogue public-key attack (`main.tex:95`) also passes RFC v4 `FastAggregateVerify` whenever
`x₁ ≠ 0`, `x₂ ≠ 0`, and `x₂ ≠ x₁` (since `X₁ + X₂ = x₂ • P₁ ≠ 0`). -/
theorem rogue_public_key_attack_fast {M : Type uM} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₂ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hne : x₂ ≠ x₁) (m : M) :
    e.fastAggregateVerifyRFC H [e.publicKey x₁, e.publicKey x₂ - e.publicKey x₁] m
      (blsSign H x₂ m) := by
  have hsum : ([e.publicKey x₁, e.publicKey x₂ - e.publicKey x₁] : List G₁).sum =
      e.publicKey x₂ := by
    simp only [List.sum_cons, List.sum_nil, add_zero, add_sub_cancel]
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rwa [keyValidate, ne_eq, e.publicKey_eq_zero_iff]
    · rw [keyValidate, sub_ne_zero]
      exact fun h ↦ hne (e.publicKey_injective h)
  · rw [keyValidate, hsum, ne_eq, e.publicKey_eq_zero_iff]
    exact hx₂
  · rw [hsum]
    exact e.verifyRaw_sign H x₂ m

end BilinearPairing

end Papers.arxiv_2104_12255
