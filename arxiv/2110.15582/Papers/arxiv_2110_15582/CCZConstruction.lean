module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2110_15582.Defs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit CCZ-Equivalence Construction from Trivially Intersecting WZ Spaces

This module formalizes Proposition 2.2 (`prop-wz-disj`) and the resulting APN permutation
construction (Section 6.2) of Benjamin Chase and Petr Lisoněk, *Construction of APN permutations
via Walsh zero spaces* (`arXiv:2110.15582v1`):

* `traceBilinForm`, `traceBilinForm_nondegenerate`, `exists_trace_dualBasis`: the symmetric
  nondegenerate trace bilinear form $(x, y) \mapsto \mathrm{Tr}(xy)$ over $\mathbb{F}_2$ and
  existence of dual bases $\{\alpha_i\}, \{\beta_i\}$ with $\mathrm{Tr}(\alpha_i\beta_j) =
  \delta_{i,j}$.
* `traceProdDualEquiv`: the $\mathbb{F}_2$-linear isomorphism
  $F \times F \simeq (F \times F)^*$ induced by $(a, b) \mapsto ((x, y) \mapsto
  \mathrm{Tr}(ax + by))$.
* `wzProj`, `card_nonzero_trace_ne_zero_of_isWZSpace`, `bijective_proj_of_isWZSpace`: the linear
  projection associated with a basis of a WZ space, the constant Hamming weight $2^{n-1}$ of
  nonzero codewords (the simplex code step), and bijectivity of $x \mapsto L(x, f(x))$ via
  character orthogonality.
* `prop_wz_disj`: if `f : F → F` admits two trivially intersecting WZ spaces `S` and `T`, then
  `f` is CCZ-equivalent to a permutation `g : F → F`.
* `exists_apn_perm_cczEquiv_of_trivially_intersecting`: if in addition `f` is APN, then `g` is
  an APN permutation CCZ-equivalent to `f`.
-/

public section

namespace Papers.arxiv_2110_15582

/-! ### 1. Trace Bilinear Form, Dual Bases, and Product Duality -/

section TraceBilin

/-- The absolute trace bilinear form $(x, y) \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(xy)$ on `F`. -/
noncomputable def traceBilinForm (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    LinearMap.BilinForm (ZMod 2) F :=
  LinearMap.mk₂ (ZMod 2) (fun x y : F ↦ Algebra.trace (ZMod 2) F (x * y))
    (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
    (fun c x y ↦ by rw [smul_mul_assoc, map_smul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun c x y ↦ by rw [mul_smul_comm, map_smul])

/-- Definitional unfolding of `traceBilinForm`. -/
theorem traceBilinForm_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    traceBilinForm F =
      LinearMap.mk₂ (ZMod 2) (fun x y : F ↦ Algebra.trace (ZMod 2) F (x * y))
        (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
        (fun c x y ↦ by rw [smul_mul_assoc, map_smul])
        (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
        (fun c x y ↦ by rw [mul_smul_comm, map_smul]) := by
  rfl

/-- Evaluation of `traceBilinForm`. -/
@[simp]
theorem traceBilinForm_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] (x y : F) :
    traceBilinForm F x y = Algebra.trace (ZMod 2) F (x * y) := by
  rfl

/-- `traceBilinForm` is symmetric. -/
theorem traceBilinForm_isSymm (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    (traceBilinForm F).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

/-- `traceBilinForm` is nondegenerate on any finite field `F` over `ZMod 2`. -/
theorem traceBilinForm_nondegenerate (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (traceBilinForm F).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · by_contra hx0
    obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero hx0
    exact hy (hx y)
  · by_contra hy0
    obtain ⟨x, hx⟩ := exists_trace_mul_ne_zero hy0
    have hxy := hy x
    rw [traceBilinForm_apply, mul_comm] at hxy
    exact hx hxy

/-- Every `ZMod 2`-basis `α` of `F` admits a trace-dual basis `β` satisfying
$\mathrm{Tr}(\alpha_i \beta_j) = \delta_{i, j}$. -/
theorem exists_trace_dualBasis {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (α : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F) :
    ∃ β : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F,
      ∀ i j, Algebra.trace (ZMod 2) F (α i * β j) = if i = j then 1 else 0 := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let hnd := traceBilinForm_nondegenerate F
  let hsym := traceBilinForm_isSymm F
  refine ⟨(traceBilinForm F).dualBasis hnd α, fun i j ↦ ?_⟩
  exact LinearMap.BilinForm.apply_dualBasis_right hnd hsym α i j

/-- The trace bilinear form $((a, b), (x, y)) \mapsto \mathrm{Tr}(ax + by)$ on `F × F`. -/
noncomputable def traceProdBilinForm (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    LinearMap.BilinForm (ZMod 2) (F × F) :=
  LinearMap.mk₂ (ZMod 2) (fun p q : F × F ↦ Algebra.trace (ZMod 2) F (p.1 * q.1 + p.2 * q.2))
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]
      abel)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← smul_add, map_smul])
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]
      abel)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add, map_smul])

/-- Definitional unfolding of `traceProdBilinForm`. -/
theorem traceProdBilinForm_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    traceProdBilinForm F =
      LinearMap.mk₂ (ZMod 2)
        (fun p q : F × F ↦ Algebra.trace (ZMod 2) F (p.1 * q.1 + p.2 * q.2))
        (fun p₁ p₂ q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]
          abel)
        (fun c p q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← smul_add, map_smul])
        (fun p q₁ q₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]
          abel)
        (fun c p q ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add, map_smul]) := by
  rfl

/-- Evaluation of `traceProdBilinForm`. -/
@[simp]
theorem traceProdBilinForm_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] (p q : F × F) :
    traceProdBilinForm F p q = Algebra.trace (ZMod 2) F (p.1 * q.1 + p.2 * q.2) := by
  rfl

/-- `traceProdBilinForm` is nondegenerate on `F × F`. -/
theorem traceProdBilinForm_nondegenerate (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (traceProdBilinForm F).Nondegenerate := by
  have hsep : ∀ p : F × F,
      (∀ q : F × F, Algebra.trace (ZMod 2) F (p.1 * q.1 + p.2 * q.2) = 0) → p = 0 := by
    intro p hp
    have hp1 : p.1 = 0 := by
      by_contra h1
      obtain ⟨x, hx⟩ := exists_trace_mul_ne_zero h1
      have h0 := hp (x, 0)
      simp only [mul_zero, add_zero] at h0
      exact hx h0
    have hp2 : p.2 = 0 := by
      by_contra h2
      obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero h2
      have h0 := hp (0, y)
      simp only [mul_zero, zero_add] at h0
      exact hy h0
    exact Prod.ext hp1 hp2
  refine ⟨fun p hp ↦ hsep p hp, fun q hq ↦ hsep q fun p ↦ ?_⟩
  have h0 := hq p
  rw [traceProdBilinForm_apply, mul_comm p.1, mul_comm p.2] at h0
  exact h0

/-- The `ZMod 2`-linear isomorphism `(F × F) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (F × F)` sending
`(a, b)` to `(x, y) ↦ Algebra.trace (ZMod 2) F (a * x + b * y)`. -/
noncomputable def traceProdDualEquiv (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    (F × F) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (F × F) :=
  have : Module.Finite (ZMod 2) (F × F) := Module.Finite.of_finite
  (traceProdBilinForm F).toDual (traceProdBilinForm_nondegenerate F)

/-- Definitional unfolding of `traceProdDualEquiv`. -/
theorem traceProdDualEquiv_def (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    traceProdDualEquiv F =
      have : Module.Finite (ZMod 2) (F × F) := Module.Finite.of_finite
      (traceProdBilinForm F).toDual (traceProdBilinForm_nondegenerate F) := by
  rfl

/-- Evaluation of `traceProdDualEquiv`. -/
@[simp]
theorem traceProdDualEquiv_apply {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (p q : F × F) :
    traceProdDualEquiv F p q = Algebra.trace (ZMod 2) F (p.1 * q.1 + p.2 * q.2) := by
  rfl

end TraceBilin

/-! ### 2. WZ-Space Linear Projection, Simplex Code Weight, and Bijectivity -/

section WZProjection

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The `ZMod 2`-linear map `F × F → F` associated with a tuple `B : Fin n → F × F` and a basis
`β : Fin n → F`: `wzProj B β (x, y) = ∑ i, Tr((B i).1 * x + (B i).2 * y) • β i`. -/
noncomputable def wzProj {n : ℕ} (B : Fin n → F × F) (β : Fin n → F) :
    (F × F) →ₗ[ZMod 2] F where
  toFun p := ∑ i : Fin n, Algebra.trace (ZMod 2) F ((B i).1 * p.1 + (B i).2 * p.2) • β i
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← map_add]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add, mul_add]
    abel
  map_smul' c p := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← smul_eq_mul c, ← map_smul]
    congr 2
    simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_add]

/-- Definitional unfolding of `wzProj`. -/
theorem wzProj_def {n : ℕ} (B : Fin n → F × F) (β : Fin n → F) :
    (wzProj B β : (F × F) → F) =
      fun p ↦ ∑ i : Fin n, Algebra.trace (ZMod 2) F ((B i).1 * p.1 + (B i).2 * p.2) • β i := by
  rfl

/-- Evaluation of `wzProj`. -/
@[simp]
theorem wzProj_apply {n : ℕ} (B : Fin n → F × F) (β : Fin n → F) (p : F × F) :
    wzProj B β p =
      ∑ i : Fin n, Algebra.trace (ZMod 2) F ((B i).1 * p.1 + (B i).2 * p.2) • β i := by
  rfl

/-- Dual-trace formula for `wzProj`: multiplying `wzProj B β p` by `c` and taking the trace
produces the trace inner product of `p` with `∑ i, Tr(c * β i) • B i`. -/
theorem trace_mul_wzProj {n : ℕ} (B : Fin n → F × F) (β : Fin n → F) (c : F) (p : F × F) :
    let u : F × F := ∑ i : Fin n, Algebra.trace (ZMod 2) F (c * β i) • B i
    Algebra.trace (ZMod 2) F (c * wzProj B β p) =
      Algebra.trace (ZMod 2) F (u.1 * p.1 + u.2 * p.2) := by
  dsimp only
  rw [wzProj_apply, Finset.mul_sum, map_sum]
  have h1 :
      ∑ i : Fin n,
          Algebra.trace (ZMod 2) F
            (c * (Algebra.trace (ZMod 2) F ((B i).1 * p.1 + (B i).2 * p.2) • β i)) =
        ∑ i : Fin n,
          Algebra.trace (ZMod 2) F
            (Algebra.trace (ZMod 2) F (c * β i) • ((B i).1 * p.1 + (B i).2 * p.2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, ← map_sum]
  congr 1
  simp only [smul_add, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, Finset.sum_mul, smul_mul_assoc]

/-- The dual image `c ↦ ((x, y) ↦ Tr(c * wzProj B β (x, y)))` of `wzProj` built from a basis
`bS` of a subspace `S` and a basis `β` of `F` equals `S.map (traceProdDualEquiv F).toLinearMap`. -/
theorem range_dual_wzProj [Finite F] {S : Submodule (ZMod 2) (F × F)}
    (bS : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) S)
    (β : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F) :
    LinearMap.range
        ((LinearMap.lcomp (ZMod 2) (ZMod 2) (wzProj (fun i ↦ (bS i : F × F)) β)).comp
          (traceBilinForm F)) =
      S.map (traceProdDualEquiv F).toLinearMap := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  obtain ⟨α, hαβ⟩ := exists_trace_dualBasis β
  ext φ
  simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨∑ i, Algebra.trace (ZMod 2) F (c * β i) • (bS i : F × F), ?_, ?_⟩
    · exact S.sum_mem fun i _ ↦ S.smul_mem _ (bS i).2
    · refine LinearMap.ext fun p ↦ ?_
      rw [traceProdDualEquiv_apply, LinearMap.lcomp_apply, traceBilinForm_apply]
      exact (trace_mul_wzProj (fun i ↦ (bS i : F × F)) β c p).symm
  · rintro ⟨u, huS, rfl⟩
    let c : F := ∑ j, (bS.repr ⟨u, huS⟩ j) • α j
    refine ⟨c, ?_⟩
    refine LinearMap.ext fun p ↦ ?_
    rw [LinearMap.lcomp_apply, traceBilinForm_apply, traceProdDualEquiv_apply]
    have hcoeff : ∀ i, Algebra.trace (ZMod 2) F (c * β i) = bS.repr ⟨u, huS⟩ i := by
      intro i
      dsimp only [c]
      rw [Finset.sum_mul, map_sum]
      calc
        ∑ j, Algebra.trace (ZMod 2) F ((bS.repr ⟨u, huS⟩ j • α j) * β i)
            = ∑ j, (bS.repr ⟨u, huS⟩ j) * (if i = j then (1 : ZMod 2) else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (α j), hαβ i j]
        _ = bS.repr ⟨u, huS⟩ i := by simp
    have hu_eq : ∑ i, Algebra.trace (ZMod 2) F (c * β i) • (bS i : F × F) = u := by
      simp_rw [hcoeff]
      have hsum := congrArg Subtype.val (bS.sum_repr ⟨u, huS⟩)
      rw [Submodule.coe_sum] at hsum
      exact hsum
    have htr := trace_mul_wzProj (fun i ↦ (bS i : F × F)) β c p
    dsimp only at htr
    rw [htr, hu_eq]

/-- Balancedness at a Walsh zero: if `(a, b)` is a Walsh zero of `f`, then exactly `2 ^ (n - 1)`
inputs `x : F` satisfy `Algebra.trace (ZMod 2) F (a * x + b * f x) ≠ 0`. -/
theorem card_trace_ne_zero_of_isWalshZero [Finite F] {f : F → F} {a b : F}
    (h : IsWalshZero f a b) :
    Nat.card {x : F // Algebra.trace (ZMod 2) F (a * x + b * f x) ≠ 0} =
      2 ^ (Module.finrank (ZMod 2) F - 1) := by
  classical
  let _ := Fintype.ofFinite F
  let P : F → Prop := fun x ↦ Algebra.trace (ZMod 2) F (a * x + b * f x) = 0
  have hw : ∑ x : F, walshChar (a * x + b * f x) = 0 := by
    rw [← walshTransform_eq_sum]
    exact isWalshZero_iff.mp h
  have hsum :
      ((Finset.univ.filter P).card : ℤ) - ((Finset.univ.filter (fun x ↦ ¬ P x)).card : ℤ) = 0 := by
    have hsplit :
        ∑ x : F, walshChar (a * x + b * f x) =
          ((Finset.univ.filter P).card : ℤ) -
            ((Finset.univ.filter (fun x ↦ ¬ P x)).card : ℤ) := by
      simp_rw [walshChar_eq_ite]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, mul_one,
        nsmul_eq_mul, mul_neg_one, sub_eq_add_neg]
    linarith
  have htot :
      (Finset.univ.filter P).card + (Finset.univ.filter (fun x ↦ ¬ P x)).card = Fintype.card F := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    have hunion :
        Finset.univ.filter P ∪ Finset.univ.filter (fun x ↦ ¬ P x) = Finset.univ := by
      ext x
      simp [em]
    rw [hunion, Finset.card_univ]
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_finrank F]
  have hpos : 0 < Module.finrank (ZMod 2) F := finrank_pos_of_algebra F
  have hpow : 2 ^ Module.finrank (ZMod 2) F = 2 * 2 ^ (Module.finrank (ZMod 2) F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  have hne : (Finset.univ.filter (fun x ↦ ¬ P x)).card = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hne

/-- Simplex-code Hamming-weight characterization: when `f 0 = 0`, for every nonzero `(a, b)` in a
WZ space `S` of `f`, the codeword `x ↦ Tr(a * x + b * f x)` indexed by `F \ {0}` has Hamming
weight `2 ^ (Module.finrank (ZMod 2) F - 1)`. -/
theorem card_nonzero_trace_ne_zero_of_isWZSpace [Finite F] {f : F → F} (hf0 : f 0 = 0)
    {S : Submodule (ZMod 2) (F × F)} (hS : IsWZSpace f S)
    {a b : F} (hab : (a, b) ∈ S) (hne : (a, b) ≠ (0, 0)) :
    Nat.card {x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F (a * x + b * f x) ≠ 0} =
      2 ^ (Module.finrank (ZMod 2) F - 1) := by
  have heq :
      {x : F // x ≠ 0 ∧ Algebra.trace (ZMod 2) F (a * x + b * f x) ≠ 0} ≃
        {x : F // Algebra.trace (ZMod 2) F (a * x + b * f x) ≠ 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      constructor
      · exact And.right
      · intro htr
        refine ⟨?_, htr⟩
        rintro rfl
        simp [hf0] at htr
  rw [Nat.card_congr heq]
  exact card_trace_ne_zero_of_isWalshZero ((isWZSpace_iff.mp hS).2 (a, b) hab hne)

/-- Key bijectivity criterion via character orthogonality: if a linear map `L : F × F → F`
satisfies `∑ x, walshChar (c * L (x, f x)) = 0` for all `c ≠ 0`, then `x ↦ L (x, f x)` is
bijective on `F`. -/
theorem bijective_proj_of_isWZSpace [Fintype F] {f : F → F} (L : (F × F) →ₗ[ZMod 2] F)
    (hL : ∀ c : F, c ≠ 0 → ∑ x : F, walshChar (c * L (x, f x)) = 0) :
    Function.Bijective (fun x : F ↦ L (x, f x)) := by
  classical
  refine Finite.surjective_iff_bijective.mp fun z ↦ ?_
  have h_lhs :
      ∑ c : F, ∑ x : F, walshChar (c * (L (x, f x) + z)) = (Fintype.card F : ℤ) := by
    rw [Finset.sum_eq_single (0 : F)]
    · simp
    · intro c _ hc
      have hfac :
          ∑ x : F, walshChar (c * (L (x, f x) + z)) =
            walshChar (c * z) * ∑ x : F, walshChar (c * L (x, f x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_add, walshChar_add, mul_comm]
      rw [hfac, hL c hc, mul_zero]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have h_rhs :
      ∑ c : F, ∑ x : F, walshChar (c * (L (x, f x) + z)) =
        ((Finset.univ.filter fun x : F ↦ L (x, f x) = z).card : ℤ) * (Fintype.card F : ℤ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : F,
        ∑ c : F, walshChar (c * (L (x, f x) + z)) =
          if L (x, f x) = z then (Fintype.card F : ℤ) else 0 := by
      intro x
      have hcomm :
          ∑ c : F, walshChar (c * (L (x, f x) + z)) =
            ∑ c : F, walshChar ((L (x, f x) + z) * c) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
      rw [hcomm, sum_walshChar_mul]
      have hiff : L (x, f x) + z = 0 ↔ L (x, f x) = z := by
        constructor
        · intro h
          have h1 := congrArg (· + z) h
          simp only [add_assoc, add_self_eq_zero_of_algebra, add_zero, zero_add] at h1
          exact h1
        · rintro rfl
          exact add_self_eq_zero_of_algebra _
      simp only [hiff]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hcard_pos : (0 : ℤ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hfib : (Finset.univ.filter fun x : F ↦ L (x, f x) = z).card = 1 := by
    have hmul :
        ((Finset.univ.filter fun x : F ↦ L (x, f x) = z).card : ℤ) * (Fintype.card F : ℤ) =
          1 * (Fintype.card F : ℤ) := by
      rw [one_mul, ← h_rhs, h_lhs]
    have hcast := mul_right_cancel₀ hcard_pos.ne' hmul
    exact Nat.cast_injective hcast
  have hne : (Finset.univ.filter fun x : F ↦ L (x, f x) = z).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- For a WZ space `S` of `f` with basis `bS` and any basis `β` of `F`, the map
`x ↦ wzProj (fun i ↦ (bS i : F × F)) β (x, f x)` is bijective on `F`. -/
theorem bijective_wzProj_of_isWZSpace [Finite F] {f : F → F} {S : Submodule (ZMod 2) (F × F)}
    (hS : IsWZSpace f S)
    (bS : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) S)
    (β : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) F) :
    Function.Bijective (fun x : F ↦ wzProj (fun i ↦ (bS i : F × F)) β (x, f x)) := by
  let _ := Fintype.ofFinite F
  refine bijective_proj_of_isWZSpace (wzProj (fun i ↦ (bS i : F × F)) β) fun c hc ↦ ?_
  let u : F × F := ∑ i, Algebra.trace (ZMod 2) F (c * β i) • (bS i : F × F)
  have huS : u ∈ S := S.sum_mem fun i _ ↦ S.smul_mem _ (bS i).2
  have hu0 : u ≠ (0, 0) := by
    intro hu
    have hu_sub : ∑ i, Algebra.trace (ZMod 2) F (c * β i) • bS i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      exact hu
    have hcoeff : ∀ i, Algebra.trace (ZMod 2) F (c * β i) = 0 :=
      Fintype.linearIndependent_iff.mp bS.linearIndependent _ hu_sub
    obtain ⟨y, hy⟩ := exists_trace_mul_ne_zero hc
    have htr0 : Algebra.trace (ZMod 2) F (c * y) = 0 := by
      rw [← β.sum_repr y, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_smul_comm, map_smul, hcoeff i, smul_zero]
    exact hy htr0
  have hsum :
      ∑ x : F, walshChar (c * wzProj (fun i ↦ (bS i : F × F)) β (x, f x)) =
        walshTransform f u.1 u.2 := by
    rw [walshTransform_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [walshChar_def]
    congr 2
    exact trace_mul_wzProj (fun i ↦ (bS i : F × F)) β c (x, f x)
  rw [hsum]
  exact isWalshZero_iff.mp ((isWZSpace_iff.mp hS).2 u huS hu0)

end WZProjection

/-! ### 3. Proposition 2.2 (`prop-wz-disj`) and APN Permutation Corollary -/

section MainTheorems

private theorem isCCZEquiv_add_const {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (f : F → F) (c : F) :
    Function.IsCCZEquiv f (fun x ↦ f x + c) := by
  refine ⟨AffineEquiv.constVAdd (ZMod 2) (F × F) (0, c), ?_⟩
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, AffineEquiv.constVAdd_apply, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    refine ⟨x, ?_⟩
    exact Prod.ext (by simpa using congrArg Prod.fst h)
      (by simpa [add_comm] using congrArg Prod.snd h)
  · rintro ⟨x, h⟩
    refine ⟨(x, f x), ⟨x, rfl⟩, ?_⟩
    exact Prod.ext (by simpa using congrArg Prod.fst h)
      (by simpa [add_comm] using congrArg Prod.snd h)

/-- If a function `f : F → F` admits two Walsh zero spaces `S` and `T` that intersect trivially,
then `f` is CCZ-equivalent to a permutation `g : F → F`. -/
theorem prop_wz_disj {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {f : F → F} {S T : Submodule (ZMod 2) (F × F)}
    (hS : IsWZSpace f S) (hT : IsWZSpace f T) (hST : IntersectTrivially S T) :
    ∃ g : F → F, Function.Bijective g ∧ Function.IsCCZEquiv f g := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) (F × F) := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) S := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) T := Module.Finite.of_finite
  let f₀ : F → F := fun x ↦ f x + f 0
  have hccz0 : Function.IsCCZEquiv f f₀ := isCCZEquiv_add_const f (f 0)
  have hS₀ : IsWZSpace f₀ S := (isWZSpace_add_const f (f 0) S).mpr hS
  have hT₀ : IsWZSpace f₀ T := (isWZSpace_add_const f (f 0) T).mpr hT
  have hdimS : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) F := (isWZSpace_iff.mp hS₀).1
  have hdimT : Module.finrank (ZMod 2) T = Module.finrank (ZMod 2) F := (isWZSpace_iff.mp hT₀).1
  let α := Module.finBasis (ZMod 2) F
  obtain ⟨β, _⟩ := exists_trace_dualBasis α
  let bS : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) S :=
    Module.finBasisOfFinrankEq (ZMod 2) S hdimS
  let bT : Module.Basis (Fin (Module.finrank (ZMod 2) F)) (ZMod 2) T :=
    Module.finBasisOfFinrankEq (ZMod 2) T hdimT
  let L₁ : (F × F) →ₗ[ZMod 2] F := wzProj (fun i ↦ (bS i : F × F)) β
  let L₂ : (F × F) →ₗ[ZMod 2] F := wzProj (fun i ↦ (bT i : F × F)) β
  let L : (F × F) →ₗ[ZMod 2] (F × F) := L₁.prod L₂
  have hsup : S ⊔ T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [intersectTrivially_iff.mp hST, finrank_bot, add_zero, hdimS, hdimT] at hdim
    rw [hdim, Module.finrank_prod]
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hL1 : L₁ p = 0 := congrArg Prod.fst hp
    have hL2 : L₂ p = 0 := congrArg Prod.snd hp
    have hS_orth : ∀ q ∈ S, Algebra.trace (ZMod 2) F (q.1 * p.1 + q.2 * p.2) = 0 := by
      have hb : ∀ i, Algebra.trace (ZMod 2) F ((bS i : F × F).1 * p.1 + (bS i : F × F).2 * p.2) =
          0 :=
        Fintype.linearIndependent_iff.mp β.linearIndependent _ hL1
      intro q hq
      have hq' : q = ∑ i, (bS.repr ⟨q, hq⟩ i) • (bS i : F × F) := by
        have h1 := congrArg Subtype.val (bS.sum_repr ⟨q, hq⟩)
        rw [Submodule.coe_sum] at h1
        exact h1.symm
      rw [hq']
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_mul,
        ← Finset.sum_add_distrib, map_sum, smul_mul_assoc, ← smul_add, map_smul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hb i, smul_zero]
    have hT_orth : ∀ q ∈ T, Algebra.trace (ZMod 2) F (q.1 * p.1 + q.2 * p.2) = 0 := by
      have hb : ∀ i, Algebra.trace (ZMod 2) F ((bT i : F × F).1 * p.1 + (bT i : F × F).2 * p.2) =
          0 :=
        Fintype.linearIndependent_iff.mp β.linearIndependent _ hL2
      intro q hq
      have hq' : q = ∑ i, (bT.repr ⟨q, hq⟩ i) • (bT i : F × F) := by
        have h1 := congrArg Subtype.val (bT.sum_repr ⟨q, hq⟩)
        rw [Submodule.coe_sum] at h1
        exact h1.symm
      rw [hq']
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_mul,
        ← Finset.sum_add_distrib, map_sum, smul_mul_assoc, ← smul_add, map_smul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hb i, smul_zero]
    have hall : ∀ q : F × F, traceProdBilinForm F q p = 0 := by
      intro q
      have hq : q ∈ S ⊔ T := by rw [hsup]; trivial
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Submodule.mem_sup.mp hq
      rw [map_add, LinearMap.add_apply, traceProdBilinForm_apply, traceProdBilinForm_apply,
        hS_orth q₁ hq₁, hT_orth q₂ hq₂, add_zero]
    exact (traceProdBilinForm_nondegenerate F).2 p hall
  have hL_bij : Function.Bijective L := Finite.injective_iff_bijective.mp hL_inj
  let φ₁ : F → F := fun x ↦ L₁ (x, f₀ x)
  let φ₂ : F → F := fun x ↦ L₂ (x, f₀ x)
  have hφ₁ : Function.Bijective φ₁ := bijective_wzProj_of_isWZSpace hS₀ bS β
  have hφ₂ : Function.Bijective φ₂ := bijective_wzProj_of_isWZSpace hT₀ bT β
  let e₁ : F ≃ F := Equiv.ofBijective φ₁ hφ₁
  let g : F → F := φ₂ ∘ e₁.symm
  have hg_bij : Function.Bijective g := hφ₂.comp e₁.symm.bijective
  have hccz1 : Function.IsCCZEquiv f₀ g := by
    refine ⟨(LinearEquiv.ofBijective L hL_bij).toAffineEquiv, ?_⟩
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.ofBijective_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, h⟩
      refine ⟨φ₁ x, ?_⟩
      have h1 : φ₁ x = u := congrArg Prod.fst h
      have h2 : φ₂ x = v := congrArg Prod.snd h
      have hx : e₁.symm (φ₁ x) = x := e₁.symm_apply_apply x
      exact Prod.ext h1 (by simp only [g, Function.comp_apply, hx, h2])
    · rintro ⟨w, h⟩
      have h1 : w = u := congrArg Prod.fst h
      have h2 : g w = v := congrArg Prod.snd h
      refine ⟨(e₁.symm w, f₀ (e₁.symm w)), ⟨e₁.symm w, rfl⟩, ?_⟩
      have hw : φ₁ (e₁.symm w) = w := e₁.apply_symm_apply w
      exact Prod.ext (hw.trans h1) h2
  exact ⟨g, hg_bij, hccz0.trans hccz1⟩

/-- If an APN function `f : F → F` admits two trivially intersecting WZ spaces `S` and `T`, then
`f` is CCZ-equivalent to an APN permutation `g : F → F`. -/
theorem exists_apn_perm_cczEquiv_of_trivially_intersecting
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {f : F → F} (hf : Function.IsAPN f)
    {S T : Submodule (ZMod 2) (F × F)}
    (hS : IsWZSpace f S) (hT : IsWZSpace f T) (hST : IntersectTrivially S T) :
    ∃ g : F → F, Function.IsAPN g ∧ Function.Bijective g ∧ Function.IsCCZEquiv f g := by
  obtain ⟨g, hbij, hccz⟩ := prop_wz_disj hS hT hST
  exact ⟨g, hccz.isAPN_iff.mp hf, hbij, hccz⟩

end MainTheorems

end Papers.arxiv_2110_15582
