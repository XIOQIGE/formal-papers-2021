module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import Papers.arxiv_2109_00941.Defs
public import Papers.arxiv_2109_00941.Examples
public import Papers.arxiv_2109_00941.PrimitiveAxes

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2109.00941`, Sections 1–2.3)

Explicit compiling counterexamples on genuine `NonUnitalNonAssocRing` `F`-algebras for the
compiled-source discrepancies in Sections 1–2.3 of Rowen and Segev (`arXiv:2109.00941`,
`main.tex`): Definition 1.2(2)(ii), Albert's Fusion Theorem, Lemma 2.4(2), Theorem 2.9(ii), and
Lemma 2.10(4).
-/

@[expose] public section

namespace Papers.arxiv_2109_00941

section Erratum1_Def12_SetwiseEquality

/-- **Erratum 1 (`Def 1.2(2)(ii)`, `main.tex` l. 442)**: In `Example22i ℚ (1 / 2) (1 / 3)`,
the setwise products `B_L(a) * A_{1/2}(L_a)` and `A_{1/2}(L_a) * B_L(a)` are not equal:
`a ∈ B_L(a)` and `x ∈ A_{1/2}(L_a)` satisfy `a * x = (1/2) • x ≠ 0`, while every product
`v' * b'` with `v' ∈ A_{1/2}(L_a)` and `b' ∈ B_L(a)` is `0`. -/
theorem erratum1_leftZeroOne_mul_eigenspace_ne :
    ∃ b ∈ leftZeroOneSubspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)),
      ∃ v ∈ leftEigenspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2),
        ∀ b' ∈ leftZeroOneSubspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)),
          ∀ v' ∈ leftEigenspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2),
            b * v ≠ v' * b' := by
  have ha_mem : (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) ∈
      leftZeroOneSubspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) := by
    rw [leftZeroOneSubspace_def]
    refine Submodule.mem_sup.mpr ⟨ex1_a, ?_, 0, Submodule.zero_mem _, add_zero _⟩
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact ex1_a_mul_self
  have hx_mem : (ex1_x : Example22i ℚ (1 / 2) (1 / 3)) ∈
      leftEigenspace ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2) := by
    rw [Module.End.mem_eigenspace_iff]
    exact ex1_a_mul_x
  refine ⟨ex1_a, ha_mem, ex1_x, hx_mem, fun b' hb' v' hv' ↦ ?_⟩
  rw [leftZeroOneSubspace_def] at hb'
  obtain ⟨u₁, hu₁, u₀, hu₀, rfl⟩ := Submodule.mem_sup.mp hb'
  rw [Module.End.mem_eigenspace_iff, one_smul] at hu₁
  rw [Module.End.mem_eigenspace_iff, zero_smul] at hu₀
  rw [Module.End.mem_eigenspace_iff] at hv'
  have hv'_eq : v' = (v' 1) • ex1_x := by
    ext i; fin_cases i
    · dsimp only
      have h0 : v'.toFun 0 = (1 / 2 : ℚ) * v'.toFun 0 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 0) hv'
      change v'.toFun 0 = v'.toFun 1 * (0 : ℚ)
      linarith
    · dsimp only; change v'.toFun 1 = v'.toFun 1 * (1 : ℚ); ring
    · dsimp only
      have h2 : (0 : ℚ) = (1 / 2 : ℚ) * v'.toFun 2 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 2) hv'
      change v'.toFun 2 = v'.toFun 1 * (0 : ℚ)
      linarith
  have hu₁_eq : u₁ = (u₁ 0) • ex1_a := by
    ext i; fin_cases i
    · dsimp only; change u₁.toFun 0 = u₁.toFun 0 * (1 : ℚ); ring
    · dsimp only
      have h1 : (1 / 2 : ℚ) * u₁.toFun 1 = u₁.toFun 1 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 1) hu₁
      change u₁.toFun 1 = u₁.toFun 0 * (0 : ℚ)
      linarith
    · dsimp only
      have h2 : (0 : ℚ) = u₁.toFun 2 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 2) hu₁
      change u₁.toFun 2 = u₁.toFun 0 * (0 : ℚ)
      linarith
  have hu₀_eq : u₀ = (u₀ 2) • ex1_y := by
    ext i; fin_cases i
    · dsimp only
      have h0 : u₀.toFun 0 = 0 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 0) hu₀
      change u₀.toFun 0 = u₀.toFun 2 * (0 : ℚ)
      linarith
    · dsimp only
      have h1 : (1 / 2 : ℚ) * u₀.toFun 1 = 0 := by
        simpa [ex1_a, Example22i.mul_apply] using congrArg (fun z ↦ z 1) hu₀
      change u₀.toFun 1 = u₀.toFun 2 * (0 : ℚ)
      linarith
    · dsimp only; change u₀.toFun 2 = u₀.toFun 2 * (1 : ℚ); ring
  have h_rhs : v' * (u₁ + u₀) = 0 := by
    rw [hv'_eq, hu₁_eq, hu₀_eq, mul_add, smul_mul_assoc, mul_smul_comm, ex1_x_mul_a,
      smul_mul_assoc, mul_smul_comm, ex1_x_mul_y, smul_zero, smul_zero, smul_zero, smul_zero,
      add_zero]
  rw [h_rhs, ex1_a_mul_x]
  intro h_eq
  have h1 := congrArg (fun z ↦ z 1) h_eq
  simp at h1

end Erratum1_Def12_SetwiseEquality

section Erratum2_AlbertFusionTheorem

/-- 4-dimensional power-associative, non-flexible `ℚ`-algebra on `Fin 4 → ℚ` with basis
`(a, u, v, w)` where `a^2 = a`, `u * v = w`, `v * u = -w`, `a * w = w`. -/
@[ext]
structure AlbertCounterex4 where
  /-- Coordinate vector in `Fin 4 → ℚ`. -/
  toFun : Fin 4 → ℚ

instance : CoeFun AlbertCounterex4 (fun _ ↦ Fin 4 → ℚ) where
  coe := AlbertCounterex4.toFun

@[simp] theorem AlbertCounterex4.mk_apply (f : Fin 4 → ℚ) (i : Fin 4) :
    (⟨f⟩ : AlbertCounterex4) i = f i := rfl

instance : AddCommGroup AlbertCounterex4 where
  add p q := ⟨p.toFun + q.toFun⟩
  add_assoc p q r := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add p := by ext i; exact zero_add _
  add_zero p := by ext i; exact add_zero _
  nsmul n p := ⟨n • p.toFun⟩
  nsmul_zero p := by ext i; exact zero_nsmul _
  nsmul_succ n p := by ext i; exact succ_nsmul _ _
  neg p := ⟨-p.toFun⟩
  zsmul n p := ⟨n • p.toFun⟩
  zsmul_zero' p := by ext i; exact zero_zsmul _
  zsmul_succ' n p := by ext i; exact SubNegMonoid.zsmul_succ' n (p.toFun i)
  zsmul_neg' n p := by ext i; exact SubNegMonoid.zsmul_neg' n (p.toFun i)
  neg_add_cancel p := by ext i; exact neg_add_cancel _
  add_comm p q := by ext i; exact add_comm _ _

@[simp] theorem AlbertCounterex4.add_apply (p q : AlbertCounterex4) (i : Fin 4) :
    (p + q) i = p i + q i := rfl

@[simp] theorem AlbertCounterex4.zero_apply (i : Fin 4) : (0 : AlbertCounterex4) i = 0 := rfl

instance : Module ℚ AlbertCounterex4 where
  smul r p := ⟨r • p.toFun⟩
  one_smul p := by ext i; exact one_smul ℚ (p.toFun i)
  mul_smul r s p := by ext i; exact mul_smul r s (p.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r p q := by ext i; exact smul_add r (p.toFun i) (q.toFun i)
  add_smul r s p := by ext i; exact add_smul r s (p.toFun i)
  zero_smul p := by ext i; exact zero_smul ℚ (p.toFun i)

@[simp] theorem AlbertCounterex4.smul_apply (r : ℚ) (p : AlbertCounterex4) (i : Fin 4) :
    (r • p) i = r * p i := rfl

instance : Mul AlbertCounterex4 where
  mul p q := ⟨![p 0 * q 0, 0, 0, p 0 * q 3 + p 1 * q 2 - p 2 * q 1]⟩

theorem ac4_mul_apply (p q : AlbertCounterex4) :
    p * q = ⟨![p 0 * q 0, 0, 0, p 0 * q 3 + p 1 * q 2 - p 2 * q 1]⟩ := rfl

instance : NonUnitalNonAssocRing AlbertCounterex4 where
  left_distrib p q r := by
    ext i; fin_cases i
    · simp [ac4_mul_apply]; ring
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]; ring
  right_distrib p q r := by
    ext i; fin_cases i
    · simp [ac4_mul_apply]; ring
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]; ring
  zero_mul p := by ext i; fin_cases i <;> simp [ac4_mul_apply]
  mul_zero p := by ext i; fin_cases i <;> simp [ac4_mul_apply]

instance : SMulCommClass ℚ AlbertCounterex4 AlbertCounterex4 where
  smul_comm r p q := by
    ext i; fin_cases i
    · simp [ac4_mul_apply]; ring
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]; ring

instance : IsScalarTower ℚ AlbertCounterex4 AlbertCounterex4 where
  smul_assoc r p q := by
    ext i; fin_cases i
    · simp [ac4_mul_apply]; ring
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]
    · simp [ac4_mul_apply]; ring

theorem ac4_rightMulPow_succ (p : AlbertCounterex4) (n : ℕ) :
    rightMulPow p (n + 1) = ⟨![p 0 ^ (n + 2), 0, 0, p 0 ^ (n + 1) * p 3]⟩ := by
  induction n with
  | zero =>
    rw [rightMulPow_succ, rightMulPow_zero, ac4_mul_apply]
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
    · simp; ring
  | succ n ih =>
    rw [rightMulPow_succ, ih, ac4_mul_apply]
    ext i; fin_cases i
    · simp [pow_succ]; ring
    · simp
    · simp
    · simp [pow_succ]; ring

/-- **Erratum 2 (`Albert's Fusion Theorem`, `thmAl(ii)`, `main.tex` ll. 567–587)**:
Without flexibility (`IsFlexible A`), `A_{0,0}(a)` need not be a subalgebra in a power-associative
`ℚ`-algebra: in `AlbertCounterex4`, `u, v ∈ eigenspace₂ ℚ a 0 0` satisfy
`u * v = w ∉ eigenspace₂ ℚ a 0 0`. -/
theorem erratum2_albert_zeroZero_not_closed :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A)
      (_ : SMulCommClass ℚ A A) (_ : IsScalarTower ℚ A A) (_ : IsPowerAssociative A)
      (a u v : A),
      IsIdempotentElem a ∧
      ¬ IsFlexible A ∧
      u ∈ eigenspace₂ ℚ a 0 0 ∧
      v ∈ eigenspace₂ ℚ a 0 0 ∧
      u * v ∉ eigenspace₂ ℚ a 0 0 := by
  have hpa : IsPowerAssociative AlbertCounterex4 := ⟨fun p i j ↦ by
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [rightMulPow_zero, rightMulPow_succ, rightMulPow_zero, ac4_mul_apply]
      | succ j =>
        rw [rightMulPow_zero, ac4_rightMulPow_succ, ac4_rightMulPow_succ, ac4_mul_apply]
        ext k; fin_cases k
        · simp [pow_succ]; ring
        · simp
        · simp
        · simp [pow_succ]; ring
    | succ i =>
      cases j with
      | zero =>
        rw [rightMulPow_zero, ac4_rightMulPow_succ, ac4_rightMulPow_succ, ac4_mul_apply]
        ext k; fin_cases k
        · simp [pow_succ]
        · simp
        · simp
        · simp [pow_succ]
      | succ j =>
        rw [ac4_rightMulPow_succ, ac4_rightMulPow_succ, ac4_rightMulPow_succ, ac4_mul_apply]
        ext k; fin_cases k
        · simp [← pow_add]; ring
        · simp
        · simp
        · simp [← pow_add]; ring⟩
  let a : AlbertCounterex4 := ⟨![1, 0, 0, 0]⟩
  let u : AlbertCounterex4 := ⟨![0, 1, 0, 0]⟩
  let v : AlbertCounterex4 := ⟨![0, 0, 1, 0]⟩
  refine ⟨AlbertCounterex4, inferInstance, inferInstance, inferInstance, inferInstance, hpa,
    a, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, ac4_mul_apply]; ext i; fin_cases i <;> simp [a]
  · intro hflex
    have h : (((a + u) * v) * (a + u)) 3 = ((a + u) * (v * (a + u))) 3 :=
      congrArg (fun z ↦ z 3) (hflex.flexible (a + u) v)
    clear hflex
    rw [ac4_mul_apply, ac4_mul_apply, ac4_mul_apply, ac4_mul_apply] at h
    simp [a, u, v] at h
  · rw [mem_eigenspace₂_iff, ac4_mul_apply, ac4_mul_apply]
    constructor <;> (ext i; fin_cases i <;> simp [a, u])
  · rw [mem_eigenspace₂_iff, ac4_mul_apply, ac4_mul_apply]
    constructor <;> (ext i; fin_cases i <;> simp [a, v])
  · rw [mem_eigenspace₂_iff, ac4_mul_apply, ac4_mul_apply]
    intro ⟨hl, _⟩
    have h3 := congrArg (fun z ↦ z 3) hl
    simp [a, u, v] at h3

end Erratum2_AlbertFusionTheorem

section Erratum4_Lemma24

/-- 3-dimensional commutative `ℚ`-algebra `ℚ a ⊕ ℚ u ⊕ ℚ v` with `a^2 = a`,
`a * u = u * a = (1/2) u + v`, `a * v = v * a = (1/2) v`. -/
@[ext]
structure JordanBlock3 where
  /-- Coordinate vector in `Fin 3 → ℚ`. -/
  toFun : Fin 3 → ℚ

instance : CoeFun JordanBlock3 (fun _ ↦ Fin 3 → ℚ) where
  coe := JordanBlock3.toFun

@[simp] theorem JordanBlock3.mk_apply (f : Fin 3 → ℚ) (i : Fin 3) :
    (⟨f⟩ : JordanBlock3) i = f i := rfl

instance : AddCommGroup JordanBlock3 where
  add p q := ⟨p.toFun + q.toFun⟩
  add_assoc p q r := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add p := by ext i; exact zero_add _
  add_zero p := by ext i; exact add_zero _
  nsmul n p := ⟨n • p.toFun⟩
  nsmul_zero p := by ext i; exact zero_nsmul _
  nsmul_succ n p := by ext i; exact succ_nsmul _ _
  neg p := ⟨-p.toFun⟩
  zsmul n p := ⟨n • p.toFun⟩
  zsmul_zero' p := by ext i; exact zero_zsmul _
  zsmul_succ' n p := by ext i; exact SubNegMonoid.zsmul_succ' n (p.toFun i)
  zsmul_neg' n p := by ext i; exact SubNegMonoid.zsmul_neg' n (p.toFun i)
  neg_add_cancel p := by ext i; exact neg_add_cancel _
  add_comm p q := by ext i; exact add_comm _ _

@[simp] theorem JordanBlock3.add_apply (p q : JordanBlock3) (i : Fin 3) :
    (p + q) i = p i + q i := rfl

@[simp] theorem JordanBlock3.zero_apply (i : Fin 3) : (0 : JordanBlock3) i = 0 := rfl

instance : Module ℚ JordanBlock3 where
  smul r p := ⟨r • p.toFun⟩
  one_smul p := by ext i; exact one_smul ℚ (p.toFun i)
  mul_smul r s p := by ext i; exact mul_smul r s (p.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r p q := by ext i; exact smul_add r (p.toFun i) (q.toFun i)
  add_smul r s p := by ext i; exact add_smul r s (p.toFun i)
  zero_smul p := by ext i; exact zero_smul ℚ (p.toFun i)

@[simp] theorem JordanBlock3.smul_apply (r : ℚ) (p : JordanBlock3) (i : Fin 3) :
    (r • p) i = r * p i := rfl

instance : Mul JordanBlock3 where
  mul p q := ⟨![p 0 * q 0, (1 / 2 : ℚ) * (p 0 * q 1 + p 1 * q 0),
    (1 / 2 : ℚ) * (p 0 * q 2 + p 2 * q 0) + (p 0 * q 1 + p 1 * q 0)]⟩

theorem jb3_mul_apply (p q : JordanBlock3) :
    p * q = ⟨![p 0 * q 0, (1 / 2 : ℚ) * (p 0 * q 1 + p 1 * q 0),
      (1 / 2 : ℚ) * (p 0 * q 2 + p 2 * q 0) + (p 0 * q 1 + p 1 * q 0)]⟩ := rfl

instance : NonUnitalNonAssocRing JordanBlock3 where
  left_distrib p q r := by ext i; fin_cases i <;> (simp [jb3_mul_apply]; ring)
  right_distrib p q r := by ext i; fin_cases i <;> (simp [jb3_mul_apply]; ring)
  zero_mul p := by ext i; fin_cases i <;> simp [jb3_mul_apply]
  mul_zero p := by ext i; fin_cases i <;> simp [jb3_mul_apply]

instance : SMulCommClass ℚ JordanBlock3 JordanBlock3 where
  smul_comm r p q := by ext i; fin_cases i <;> (simp [jb3_mul_apply]; ring)

instance : IsScalarTower ℚ JordanBlock3 JordanBlock3 where
  smul_assoc r p q := by ext i; fin_cases i <;> (simp [jb3_mul_apply]; ring)

/-- **Erratum 4 (`Lemma 2.4(2)`, `acationscom20`, `main.tex` ll. 782–796)**:
Even when `L_a^2 - L_a = R_a^2 - R_a` holds for an idempotent `a`, without semisimplicity of
`L_a` and `R_a`, `A` need not be spanned by simultaneous eigenspaces `A_{μ, ν}(a)`. -/
theorem erratum4_nonSemisimple_not_spanned :
    ∃ (a u : JordanBlock3),
      IsIdempotentElem a ∧
      leftMul ℚ a ^ 2 - leftMul ℚ a = rightMul ℚ a ^ 2 - rightMul ℚ a ∧
      u ∉ (⨆ (μ : ℚ) (ν : ℚ), eigenspace₂ ℚ a μ ν) := by
  let a : JordanBlock3 := ⟨![1, 0, 0]⟩
  let u : JordanBlock3 := ⟨![0, 1, 0]⟩
  let v : JordanBlock3 := ⟨![0, 0, 1]⟩
  have hl_eq_r : leftMul ℚ a = rightMul ℚ a := by
    ext p i
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      jb3_mul_apply]
    fin_cases i <;> simp [a]
  refine ⟨a, u, ?_, by rw [hl_eq_r], ?_⟩
  · rw [IsIdempotentElem, jb3_mul_apply]; ext i; fin_cases i <;> simp [a]
  · have hle : (⨆ (μ : ℚ) (ν : ℚ), eigenspace₂ ℚ a μ ν) ≤
        Submodule.span ℚ ({a, v} : Set JordanBlock3) := by
      refine iSup_le fun μ ↦ iSup_le fun ν x hx ↦ ?_
      rw [mem_eigenspace₂_iff, jb3_mul_apply] at hx
      have h1 := congrArg (fun z ↦ z 1) hx.1
      have h2 := congrArg (fun z ↦ z 2) hx.1
      have h1' : (1 / 2 : ℚ) * x 1 = μ * x 1 := by simpa [a] using h1
      have h2' : (1 / 2 : ℚ) * x 2 + x 1 = μ * x 2 := by simpa [a] using h2
      have hx1 : x 1 = 0 := by
        by_cases h1_zero : x 1 = 0
        · exact h1_zero
        · have hμ : μ = 1 / 2 := mul_right_cancel₀ h1_zero (by linarith)
          rw [hμ] at h2'
          linarith
      have hx_eq : x = (x 0) • a + (x 2) • v := by
        ext i; fin_cases i <;> simp [a, v, hx1]
      rw [hx_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    intro hu
    have hmem := hle hu
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hu_eq⟩ := hmem
    have h1 := congrArg (fun z ↦ z 1) hu_eq
    simp [a, u, v] at h1

end Erratum4_Lemma24

section Erratum5_Theorem29

/-- 2-dimensional associative upper-triangular `ℚ`-algebra `ℚ E₁₁ ⊕ ℚ E₁₂` with
`E₁₁^2 = E₁₁`, `E₁₁ E₁₂ = E₁₂`, and `E₁₂ E₁₁ = E₁₂^2 = 0`. -/
@[ext]
structure UpperTri2 where
  /-- Coordinate vector in `Fin 2 → ℚ`. -/
  toFun : Fin 2 → ℚ

instance : CoeFun UpperTri2 (fun _ ↦ Fin 2 → ℚ) where
  coe := UpperTri2.toFun

@[simp] theorem UpperTri2.mk_apply (f : Fin 2 → ℚ) (i : Fin 2) :
    (⟨f⟩ : UpperTri2) i = f i := rfl

instance : AddCommGroup UpperTri2 where
  add p q := ⟨p.toFun + q.toFun⟩
  add_assoc p q r := by ext i; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add p := by ext i; exact zero_add _
  add_zero p := by ext i; exact add_zero _
  nsmul n p := ⟨n • p.toFun⟩
  nsmul_zero p := by ext i; exact zero_nsmul _
  nsmul_succ n p := by ext i; exact succ_nsmul _ _
  neg p := ⟨-p.toFun⟩
  zsmul n p := ⟨n • p.toFun⟩
  zsmul_zero' p := by ext i; exact zero_zsmul _
  zsmul_succ' n p := by ext i; exact SubNegMonoid.zsmul_succ' n (p.toFun i)
  zsmul_neg' n p := by ext i; exact SubNegMonoid.zsmul_neg' n (p.toFun i)
  neg_add_cancel p := by ext i; exact neg_add_cancel _
  add_comm p q := by ext i; exact add_comm _ _

@[simp] theorem UpperTri2.add_apply (p q : UpperTri2) (i : Fin 2) :
    (p + q) i = p i + q i := rfl

@[simp] theorem UpperTri2.zero_apply (i : Fin 2) : (0 : UpperTri2) i = 0 := rfl

@[simp] theorem UpperTri2.sub_apply (p q : UpperTri2) (i : Fin 2) :
    (p - q) i = p i - q i := (sub_eq_add_neg (p.toFun i) (q.toFun i)).symm

instance : Module ℚ UpperTri2 where
  smul r p := ⟨r • p.toFun⟩
  one_smul p := by ext i; exact one_smul ℚ (p.toFun i)
  mul_smul r s p := by ext i; exact mul_smul r s (p.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r p q := by ext i; exact smul_add r (p.toFun i) (q.toFun i)
  add_smul r s p := by ext i; exact add_smul r s (p.toFun i)
  zero_smul p := by ext i; exact zero_smul ℚ (p.toFun i)

@[simp] theorem UpperTri2.smul_apply (r : ℚ) (p : UpperTri2) (i : Fin 2) :
    (r • p) i = r * p i := rfl

instance : Mul UpperTri2 where
  mul p q := ⟨![p 0 * q 0, p 0 * q 1]⟩

theorem ut2_mul_apply (p q : UpperTri2) :
    p * q = ⟨![p 0 * q 0, p 0 * q 1]⟩ := rfl

instance : NonUnitalNonAssocRing UpperTri2 where
  left_distrib p q r := by ext i; fin_cases i <;> (simp [ut2_mul_apply]; ring)
  right_distrib p q r := by ext i; fin_cases i <;> (simp [ut2_mul_apply]; ring)
  zero_mul p := by ext i; fin_cases i <;> simp [ut2_mul_apply]
  mul_zero p := by ext i; fin_cases i <;> simp [ut2_mul_apply]

instance : SMulCommClass ℚ UpperTri2 UpperTri2 where
  smul_comm r p q := by ext i; fin_cases i <;> (simp [ut2_mul_apply]; ring)

instance : IsScalarTower ℚ UpperTri2 UpperTri2 where
  smul_assoc r p q := by ext i; fin_cases i <;> (simp [ut2_mul_apply]; ring)

theorem ut2_rightMulPow_succ (p : UpperTri2) (n : ℕ) :
    rightMulPow p (n + 1) = ⟨![p 0 ^ (n + 2), p 0 ^ (n + 1) * p 1]⟩ := by
  induction n with
  | zero =>
    rw [rightMulPow_succ, rightMulPow_zero, ut2_mul_apply]
    ext i; fin_cases i <;> simp; ring
  | succ n ih =>
    rw [rightMulPow_succ, ih, ut2_mul_apply]
    ext i; fin_cases i <;> (simp [pow_succ]; ring)

/-- **Erratum 5 (`Theorem 2.9(ii)`, `axi(ii)`, `main.tex` l. 893)**:
In `UpperTri2`, `E₁₂ ∈ leftEigenspace ℚ E₁₁ 1`, yet `E₁₂` is not in the range of
`leftMul ℚ E₁₁ * (leftMul ℚ E₁₁ + rightMul ℚ E₁₁ - 1)`. -/
theorem erratum5_theorem29_leftEigenspace_ne_range :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A)
      (_ : SMulCommClass ℚ A A) (_ : IsScalarTower ℚ A A) (_ : IsPowerAssociative A)
      (a e : A),
      IsIdempotentElem a ∧
      e ∈ leftEigenspace ℚ a 1 ∧
      e ∉ LinearMap.range (leftMul ℚ a * (leftMul ℚ a + rightMul ℚ a - 1)) := by
  have hpa : IsPowerAssociative UpperTri2 := ⟨fun p i j ↦ by
    cases i with
    | zero =>
      cases j with
      | zero =>
        rw [rightMulPow_zero, rightMulPow_succ, rightMulPow_zero, ut2_mul_apply]
      | succ j =>
        rw [rightMulPow_zero, ut2_rightMulPow_succ, ut2_rightMulPow_succ, ut2_mul_apply]
        ext k; fin_cases k
        · simp [pow_succ]; ring
        · simp [pow_succ]; ring
    | succ i =>
      cases j with
      | zero =>
        rw [rightMulPow_zero, ut2_rightMulPow_succ, ut2_rightMulPow_succ, ut2_mul_apply]
        ext k; fin_cases k
        · simp [pow_succ]
        · simp [pow_succ]
      | succ j =>
        rw [ut2_rightMulPow_succ, ut2_rightMulPow_succ, ut2_rightMulPow_succ, ut2_mul_apply]
        ext k; fin_cases k
        · simp [← pow_add]; ring
        · simp [← pow_add]; ring⟩
  let a : UpperTri2 := ⟨![1, 0]⟩
  let e : UpperTri2 := ⟨![0, 1]⟩
  refine ⟨UpperTri2, inferInstance, inferInstance, inferInstance, inferInstance, hpa,
    a, e, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, ut2_mul_apply]; ext i; fin_cases i <;> simp [a]
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    dsimp only [LinearMap.mulLeft_apply]
    rw [ut2_mul_apply]; ext i; fin_cases i <;> simp [a, e]
  · rintro ⟨p, hp⟩
    have h1 := congrArg (fun z ↦ z 1) hp
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ut2_mul_apply] at h1
    simp [a, e] at h1

end Erratum5_Theorem29

section Erratum6_Lemma210Sign

/-- **Erratum 6 (`Lemma 2.10(4)`, `lem some computations(4)`, `main.tex` l. 985)**:
In `Example22i ℚ (1 / 2) (1 / 3)` at `y = a`, the true `A_0(L_a)` component is `0`, whereas
the source's sign `y - λ⁻¹ • (a * y - (λ + 1) • (α_y • a))` evaluates to `2 • a ≠ 0`. -/
theorem erratum6_lemma210_sign_counterexample :
    let a : Example22i ℚ (1 / 2) (1 / 3) := ex1_a
    let lam : ℚ := 1 / 2
    axisLeftCompZero ℚ a lam a = 0 ∧
    a - lam⁻¹ • (a * a - (lam + 1) • (axisCoeff ℚ a lam a • a)) = (2 : ℚ) • a ∧
    (2 : ℚ) • a ≠ (0 : Example22i ℚ (1 / 2) (1 / 3)) := by
  have h12_0 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have h12_1 : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have h13_0 : (1 / 3 : ℚ) ≠ 0 := by norm_num
  have h13_1 : (1 / 3 : ℚ) ≠ 1 := by norm_num
  have ha := ex1_isPrimitiveAxisOfType h12_0 h12_1 h13_0 h13_1
  have hcoeff : axisCoeff ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2) ex1_a = 1 := by
    have hmul1 := axis_mul_eq ha (ex1_a : Example22i ℚ (1 / 2) (1 / 3))
    have hlam : (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) *
        axisLeftCompLam ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2) ex1_a =
        (1 / 2 : ℚ) • axisLeftCompLam ℚ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) (1 / 2) ex1_a :=
      (Module.End.mem_eigenspace_iff).mp
        (axisLeftCompLam_mem ha.left (ex1_a : Example22i ℚ (1 / 2) (1 / 3)))
    have hmul2 := congrArg (fun z ↦ (ex1_a : Example22i ℚ (1 / 2) (1 / 3)) * z) hmul1
    simp only [mul_add, mul_smul_comm, ha.left.idempotent.eq, hlam] at hmul2
    have hdiff := congrArg (fun z ↦ z 0) hmul2
    have hfirst := congrArg (fun z ↦ z 0) hmul1
    rw [ha.left.idempotent.eq] at hfirst
    simp only [Example22i.add_apply, Example22i.smul_apply, ex1_a_zero, smul_eq_mul,
      mul_one] at hfirst hdiff
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [axisLeftCompZero_eq ha ex1_a, hcoeff, ha.left.idempotent]
    ext i; fin_cases i <;> simp; norm_num
  · rw [hcoeff, ha.left.idempotent]
    ext i; fin_cases i <;> simp; norm_num
  · intro h0
    have h := congrArg (fun z ↦ z 0) h0
    simp only [Example22i.smul_apply, ex1_a_zero, Example22i.zero_apply, smul_eq_mul,
      mul_one] at h
    norm_num at h

end Erratum6_Lemma210Sign

end Papers.arxiv_2109_00941

end
