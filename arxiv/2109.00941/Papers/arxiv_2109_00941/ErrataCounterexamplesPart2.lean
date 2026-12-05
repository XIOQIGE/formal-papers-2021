module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2109_00941.Defs
public import Papers.arxiv_2109_00941.Examples
public import Papers.arxiv_2109_00941.PrimitiveAxes
public import Papers.arxiv_2109_00941.Miyamoto

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2109.00941`, Sections 2.3–4)

Explicit compiling counterexamples on genuine `NonUnitalNonAssocRing` `F`-algebras for the
compiled-source discrepancies in Sections 2.3–4 of Rowen and Segev (`arXiv:2109.00941`,
`main.tex`): Lemma 2.11(i)–(ii) & Lemma 4.9, Corollary 2.12(i), Lemma 2.13 (right), and
Theorem 3.3(i)–(ii).
-/

@[expose] public section

namespace Papers.arxiv_2109_00941

section Erratum7_DistinctAxes

/-- **Erratum 7 (`Lemma 2.11(i)–(ii)` & `Lemma 4.9`, `main.tex` ll. 1014–1023, 1533–1535)**:
Without `a ≠ b`, taking `a = b = (1 : ℚ)` in the 1-dimensional `ℚ`-algebra `ℚ` satisfies all
hypotheses while `1 * 1 = 1 ∈ ℚ ∙ 1`, `1 * 1 ≠ 0`, and `(1)_{1/2} = 0`. -/
theorem erratum7_equal_axes_counterexample :
    IsIdempotentElem (1 : ℚ) ∧
    IsPrimitiveAxisOfType ℚ (1 : ℚ) (1 / 2) (1 / 2) ∧
    (1 : ℚ) * 1 ∈ Submodule.span ℚ ({(1 : ℚ)} : Set ℚ) ∧
    (1 : ℚ) * 1 ≠ 0 ∧
    axisLeftCompLam ℚ (1 : ℚ) (1 / 2) 1 = 0 := by
  have hax : IsPrimitiveAxisOfType ℚ (1 : ℚ) (1 / 2) (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by simp, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext; simp
      · apply le_antisymm
        · intro x _; exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
          rfl
      · intro x y _ _
        rw [leftZeroOneSubspace_def]
        refine Submodule.mem_sup.mpr ⟨x * y, ?_, 0, Submodule.zero_mem _, add_zero _⟩
        rw [Module.End.mem_eigenspace_iff, one_smul]; simp
      · intro b v _ hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        simp at hv
        have hv0 : v = 0 := by linarith
        simp [hv0]
      · intro v b hv _
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        simp at hv
        have hv0 : v = 0 := by linarith
        simp [hv0]
      · intro u v hu _
        rw [Module.End.mem_eigenspace_iff] at hu
        simp at hu
        have hu0 : u = 0 := by linarith
        simp [hu0]
    · refine ⟨by simp, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext; simp
      · apply le_antisymm
        · intro x _; exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
          rfl
      · intro x y _ _
        rw [rightZeroOneSubspace_def]
        refine Submodule.mem_sup.mpr ⟨x * y, ?_, 0, Submodule.zero_mem _, add_zero _⟩
        rw [Module.End.mem_eigenspace_iff, one_smul]; simp
      · intro b v _ hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        simp at hv
        have hv0 : v = 0 := by linarith
        simp [hv0]
      · intro v b hv _
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        simp at hv
        have hv0 : v = 0 := by linarith
        simp [hv0]
      · intro u v hu _
        rw [Module.End.mem_eigenspace_iff] at hu
        simp at hu
        have hu0 : u = 0 := by linarith
        simp [hu0]
    · ext; simp
  refine ⟨by simp, hax, Submodule.subset_span (by simp), by norm_num, ?_⟩
  have hlam : (1 : ℚ) * axisLeftCompLam ℚ (1 : ℚ) (1 / 2) 1 =
      (1 / 2 : ℚ) • axisLeftCompLam ℚ (1 : ℚ) (1 / 2) 1 :=
    (Module.End.mem_eigenspace_iff).mp (axisLeftCompLam_mem hax.left (1 : ℚ))
  simp only [one_mul, smul_eq_mul] at hlam
  linarith

end Erratum7_DistinctAxes

section Erratum8_Corollary212

/-- 2-dimensional associative `ℚ`-algebra `ℚ a ⊕ ℚ z` (`ℚ[z]/(z^2 - 1)`) with `a^2 = a` and
`z^2 = a`. -/
@[ext]
structure JordanNonCenter2 where
  /-- Coordinate vector in `Fin 2 → ℚ`. -/
  toFun : Fin 2 → ℚ

instance : CoeFun JordanNonCenter2 (fun _ ↦ Fin 2 → ℚ) where
  coe := JordanNonCenter2.toFun

@[simp] theorem JordanNonCenter2.mk_apply (f : Fin 2 → ℚ) (i : Fin 2) :
    (⟨f⟩ : JordanNonCenter2) i = f i := rfl

instance : AddCommGroup JordanNonCenter2 where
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

@[simp] theorem JordanNonCenter2.add_apply (p q : JordanNonCenter2) (i : Fin 2) :
    (p + q) i = p i + q i := rfl

@[simp] theorem JordanNonCenter2.zero_apply (i : Fin 2) : (0 : JordanNonCenter2) i = 0 := rfl

instance : Module ℚ JordanNonCenter2 where
  smul r p := ⟨r • p.toFun⟩
  one_smul p := by ext i; exact one_smul ℚ (p.toFun i)
  mul_smul r s p := by ext i; exact mul_smul r s (p.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r p q := by ext i; exact smul_add r (p.toFun i) (q.toFun i)
  add_smul r s p := by ext i; exact add_smul r s (p.toFun i)
  zero_smul p := by ext i; exact zero_smul ℚ (p.toFun i)

@[simp] theorem JordanNonCenter2.smul_apply (r : ℚ) (p : JordanNonCenter2) (i : Fin 2) :
    (r • p) i = r * p i := rfl

instance : Mul JordanNonCenter2 where
  mul p q := ⟨![p 0 * q 0 + p 1 * q 1, 0]⟩

theorem jnc2_mul_apply (p q : JordanNonCenter2) :
    p * q = ⟨![p 0 * q 0 + p 1 * q 1, 0]⟩ := rfl

instance : NonUnitalNonAssocRing JordanNonCenter2 where
  left_distrib p q r := by
    ext i; fin_cases i
    · simp [jnc2_mul_apply]; ring
    · simp [jnc2_mul_apply]
  right_distrib p q r := by
    ext i; fin_cases i
    · simp [jnc2_mul_apply]; ring
    · simp [jnc2_mul_apply]
  zero_mul p := by ext i; fin_cases i <;> simp [jnc2_mul_apply]
  mul_zero p := by ext i; fin_cases i <;> simp [jnc2_mul_apply]

instance : SMulCommClass ℚ JordanNonCenter2 JordanNonCenter2 where
  smul_comm r p q := by
    ext i; fin_cases i
    · simp [jnc2_mul_apply]; ring
    · simp [jnc2_mul_apply]

instance : IsScalarTower ℚ JordanNonCenter2 JordanNonCenter2 where
  smul_assoc r p q := by
    ext i; fin_cases i
    · simp [jnc2_mul_apply]; ring
    · simp [jnc2_mul_apply]

/-- **Erratum 8 (`Corollary 2.12(i)`, `Jt(i)`, `main.tex` ll. 1048–1049)**:
In `JordanNonCenter2`, `a` is a primitive axis of Jordan type `(1/2, 1/2)` with
`eigenspace₂ ℚ a (1/2) (1/2) = ⊥`, yet `(z * z) * a ≠ z * (z * a)` because
`(A_{0,0}(a))^2 = ℚ a ⊈ A_{0,0}(a)`. -/
theorem erratum8_jordanType_not_in_center :
    let a : JordanNonCenter2 := ⟨![1, 0]⟩
    let z : JordanNonCenter2 := ⟨![0, 1]⟩
    IsJordanTypeAxis ℚ a (1 / 2) (1 / 2) ∧
    eigenspace₂ ℚ a (1 / 2) (1 / 2) = ⊥ ∧
    (z * z) * a ≠ z * (z * a) := by
  dsimp only
  let a : JordanNonCenter2 := ⟨![1, 0]⟩
  let z : JordanNonCenter2 := ⟨![0, 1]⟩
  have h12_eig_bot : leftEigenspace ℚ a (1 / 2) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    dsimp only [LinearMap.mulLeft_apply] at hx
    rw [jnc2_mul_apply] at hx
    have h0 := congrArg (fun w ↦ w 0) hx
    have h1 := congrArg (fun w ↦ w 1) hx
    simp [a] at h0 h1
    ext i; fin_cases i
    · simp; linarith
    · simp [h1]
  have hr12_eig_bot : rightEigenspace ℚ a (1 / 2) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    dsimp only [LinearMap.mulRight_apply] at hx
    rw [jnc2_mul_apply] at hx
    have h0 := congrArg (fun w ↦ w 0) hx
    have h1 := congrArg (fun w ↦ w 1) hx
    simp [a] at h0 h1
    ext i; fin_cases i
    · simp; linarith
    · simp [h1]
  have hax : IsPrimitiveAxisOfType ℚ a (1 / 2) (1 / 2) := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [IsIdempotentElem, jnc2_mul_apply]; ext i; fin_cases i <;> simp [a]
      · ext p i
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, LinearMap.zero_apply,
          LinearMap.mulLeft_apply, jnc2_mul_apply]
        fin_cases i <;> simp [a]
      · apply le_antisymm
        · intro x hx
          rw [Module.End.mem_eigenspace_iff, one_smul] at hx
          dsimp only [LinearMap.mulLeft_apply] at hx
          rw [jnc2_mul_apply] at hx
          have h1 : x 1 = 0 := by simpa [a] using (congrArg (fun w ↦ w 1) hx).symm
          exact Submodule.mem_span_singleton.mpr ⟨x 0, by
            ext i; fin_cases i <;> simp [a, h1]⟩
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, one_smul]
          dsimp only [LinearMap.mulLeft_apply]
          rw [jnc2_mul_apply]; ext i; fin_cases i <;> simp [a]
      · intro x y _ _
        rw [leftZeroOneSubspace_def]
        refine Submodule.mem_sup.mpr ⟨x * y, ?_, 0, Submodule.zero_mem _, add_zero _⟩
        rw [Module.End.mem_eigenspace_iff, one_smul]
        dsimp only [LinearMap.mulLeft_apply]
        ext i; fin_cases i <;> simp [a, jnc2_mul_apply]
      · intro b v _ hv; rw [h12_eig_bot, Submodule.mem_bot] at hv; simp [hv]
      · intro v b hv _; rw [h12_eig_bot, Submodule.mem_bot] at hv; simp [hv]
      · intro u v hu _; rw [h12_eig_bot, Submodule.mem_bot] at hu; simp [hu]
    · refine ⟨?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [IsIdempotentElem, jnc2_mul_apply]; ext i; fin_cases i <;> simp [a]
      · ext p i
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, LinearMap.zero_apply,
          LinearMap.mulRight_apply, jnc2_mul_apply]
        fin_cases i <;> simp [a]
      · apply le_antisymm
        · intro x hx
          rw [Module.End.mem_eigenspace_iff, one_smul] at hx
          dsimp only [LinearMap.mulRight_apply] at hx
          rw [jnc2_mul_apply] at hx
          have h1 : x 1 = 0 := by simpa [a] using (congrArg (fun w ↦ w 1) hx).symm
          exact Submodule.mem_span_singleton.mpr ⟨x 0, by
            ext i; fin_cases i <;> simp [a, h1]⟩
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, one_smul]
          dsimp only [LinearMap.mulRight_apply]
          rw [jnc2_mul_apply]; ext i; fin_cases i <;> simp [a]
      · intro x y _ _
        rw [rightZeroOneSubspace_def]
        refine Submodule.mem_sup.mpr ⟨x * y, ?_, 0, Submodule.zero_mem _, add_zero _⟩
        rw [Module.End.mem_eigenspace_iff, one_smul]
        dsimp only [LinearMap.mulRight_apply]
        ext i; fin_cases i <;> simp [a, jnc2_mul_apply]
      · intro b v _ hv; rw [hr12_eig_bot, Submodule.mem_bot] at hv; simp [hv]
      · intro v b hv _; rw [hr12_eig_bot, Submodule.mem_bot] at hv; simp [hv]
      · intro u v hu _; rw [hr12_eig_bot, Submodule.mem_bot] at hu; simp [hu]
    · ext p i
      simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, jnc2_mul_apply]
      fin_cases i
      · simp [a]
      · simp
  refine ⟨⟨hax, ?_, ?_⟩, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : x ∈ leftEigenspace ℚ a (1 / 2) :=
      (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hx).1
    rwa [h12_eig_bot] at hmem
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : x ∈ rightEigenspace ℚ a (1 / 2) :=
      (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hx).2
    rwa [hr12_eig_bot] at hmem
  · apply le_antisymm _ bot_le
    intro x hx
    have hmem : x ∈ leftEigenspace ℚ a (1 / 2) :=
      (Module.End.mem_eigenspace_iff).mpr (mem_eigenspace₂_iff.mp hx).1
    rwa [h12_eig_bot] at hmem
  · intro h_eq
    rw [jnc2_mul_apply, jnc2_mul_apply, jnc2_mul_apply, jnc2_mul_apply] at h_eq
    have h0 := congrArg (fun w ↦ w 0) h_eq
    simp at h0

end Erratum8_Corollary212

section Erratum9_GeneralSeressRight

/-- 4-dimensional `ℚ`-algebra extending `Example22i ℚ (1 / 2) (1 / 3)` by `w ∈ A_{0,0}(a)` with
`x * w = y` and `w * x = 0`. -/
@[ext]
structure SeressCounterex4 where
  /-- Coordinate vector in `Fin 4 → ℚ`. -/
  toFun : Fin 4 → ℚ

instance : CoeFun SeressCounterex4 (fun _ ↦ Fin 4 → ℚ) where
  coe := SeressCounterex4.toFun

@[simp] theorem SeressCounterex4.mk_apply (f : Fin 4 → ℚ) (i : Fin 4) :
    (⟨f⟩ : SeressCounterex4) i = f i := rfl

instance : AddCommGroup SeressCounterex4 where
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

@[simp] theorem SeressCounterex4.add_apply (p q : SeressCounterex4) (i : Fin 4) :
    (p + q) i = p i + q i := rfl

@[simp] theorem SeressCounterex4.zero_apply (i : Fin 4) : (0 : SeressCounterex4) i = 0 := rfl

instance : Module ℚ SeressCounterex4 where
  smul r p := ⟨r • p.toFun⟩
  one_smul p := by ext i; exact one_smul ℚ (p.toFun i)
  mul_smul r s p := by ext i; exact mul_smul r s (p.toFun i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r p q := by ext i; exact smul_add r (p.toFun i) (q.toFun i)
  add_smul r s p := by ext i; exact add_smul r s (p.toFun i)
  zero_smul p := by ext i; exact zero_smul ℚ (p.toFun i)

@[simp] theorem SeressCounterex4.smul_apply (r : ℚ) (p : SeressCounterex4) (i : Fin 4) :
    (r • p) i = r * p i := rfl

instance : Mul SeressCounterex4 where
  mul p q := ⟨![p 0 * q 0 + p 1 * q 1 + p 2 * q 2,
    (1 / 2 : ℚ) * (p 0 * q 1),
    (1 / 3 : ℚ) * (p 2 * q 0) + p 1 * q 3,
    0]⟩

theorem sc4_mul_apply (p q : SeressCounterex4) :
    p * q = ⟨![p 0 * q 0 + p 1 * q 1 + p 2 * q 2,
      (1 / 2 : ℚ) * (p 0 * q 1),
      (1 / 3 : ℚ) * (p 2 * q 0) + p 1 * q 3,
      0]⟩ := rfl

instance : NonUnitalNonAssocRing SeressCounterex4 where
  left_distrib p q r := by
    ext i; fin_cases i
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]
  right_distrib p q r := by
    ext i; fin_cases i
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]
  zero_mul p := by ext i; fin_cases i <;> simp [sc4_mul_apply]
  mul_zero p := by ext i; fin_cases i <;> simp [sc4_mul_apply]

instance : SMulCommClass ℚ SeressCounterex4 SeressCounterex4 where
  smul_comm r p q := by
    ext i; fin_cases i
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]

instance : IsScalarTower ℚ SeressCounterex4 SeressCounterex4 where
  smul_assoc r p q := by
    ext i; fin_cases i
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]; ring
    · simp [sc4_mul_apply]

/-- **Erratum 9 (`Lemma 2.13` right statement, `lem seress`, `main.tex` l. 1101)**:
In `SeressCounterex4`, `x ∈ A_0(R_a)` and `w ∈ A_{0,0}(a)` satisfy
`(x * w) * a = (1/3) • y ≠ 0`, whereas `x * (w * a) + a * (x * w) = 0`.
The repaired identity `(y * x) * a = y * (x * a) + (y * x₀) * a` holds. -/
theorem erratum9_seress_right_counterexample :
    let a : SeressCounterex4 := ⟨![1, 0, 0, 0]⟩
    let x : SeressCounterex4 := ⟨![0, 1, 0, 0]⟩
    let w : SeressCounterex4 := ⟨![0, 0, 0, 1]⟩
    x ∈ rightZeroOneSubspace ℚ a ∧
    w ∈ eigenspace₂ ℚ a 0 0 ∧
    (x * w) * a ≠ x * (w * a) + a * (x * w) ∧
    (x * w) * a = x * (w * a) + (x * w) * a := by
  dsimp only
  let a : SeressCounterex4 := ⟨![1, 0, 0, 0]⟩
  let x : SeressCounterex4 := ⟨![0, 1, 0, 0]⟩
  let y : SeressCounterex4 := ⟨![0, 0, 1, 0]⟩
  let w : SeressCounterex4 := ⟨![0, 0, 0, 1]⟩
  have h_xw : x * w = y := by rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [x, y, w]
  have h_wa : w * a = ⟨![0, 0, 0, 0]⟩ := by
    rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [a, w]
  have h_ay : a * y = ⟨![0, 0, 0, 0]⟩ := by
    rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [a, y]
  have h_ya : y * a = ⟨![0, 0, 1 / 3, 0]⟩ := by
    rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [a, y]
  have h_x0 : x * (⟨![0, 0, 0, 0]⟩ : SeressCounterex4) = ⟨![0, 0, 0, 0]⟩ := by
    rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rightZeroOneSubspace_def]
    refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, x, ?_, zero_add _⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    dsimp only [LinearMap.mulRight_apply]
    rw [sc4_mul_apply]; ext i; fin_cases i <;> simp [x]
  · rw [mem_eigenspace₂_iff, sc4_mul_apply, sc4_mul_apply]
    constructor <;> (ext i; fin_cases i <;> simp)
  · rw [h_xw, h_wa, h_ay, h_ya, h_x0]
    intro h_eq
    have h2 := congrArg (fun z ↦ z 2) h_eq
    simp at h2
  · rw [h_wa, h_x0, h_xw, h_ya]
    ext i; fin_cases i <;> simp

end Erratum9_GeneralSeressRight

section Erratum10_CharacteristicTwoMiyamoto

/-- **Erratum 10 (`Theorem 3.3(i)–(ii)`, `thm KMt`, `main.tex` ll. 1187–1195)**:
Over any field `F` with `(2 : F) = 0`, every Miyamoto involution `τ_λ(y) = y - 2 y_λ = y` is
the identity map, so `miyamotoGroup F X = ⊥` and `miyamotoOrbit F X = X`. -/
theorem erratum10_charTwo_miyamoto_trivial {F A : Type*} [Field F] (h2 : (2 : F) = 0)
    [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    {a : A} {lam del : F} (ha : IsPrimitiveAxisOfType F a lam del) :
    miyamotoLeft F a lam ha.left = NonUnitalAlgEquiv.refl F A ∧
    miyamotoRight F a lam del ha = NonUnitalAlgEquiv.refl F A ∧
    miyamotoDiag F a lam del ha = NonUnitalAlgEquiv.refl F A := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp [h2]
  · ext x; simp [h2]
  · have hneg : ∀ u : A, -u = u := fun u ↦
      neg_eq_iff_add_eq_zero.mpr (by rw [← two_smul F, h2, zero_smul])
    ext x
    change miyamotoDiag F a lam del ha x = x
    rw [miyamotoDiag_apply_decomp ha x,
      sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]
    exact (eq_axis_decomp ha x).symm

private theorem erratum10_ex2r_adjoin_top {F : Type*} [Field F] {lam del : F}
    (hlam0 : lam ≠ 0) (hdel0 : del ≠ 0) :
    NonUnitalAlgebra.adjoin F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) = ⊤ := by
  let B := NonUnitalAlgebra.adjoin F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del))
  have haB : (ex2r_a : Example22iiRepaired F lam del) ∈ B :=
    NonUnitalAlgebra.subset_adjoin F (by simp)
  have hbB : (ex2r_b : Example22iiRepaired F lam del) ∈ B :=
    NonUnitalAlgebra.subset_adjoin F (by simp)
  have hrange_le :
      Submodule.span F (Set.range (ex2r_genTuple : Fin 5 → Example22iiRepaired F lam del)) ≤
        B.toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact haB
    · exact hbB
    · exact B.mul_mem haB hbB
    · exact B.mul_mem hbB haB
    · exact B.mul_mem (B.mul_mem haB hbB) haB
  rw [ex2r_gen_span_top hlam0 hdel0] at hrange_le
  exact le_antisymm le_top (fun x _ ↦ hrange_le trivial)

private theorem erratum10_ex2r_miyamoto_bot {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {lam del : F} :
    miyamotoGroup F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) = ⊥ ∧
    miyamotoOrbit F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) =
      {ex2r_a, ex2r_b} := by
  have hgrp :
      miyamotoGroup F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) = ⊥ := by
    rw [eq_bot_iff, miyamotoGroup_def, Subgroup.closure_le]
    rintro g ⟨x, _, mu, nu, hx, rfl | rfl | rfl⟩
    · exact (erratum10_charTwo_miyamoto_trivial h2 hx).1
    · exact (erratum10_charTwo_miyamoto_trivial h2 hx).2.1
    · exact (erratum10_charTwo_miyamoto_trivial h2 hx).2.2
  refine ⟨hgrp, ?_⟩
  apply le_antisymm _ (subset_miyamotoOrbit _)
  rintro y ⟨x, hxX, g, hgG, rfl⟩
  rw [hgrp, Subgroup.mem_bot] at hgG
  rw [hgG]
  exact hxX

private theorem erratum10_ex2r_span_ne_top {F : Type*} [Field F] {lam del : F}
    (hlam0 : lam ≠ 0) :
    Submodule.span F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) ≠ ⊤ := by
  intro hspan_top
  have hab_mem :
      (ex2r_a : Example22iiRepaired F lam del) * ex2r_b ∈
        Submodule.span F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) := by
    rw [hspan_top]; trivial
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hab_mem
  have h1 : c₁ = 0 := by
    have h1' := congrArg (· 1) hc
    simpa [Example22iiFamily.mul_apply] using h1'
  have h2 : c₁ = lam := by
    have h2' := congrArg (· 2) hc
    simpa [Example22iiFamily.mul_apply] using h2'
  exact hlam0 (h2.symm.trans h1)

private theorem erratum10_charTwo_field_counterexample {F : Type*} [Field F]
    (hchar : ringChar F = 2) {lam del : F} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel_eq : del = 1 - lam) :
    del ≠ 0 ∧ del ≠ 1 ∧
    IsPrimitiveAxisOfType F (ex2r_a : Example22iiRepaired F lam del) lam del ∧
    IsIdempotentElem (ex2r_b : Example22iiRepaired F lam del) ∧
    NonUnitalAlgebra.adjoin F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) = ⊤ ∧
    miyamotoGroup F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) = ⊥ ∧
    miyamotoOrbit F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del)) =
      {ex2r_a, ex2r_b} ∧
    Submodule.span F
      (miyamotoOrbit F ({ex2r_a, ex2r_b} : Set (Example22iiRepaired F lam del))) ≠ ⊤ := by
  have hdel0 : del ≠ 0 := by
    rw [hdel_eq]
    exact sub_ne_zero.mpr (Ne.symm hlam1)
  have hdel1 : del ≠ 1 := by
    intro h1
    apply hlam0
    calc lam = 1 - (1 - lam) := by ring
      _ = 1 - del := by rw [← hdel_eq]
      _ = 1 - 1 := by rw [h1]
      _ = 0 := sub_self 1
  have hsum : lam + del = 1 := by
    rw [hdel_eq]
    exact add_sub_cancel _ _
  have h2 : (2 : F) = 0 := by
    have h := (ringChar.spec F 2).mpr ⟨1, by omega⟩
    exact_mod_cast h
  have ⟨hgrp, horb⟩ := erratum10_ex2r_miyamoto_bot (lam := lam) (del := del) h2
  refine ⟨hdel0, hdel1, ex2r_isPrimitiveAxisOfType hlam0 hlam1 hdel0 hdel1,
    ex2r_b_idempotent hsum, erratum10_ex2r_adjoin_top hlam0 hdel0, hgrp, horb, ?_⟩
  rw [horb]
  exact erratum10_ex2r_span_ne_top hlam0

/-- **Erratum 10, concrete counterexample over $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$**:
in the 5-dimensional algebra `Example22iiRepaired (GaloisField 2 2) lam del` generated by
`X = {ex2r_a, ex2r_b}` (`ex2r_a` a primitive axis of type `(lam, del)` and `ex2r_b` an idempotent,
with `lam, del ∉ {0, 1}`), we have `NonUnitalAlgebra.adjoin F X = ⊤`, `miyamotoGroup F X = ⊥`,
`miyamotoOrbit F X = X`, and `Submodule.span F (miyamotoOrbit F X) ≠ ⊤`. -/
theorem erratum10_charTwo_gf4_counterexample :
    ∃ (lam del : GaloisField 2 2),
      lam ≠ 0 ∧ lam ≠ 1 ∧ del ≠ 0 ∧ del ≠ 1 ∧
      IsPrimitiveAxisOfType (GaloisField 2 2)
        (ex2r_a : Example22iiRepaired (GaloisField 2 2) lam del) lam del ∧
      IsIdempotentElem (ex2r_b : Example22iiRepaired (GaloisField 2 2) lam del) ∧
      NonUnitalAlgebra.adjoin (GaloisField 2 2)
        ({ex2r_a, ex2r_b} : Set (Example22iiRepaired (GaloisField 2 2) lam del)) = ⊤ ∧
      miyamotoGroup (GaloisField 2 2)
        ({ex2r_a, ex2r_b} : Set (Example22iiRepaired (GaloisField 2 2) lam del)) = ⊥ ∧
      miyamotoOrbit (GaloisField 2 2)
        ({ex2r_a, ex2r_b} : Set (Example22iiRepaired (GaloisField 2 2) lam del)) =
          {ex2r_a, ex2r_b} ∧
      Submodule.span (GaloisField 2 2)
        (miyamotoOrbit (GaloisField 2 2)
          ({ex2r_a, ex2r_b} : Set (Example22iiRepaired (GaloisField 2 2) lam del))) ≠ ⊤ := by
  classical
  let fG : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : @Fintype.card (GaloisField 2 2) fG = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by norm_num)
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (@Finset.univ (GaloisField 2 2) fG).card := by
    rw [Finset.card_univ, hcard]
    exact (Finset.card_insert_le _ _).trans_lt (by simp)
  obtain ⟨lam, _, hlam_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlam_notMem
  obtain ⟨hlam0, hlam1⟩ := hlam_notMem
  have hchar : ringChar (GaloisField 2 2) = 2 :=
    CharP.ringChar_of_prime_eq_zero Nat.prime_two
      (by exact_mod_cast CharP.cast_eq_zero (GaloisField 2 2) 2)
  exact ⟨lam, 1 - lam, hlam0, hlam1,
    erratum10_charTwo_field_counterexample hchar hlam0 hlam1 rfl⟩

end Erratum10_CharacteristicTwoMiyamoto

end Papers.arxiv_2109_00941

end
