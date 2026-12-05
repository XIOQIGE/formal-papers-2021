module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $2\times 2$ Matrices Modulo $n$", arXiv:2103.11077 (v1),
   https://arxiv.org/abs/2103.11077. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11077.Defs

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Multiplicativity, Unit Scaling, and Prime-Power Reduction for $\mathrm{GL}_2$

Establishes the Chinese Remainder Theorem decompositions for $F_n(x)$ and $G_n(x)$, the
multiplicativity of $|F_n(x)|$ and $g_n(x)$, unit-row scaling invariance $g_n(ux) = g_n(x)$,
and the cardinality formula for $\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})$ via reduction modulo $p$.

## Main declarations

* `Papers.arxiv_2103_11077.card_matPermSet_mul_of_coprime`: multiplicativity
  $|F_{ab}(x)| = |F_a(x)| \cdot |F_b(x)|$ for coprime $a, b$.
* `Papers.arxiv_2103_11077.g_mul_of_coprime`: multiplicativity
  $g_{ab}(x) = g_a(x) \cdot g_b(x)$ for coprime $a, b$.
* `Papers.arxiv_2103_11077.g_eq_g_one_of_isUnit`: unit invariance $g_n(x) = g_n(1)$ whenever
  $x \bmod n \in (\mathbb{Z}/n\mathbb{Z})^\times$.
* `Papers.arxiv_2103_11077.glReductionHom_surjective`: surjectivity of
  $\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$.
* `Papers.arxiv_2103_11077.card_ker_glReductionHom`: $|\ker \psi| = p^{4(k-1)}$.
* `Papers.arxiv_2103_11077.card_gl_prime_pow`:
  $|\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})| = p^{4(k-1)}(p^2 - p)(p^2 - 1)$.

## Source correspondence

* Section 1 (``): multiplicativity of $|F_n(x)|$ (`main.tex:224-225`) and
  Equation `\eqref{eq-one}` (`main.tex:241-244`) for `arXiv:2103.11077v1`.
* Section 2 (``): Proposition `\ref{pro:multg}` (`main.tex:279-285`) and the
  unit-scaling invariance in the proof of Proposition `\ref{pro:zero}(ii)` (`main.tex:344-352`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global conventions and errata.
-/

public section

namespace Papers.arxiv_2103_11077

private def crtFstHom {a b : ℕ} (hab : a.Coprime b) : ZMod (a * b) →+* ZMod a :=
  (RingHom.fst (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hab).toRingHom

private def crtSndHom {a b : ℕ} (hab : a.Coprime b) : ZMod (a * b) →+* ZMod b :=
  (RingHom.snd (ZMod a) (ZMod b)).comp (ZMod.chineseRemainder hab).toRingHom

private def matCrtEquiv {a b : ℕ} (hab : a.Coprime b) :
    Matrix (Fin 2) (Fin 2) (ZMod (a * b)) ≃
      Matrix (Fin 2) (Fin 2) (ZMod a) × Matrix (Fin 2) (Fin 2) (ZMod b) where
  toFun M := (M.map (crtFstHom hab), M.map (crtSndHom hab))
  invFun P := Matrix.of fun i j ↦ (ZMod.chineseRemainder hab).symm (P.1 i j, P.2 i j)
  left_inv M := by
    ext i j
    simp [crtFstHom, crtSndHom]
  right_inv P := by
    refine Prod.ext ?_ ?_ <;> (ext i j; simp [crtFstHom, crtSndHom])

private lemma permanent_matCrtEquiv_fst {a b : ℕ} (hab : a.Coprime b)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (a * b))) :
    Matrix.permanent (matCrtEquiv hab M).1 =
      (ZMod.chineseRemainder hab (Matrix.permanent M)).1 := by
  simp [matCrtEquiv, crtFstHom, permanent_fin_two]

private lemma permanent_matCrtEquiv_snd {a b : ℕ} (hab : a.Coprime b)
    (M : Matrix (Fin 2) (Fin 2) (ZMod (a * b))) :
    Matrix.permanent (matCrtEquiv hab M).2 =
      (ZMod.chineseRemainder hab (Matrix.permanent M)).2 := by
  simp [matCrtEquiv, crtSndHom, permanent_fin_two]

/-- Chinese Remainder Theorem bijection $F_{ab}(x) \simeq F_a(x) \times F_b(x)$ for coprime
$a, b$. -/
def matPermSetCrtEquiv {a b : ℕ} (hab : a.Coprime b) (x : ℤ) :
    matPermSet (a * b) x ≃ matPermSet a x × matPermSet b x where
  toFun M :=
    (⟨(matCrtEquiv hab M.1).1, by
        rw [mem_matPermSet_iff, permanent_matCrtEquiv_fst, mem_matPermSet_iff.mp M.2]
        simp⟩,
      ⟨(matCrtEquiv hab M.1).2, by
        rw [mem_matPermSet_iff, permanent_matCrtEquiv_snd, mem_matPermSet_iff.mp M.2]
        simp⟩)
  invFun P :=
    ⟨(matCrtEquiv hab).symm (P.1.1, P.2.1), by
      rw [mem_matPermSet_iff]
      apply (ZMod.chineseRemainder hab).injective
      ext
      · rw [← permanent_matCrtEquiv_fst, (matCrtEquiv hab).apply_symm_apply]
        simpa using mem_matPermSet_iff.mp P.1.2
      · rw [← permanent_matCrtEquiv_snd, (matCrtEquiv hab).apply_symm_apply]
        simpa using mem_matPermSet_iff.mp P.2.2⟩
  left_inv M := Subtype.ext ((matCrtEquiv hab).left_inv M.1)
  right_inv P := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst ((matCrtEquiv hab).right_inv (P.1.1, P.2.1))
    · exact congrArg Prod.snd ((matCrtEquiv hab).right_inv (P.1.1, P.2.1))

@[simp]
theorem matPermSetCrtEquiv_apply_fst_val {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (M : matPermSet (a * b) x) (i j : Fin 2) :
    ((matPermSetCrtEquiv hab x M).1 : Matrix (Fin 2) (Fin 2) (ZMod a)) i j =
      (ZMod.chineseRemainder hab (M.1 i j)).1 := by
  rfl

@[simp]
theorem matPermSetCrtEquiv_apply_snd_val {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (M : matPermSet (a * b) x) (i j : Fin 2) :
    ((matPermSetCrtEquiv hab x M).2 : Matrix (Fin 2) (Fin 2) (ZMod b)) i j =
      (ZMod.chineseRemainder hab (M.1 i j)).2 := by
  rfl

@[simp]
theorem matPermSetCrtEquiv_symm_apply_val {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (P : matPermSet a x × matPermSet b x) (i j : Fin 2) :
    ((matPermSetCrtEquiv hab x).symm P : Matrix (Fin 2) (Fin 2) (ZMod (a * b))) i j =
      (ZMod.chineseRemainder hab).symm (P.1.1 i j, P.2.1 i j) := by
  rfl

/-- Multiplicativity of $|F_n(x)|$: if $\gcd(a, b) = 1$, then
$|F_{ab}(x)| = |F_a(x)| \cdot |F_b(x)|$. -/
theorem card_matPermSet_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) (x : ℤ) :
    Nat.card (matPermSet (a * b) x) = Nat.card (matPermSet a x) * Nat.card (matPermSet b x) := by
  rw [Nat.card_congr (matPermSetCrtEquiv hab x), Nat.card_prod]

private def glCrtMulEquiv {a b : ℕ} (hab : a.Coprime b) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod (a * b)) ≃*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod a) ×
        Matrix.GeneralLinearGroup (Fin 2) (ZMod b) where
  toFun A :=
    (Matrix.GeneralLinearGroup.map (crtFstHom hab) A,
      Matrix.GeneralLinearGroup.map (crtSndHom hab) A)
  invFun P :=
    { val := Matrix.of fun i j ↦ (ZMod.chineseRemainder hab).symm (P.1 i j, P.2 i j)
      inv := Matrix.of fun i j ↦ (ZMod.chineseRemainder hab).symm (P.1⁻¹ i j, P.2⁻¹ i j)
      val_inv := by
        ext i j
        apply (ZMod.chineseRemainder hab).injective
        ext
        · have h1 := congrFun (congrFun (Matrix.GeneralLinearGroup.coe_mul P.1 P.1⁻¹) i) j
          rw [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one] at h1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at h1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv]
          split_ifs at h1 ⊢ <;> simp_all
        · have h2 := congrFun (congrFun (Matrix.GeneralLinearGroup.coe_mul P.2 P.2⁻¹) i) j
          rw [mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one] at h2
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at h2
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv]
          split_ifs at h2 ⊢ <;> simp_all
      inv_val := by
        ext i j
        apply (ZMod.chineseRemainder hab).injective
        ext
        · have h1 := congrFun (congrFun (Matrix.GeneralLinearGroup.coe_mul P.1⁻¹ P.1) i) j
          rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one] at h1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at h1
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv]
          split_ifs at h1 ⊢ <;> simp_all
        · have h2 := congrFun (congrFun (Matrix.GeneralLinearGroup.coe_mul P.2⁻¹ P.2) i) j
          rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one] at h2
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at h2
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv]
          split_ifs at h2 ⊢ <;> simp_all }
  left_inv A := by
    ext i j
    simp [crtFstHom, crtSndHom]
  right_inv P := by
    refine Prod.ext ?_ ?_ <;> (ext i j; simp [crtFstHom, crtSndHom])
  map_mul' A B := by
    refine Prod.ext ?_ ?_
    · ext i j
      simp [crtFstHom]
    · ext i j
      simp [crtSndHom]

private lemma glCrtMulEquiv_apply_fst_entry {a b : ℕ} (hab : a.Coprime b)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (a * b))) (i j : Fin 2) :
    (glCrtMulEquiv hab A).1 i j = (ZMod.chineseRemainder hab (A i j)).1 :=
  rfl

private lemma glCrtMulEquiv_apply_snd_entry {a b : ℕ} (hab : a.Coprime b)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (a * b))) (i j : Fin 2) :
    (glCrtMulEquiv hab A).2 i j = (ZMod.chineseRemainder hab (A i j)).2 :=
  rfl

/-- Chinese Remainder Theorem bijection $G_{ab}(x) \simeq G_a(x) \times G_b(x)$ for coprime
$a, b$. -/
def glPermSetCrtEquiv {a b : ℕ} (hab : a.Coprime b) (x : ℤ) :
    glPermSet (a * b) x ≃ glPermSet a x × glPermSet b x where
  toFun A :=
    (⟨(glCrtMulEquiv hab A.1).1, by
        rw [mem_glPermSet_iff, permanent_fin_two]
        simp only [glCrtMulEquiv_apply_fst_entry]
        have hperm := mem_glPermSet_iff.mp A.2
        rw [permanent_fin_two] at hperm
        have h1 := congrArg Prod.fst (congrArg (ZMod.chineseRemainder hab) hperm)
        simpa using h1⟩,
      ⟨(glCrtMulEquiv hab A.1).2, by
        rw [mem_glPermSet_iff, permanent_fin_two]
        simp only [glCrtMulEquiv_apply_snd_entry]
        have hperm := mem_glPermSet_iff.mp A.2
        rw [permanent_fin_two] at hperm
        have h2 := congrArg Prod.snd (congrArg (ZMod.chineseRemainder hab) hperm)
        simpa using h2⟩)
  invFun P :=
    ⟨(glCrtMulEquiv hab).symm (P.1.1, P.2.1), by
      rw [mem_glPermSet_iff, permanent_fin_two]
      apply (ZMod.chineseRemainder hab).injective
      ext
      · have h1 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).1 = P.1.1 :=
          congrArg Prod.fst ((glCrtMulEquiv hab).apply_symm_apply (P.1.1, P.2.1))
        have h00 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).1 0 0 =
            P.1.1 0 0 := by rw [h1]
        have h01 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).1 0 1 =
            P.1.1 0 1 := by rw [h1]
        have h10 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).1 1 0 =
            P.1.1 1 0 := by rw [h1]
        have h11 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).1 1 1 =
            P.1.1 1 1 := by rw [h1]
        simp only [glCrtMulEquiv_apply_fst_entry] at h00 h01 h10 h11
        have hp1 := mem_glPermSet_iff.mp P.1.2
        rw [permanent_fin_two] at hp1
        simpa [h00, h01, h10, h11] using hp1
      · have h2 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).2 = P.2.1 :=
          congrArg Prod.snd ((glCrtMulEquiv hab).apply_symm_apply (P.1.1, P.2.1))
        have h00 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).2 0 0 =
            P.2.1 0 0 := by rw [h2]
        have h01 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).2 0 1 =
            P.2.1 0 1 := by rw [h2]
        have h10 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).2 1 0 =
            P.2.1 1 0 := by rw [h2]
        have h11 : (glCrtMulEquiv hab ((glCrtMulEquiv hab).symm (P.1.1, P.2.1))).2 1 1 =
            P.2.1 1 1 := by rw [h2]
        simp only [glCrtMulEquiv_apply_snd_entry] at h00 h01 h10 h11
        have hp2 := mem_glPermSet_iff.mp P.2.2
        rw [permanent_fin_two] at hp2
        simpa [h00, h01, h10, h11] using hp2⟩
  left_inv A := Subtype.ext ((glCrtMulEquiv hab).left_inv A.1)
  right_inv P := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg Prod.fst ((glCrtMulEquiv hab).right_inv (P.1.1, P.2.1))
    · exact congrArg Prod.snd ((glCrtMulEquiv hab).right_inv (P.1.1, P.2.1))

@[simp]
theorem glPermSetCrtEquiv_apply_fst_entry {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (A : glPermSet (a * b) x) (i j : Fin 2) :
    (glPermSetCrtEquiv hab x A).1.1 i j = (ZMod.chineseRemainder hab (A.1 i j)).1 := by
  rfl

@[simp]
theorem glPermSetCrtEquiv_apply_snd_entry {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (A : glPermSet (a * b) x) (i j : Fin 2) :
    (glPermSetCrtEquiv hab x A).2.1 i j = (ZMod.chineseRemainder hab (A.1 i j)).2 := by
  rfl

@[simp]
theorem glPermSetCrtEquiv_symm_apply_entry {a b : ℕ} (hab : a.Coprime b) (x : ℤ)
    (P : glPermSet a x × glPermSet b x) (i j : Fin 2) :
    ((glPermSetCrtEquiv hab x).symm P).1 i j =
      (ZMod.chineseRemainder hab).symm (P.1.1 i j, P.2.1 i j) := by
  rfl

/-- Multiplicativity of $g_n(x)$: if $\gcd(a, b) = 1$, then
$g_{ab}(x) = g_a(x) \cdot g_b(x)$ for every $x \in \mathbb{Z}$. -/
theorem g_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) (x : ℤ) :
    g (a * b) x = g a x * g b x := by
  rw [g_def, g_def, g_def, Nat.card_congr (glPermSetCrtEquiv hab x), Nat.card_prod]

/-- Multiplicativity of $g_n(x)$ over a finite product of pairwise coprime moduli. -/
theorem g_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j)) (x : ℤ) :
    g (∏ i ∈ s, f i) x = ∏ i ∈ s, g (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop_a : (f a).Coprime (∏ i ∈ s, f i) :=
        Nat.Coprime.prod_right fun i hi ↦
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
            (ne_of_mem_of_not_mem hi ha).symm
      rw [g_mul_of_coprime hcop_a,
        ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private def diagRow1Unit {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![u.1, 0], ![0, 1]]
  inv := Matrix.of ![![u.inv, 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma diagRow1Unit_mul_apply {R : Type*} [CommRing R] (u : Rˣ)
    (A : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.permanent ((diagRow1Unit u * A : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = u.1 * Matrix.permanent (A : Matrix (Fin 2) (Fin 2) R) := by
  rw [permanent_fin_two, permanent_fin_two]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, diagRow1Unit,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero, one_mul, zero_add]
  ring

private lemma diagRow1Unit_mul_diagRow1Unit {R : Type*} [CommRing R] (u v : Rˣ) :
    diagRow1Unit u * diagRow1Unit v = diagRow1Unit (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagRow1Unit, Matrix.mul_apply]

private lemma diagRow1Unit_one {R : Type*} [CommRing R] :
    diagRow1Unit (1 : Rˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagRow1Unit]

/-- Multiplying the permanent residue by a unit of $\mathbb{Z}/n\mathbb{Z}$ induces a bijection
between $G_n(1)$ and $G_n(u)$. -/
def glPermSetUnitEquiv {n : ℕ} (u : (ZMod n)ˣ) :
    glPermSet n 1 ≃ glPermSet n (ZMod.cast u.1) where
  toFun A :=
    ⟨diagRow1Unit u * A.1, by
      rw [mem_glPermSet_iff, diagRow1Unit_mul_apply]
      have hA := mem_glPermSet_iff.mp A.2
      rw [Int.cast_one] at hA
      rw [hA, mul_one, ZMod.intCast_zmod_cast]⟩
  invFun B :=
    ⟨diagRow1Unit u⁻¹ * B.1, by
      rw [mem_glPermSet_iff, diagRow1Unit_mul_apply]
      have hB := mem_glPermSet_iff.mp B.2
      rw [hB, ZMod.intCast_zmod_cast, Units.inv_mul, Int.cast_one]⟩
  left_inv A := Subtype.ext (by
    dsimp only
    rw [← mul_assoc, diagRow1Unit_mul_diagRow1Unit, inv_mul_cancel, diagRow1Unit_one, one_mul])
  right_inv B := Subtype.ext (by
    dsimp only
    rw [← mul_assoc, diagRow1Unit_mul_diagRow1Unit, mul_inv_cancel, diagRow1Unit_one, one_mul])

@[simp]
theorem glPermSetUnitEquiv_apply_zero_zero {n : ℕ} (u : (ZMod n)ˣ) (A : glPermSet n 1) :
    (glPermSetUnitEquiv u A).1 0 0 = u.1 * A.1 0 0 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_apply_zero_one {n : ℕ} (u : (ZMod n)ˣ) (A : glPermSet n 1) :
    (glPermSetUnitEquiv u A).1 0 1 = u.1 * A.1 0 1 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_apply_one_zero {n : ℕ} (u : (ZMod n)ˣ) (A : glPermSet n 1) :
    (glPermSetUnitEquiv u A).1 1 0 = A.1 1 0 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_apply_one_one {n : ℕ} (u : (ZMod n)ˣ) (A : glPermSet n 1) :
    (glPermSetUnitEquiv u A).1 1 1 = A.1 1 1 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

theorem glPermSetUnitEquiv_apply_entry {n : ℕ} (u : (ZMod n)ˣ) (A : glPermSet n 1)
    (i j : Fin 2) :
    (glPermSetUnitEquiv u A).1 i j = if i = 0 then u.1 * A.1 i j else A.1 i j := by
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem glPermSetUnitEquiv_symm_apply_zero_zero {n : ℕ} (u : (ZMod n)ˣ)
    (B : glPermSet n (ZMod.cast u.1)) :
    ((glPermSetUnitEquiv u).symm B).1 0 0 = u⁻¹.1 * B.1 0 0 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_symm_apply_zero_one {n : ℕ} (u : (ZMod n)ˣ)
    (B : glPermSet n (ZMod.cast u.1)) :
    ((glPermSetUnitEquiv u).symm B).1 0 1 = u⁻¹.1 * B.1 0 1 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_symm_apply_one_zero {n : ℕ} (u : (ZMod n)ˣ)
    (B : glPermSet n (ZMod.cast u.1)) :
    ((glPermSetUnitEquiv u).symm B).1 1 0 = B.1 1 0 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

@[simp]
theorem glPermSetUnitEquiv_symm_apply_one_one {n : ℕ} (u : (ZMod n)ˣ)
    (B : glPermSet n (ZMod.cast u.1)) :
    ((glPermSetUnitEquiv u).symm B).1 1 1 = B.1 1 1 := by
  simp [glPermSetUnitEquiv, diagRow1Unit, Matrix.mul_apply]

theorem glPermSetUnitEquiv_symm_apply_entry {n : ℕ} (u : (ZMod n)ˣ)
    (B : glPermSet n (ZMod.cast u.1)) (i j : Fin 2) :
    ((glPermSetUnitEquiv u).symm B).1 i j = if i = 0 then u⁻¹.1 * B.1 i j else B.1 i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- If $x \bmod n$ is a unit in $\mathbb{Z}/n\mathbb{Z}$, then $g_n(x) = g_n(1)$. -/
theorem g_eq_g_one_of_isUnit {n : ℕ} {x : ℤ} (hx : IsUnit (x : ZMod n)) :
    g n x = g n 1 := by
  rcases hx with ⟨u, hu⟩
  have hcast : (x : ZMod n) = ((ZMod.cast u.1 : ℤ) : ZMod n) := by
    rw [← hu, ZMod.intCast_zmod_cast]
  rw [g_eq_of_intCast_eq hcast, g_def, g_def, Nat.card_congr (glPermSetUnitEquiv u)]

/-- If $\gcd(x, n) = 1$, then $g_n(x) = g_n(1)$. -/
theorem g_eq_g_one_of_coprime {n : ℕ} [NeZero n] {x : ℤ} (hcop : Int.gcd x n = 1) :
    g n x = g n 1 := by
  apply g_eq_g_one_of_isUnit
  rw [← ZMod.intCast_mod]
  have hnonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hval : ((x % (n : ℤ)).toNat : ℤ) = x % (n : ℤ) := Int.toNat_of_nonneg hnonneg
  rw [← hval, Int.cast_natCast, ZMod.isUnit_iff_coprime]
  have hgcd : ((x % (n : ℤ)).toNat.gcd n : ℤ) = Int.gcd (x % (n : ℤ)) (n : ℤ) := by
    rw [← Int.gcd_natCast_natCast, hval]
  have h1 : ((x % (n : ℤ)).toNat.gcd n : ℤ) = 1 := by
    rw [hgcd, Int.gcd_emod, hcop, Nat.cast_one]
  exact Nat.cast_injective h1

private lemma isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (z : ZMod (p ^ k)) :
    IsUnit z ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) z ≠ 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk,
    Nat.coprime_comm, hp.coprime_iff_not_dvd, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

/-- The reduction homomorphism
$\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$
is surjective for every prime $p$ and $k \ge 1$. -/
theorem glReductionHom_surjective {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Function.Surjective (glReductionHom p k hk) := by
  intro B
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
    Matrix.of fun i j ↦ ((B i j).val : ZMod (p ^ k))
  have hmap : A.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) =
      (B : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    simp [A]
  have hdet : IsUnit A.det := by
    rw [isUnit_zmod_prime_pow_iff hp hk]
    have hdet_map :
        ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) A.det =
          (A.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))).det :=
      (RingHom.map_det (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) A)
    rw [hdet_map, hmap]
    exact B.det.isUnit.ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mk'' A hdet, ?_⟩
  ext i j
  simp [A]

private def liftDeltaEntry {p k : ℕ} (i j : Fin 2)
    (y : ZMod (p ^ (k - 1))) : ZMod (p ^ k) :=
  (if i = j then 1 else 0) + (p : ZMod (p ^ k)) * (y.val : ZMod (p ^ k))

private lemma castHom_liftDeltaEntry {p k : ℕ} (hk : 0 < k) (i j : Fin 2)
    (y : ZMod (p ^ (k - 1))) :
    ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (liftDeltaEntry i j y) =
      if i = j then 1 else 0 := by
  simp [liftDeltaEntry, map_add, map_mul]

private lemma mem_ker_glReductionHom_iff {p k : ℕ} (hk : 0 < k)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))) :
    A ∈ (glReductionHom p k hk).ker ↔
      ∀ i j, ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (A i j) = if i = j then 1 else 0 := by
  rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.ext_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [Matrix.one_apply] using h i j
  · simpa [Matrix.one_apply] using h i j

/-- Bijection between $\ker(\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to
\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z}))$ and $M_2(\mathbb{Z}/p^{k-1}\mathbb{Z})$. -/
noncomputable def kerGlReductionHomEquiv {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (glReductionHom p k hk).ker ≃ Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k - 1))) where
  toFun A :=
    Matrix.of fun i j ↦
      (((A.1 i j).val - if i = j then 1 else 0) / p : ZMod (p ^ (k - 1)))
  invFun Y :=
    let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) :=
      Matrix.of fun i j ↦ liftDeltaEntry i j (Y i j)
    have hM_red : M.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) = 1 := by
      ext i j
      simp [M, castHom_liftDeltaEntry hk, Matrix.one_apply]
    have hdet : IsUnit M.det := by
      rw [isUnit_zmod_prime_pow_iff hp hk]
      have hdet_map :
          ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) M.det =
            (M.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))).det :=
        RingHom.map_det (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) M
      rw [hdet_map, hM_red, Matrix.det_one]
      have : Fact p.Prime := ⟨hp⟩
      exact one_ne_zero
    ⟨Matrix.GeneralLinearGroup.mk'' M hdet, by
      rw [mem_ker_glReductionHom_iff]
      intro i j
      have h0 := congrFun (congrFun hM_red i) j
      simpa [M, Matrix.one_apply] using h0⟩
  left_inv A := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    ext i j
    dsimp only
    have hmem := (mem_ker_glReductionHom_iff hk A.1).mp A.2 i j
    rw [← ZMod.natCast_zmod_val (A.1 i j), map_natCast] at hmem
    have hle : (if i = j then 1 else 0) ≤ (A.1 i j).val := by
      split_ifs with hij
      · by_contra hlt
        have hzero : (A.1 i j).val = 0 := by omega
        rw [hzero] at hmem
        simp [hij] at hmem
      · exact Nat.zero_le _
    have hdvd : p ∣ ((A.1 i j).val - if i = j then 1 else 0) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, hmem]
      split_ifs <;> simp
    have hlt_pk1 : ((A.1 i j).val - if i = j then 1 else 0) / p < p ^ (k - 1) := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ, Nat.sub_add_cancel hk]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
    change liftDeltaEntry i j (((A.1 i j).val - if i = j then 1 else 0) / p : ZMod (p ^ (k - 1))) =
      A.1 i j
    dsimp only [liftDeltaEntry]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pk1, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd,
      Nat.cast_sub hle, ZMod.natCast_zmod_val]
    split_ifs <;> simp
  right_inv Y := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    have hp2 : 2 ≤ p := hp.two_le
    ext i j
    dsimp only
    have hlt : (if i = j then 1 else 0) + p * (Y i j).val < p ^ k := by
      have hy : (Y i j).val + 1 ≤ p ^ (k - 1) := ZMod.val_lt _
      have hmul : p * (Y i j).val + p ≤ p ^ k := by
        calc
          p * (Y i j).val + p = p * ((Y i j).val + 1) := by ring
          _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p hy
          _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have hle1 : (if i = j then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      omega
    change (((liftDeltaEntry i j (Y i j)).val - if i = j then 1 else 0) / p : ZMod (p ^ (k - 1))) =
      Y i j
    have hval : (liftDeltaEntry i j (Y i j)).val = (if i = j then 1 else 0) + p * (Y i j).val := by
      dsimp only [liftDeltaEntry]
      have hcast :
          ((if i = j then (1 : ZMod (p ^ k)) else 0) +
            (p : ZMod (p ^ k)) * ((Y i j).val : ZMod (p ^ k))) =
            (((if i = j then 1 else 0) + p * (Y i j).val : ℕ) : ZMod (p ^ k)) := by
        split_ifs <;> simp
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp.pos, ZMod.natCast_zmod_val]

@[simp]
theorem kerGlReductionHomEquiv_apply_entry {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (A : (glReductionHom p k hk).ker) (i j : Fin 2) :
    kerGlReductionHomEquiv hp hk A i j =
      (((A.1 i j).val - if i = j then 1 else 0) / p : ZMod (p ^ (k - 1))) := by
  rfl

@[simp]
theorem kerGlReductionHomEquiv_symm_apply_entry {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (k - 1)))) (i j : Fin 2) :
    ((kerGlReductionHomEquiv hp hk).symm Y).1 i j =
      (if i = j then (1 : ZMod (p ^ k)) else 0) +
        (p : ZMod (p ^ k)) * ((Y i j).val : ZMod (p ^ k)) := by
  rfl

/-- The kernel of $\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to
\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ has cardinality $p^{4(k-1)}$. -/
theorem card_ker_glReductionHom {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (glReductionHom p k hk).ker = p ^ (4 * (k - 1)) := by
  rw [Nat.card_congr (kerGlReductionHomEquiv hp hk), Matrix.card_matrix, Nat.card_zmod]
  simp [← pow_mul, mul_comm]

/-- Order of $\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$ for a prime $p$. -/
theorem card_gl_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - p) * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two, mul_comm]
  simp [pow_two]

/-- Order of $\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})$ in terms of
$|\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})|$ for a prime $p$ and $k \ge 1$. -/
theorem card_gl_prime_pow_eq_mul_card_gl_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))) =
      p ^ (4 * (k - 1)) * Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := by
  have hmul := Subgroup.card_mul_index (glReductionHom p k hk).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (glReductionHom_surjective hp hk),
    Subgroup.card_top, card_ker_glReductionHom hp hk] at hmul
  exact hmul.symm

/-- Order of $\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})$ for a prime $p$ and $k \ge 1$:
$|\mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z})| = p^{4(k-1)} (p^2 - p)(p^2 - 1)$. -/
theorem card_gl_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))) =
      p ^ (4 * (k - 1)) * (p ^ 2 - p) * (p ^ 2 - 1) := by
  rw [card_gl_prime_pow_eq_mul_card_gl_prime hp hk, card_gl_prime hp, mul_assoc]

end Papers.arxiv_2103_11077
