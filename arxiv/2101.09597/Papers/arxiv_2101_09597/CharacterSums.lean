module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.FieldTheory.Finite.Trace
public import Papers.arxiv_2101_09597.Defs

/-!
# Finite-Field Character Sums and Bilinear Exponential Bounds

This module formalizes the finite-field additive character properties, nontriviality on subspaces,
Vinogradov-type bilinear character sum bounds, and the orthogonal pair discrepancy estimate from
Sections 5 and 7 of `arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis, *Almost orthogonal
subsets of vector spaces over finite fields*), reusing `AddChar.FiniteField.stdAddChar` and
`AddChar.sum_addSubgroup_eq_ite` from `PaperLib.FieldTheory.Finite.QuadraticInvolution`.

All declarations in this module rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.stdAddChar_eq_exp`,
  `Papers.arxiv_2101_09597.algebraMap_trace_ringChar_eq_sum_pow`, and
  `Papers.arxiv_2101_09597.existsUnique_mulShift_stdAddChar`: exponential and Frobenius-trace
  formulas for `AddChar.FiniteField.stdAddChar` and its multiplicative-shift bijection onto
  `AddChar F ℂ`.
* `Papers.arxiv_2101_09597.bilinAddChar` and
  `Papers.arxiv_2101_09597.nontrivial_addChar_of_notMem_subsetOrthogonal`: nontriviality and
  vanishing sum of $v \mapsto \psi(\mathcal{B}(s, v))$ on a subspace $V$ when $s \notin V^\perp$.
* `Papers.arxiv_2101_09597.norm_sum_stdAddChar_le`: Vinogradov's bound
  $\big|\sum_{x \in X} \sum_{y \in Y} \psi(\mathcal{B}(x, y))\big| \le \sqrt{|X||Y|q^n}$ for a
  non-degenerate bilinear form $\mathcal{B}$.
* `Papers.arxiv_2101_09597.orthPairCount` and
  `Papers.arxiv_2101_09597.abs_orthPairCount_sub_le`: the orthogonal pair count $O(X, Y)$ and
  the discrepancy bound $|O(X, Y) - |X||Y|/q| \le \sqrt{|X||Y|q^n}$.

## Source correspondence

* Section 5, Lemma 5.1 `` (`main.tex` lines 766–775): reused directly via
  `AddChar.sum_addSubgroup_eq_ite`.
* Section 5 (`main.tex` line 777): `stdAddChar_eq_exp`, `algebraMap_trace_ringChar_eq_sum_pow`,
  `mulShift_stdAddChar_surjective`, `mulShift_stdAddChar_bijective`,
  `existsUnique_mulShift_stdAddChar` on `AddChar.FiniteField.stdAddChar`.
* Section 5, Lemma 5.2 `` (`main.tex` lines 778–781):
  `nontrivial_addChar_of_notMem_subsetOrthogonal`,
  `exists_stdAddChar_ne_one_of_notMem_subsetOrthogonal`,
  `sum_stdAddChar_submodule_eq_zero_of_notMem_subsetOrthogonal`.
* Section 5, Lemma 5.3 `` (`main.tex` lines 783–800):
  `norm_sum_stdAddChar_le_of_nondegenerate`, `norm_sum_stdAddChar_le`.
* Section 7, Lemma 7.1 `` (`main.tex` lines 1227–1237):
  `orthPairCount`, `abs_orthPairCount_sub_le_of_nondegenerate`, `abs_orthPairCount_sub_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)

/-! ### Exponential formula and multiplicative shifts of `AddChar.FiniteField.stdAddChar` -/

section StdAddCharProps

/-- Explicit complex exponential formula $\psi(x) = \exp(2\pi i \mathrm{Tr}(x) / p)$ for
`AddChar.FiniteField.stdAddChar`. -/
lemma stdAddChar_eq_exp (F : Type*) [Field F] [Finite F] [NeZero (ringChar F)]
    [Algebra (ZMod (ringChar F)) F] (x : F) :
    AddChar.FiniteField.stdAddChar F x =
      Complex.exp (2 * Real.pi * Complex.I *
        ((Algebra.trace (ZMod (ringChar F)) F x).val : ℂ) / (ringChar F : ℂ)) := by
  rw [AddChar.FiniteField.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Explicit Frobenius-sum formula $\mathrm{Tr}(x) = \sum_{i=0}^{m-1} x^{p^i}$ for the absolute
trace from a finite field $F$ to $\mathbb{Z}/p\mathbb{Z}$, where $p = \mathrm{ringChar}(F)$ and
$m = [F : \mathbb{F}_p]$. -/
lemma algebraMap_trace_ringChar_eq_sum_pow {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod (ringChar F)) F] (x : F) :
    algebraMap (ZMod (ringChar F)) F (Algebra.trace (ZMod (ringChar F)) F x) =
      ∑ i ∈ Finset.range (Module.finrank (ZMod (ringChar F)) F), x ^ (ringChar F ^ i) := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  simpa [Nat.card_zmod] using FiniteField.algebraMap_trace_eq_sum_pow (ZMod (ringChar F)) F x

private lemma star_stdAddChar {F : Type*} [Field F] [Finite F] (x : F) :
    star (AddChar.FiniteField.stdAddChar F x) = AddChar.FiniteField.stdAddChar F (-x) := by
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [RCLike.star_def, AddChar.starComp_apply hp]
  rfl

private lemma stdAddChar_sub {F : Type*} [Field F] [Finite F] (x y : F) :
    AddChar.FiniteField.stdAddChar F (x - y) =
      AddChar.FiniteField.stdAddChar F x * star (AddChar.FiniteField.stdAddChar F y) := by
  rw [sub_eq_add_neg, (AddChar.FiniteField.stdAddChar F).map_add_eq_mul, star_stdAddChar]

private lemma sum_stdAddChar_mul {F : Type*} [Field F] [Fintype F] (a : F) [Decidable (a = 0)] :
    ∑ x : F, AddChar.FiniteField.stdAddChar F (a * x) =
      if a = 0 then (Fintype.card F : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift a (AddChar.FiniteField.isPrimitive_stdAddChar F)
  simp_rw [mul_comm a]
  split_ifs with ha
  · simp [ha]
  · simpa [ha] using h

/-- Every complex-valued additive character $\chi$ of a finite field $F$ has the form
$x \mapsto \psi(\lambda x)$ for some $\lambda \in F$. -/
theorem mulShift_stdAddChar_surjective (F : Type*) [Field F] [Finite F] :
    Function.Surjective (AddChar.FiniteField.stdAddChar F).mulShift := by
  classical
  let _ := Fintype.ofFinite F
  intro χ
  by_contra hno
  push Not at hno
  have hrow : ∀ a : F,
      ∑ x : F, (χ * ((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x = 0 := by
    intro a
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro heq
    exact hno a (eq_of_mul_inv_eq_one heq).symm
  have hzero :
      (∑ a : F, ∑ x : F, (χ * ((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hrow a
  have hcard :
      (∑ a : F, ∑ x : F, (χ * ((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x) =
        (Fintype.card F : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : F,
        (∑ a : F, (χ * ((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x) =
          if x = 0 then (Fintype.card F : ℂ) else 0 := by
      intro x
      calc
        ∑ a : F, (χ * ((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x =
            ∑ a : F, χ x * AddChar.FiniteField.stdAddChar F ((-x) * a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change χ x * (((AddChar.FiniteField.stdAddChar F).mulShift a)⁻¹) x =
            χ x * AddChar.FiniteField.stdAddChar F ((-x) * a)
          rw [AddChar.inv_apply, AddChar.mulShift_apply, mul_comm a (-x)]
        _ = χ x * ∑ a : F, AddChar.FiniteField.stdAddChar F ((-x) * a) :=
          (Finset.mul_sum _ _ _).symm
        _ = χ x * (if -x = 0 then (Fintype.card F : ℂ) else 0) := by
          rw [sum_stdAddChar_mul (-x)]
        _ = if x = 0 then (Fintype.card F : ℂ) else 0 := by
          by_cases hx : x = 0 <;> simp [hx]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
    simp
  have hne0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact hne0 (hcard.symm.trans hzero)

/-- Multiplicative shifting $\lambda \mapsto (x \mapsto \psi(\lambda x))$ is a bijection from $F$
onto `AddChar F ℂ`. -/
theorem mulShift_stdAddChar_bijective (F : Type*) [Field F] [Finite F] :
    Function.Bijective (AddChar.FiniteField.stdAddChar F).mulShift :=
  ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.FiniteField.isPrimitive_stdAddChar F),
    mulShift_stdAddChar_surjective F⟩

/-- Every additive character $\chi : \mathrm{AddChar}\ F\ \mathbb{C}$ of a finite field $F$ arises
as `(AddChar.FiniteField.stdAddChar F).mulShift a` for a unique $a \in F$. -/
theorem existsUnique_mulShift_stdAddChar {F : Type*} [Field F] [Finite F]
    (χ : AddChar F ℂ) :
    ∃! a : F, (AddChar.FiniteField.stdAddChar F).mulShift a = χ :=
  (mulShift_stdAddChar_bijective F).existsUnique χ

end StdAddCharProps

/-! ### Nontriviality of bilinear additive characters on subspaces -/

section SubspaceCharacters

/-- The additive character $v \mapsto \psi(\mathcal{B}(s, v))$ on $W$ induced by a bilinear form
$\mathcal{B}$ and a fixed vector $s \in W$. -/
noncomputable def bilinAddChar {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (s : W) : AddChar W ℂ :=
  (AddChar.FiniteField.stdAddChar F).compAddMonoidHom (B s).toAddMonoidHom

/-- Unapplied characterization of `bilinAddChar`. -/
lemma bilinAddChar_def {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (s : W) :
    bilinAddChar B s =
      (AddChar.FiniteField.stdAddChar F).compAddMonoidHom (B s).toAddMonoidHom := by
  rfl

/-- Pointwise evaluation of `bilinAddChar B s`. -/
@[simp]
lemma bilinAddChar_apply {F W : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (s v : W) :
    bilinAddChar B s v = AddChar.FiniteField.stdAddChar F (B s v) := by
  rfl

/-- For a non-degenerate bilinear form $\mathcal{B}$ on $W$, the orthogonal complement of the
ambient space $W$ is $\{\bm{0}\}$. -/
lemma subsetOrthogonal_univ_eq_bot {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    {B : BilinForm F W} (hB : B.Nondegenerate) :
    subsetOrthogonal B (Set.univ : Set W) = ⊥ := by
  ext v
  simp only [mem_subsetOrthogonal_iff, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun hv ↦ hB.1 v hv, fun hv y ↦ by simp [hv]⟩

/-- If $s \notin V^\perp$ for a subspace $V \le W$, there exists $v \in V$ such that
$\psi(\mathcal{B}(s, v)) \neq 1$. -/
theorem exists_stdAddChar_ne_one_of_notMem_subsetOrthogonal {F W : Type*} [Field F]
    [Finite F] [AddCommGroup W] [Module F W] {B : BilinForm F W} {V : Submodule F W} {s : W}
    (hs : s ∉ subsetOrthogonal B (V : Set W)) :
    ∃ v ∈ V, AddChar.FiniteField.stdAddChar F (B s v) ≠ 1 := by
  rw [mem_subsetOrthogonal_iff] at hs
  push Not at hs
  obtain ⟨v₀, hv₀, hne⟩ := hs
  have hshift := (AddChar.FiniteField.isPrimitive_stdAddChar F) hne
  rw [AddChar.ne_one_iff] at hshift
  obtain ⟨c, hc⟩ := hshift
  refine ⟨c • v₀, V.smul_mem c hv₀, ?_⟩
  simpa [map_smul, smul_eq_mul, mul_comm (B s v₀) c] using hc

/-- If $s \notin V^\perp$ for a subspace $V \le W$, then the restricted additive character
$v \mapsto \psi(\mathcal{B}(s, v))$ on $V$ is nontrivial. -/
theorem nontrivial_addChar_of_notMem_subsetOrthogonal {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] {B : BilinForm F W} {V : Submodule F W} {s : W}
    (hs : s ∉ subsetOrthogonal B (V : Set W)) :
    (bilinAddChar B s).compAddMonoidHom V.subtype.toAddMonoidHom ≠ 1 := by
  rw [AddChar.ne_one_iff]
  obtain ⟨v, hv, hne⟩ := exists_stdAddChar_ne_one_of_notMem_subsetOrthogonal hs
  exact ⟨⟨v, hv⟩, hne⟩

/-- For a symmetric bilinear form $\mathcal{B}$, if $s \notin \mathcal{B}.\mathrm{orthogonal}(V)$,
then the restricted additive character $v \mapsto \psi(\mathcal{B}(s, v))$ on $V$ is
nontrivial. -/
theorem nontrivial_addChar_of_notMem_orthogonal {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] {B : BilinForm F W} (hB : B.IsSymm) {V : Submodule F W} {s : W}
    (hs : s ∉ B.orthogonal V) :
    (bilinAddChar B s).compAddMonoidHom V.subtype.toAddMonoidHom ≠ 1 := by
  apply nontrivial_addChar_of_notMem_subsetOrthogonal
  rwa [subsetOrthogonal_eq_orthogonal_span hB (V : Set W), Submodule.span_eq]

/-- If $s \notin V^\perp$ for a finite subspace $V \le W$, then
$\sum_{v \in V} \psi(\mathcal{B}(s, v)) = 0$. -/
theorem sum_stdAddChar_submodule_eq_zero_of_notMem_subsetOrthogonal {F W : Type*} [Field F]
    [Finite F] [AddCommGroup W] [Module F W] {B : BilinForm F W} {V : Submodule F W} [Fintype V]
    {s : W} (hs : s ∉ subsetOrthogonal B (V : Set W)) :
    ∑ v : V, AddChar.FiniteField.stdAddChar F (B s v) = 0 := by
  obtain ⟨v₀, hv₀, hne⟩ := exists_stdAddChar_ne_one_of_notMem_subsetOrthogonal hs
  let _ := Classical.propDecidable
  have h := @AddChar.sum_addSubgroup_eq_ite _ ℂ _ _ _ V.toAddSubgroup ‹_›
    (bilinAddChar B s) (Classical.propDecidable _)
  rw [ite_eq_right_iff.mpr fun hall ↦ absurd (hall v₀ hv₀) hne] at h
  exact (@Fintype.sum_equiv V V.toAddSubgroup ℂ ‹_› ‹_› inferInstance
    ⟨fun x : V ↦ ⟨x.1, x.2⟩, fun x : V.toAddSubgroup ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun x : V ↦ AddChar.FiniteField.stdAddChar F (B s x))
    (fun x : V.toAddSubgroup ↦ bilinAddChar B s x)
    (fun _ ↦ rfl)).trans h

/-- `Finset`-indexed form of `sum_stdAddChar_submodule_eq_zero_of_notMem_subsetOrthogonal`
over `(V : Set W).toFinset`. -/
theorem sum_stdAddChar_toFinset_eq_zero_of_notMem_subsetOrthogonal {F W : Type*} [Field F]
    [Finite F] [AddCommGroup W] [Module F W] {B : BilinForm F W} {V : Submodule F W} [Fintype V]
    {s : W} (hs : s ∉ subsetOrthogonal B (V : Set W)) :
    ∑ v ∈ (V : Set W).toFinset, AddChar.FiniteField.stdAddChar F (B s v) = 0 := by
  rw [Finset.sum_subtype (V : Set W).toFinset (fun _ ↦ Set.mem_toFinset)
    (fun v ↦ AddChar.FiniteField.stdAddChar F (B s v))]
  convert sum_stdAddChar_submodule_eq_zero_of_notMem_subsetOrthogonal hs

end SubspaceCharacters

/-! ### Vinogradov's bilinear character sum bound -/

section VinogradovBound

/-- For a non-degenerate bilinear form $\mathcal{B}$ on a finite vector space $W$ over $F$,
summing $y \mapsto \psi(\mathcal{B}(x, y))$ over $W$ yields $|W|$ if $x = 0$ and $0$ otherwise. -/
theorem sum_stdAddChar_bilin_left_eq_ite {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [Fintype W] {B : BilinForm F W} (hB : B.Nondegenerate) (x : W)
    [Decidable (x = 0)] :
    ∑ y : W, AddChar.FiniteField.stdAddChar F (B x y) =
      if x = 0 then (Fintype.card W : ℂ) else 0 := by
  classical
  split_ifs with hx
  · subst hx
    simp
  · have hx_notMem : x ∉ subsetOrthogonal B ((⊤ : Submodule F W) : Set W) := by
      change x ∉ subsetOrthogonal B (Set.univ : Set W)
      rw [subsetOrthogonal_univ_eq_bot hB, Submodule.mem_bot]
      exact hx
    have h := sum_stdAddChar_submodule_eq_zero_of_notMem_subsetOrthogonal hx_notMem
    rw [← h]
    exact Fintype.sum_equiv
      { toFun := fun y ↦ ⟨y, Submodule.mem_top⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- For a non-degenerate bilinear form $\mathcal{B}$ on a finite vector space $W$ over $F$,
summing $x \mapsto \psi(\mathcal{B}(x, y))$ over $W$ yields $|W|$ if $y = 0$ and $0$ otherwise. -/
theorem sum_stdAddChar_bilin_right_eq_ite {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [Fintype W] {B : BilinForm F W} (hB : B.Nondegenerate) (y : W)
    [Decidable (y = 0)] :
    ∑ x : W, AddChar.FiniteField.stdAddChar F (B x y) =
      if y = 0 then (Fintype.card W : ℂ) else 0 :=
  sum_stdAddChar_bilin_left_eq_ite hB.flip y

private lemma norm_sq_sum_stdAddChar_eq_re {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] (B : BilinForm F W) (Y : Finset W) (x : W) :
    ((‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ Y, ∑ z ∈ Y, AddChar.FiniteField.stdAddChar F (B x (y - z)) := by
  set s : ℂ := ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)
  calc
    ((‖s‖ ^ 2 : ℝ) : ℂ) = ↑(Complex.normSq s) := by rw [Complex.normSq_eq_norm_sq]
    _ = s * (starRingEnd ℂ) s := (Complex.mul_conj s).symm
    _ = (∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)) *
          ∑ z ∈ Y, star (AddChar.FiniteField.stdAddChar F (B x z)) := by
      rw [RCLike.star_def, map_sum]
    _ = ∑ y ∈ Y, ∑ z ∈ Y,
          AddChar.FiniteField.stdAddChar F (B x y) *
            star (AddChar.FiniteField.stdAddChar F (B x z)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum _ _ _
    _ = ∑ y ∈ Y, ∑ z ∈ Y, AddChar.FiniteField.stdAddChar F (B x (y - z)) := by
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← stdAddChar_sub, ← map_sub (B x)]

/-- Vinogradov's bilinear character sum bound on a general finite vector space $W$ over a finite
field $F$: for any non-degenerate bilinear form $\mathcal{B}$ on $W$ and subsets
$X, Y \subseteq W$,
$\big|\sum_{x \in X} \sum_{y \in Y} \psi(\mathcal{B}(x, y))\big| \le \sqrt{|X||Y||W|}$. -/
theorem norm_sum_stdAddChar_le_of_nondegenerate {F W : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] [Fintype W] {B : BilinForm F W} (hB : B.Nondegenerate)
    (X Y : Finset W) :
    ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ≤
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
  classical
  apply Real.le_sqrt_of_sq_le
  have htri :
      ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ≤
        ∑ x ∈ X, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ :=
    norm_sum_le X _
  have htri_sq :
      ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 ≤
        (∑ x ∈ X, (1 : ℝ) * ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖) ^ 2 := by
    simp only [one_mul]
    exact sq_le_sq'
      (by linarith [norm_nonneg (∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y))]) htri
  have hcs :
      (∑ x ∈ X, (1 : ℝ) * ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖) ^ 2 ≤
        (X.card : ℝ) * ∑ x ∈ X, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℝ))
      (fun x ↦ ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖)
  have hsub :
      ∑ x ∈ X, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 ≤
        ∑ x : W, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have horth_c :
      ((∑ x : W, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 : ℝ) : ℂ) =
        (((Y.card : ℝ) * (Fintype.card W : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc
      ∑ x : W, ((‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : W, ∑ y ∈ Y, ∑ z ∈ Y, AddChar.FiniteField.stdAddChar F (B x (y - z)) :=
        Finset.sum_congr rfl fun x _ ↦ norm_sq_sum_stdAddChar_eq_re B Y x
      _ = ∑ y ∈ Y, ∑ z ∈ Y, ∑ x : W, AddChar.FiniteField.stdAddChar F (B x (y - z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = ∑ y ∈ Y, ∑ z ∈ Y, if y = z then (Fintype.card W : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        rw [sum_stdAddChar_bilin_right_eq_ite hB (y - z)]
        by_cases hyz : y = z
        · subst hyz
          simp
        · have hsub_ne : y - z ≠ 0 := sub_ne_zero.mpr hyz
          simp [hyz, hsub_ne]
      _ = (((Y.card : ℝ) * (Fintype.card W : ℝ) : ℝ) : ℂ) := by
        have hinner : ∀ y ∈ Y,
            (∑ z ∈ Y, if y = z then (Fintype.card W : ℂ) else 0) = (Fintype.card W : ℂ) := by
          intro y hy
          simp [hy]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
        push_cast
        rfl
  have horth :
      (∑ x : W, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2) =
        (Y.card : ℝ) * (Fintype.card W : ℝ) :=
    Complex.ofReal_injective horth_c
  calc
    ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2
      ≤ (X.card : ℝ) * ∑ x ∈ X, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 :=
        htri_sq.trans hcs
    _ ≤ (X.card : ℝ) * ∑ x : W, ‖∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = (X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ) := by
      rw [horth, mul_assoc]

/-- Vinogradov's bilinear character sum bound on $F^n$: for any non-degenerate bilinear form
$\mathcal{B}$ on $F^n$ and subsets $X, Y \subseteq F^n$,
$\big|\sum_{x \in X} \sum_{y \in Y} \psi(\mathcal{B}(x, y))\big| \le \sqrt{|X||Y||F|^n}$. -/
theorem norm_sum_stdAddChar_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hB : B.Nondegenerate) (X Y : Finset (Fin n → F)) :
    ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x y)‖ ≤
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card F : ℝ) ^ n) := by
  simpa [Fintype.card_pi, Finset.prod_const, Finset.card_fin] using
    norm_sum_stdAddChar_le_of_nondegenerate hB X Y

/-- Diagonal specialization of `norm_sum_stdAddChar_le`: for $S \subseteq F^n$,
$\big|\sum_{s_1 \in S} \sum_{s_2 \in S} \psi(\mathcal{B}(s_1, s_2))\big| \le |S|\sqrt{|F|^n}$. -/
theorem norm_sum_stdAddChar_self_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hB : B.Nondegenerate) (S : Finset (Fin n → F)) :
    ‖∑ s₁ ∈ S, ∑ s₂ ∈ S, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ ≤
      (S.card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ n) := by
  refine (norm_sum_stdAddChar_le hB S S).trans_eq ?_
  have hsq : (S.card : ℝ) * (S.card : ℝ) * (Fintype.card F : ℝ) ^ n =
      (S.card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ n := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Even-dimension diagonal specialization of `norm_sum_stdAddChar_le`: when $n$ is even,
$\big|\sum_{s_1 \in S} \sum_{s_2 \in S} \psi(\mathcal{B}(s_1, s_2))\big| \le |S||F|^{n/2}$. -/
theorem norm_sum_stdAddChar_self_even_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : Even n) {B : BilinForm F (Fin n → F)} (hB : B.Nondegenerate)
    (S : Finset (Fin n → F)) :
    ‖∑ s₁ ∈ S, ∑ s₂ ∈ S, AddChar.FiniteField.stdAddChar F (B s₁ s₂)‖ ≤
      (S.card : ℝ) * (Fintype.card F : ℝ) ^ (n / 2) := by
  refine (norm_sum_stdAddChar_self_le hB S).trans_eq ?_
  congr 1
  obtain ⟨k, rfl⟩ := hn
  have hdiv : (k + k) / 2 = k := by omega
  have hpow : (Fintype.card F : ℝ) ^ (k + k) = ((Fintype.card F : ℝ) ^ k) ^ 2 := by ring
  rw [hdiv, hpow, Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) _)]

end VinogradovBound

/-! ### Orthogonal pair count and discrepancy bound -/

section OrthPairCount

/-- The number $O(X, Y) = |\{(x, y) \in X \times Y : \mathcal{B}(x, y) = 0\}|$ of ordered pairs
between finite subsets $X, Y \subseteq W$ that are orthogonal under $\mathcal{B}$. -/
noncomputable def orthPairCount {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (X Y : Finset W) : ℕ := by
  classical
  exact ((X ×ˢ Y).filter fun p ↦ B p.1 p.2 = 0).card

/-- Definitional formula for `orthPairCount`. -/
lemma orthPairCount_def {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (X Y : Finset W) :
    orthPairCount B X Y = by
      classical
      exact ((X ×ˢ Y).filter fun p ↦ B p.1 p.2 = 0).card := by
  rfl

/-- `orthPairCount` with empty left set is zero. -/
@[simp]
lemma orthPairCount_empty_left {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (Y : Finset W) :
    orthPairCount B ∅ Y = 0 := by
  classical
  simp [orthPairCount_def]

/-- `orthPairCount` with empty right set is zero. -/
@[simp]
lemma orthPairCount_empty_right {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (X : Finset W) :
    orthPairCount B X ∅ = 0 := by
  classical
  simp [orthPairCount_def]

/-- `orthPairCount B X Y` is at most $|X| \cdot |Y|$. -/
lemma orthPairCount_le_card_mul_card {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (X Y : Finset W) :
    orthPairCount B X Y ≤ X.card * Y.card := by
  classical
  rw [orthPairCount_def]
  calc
    ((X ×ˢ Y).filter fun p ↦ B p.1 p.2 = 0).card ≤ (X ×ˢ Y).card := Finset.card_filter_le _ _
    _ = X.card * Y.card := Finset.card_product X Y

/-- Iterated fiber-sum representation of `orthPairCount B X Y`. -/
lemma orthPairCount_eq_sum_card_filter {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    (B : BilinForm F W) (X Y : Finset W) :
    orthPairCount B X Y =
      by classical exact ∑ x ∈ X, (Y.filter fun y ↦ B x y = 0).card := by
  classical
  rw [orthPairCount_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.card_filter]

/-- For a symmetric bilinear form $\mathcal{B}$, `orthPairCount B X Y = orthPairCount B Y X`. -/
lemma orthPairCount_comm {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W]
    {B : BilinForm F W} (hB : B.IsSymm) (X Y : Finset W) :
    orthPairCount B X Y = orthPairCount B Y X := by
  classical
  rw [orthPairCount_def, orthPairCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [hB.eq]; exact hp.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simpa [Prod.ext_iff, and_comm] using h
  · rintro ⟨b, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      by rw [hB.eq]; exact hp.2⟩, rfl⟩

/-- Discrepancy bound for orthogonal pairs on a general finite vector space $W$ over a finite
field $F$: for any non-degenerate bilinear form $\mathcal{B}$ on $W$ and $X, Y \subseteq W$,
$\big|O(X, Y) - |X||Y|/|F|\big| \le \sqrt{|X||Y||W|}$. -/
theorem abs_orthPairCount_sub_le_of_nondegenerate {F W : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] {B : BilinForm F W} (hB : B.Nondegenerate)
    (X Y : Finset W) :
    |(orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card F : ℝ)| ≤
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htotal :
      (Fintype.card F : ℂ) * (orthPairCount B X Y : ℂ) =
        ∑ a : F, ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (a * B x y) := by
    have hcard :
        (orthPairCount B X Y : ℂ) = ∑ p ∈ X ×ˢ Y, if B p.1 p.2 = 0 then (1 : ℂ) else 0 := by
      rw [orthPairCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    calc
      (Fintype.card F : ℂ) * (orthPairCount B X Y : ℂ)
        = ∑ p ∈ X ×ˢ Y, if B p.1 p.2 = 0 then (Fintype.card F : ℂ) else 0 := by
          rw [hcard, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ x ∈ X, ∑ y ∈ Y, if B x y = 0 then (Fintype.card F : ℂ) else 0 :=
        Finset.sum_product _ _ _
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ a : F, AddChar.FiniteField.stdAddChar F (a * B x y) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        simp_rw [mul_comm _ (B x y)]
        exact (sum_stdAddChar_mul (B x y)).symm
      _ = ∑ x ∈ X, ∑ a : F, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (a * B x y) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : F, ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (a * B x y) := Finset.sum_comm
  have hident :
      (((Fintype.card F : ℝ) * (orthPairCount B X Y : ℝ) -
        (X.card : ℝ) * (Y.card : ℝ) : ℝ) : ℂ) =
      ∑ a ∈ Finset.univ.erase (0 : F),
        ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : F ↦ ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (a * B x y))
      (Finset.mem_univ (0 : F))
    have hzero_term :
        (∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F ((0 : F) * B x y)) =
          (X.card : ℂ) * (Y.card : ℂ) := by
      simp [nsmul_eq_mul]
    have hsmul_sum :
        (∑ a ∈ Finset.univ.erase (0 : F),
            ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (a * B x y)) =
          ∑ a ∈ Finset.univ.erase (0 : F),
            ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ ?_
      rw [LinearMap.map_smul₂, smul_eq_mul]
    push_cast
    rw [htotal, ← hsplit, hzero_term, hsmul_sum]
    ring
  have hterm_le :
      ∀ a ∈ Finset.univ.erase (0 : F),
        ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y)‖ ≤
          Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
    intro a ha_mem
    have ha : a ≠ 0 := Finset.ne_of_mem_erase ha_mem
    let emb : W ↪ W :=
      ⟨fun x ↦ a • x, fun x₁ x₂ h ↦ by simpa [ha] using congr_arg (a⁻¹ • ·) h⟩
    have hmap :
        (∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y)) =
          ∑ x' ∈ X.map emb, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x' y) :=
      (Finset.sum_map X emb fun x' ↦ ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B x' y)).symm
    rw [hmap]
    simpa [Finset.card_map] using norm_sum_stdAddChar_le_of_nondegenerate hB (X.map emb) Y
  have hscaled :
      |(Fintype.card F : ℝ) * (orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ)| ≤
        (Fintype.card F : ℝ) *
          Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
    have hnorm :
        |(Fintype.card F : ℝ) * (orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ)| =
          ‖(((Fintype.card F : ℝ) * (orthPairCount B X Y : ℝ) -
            (X.card : ℝ) * (Y.card : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hident]
    calc
      ‖∑ a ∈ Finset.univ.erase (0 : F),
          ∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y)‖
        ≤ ∑ a ∈ Finset.univ.erase (0 : F),
            ‖∑ x ∈ X, ∑ y ∈ Y, AddChar.FiniteField.stdAddChar F (B (a • x) y)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ Finset.univ.erase (0 : F),
            Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) :=
        Finset.sum_le_sum hterm_le
      _ = ((Finset.univ.erase (0 : F)).card : ℝ) *
            Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
        simp [nsmul_eq_mul]
      _ ≤ (Fintype.card F : ℝ) *
            Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card W : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact Nat.cast_le.mpr (Finset.card_erase_le.trans_eq Finset.card_univ)
  refine le_of_mul_le_mul_right ?_ hq_pos
  have hlhs :
      |(orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card F : ℝ)| *
        (Fintype.card F : ℝ) =
      |(Fintype.card F : ℝ) * (orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ)| := by
    rw [← abs_of_pos hq_pos, ← abs_mul, abs_of_pos hq_pos]
    congr 1
    rw [sub_mul, div_mul_cancel₀ _ hq_pos.ne', mul_comm (orthPairCount B X Y : ℝ)]
  rw [hlhs, mul_comm _ (Fintype.card F : ℝ)]
  exact hscaled

/-- Discrepancy bound for orthogonal pairs on $F^n$: for any non-degenerate bilinear form
$\mathcal{B}$ on $F^n$ and subsets $X, Y \subseteq F^n$,
$\big|O(X, Y) - |X||Y|/|F|\big| \le \sqrt{|X||Y||F|^n}$. -/
theorem abs_orthPairCount_sub_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hB : B.Nondegenerate) (X Y : Finset (Fin n → F)) :
    |(orthPairCount B X Y : ℝ) - (X.card : ℝ) * (Y.card : ℝ) / (Fintype.card F : ℝ)| ≤
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ) * (Fintype.card F : ℝ) ^ n) := by
  simpa [Fintype.card_pi, Finset.prod_const, Finset.card_fin] using
    abs_orthPairCount_sub_le_of_nondegenerate hB X Y

end OrthPairCount

end Papers.arxiv_2101_09597
