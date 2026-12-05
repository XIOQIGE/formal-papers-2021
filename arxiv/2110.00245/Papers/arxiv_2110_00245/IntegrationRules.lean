module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
"Integration in semirings", arXiv:2110.00245 (v1), https://arxiv.org/abs/2110.00245.
Original paper copyright (c) 2021 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2110_00245.Defs

/-!
# Operational Rules for Semiring Integrals and Constants

This module formalizes the operational calculus of `d`-integral sets $I_d(a)$, `d`-constants
$\mathrm{Const}_d(S)$, and `d`-integrable elements $\mathrm{Int}_d(S)$ for a derivation `d` on a
unital semiring `S`, following Ivan Chajda and Helmut Länger, *Integration in semirings*
(arXiv:2110.00245v1).

Topics covered include translation and scaling of `d`-integral sets by `d`-constants, two-sided
and one-sided invertibility rules, decomposition into $\mathrm{Const}_d(S) + \mathrm{Int}_d(S)$
for elements satisfying $d(d(a)) = d(a)$ with $d(a)$ additively invertible, an integration-by-parts
rule, and exact additivity $I_d(a + b) = I_d(a) + I_d(b)$ in the presence of an additively
invertible `d`-integral of `a`.

## Main declarations

- `SemiringDerivation.integralSet_add_singleton_subset`,
  `SemiringDerivation.singleton_mul_integralSet_subset`,
  `SemiringDerivation.integralSet_mul_singleton_subset`,
  `SemiringDerivation.singleton_mul_integrableSet_subset`,
  `SemiringDerivation.integrableSet_mul_singleton_subset`: translation and left/right multiplication
  of `d`-integral sets and $\mathrm{Int}_d(S)$ by `d`-constants.
- `SemiringDerivation.mem_integralSet_mul_apply_iff`,
  `SemiringDerivation.mem_integralSet_apply_mul_iff`,
  `SemiringDerivation.inv_mem_integralSet_inter`: reciprocal `d`-integral characterizations for
  units and consequence for invertible `d`-constants.
- `SemiringDerivation.subset_integralSet_add_singleton`,
  `SemiringDerivation.integralSet_mul_subset_singleton_mul`,
  `SemiringDerivation.integralSet_mul_subset_mul_singleton`,
  `SemiringDerivation.integralSet_add_singleton_eq`,
  `SemiringDerivation.integralSet_const_mul_eq`,
  `SemiringDerivation.integralSet_mul_const_eq`: converse inclusions and set equalities under
  additively or multiplicatively invertible constants.
- `SemiringDerivation.singleton_mul_integralSet_mul_subset`,
  `SemiringDerivation.mem_integralSet_const_mul_of_mul_mem`,
  `SemiringDerivation.integralSet_mul_mul_singleton_subset`,
  `SemiringDerivation.mem_integralSet_mul_const_of_mul_mem`: integration rules for `d`-constants
  with one-sided multiplicative inverses.
- `SemiringDerivation.mem_constSet_add_integrableSet`,
  `SemiringDerivation.map_map_eq_zero_of_mem_constSet`,
  `SemiringDerivation.map_map_eq_map_of_mem_constSet`: decomposition into
  $\mathrm{Const}_d(S) + \mathrm{Int}_d(S)$ when $d(d(a)) = d(a)$ and $d(a)$ is additively
  invertible, together with second-derivation identities on $\mathrm{Const}_d(S)$.
- `SemiringDerivation.mul_add_neg_mem_integralSet_mul`: integration-by-parts formula on a semiring.
- `SemiringDerivation.integralSet_add_eq`: exact additivity $I_d(a + b) = I_d(a) + I_d(b)$ when
  $I_d(a)$ contains an additively invertible element.

## Source correspondence

- Lemma 7 and multiplication closure of $\mathrm{Int}_d(S)$ (`main.tex`, lines 267–286):
  `SemiringDerivation.integralSet_add_singleton_subset`,
  `SemiringDerivation.singleton_mul_integralSet_subset`,
  `SemiringDerivation.integralSet_mul_singleton_subset`,
  `SemiringDerivation.singleton_mul_integrableSet_subset`,
  `SemiringDerivation.integrableSet_mul_singleton_subset`.
- Lemma 8 (`main.tex`, lines 290–300):
  `SemiringDerivation.mem_integralSet_mul_apply_iff`,
  `SemiringDerivation.mem_integralSet_apply_mul_iff`.
- Inverse of a constant in $I_d(c^{-1} \cdot d(1)) \cap I_d(d(1) \cdot c^{-1})$ (`main.tex`,
  Corollary 9, lines 302–308): `SemiringDerivation.inv_mem_integralSet_inter`.
- Proposition 10 (`main.tex`, lines 312–339):
  `SemiringDerivation.subset_integralSet_add_singleton`,
  `SemiringDerivation.integralSet_mul_subset_singleton_mul`,
  `SemiringDerivation.integralSet_mul_subset_mul_singleton`.
- Equality under invertible constants (`main.tex`, Corollary 11, lines 343–357):
  `SemiringDerivation.integralSet_add_singleton_eq`,
  `SemiringDerivation.integralSet_const_mul_eq`,
  `SemiringDerivation.integralSet_mul_const_eq`.
- One-sided inverse rules (`main.tex`, Proposition 12, lines 361–383):
  `SemiringDerivation.singleton_mul_integralSet_mul_subset`,
  `SemiringDerivation.mem_integralSet_const_mul_of_mul_mem`,
  `SemiringDerivation.integralSet_mul_mul_singleton_subset`,
  `SemiringDerivation.mem_integralSet_mul_const_of_mul_mem`.
- Idempotent second derivation decomposition and constant remark (`main.tex`, Lemma 13 and
  observation, lines 385–398): `SemiringDerivation.mem_constSet_add_integrableSet`,
  `SemiringDerivation.map_map_eq_zero_of_mem_constSet`,
  `SemiringDerivation.map_map_eq_map_of_mem_constSet`.
- Integration by parts (`main.tex`, Lemma 14, lines 402–412):
  `SemiringDerivation.mul_add_neg_mem_integralSet_mul`.
- Additivity of `d`-integral sets (`main.tex`, Theorem 15, lines 416–430):
  `SemiringDerivation.integralSet_add_eq`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2110_00245

namespace SemiringDerivation

section ConstantRules

variable {S : Type*} [Semiring S]

/-- Adding a `d`-constant `c` on the right preserves the `d`-integral set $I_d(a)$:
$I_d(a) + \{c\} \subseteq I_d(a)$. -/
theorem integralSet_add_singleton_subset (d : SemiringDerivation S) (a : S) {c : S}
    (hc : c ∈ d.constSet) : d.integralSet a + {c} ⊆ d.integralSet a := by
  rintro _ ⟨b, hb, _, rfl, rfl⟩
  rw [mem_integralSet_iff] at hb ⊢
  rw [map_add, hb, mem_constSet_iff.mp hc, add_zero]

/-- Left-multiplying $I_d(a)$ by a `d`-constant `c` maps into $I_d(c * a)$:
$\{c\} * I_d(a) \subseteq I_d(c * a)$. -/
theorem singleton_mul_integralSet_subset (d : SemiringDerivation S) (a : S) {c : S}
    (hc : c ∈ d.constSet) : {c} * d.integralSet a ⊆ d.integralSet (c * a) := by
  rintro _ ⟨_, rfl, b, hb, rfl⟩
  rw [mem_integralSet_iff] at hb ⊢
  rw [d.leibniz, mem_constSet_iff.mp hc, hb, zero_mul, zero_add]

/-- Right-multiplying $I_d(a)$ by a `d`-constant `c` maps into $I_d(a * c)$:
$I_d(a) * \{c\} \subseteq I_d(a * c)$. -/
theorem integralSet_mul_singleton_subset (d : SemiringDerivation S) (a : S) {c : S}
    (hc : c ∈ d.constSet) : d.integralSet a * {c} ⊆ d.integralSet (a * c) := by
  rintro _ ⟨b, hb, _, rfl, rfl⟩
  rw [mem_integralSet_iff] at hb ⊢
  rw [d.leibniz, hb, mem_constSet_iff.mp hc, mul_zero, add_zero]

/-- Left-multiplying the set of `d`-integrable elements $\mathrm{Int}_d(S)$ by a `d`-constant `c`
maps into $\mathrm{Int}_d(S)$. -/
theorem singleton_mul_integrableSet_subset (d : SemiringDerivation S) {c : S}
    (hc : c ∈ d.constSet) : {c} * d.integrableSet ⊆ d.integrableSet := by
  intro x hx
  obtain ⟨c, rfl, a, ha, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨b, hb⟩ := mem_integrableSet_iff.mp ha
  exact mem_integrableSet_iff.mpr
    ⟨c * b, d.singleton_mul_integralSet_subset a hc (Set.mem_mul.mpr ⟨c, rfl, b, hb, rfl⟩)⟩

/-- Right-multiplying the set of `d`-integrable elements $\mathrm{Int}_d(S)$ by a `d`-constant `c`
maps into $\mathrm{Int}_d(S)$. -/
theorem integrableSet_mul_singleton_subset (d : SemiringDerivation S) {c : S}
    (hc : c ∈ d.constSet) : d.integrableSet * {c} ⊆ d.integrableSet := by
  intro x hx
  obtain ⟨a, ha, c, rfl, rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨b, hb⟩ := mem_integrableSet_iff.mp ha
  exact mem_integrableSet_iff.mpr
    ⟨b * c, d.integralSet_mul_singleton_subset a hc (Set.mem_mul.mpr ⟨b, hb, c, rfl, rfl⟩)⟩

end ConstantRules

section InvertibleRules

variable {S : Type*} [Semiring S]

/-- For a multiplicatively invertible element `e : S`, `a` belongs to $I_d(e * d(b))$ if and only
if `b` belongs to $I_d(e^{-1} * d(a))$. -/
theorem mem_integralSet_mul_apply_iff (d : SemiringDerivation S) (a b : S) {e : S}
    (he : IsUnit e) :
    a ∈ d.integralSet (e * d b) ↔ b ∈ d.integralSet ((↑he.unit⁻¹ : S) * d a) := by
  simp only [mem_integralSet_iff]
  constructor
  · intro h
    calc
      d b = 1 * d b := (one_mul _).symm
      _ = ((↑he.unit⁻¹ : S) * e) * d b := by rw [he.val_inv_mul]
      _ = (↑he.unit⁻¹ : S) * (e * d b) := by rw [mul_assoc]
      _ = (↑he.unit⁻¹ : S) * d a := by rw [h]
  · intro h
    calc
      d a = 1 * d a := (one_mul _).symm
      _ = (e * (↑he.unit⁻¹ : S)) * d a := by rw [he.mul_val_inv]
      _ = e * ((↑he.unit⁻¹ : S) * d a) := by rw [mul_assoc]
      _ = e * d b := by rw [h]

/-- For a multiplicatively invertible element `e : S`, `a` belongs to $I_d(d(b) * e)$ if and only
if `b` belongs to $I_d(d(a) * e^{-1})$. -/
theorem mem_integralSet_apply_mul_iff (d : SemiringDerivation S) (a b : S) {e : S}
    (he : IsUnit e) :
    a ∈ d.integralSet (d b * e) ↔ b ∈ d.integralSet (d a * (↑he.unit⁻¹ : S)) := by
  simp only [mem_integralSet_iff]
  constructor
  · intro h
    calc
      d b = d b * 1 := (mul_one _).symm
      _ = d b * (e * (↑he.unit⁻¹ : S)) := by rw [he.mul_val_inv]
      _ = (d b * e) * (↑he.unit⁻¹ : S) := by rw [← mul_assoc]
      _ = d a * (↑he.unit⁻¹ : S) := by rw [h]
  · intro h
    calc
      d a = d a * 1 := (mul_one _).symm
      _ = d a * ((↑he.unit⁻¹ : S) * e) := by rw [he.val_inv_mul]
      _ = (d a * (↑he.unit⁻¹ : S)) * e := by rw [← mul_assoc]
      _ = d b * e := by rw [h]

/-- If `c` is a multiplicatively invertible `d`-constant, then its inverse $c^{-1}$ belongs to
$I_d(c^{-1} * d(1)) \cap I_d(d(1) * c^{-1})$. -/
theorem inv_mem_integralSet_inter (d : SemiringDerivation S) {c : S}
    (hc_const : c ∈ d.constSet) (hc : IsUnit c) :
    (↑hc.unit⁻¹ : S) ∈
      d.integralSet ((↑hc.unit⁻¹ : S) * d 1) ∩ d.integralSet (d 1 * (↑hc.unit⁻¹ : S)) := by
  have hmem : (↑hc.unit⁻¹ : S) ∈ d.integralSet (d (↑hc.unit⁻¹ : S)) :=
    d.mem_integralSet_apply (↑hc.unit⁻¹ : S)
  refine ⟨?_, ?_⟩
  · have h1 : (1 : S) ∈ d.integralSet (c * d (↑hc.unit⁻¹ : S)) := by
      rw [← hc.mul_val_inv]
      exact d.singleton_mul_integralSet_subset _ hc_const ⟨c, rfl, _, hmem, rfl⟩
    exact (d.mem_integralSet_mul_apply_iff 1 (↑hc.unit⁻¹ : S) hc).mp h1
  · have h2 : (1 : S) ∈ d.integralSet (d (↑hc.unit⁻¹ : S) * c) := by
      rw [← hc.val_inv_mul]
      exact d.integralSet_mul_singleton_subset _ hc_const ⟨_, hmem, c, rfl, rfl⟩
    exact (d.mem_integralSet_apply_mul_iff 1 (↑hc.unit⁻¹ : S) hc).mp h2

/-- If `b` is additively invertible and `-b` is a `d`-constant, then
$I_d(a) \subseteq I_d(a) + \{b\}$. -/
theorem subset_integralSet_add_singleton (d : SemiringDerivation S) (a : S) {b : S}
    (hb : IsAddUnit b) (hneg : (↑(-hb.addUnit) : S) ∈ d.constSet) :
    d.integralSet a ⊆ d.integralSet a + {b} := by
  intro x hx
  have hnb : (↑(-hb.addUnit) : S) + b = 0 := hb.addUnit.neg_add
  refine Set.mem_add.mpr ⟨x + (↑(-hb.addUnit) : S),
    d.integralSet_add_singleton_subset a hneg (Set.mem_add.mpr ⟨x, hx, _, rfl, rfl⟩), b, rfl, ?_⟩
  rw [add_assoc, hnb, add_zero]

/-- If `b` is multiplicatively invertible and $b^{-1}$ is a `d`-constant, then
$I_d(b * a) \subseteq \{b\} * I_d(a)$. -/
theorem integralSet_mul_subset_singleton_mul (d : SemiringDerivation S) (a : S) {b : S}
    (hb : IsUnit b) (hinv : (↑hb.unit⁻¹ : S) ∈ d.constSet) :
    d.integralSet (b * a) ⊆ {b} * d.integralSet a := by
  intro x hx
  have hy : (↑hb.unit⁻¹ : S) * x ∈ d.integralSet a := by
    have h :=
      d.singleton_mul_integralSet_subset (b * a) hinv (Set.mem_mul.mpr ⟨_, rfl, x, hx, rfl⟩)
    rwa [← mul_assoc, hb.val_inv_mul, one_mul] at h
  refine Set.mem_mul.mpr ⟨b, rfl, (↑hb.unit⁻¹ : S) * x, hy, ?_⟩
  rw [← mul_assoc, hb.mul_val_inv, one_mul]

/-- If `b` is multiplicatively invertible and $b^{-1}$ is a `d`-constant, then
$I_d(a * b) \subseteq I_d(a) * \{b\}$. -/
theorem integralSet_mul_subset_mul_singleton (d : SemiringDerivation S) (a : S) {b : S}
    (hb : IsUnit b) (hinv : (↑hb.unit⁻¹ : S) ∈ d.constSet) :
    d.integralSet (a * b) ⊆ d.integralSet a * {b} := by
  intro x hx
  have hy : x * (↑hb.unit⁻¹ : S) ∈ d.integralSet a := by
    have h :=
      d.integralSet_mul_singleton_subset (a * b) hinv (Set.mem_mul.mpr ⟨x, hx, _, rfl, rfl⟩)
    rwa [mul_assoc, hb.mul_val_inv, mul_one] at h
  refine Set.mem_mul.mpr ⟨x * (↑hb.unit⁻¹ : S), hy, b, rfl, ?_⟩
  rw [mul_assoc, hb.val_inv_mul, mul_one]

/-- If `c` is an additively invertible `d`-constant whose additive inverse `-c` is also a
`d`-constant, then $I_d(a) + \{c\} = I_d(a)$. -/
theorem integralSet_add_singleton_eq (d : SemiringDerivation S) (a : S) {c : S}
    (hc_const : c ∈ d.constSet) (hc : IsAddUnit c)
    (hneg : (↑(-hc.addUnit) : S) ∈ d.constSet) :
    d.integralSet a + {c} = d.integralSet a :=
  Set.Subset.antisymm (d.integralSet_add_singleton_subset a hc_const)
    (d.subset_integralSet_add_singleton a hc hneg)

/-- If `c` is a multiplicatively invertible `d`-constant whose inverse $c^{-1}$ is also a
`d`-constant, then $I_d(c * a) = \{c\} * I_d(a)$. -/
theorem integralSet_const_mul_eq (d : SemiringDerivation S) (a : S) {c : S}
    (hc_const : c ∈ d.constSet) (hc : IsUnit c)
    (hinv : (↑hc.unit⁻¹ : S) ∈ d.constSet) :
    d.integralSet (c * a) = {c} * d.integralSet a :=
  Set.Subset.antisymm (d.integralSet_mul_subset_singleton_mul a hc hinv)
    (d.singleton_mul_integralSet_subset a hc_const)

/-- If `c` is a multiplicatively invertible `d`-constant whose inverse $c^{-1}$ is also a
`d`-constant, then $I_d(a * c) = I_d(a) * \{c\}$. -/
theorem integralSet_mul_const_eq (d : SemiringDerivation S) (a : S) {c : S}
    (hc_const : c ∈ d.constSet) (hc : IsUnit c)
    (hinv : (↑hc.unit⁻¹ : S) ∈ d.constSet) :
    d.integralSet (a * c) = d.integralSet a * {c} :=
  Set.Subset.antisymm (d.integralSet_mul_subset_mul_singleton a hc hinv)
    (d.integralSet_mul_singleton_subset a hc_const)

end InvertibleRules

section OneSidedInverseRules

variable {S : Type*} [Semiring S]

/-- If `c` is a `d`-constant with right inverse `a` (`c * a = 1`), then
$\{c\} * I_d(a * b) \subseteq I_d(b)$. -/
theorem singleton_mul_integralSet_mul_subset (d : SemiringDerivation S) {a c : S} (b : S)
    (hc : c ∈ d.constSet) (hca : c * a = 1) :
    {c} * d.integralSet (a * b) ⊆ d.integralSet b := by
  have h := d.singleton_mul_integralSet_subset (a * b) hc
  rwa [← mul_assoc, hca, one_mul] at h

/-- If `c` is a `d`-constant with right inverse `a` (`c * a = 1`) and `a * e ∈ I_d(b)`, then
`e ∈ I_d(c * b)`. -/
theorem mem_integralSet_const_mul_of_mul_mem (d : SemiringDerivation S) {a b c e : S}
    (hc : c ∈ d.constSet) (hca : c * a = 1) (hae : a * e ∈ d.integralSet b) :
    e ∈ d.integralSet (c * b) := by
  have h : c * (a * e) ∈ d.integralSet (c * b) :=
    d.singleton_mul_integralSet_subset b hc ⟨c, rfl, a * e, hae, rfl⟩
  rwa [← mul_assoc, hca, one_mul] at h

/-- If `c` is a `d`-constant with left inverse `a` (`a * c = 1`), then
$I_d(b * a) * \{c\} \subseteq I_d(b)$. -/
theorem integralSet_mul_mul_singleton_subset (d : SemiringDerivation S) {a c : S} (b : S)
    (hc : c ∈ d.constSet) (hac : a * c = 1) :
    d.integralSet (b * a) * {c} ⊆ d.integralSet b := by
  have h := d.integralSet_mul_singleton_subset (b * a) hc
  rwa [mul_assoc, hac, mul_one] at h

/-- If `c` is a `d`-constant with left inverse `a` (`a * c = 1`) and `e * a ∈ I_d(b)`, then
`e ∈ I_d(b * c)`. -/
theorem mem_integralSet_mul_const_of_mul_mem (d : SemiringDerivation S) {a b c e : S}
    (hc : c ∈ d.constSet) (hac : a * c = 1) (hea : e * a ∈ d.integralSet b) :
    e ∈ d.integralSet (b * c) := by
  have h : (e * a) * c ∈ d.integralSet (b * c) :=
    d.integralSet_mul_singleton_subset b hc ⟨e * a, hea, c, rfl, rfl⟩
  rwa [mul_assoc, hac, mul_one] at h

end OneSidedInverseRules

section DecompositionAndParts

variable {S : Type*} [Semiring S]

/-- If `d (d a) = d a` and `d a` is additively invertible, then `a` decomposes as a sum of a
`d`-constant and a `d`-integrable element: $a \in \mathrm{Const}_d(S) + \mathrm{Int}_d(S)$. -/
theorem mem_constSet_add_integrableSet (d : SemiringDerivation S) {a : S}
    (hdd : d (d a) = d a) (hda : IsAddUnit (d a)) :
    a ∈ d.constSet + d.integrableSet := by
  have he : a + (↑(-hda.addUnit) : S) ∈ d.constSet := by
    have h0 := d.add_map_neg_addUnit hda
    rw [hdd] at h0
    rw [mem_constSet_iff, map_add, h0]
  have hna : (↑(-hda.addUnit) : S) + d a = 0 := hda.addUnit.neg_add
  refine Set.mem_add.mpr ⟨a + (↑(-hda.addUnit) : S), he, d a, d.apply_mem_integrableSet a, ?_⟩
  rw [add_assoc, hna, add_zero]

/-- Applying `d` twice to any `d`-constant `c` yields `0`. -/
theorem map_map_eq_zero_of_mem_constSet (d : SemiringDerivation S) {c : S}
    (hc : c ∈ d.constSet) : d (d c) = 0 := by
  rw [mem_constSet_iff.mp hc, map_zero]

/-- Every `d`-constant `c` satisfies `d (d c) = d c`. -/
theorem map_map_eq_map_of_mem_constSet (d : SemiringDerivation S) {c : S}
    (hc : c ∈ d.constSet) : d (d c) = d c := by
  rw [d.map_map_eq_zero_of_mem_constSet hc, mem_constSet_iff.mp hc]

/-- Integration by parts on a semiring: if `e ∈ I_d(a)`, `f ∈ I_d(e * d b)`, and `f` is additively
invertible, then `e * b + (-f) ∈ I_d(a * b)`. -/
theorem mul_add_neg_mem_integralSet_mul (d : SemiringDerivation S) {a b e f : S}
    (he : e ∈ d.integralSet a) (hf : f ∈ d.integralSet (e * d b)) (hf_add : IsAddUnit f) :
    e * b + (↑(-hf_add.addUnit) : S) ∈ d.integralSet (a * b) := by
  rw [mem_integralSet_iff] at he hf ⊢
  calc
    d (e * b + (↑(-hf_add.addUnit) : S))
        = (d e * b + e * d b) + d (↑(-hf_add.addUnit) : S) := by rw [map_add, d.leibniz]
    _ = a * b + (d f + d (↑(-hf_add.addUnit) : S)) := by rw [he, ← hf, add_assoc]
    _ = a * b := by rw [d.add_map_neg_addUnit hf_add, add_zero]

/-- If $I_d(a)$ contains an additively invertible element, then the `d`-integral set is additive in
the first summand: $I_d(a + b) = I_d(a) + I_d(b)$. -/
theorem integralSet_add_eq (d : SemiringDerivation S) (a b : S)
    (h : ∃ e ∈ d.integralSet a, IsAddUnit e) :
    d.integralSet (a + b) = d.integralSet a + d.integralSet b := by
  refine Set.Subset.antisymm ?_ (d.integralSet_add_subset a b)
  obtain ⟨e, he, he_add⟩ := h
  intro f hf
  have hg : (↑(-he_add.addUnit) : S) + f ∈ d.integralSet b := by
    rw [mem_integralSet_iff]
    calc
      d ((↑(-he_add.addUnit) : S) + f)
          = d (↑(-he_add.addUnit) : S) + d f := map_add d _ _
      _ = d (↑(-he_add.addUnit) : S) + (d e + b) := by
        rw [mem_integralSet_iff.mp hf, mem_integralSet_iff.mp he]
      _ = (d (↑(-he_add.addUnit) : S) + d e) + b := (add_assoc _ _ _).symm
      _ = b := by rw [d.map_neg_addUnit_add he_add, zero_add]
  have hen : e + (↑(-he_add.addUnit) : S) = 0 := he_add.addUnit.add_neg
  refine Set.mem_add.mpr ⟨e, he, (↑(-he_add.addUnit) : S) + f, hg, ?_⟩
  rw [← add_assoc, hen, zero_add]

end DecompositionAndParts

end SemiringDerivation

end Papers.arxiv_2110_00245
