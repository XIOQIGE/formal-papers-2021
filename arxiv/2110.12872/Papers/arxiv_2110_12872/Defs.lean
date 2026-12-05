module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Complex.EntireFunction.Helmer
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The Ring of Integer-Valued Entire Functions: Core Type, Units, and Interpolation

This module defines the ring $\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`) of
integer-valued entire functions (entire functions $f : \mathbb{C} \to \mathbb{C}$ satisfying
$f(\mathbb{Z}) \subseteq \mathbb{Z}$), builds its commutative ring, integral domain,
characteristic-zero, `FunLike`, and integer-evaluation APIs, and formalizes the foundational
Section 2 results from Béchir Amri, *On the structure of the ring of integer-valued entire
functions* (`arXiv:2110.12872`):

1. **Core carrier and algebra (`IntValuedEntire`)**: subring isomorphism with `subringEntire`,
   injective embedding `toEntireHom : IntValuedEntire →+* Complex.EntireFunction`, integer-value
   map `intVal`, zero sets `zeroSet`, vanishing orders `orderAt`, and integral domain structure
   (`instIsDomain`).
2. **Interpolation on $\mathbb{Z}$**: entire interpolation (`exists_entire_apply_int_eq`,
   `exists_intVal_eq`), nowhere-vanishing entire interpolation
   (`exists_isUnit_entire_apply_int_eq`), and unit clearing into $\mathfrak{A}$
   (`exists_isUnit_entire_mul_mem`).
3. **Units and integer-nonvanishing divisibility**: unit characterization `isUnit_iff`
   ($f \in \mathfrak{A}^\times \iff (\forall z \in \mathbb{C},\, f(z) \neq 0) \land
   \forall k \in \mathbb{Z},\, f(k) \in \{-1, 1\}$) and divisibility characterizations when $g$ does
   not vanish (or takes unit values) on $\mathbb{Z}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire`, `IntValuedEntire.subringEntire`, `IntValuedEntire.equivSubring`,
  `IntValuedEntire.toEntireHom`, `IntValuedEntire.instCommRing`, `IntValuedEntire.instIsDomain`
* `IntValuedEntire.intVal`, `IntValuedEntire.zeroSet`, `IntValuedEntire.orderAt`,
  `IntValuedEntire.coord`, `IntValuedEntire.sinePi`
* `IntValuedEntire.exists_entire_apply_int_eq`, `IntValuedEntire.exists_intVal_eq`,
  `IntValuedEntire.exists_isUnit_entire_apply_int_eq`,
  `IntValuedEntire.exists_isUnit_entire_mul_mem`
* `IntValuedEntire.isUnit_iff`, `IntValuedEntire.isUnit_iff_mem_pair`,
  `IntValuedEntire.dvd_iff_of_forall_intVal_ne_zero`,
  `IntValuedEntire.dvd_iff_of_forall_intVal_isUnit`

## Source correspondence

Corresponds to Section 2 (`main.tex:47-67`) of `arXiv:2110.12872`:
* Lemma `` (`main.tex:49-52`): `IntValuedEntire.exists_entire_apply_int_eq`.
* Corollary `` (`main.tex:58-61`):
  `IntValuedEntire.exists_isUnit_entire_apply_int_eq`.
* Integral domain and units (`main.tex:65-67`): `IntValuedEntire`,
  `IntValuedEntire.instIsDomain`, `IntValuedEntire.isUnit_iff`,
  `IntValuedEntire.isUnit_iff_mem_pair`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set

/-- The ring $\mathfrak{A}$ of integer-valued entire functions: entire functions
$f : \mathbb{C} \to \mathbb{C}$ satisfying $f(n) \in \mathbb{Z}$ for all $n \in \mathbb{Z}$. -/
structure IntValuedEntire where
  /-- The underlying entire function in $\mathcal{O}(\mathbb{C})$. -/
  toEntire : Complex.EntireFunction
  /-- Integrity at all integer points $n \in \mathbb{Z}$. -/
  int_mem' : ∀ n : ℤ, ∃ k : ℤ, toEntire (n : ℂ) = k

namespace IntValuedEntire

instance : FunLike IntValuedEntire ℂ ℂ where
  coe f := f.toEntire
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Extensionality for `IntValuedEntire` via pointwise equality on $\mathbb{C}$. -/
@[ext]
theorem ext {f g : IntValuedEntire} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.coe_injective (funext h)

/-- Pointwise evaluation coincides with evaluating `toEntire`. -/
@[simp, grind =]
theorem coe_toEntire (f : IntValuedEntire) (z : ℂ) : f.toEntire z = f z := by
  rfl

/-- `IntValuedEntire.toEntire` is injective. -/
theorem toEntire_injective : Injective toEntire := fun _ _ h ↦
  ext (fun z ↦ DFunLike.congr_fun h z)

/-- Every `IntValuedEntire` function is everywhere complex differentiable on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable (f : IntValuedEntire) : Differentiable ℂ (f : ℂ → ℂ) :=
  f.toEntire.differentiable

/-- Every `IntValuedEntire` function is continuous on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous (f : IntValuedEntire) : Continuous (f : ℂ → ℂ) :=
  f.toEntire.continuous

/-- Every `IntValuedEntire` function is complex analytic at every point of $\mathbb{C}$. -/
@[fun_prop]
theorem analyticAt (f : IntValuedEntire) (z : ℂ) : AnalyticAt ℂ (f : ℂ → ℂ) z :=
  f.toEntire.analyticAt z

instance : Zero IntValuedEntire where
  zero := ⟨0, fun _ ↦ ⟨0, by simp⟩⟩

instance : One IntValuedEntire where
  one := ⟨1, fun _ ↦ ⟨1, by simp⟩⟩

instance : Add IntValuedEntire where
  add f g := ⟨f.toEntire + g.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    obtain ⟨kg, hkg⟩ := g.int_mem' n
    exact ⟨kf + kg, by simp [hkf, hkg]⟩⟩

instance : Neg IntValuedEntire where
  neg f := ⟨-f.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    exact ⟨-kf, by simp [hkf]⟩⟩

instance : Sub IntValuedEntire where
  sub f g := ⟨f.toEntire - g.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    obtain ⟨kg, hkg⟩ := g.int_mem' n
    exact ⟨kf - kg, by simp [hkf, hkg]⟩⟩

instance : Mul IntValuedEntire where
  mul f g := ⟨f.toEntire * g.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    obtain ⟨kg, hkg⟩ := g.int_mem' n
    exact ⟨kf * kg, by simp [hkf, hkg]⟩⟩

instance : SMul ℕ IntValuedEntire where
  smul m f := ⟨m • f.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    exact ⟨(m : ℤ) * kf, by simp [nsmul_eq_mul, hkf]⟩⟩

instance : SMul ℤ IntValuedEntire where
  smul m f := ⟨m • f.toEntire, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    exact ⟨m * kf, by simp [zsmul_eq_mul, hkf]⟩⟩

instance : Pow IntValuedEntire ℕ where
  pow f m := ⟨f.toEntire ^ m, fun n ↦ by
    obtain ⟨kf, hkf⟩ := f.int_mem' n
    exact ⟨kf ^ m, by simp [hkf]⟩⟩

instance : NatCast IntValuedEntire where
  natCast m := ⟨(m : Complex.EntireFunction), fun _ ↦ ⟨(m : ℤ), by simp⟩⟩

instance : IntCast IntValuedEntire where
  intCast m := ⟨(m : Complex.EntireFunction), fun _ ↦ ⟨m, by simp⟩⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : IntValuedEntire) z = 0 := by rfl
@[simp, grind =] theorem one_apply (z : ℂ) : (1 : IntValuedEntire) z = 1 := by rfl
@[simp, grind =] theorem add_apply (f g : IntValuedEntire) (z : ℂ) :
    (f + g) z = f z + g z := by rfl
@[simp, grind =] theorem neg_apply (f : IntValuedEntire) (z : ℂ) : (-f) z = -f z := by rfl
@[simp, grind =] theorem sub_apply (f g : IntValuedEntire) (z : ℂ) :
    (f - g) z = f z - g z := by rfl
@[simp, grind =] theorem mul_apply (f g : IntValuedEntire) (z : ℂ) :
    (f * g) z = f z * g z := by rfl
@[simp, grind =] theorem pow_apply (f : IntValuedEntire) (m : ℕ) (z : ℂ) :
    (f ^ m) z = f z ^ m := by rfl
@[simp, grind =] theorem natCast_apply (m : ℕ) (z : ℂ) :
    ((m : IntValuedEntire) z) = (m : ℂ) := by rfl
@[simp, grind =] theorem intCast_apply (m : ℤ) (z : ℂ) :
    ((m : IntValuedEntire) z) = (m : ℂ) := by rfl

private theorem nsmul_apply (m : ℕ) (f : IntValuedEntire) (z : ℂ) :
    (m • f) z = m • f z := rfl

private theorem zsmul_apply (m : ℤ) (f : IntValuedEntire) (z : ℂ) :
    (m • f) z = m • f z := rfl

/-- Commutative ring structure on `IntValuedEntire`. -/
instance instCommRing : CommRing IntValuedEntire where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext z; simp [nsmul_apply]
  nsmul_succ m a := by ext z; simp [nsmul_apply]; ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext z; simp [zsmul_apply]
  zsmul_succ' m a := by ext z; simp [zsmul_apply]; ring
  zsmul_neg' m a := by ext z; simp [zsmul_apply, Int.negSucc_eq]; ring
  neg_add_cancel a := by ext z; simp
  add_comm a b := by ext z; simp [add_comm]
  left_distrib a b c := by ext z; simp [mul_add]
  right_distrib a b c := by ext z; simp [add_mul]
  zero_mul a := by ext z; simp
  mul_zero a := by ext z; simp
  mul_assoc a b c := by ext z; simp [mul_assoc]
  one_mul a := by ext z; simp
  mul_one a := by ext z; simp
  npow m a := a ^ m
  npow_zero a := by ext z; simp
  npow_succ m a := by ext z; simp [pow_succ]
  natCast m := m
  natCast_zero := by ext z; simp
  natCast_succ m := by ext z; simp
  intCast m := m
  intCast_ofNat m := by ext z; simp
  intCast_negSucc m := by ext z; simp [Int.negSucc_eq]
  mul_comm a b := by ext z; simp [mul_comm]
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]

/-- `IntValuedEntire` has characteristic zero. -/
instance instCharZero : CharZero IntValuedEntire where
  cast_injective m n h := by
    have h0 := congrArg (fun f : IntValuedEntire ↦ f 0) h
    simpa using h0

/-- `IntValuedEntire` is nontrivial. -/
instance instNontrivial : Nontrivial IntValuedEntire :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun f : IntValuedEntire ↦ f 0) h)⟩⟩

/-- Canonical injective ring homomorphism embedding `IntValuedEntire` into
`Complex.EntireFunction`. -/
def toEntireHom : IntValuedEntire →+* Complex.EntireFunction where
  toFun := toEntire
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toEntireHom_apply (f : IntValuedEntire) : toEntireHom f = f.toEntire := by
  rfl

/-- `IntValuedEntire.toEntireHom` is injective. -/
theorem toEntireHom_injective : Injective toEntireHom :=
  toEntire_injective

/-- The ring $\mathfrak{A}$ of integer-valued entire functions is an integral domain. -/
instance instIsDomain : IsDomain IntValuedEntire :=
  toEntireHom_injective.isDomain toEntireHom

/-- The subring of `Complex.EntireFunction` consisting of integer-valued entire functions. -/
def subringEntire : Subring Complex.EntireFunction where
  carrier := {f : Complex.EntireFunction | ∀ n : ℤ, ∃ k : ℤ, f (n : ℂ) = k}
  mul_mem' hf hg n := by
    obtain ⟨kf, hkf⟩ := hf n
    obtain ⟨kg, hkg⟩ := hg n
    exact ⟨kf * kg, by simp [hkf, hkg]⟩
  one_mem' _ := ⟨1, by simp⟩
  add_mem' hf hg n := by
    obtain ⟨kf, hkf⟩ := hf n
    obtain ⟨kg, hkg⟩ := hg n
    exact ⟨kf + kg, by simp [hkf, hkg]⟩
  zero_mem' _ := ⟨0, by simp⟩
  neg_mem' hf n := by
    obtain ⟨kf, hkf⟩ := hf n
    exact ⟨-kf, by simp [hkf]⟩

/-- Canonical ring isomorphism between `IntValuedEntire` and `IntValuedEntire.subringEntire`. -/
def equivSubring : IntValuedEntire ≃+* subringEntire where
  toFun f := ⟨f.toEntire, f.int_mem'⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional carrier formula for `IntValuedEntire.subringEntire`. -/
theorem coe_subringEntire :
    (subringEntire : Set Complex.EntireFunction) =
      {f : Complex.EntireFunction | ∀ n : ℤ, ∃ k : ℤ, f (n : ℂ) = k} := by
  rfl

/-- Membership characterization for `IntValuedEntire.subringEntire`. -/
@[simp, grind =]
theorem mem_subringEntire {f : Complex.EntireFunction} :
    f ∈ subringEntire ↔ ∀ n : ℤ, ∃ k : ℤ, f (n : ℂ) = k := by
  rfl

/-- Definitional formula for `IntValuedEntire.equivSubring`. -/
theorem equivSubring_def (f : IntValuedEntire) :
    equivSubring f = ⟨f.toEntire, mem_subringEntire.mpr f.int_mem'⟩ := by
  apply Subtype.ext
  rfl

/-- Coercion of `IntValuedEntire.equivSubring f` to `Complex.EntireFunction`. -/
@[simp, grind =]
theorem coe_equivSubring (f : IntValuedEntire) :
    (equivSubring f : Complex.EntireFunction) = f.toEntire := by
  rfl

/-- Pointwise evaluation of `IntValuedEntire.equivSubring f`. -/
theorem equivSubring_apply (f : IntValuedEntire) (z : ℂ) :
    (equivSubring f : Complex.EntireFunction) z = f z := by
  rfl

/-- Definitional inverse formula for `IntValuedEntire.equivSubring`. -/
theorem equivSubring_symm_def (g : subringEntire) :
    equivSubring.symm g = ⟨g.1, mem_subringEntire.mp g.2⟩ := by
  apply ext
  intro z
  rfl

/-- Underlying entire function of `IntValuedEntire.equivSubring.symm g`. -/
@[simp, grind =]
theorem toEntire_equivSubring_symm (g : subringEntire) :
    (equivSubring.symm g).toEntire = (g : Complex.EntireFunction) := by
  rfl

/-- Pointwise evaluation of `IntValuedEntire.equivSubring.symm g`. -/
@[simp, grind =]
theorem equivSubring_symm_apply (g : subringEntire) (z : ℂ) :
    equivSubring.symm g z = (g : Complex.EntireFunction) z := by
  rfl

@[simp]
theorem toEntire_zero : (0 : IntValuedEntire).toEntire = 0 := by
  rfl

@[simp]
theorem toEntire_one : (1 : IntValuedEntire).toEntire = 1 := by
  rfl

@[simp]
theorem toEntire_add (f g : IntValuedEntire) :
    (f + g).toEntire = f.toEntire + g.toEntire := by
  rfl

@[simp]
theorem toEntire_neg (f : IntValuedEntire) : (-f).toEntire = -f.toEntire := by
  rfl

@[simp]
theorem toEntire_sub (f g : IntValuedEntire) :
    (f - g).toEntire = f.toEntire - g.toEntire := by
  rfl

@[simp]
theorem toEntire_mul (f g : IntValuedEntire) :
    (f * g).toEntire = f.toEntire * g.toEntire := by
  rfl

@[simp]
theorem toEntire_pow (f : IntValuedEntire) (n : ℕ) : (f ^ n).toEntire = f.toEntire ^ n := by
  rfl

@[simp]
theorem toEntire_natCast (n : ℕ) :
    ((n : IntValuedEntire).toEntire) = (n : Complex.EntireFunction) := by
  rfl

@[simp]
theorem toEntire_intCast (n : ℤ) :
    ((n : IntValuedEntire).toEntire) = (n : Complex.EntireFunction) := by
  rfl

section IntValues

/-- The integer value $f(n) \in \mathbb{Z}$ of an integer-valued entire function
$f \in \mathfrak{A}$ at $n \in \mathbb{Z}$. -/
noncomputable def intVal (f : IntValuedEntire) (n : ℤ) : ℤ :=
  (f.int_mem' n).choose

/-- Definitional characterization: `(f.intVal n : ℂ) = f (n : ℂ)`. -/
@[simp, grind =]
theorem coe_intVal (f : IntValuedEntire) (n : ℤ) : (f.intVal n : ℂ) = f (n : ℂ) :=
  (f.int_mem' n).choose_spec.symm

/-- Characterization of `IntValuedEntire.intVal`: `f.intVal n = k ↔ f (n : ℂ) = k`. -/
theorem intVal_eq_iff {f : IntValuedEntire} {n k : ℤ} :
    f.intVal n = k ↔ f (n : ℂ) = k := by
  rw [← coe_intVal]
  exact (Int.cast_inj (α := ℂ)).symm

@[simp, grind =]
theorem intVal_zero (n : ℤ) : (0 : IntValuedEntire).intVal n = 0 :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_one (n : ℤ) : (1 : IntValuedEntire).intVal n = 1 :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_add (f g : IntValuedEntire) (n : ℤ) :
    (f + g).intVal n = f.intVal n + g.intVal n :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_neg (f : IntValuedEntire) (n : ℤ) : (-f).intVal n = -f.intVal n :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_sub (f g : IntValuedEntire) (n : ℤ) :
    (f - g).intVal n = f.intVal n - g.intVal n :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_mul (f g : IntValuedEntire) (n : ℤ) :
    (f * g).intVal n = f.intVal n * g.intVal n :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_pow (f : IntValuedEntire) (m : ℕ) (n : ℤ) :
    (f ^ m).intVal n = f.intVal n ^ m :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_natCast (m : ℕ) (n : ℤ) : (m : IntValuedEntire).intVal n = m :=
  intVal_eq_iff.mpr (by simp)

@[simp, grind =]
theorem intVal_intCast (m n : ℤ) : (m : IntValuedEntire).intVal n = m :=
  intVal_eq_iff.mpr (by simp)

@[simp]
theorem intVal_eq_zero_iff {f : IntValuedEntire} {n : ℤ} :
    f.intVal n = 0 ↔ f (n : ℂ) = 0 := by
  simpa using (intVal_eq_iff (f := f) (n := n) (k := 0))

/-- Evaluation at $n \in \mathbb{Z}$ as a ring homomorphism `IntValuedEntire →+* ℤ`. -/
noncomputable def intValRingHom (n : ℤ) : IntValuedEntire →+* ℤ where
  toFun f := f.intVal n
  map_one' := intVal_one n
  map_mul' f g := intVal_mul f g n
  map_zero' := intVal_zero n
  map_add' f g := intVal_add f g n

@[simp]
theorem intValRingHom_apply (n : ℤ) (f : IntValuedEntire) :
    intValRingHom n f = f.intVal n := by
  rfl

end IntValues

section ZerosAndElements

/-- Zero set $Z(f) = \{z \in \mathbb{C} \mid f(z) = 0\}$ of $f \in \mathfrak{A}$. -/
def zeroSet (f : IntValuedEntire) : Set ℂ :=
  f.toEntire.zeroSet

/-- Definitional unfolding of `IntValuedEntire.zeroSet`. -/
theorem zeroSet_def (f : IntValuedEntire) : f.zeroSet = f.toEntire.zeroSet := by
  rfl

@[simp, grind =]
theorem mem_zeroSet_iff {f : IntValuedEntire} {z : ℂ} : z ∈ f.zeroSet ↔ f z = 0 := by
  rw [zeroSet_def, ← coe_toEntire]
  exact Complex.EntireFunction.mem_zeroSet_iff

/-- The zero set of any $f \in \mathfrak{A}$ is closed in $\mathbb{C}$. -/
theorem isClosed_zeroSet (f : IntValuedEntire) : IsClosed f.zeroSet := by
  rw [zeroSet_def]
  exact f.toEntire.isClosed_zeroSet

/-- The zero set of any nonzero $f \in \mathfrak{A}$ is discrete in $\mathbb{C}$. -/
theorem isDiscrete_zeroSet {f : IntValuedEntire} (hf : f ≠ 0) : IsDiscrete f.zeroSet := by
  rw [zeroSet_def]
  exact f.toEntire.isDiscrete_zeroSet (fun h0 ↦ hf (toEntire_injective h0))

@[simp]
theorem zeroSet_mul (f g : IntValuedEntire) : (f * g).zeroSet = f.zeroSet ∪ g.zeroSet := by
  rw [zeroSet_def, zeroSet_def, zeroSet_def, toEntire_mul]
  exact Complex.EntireFunction.zeroSet_mul f.toEntire g.toEntire

/-- Vanishing order $o(f, z) \in \mathbb{N}_\infty$ of $f \in \mathfrak{A}$ at
$z \in \mathbb{C}$. -/
noncomputable def orderAt (f : IntValuedEntire) (z : ℂ) : ℕ∞ :=
  f.toEntire.orderAt z

/-- Definitional unfolding of `IntValuedEntire.orderAt`. -/
theorem orderAt_def (f : IntValuedEntire) (z : ℂ) : f.orderAt z = f.toEntire.orderAt z := by
  rfl

@[simp]
theorem orderAt_zero (z : ℂ) : (0 : IntValuedEntire).orderAt z = ⊤ := by
  rw [orderAt_def, toEntire_zero]
  exact Complex.EntireFunction.orderAt_zero z

@[simp]
theorem orderAt_one (z : ℂ) : (1 : IntValuedEntire).orderAt z = 0 := by
  rw [orderAt_def, toEntire_one]
  exact Complex.EntireFunction.orderAt_one z

/-- Any nonzero $f \in \mathfrak{A}$ has finite vanishing order at every point. -/
theorem orderAt_ne_top {f : IntValuedEntire} (hf : f ≠ 0) (z : ℂ) : f.orderAt z ≠ ⊤ := by
  rw [orderAt_def]
  exact Complex.EntireFunction.orderAt_ne_top (fun h0 ↦ hf (toEntire_injective h0)) z

@[simp]
theorem orderAt_eq_zero_iff {f : IntValuedEntire} {z : ℂ} : f.orderAt z = 0 ↔ f z ≠ 0 := by
  rw [orderAt_def, ← coe_toEntire]
  exact Complex.EntireFunction.orderAt_eq_zero_iff

/-- A function $f \in \mathfrak{A}$ has strictly positive vanishing order at $z$ iff $f(z) = 0$. -/
theorem orderAt_pos_iff {f : IntValuedEntire} {z : ℂ} : 0 < f.orderAt z ↔ f z = 0 := by
  rw [orderAt_def, ← coe_toEntire]
  exact Complex.EntireFunction.orderAt_pos_iff

@[simp]
theorem orderAt_mul (f g : IntValuedEntire) (z : ℂ) :
    (f * g).orderAt z = f.orderAt z + g.orderAt z := by
  rw [orderAt_def, orderAt_def, orderAt_def, toEntire_mul]
  exact Complex.EntireFunction.orderAt_mul f.toEntire g.toEntire z

@[simp]
theorem orderAt_pow (f : IntValuedEntire) (n : ℕ) (z : ℂ) :
    (f ^ n).orderAt z = n * f.orderAt z := by
  rw [orderAt_def, orderAt_def, toEntire_pow]
  exact Complex.EntireFunction.orderAt_pow f.toEntire n z

/-- The coordinate function $z \mapsto z$ as an element of $\mathfrak{A}$. -/
def coord : IntValuedEntire :=
  ⟨Complex.EntireFunction.coord, fun n ↦ ⟨n, by simp⟩⟩

@[simp, grind =]
theorem coord_apply (z : ℂ) : coord z = z := by
  rw [← coe_toEntire]
  change Complex.EntireFunction.coord z = z
  exact Complex.EntireFunction.coord_apply z

@[simp, grind =]
theorem intVal_coord (n : ℤ) : coord.intVal n = n :=
  intVal_eq_iff.mpr (by simp)

@[simp]
theorem orderAt_coord_sub_intCast (n : ℤ) :
    (coord - (n : IntValuedEntire)).orderAt (n : ℂ) = 1 := by
  have heq : (coord - (n : IntValuedEntire)).toEntire =
      Complex.EntireFunction.coord - Complex.EntireFunction.const (n : ℂ) := by
    ext z
    simp
  rw [orderAt_def, heq]
  exact Complex.EntireFunction.orderAt_coord_sub_self (n : ℂ)

/-- The normalized sine function $z \mapsto \sin(\pi z)$ as an element of $\mathfrak{A}$. -/
noncomputable def sinePi : IntValuedEntire :=
  ⟨Complex.EntireFunction.sinePi, fun n ↦ ⟨0, by
    simpa [Complex.EntireFunction.coe_apply] using
      Complex.EntireFunction.sinePi_eq_zero_iff.mpr ⟨n, rfl⟩⟩⟩

@[simp, grind =]
theorem sinePi_apply (z : ℂ) : sinePi z = Complex.sin (Real.pi * z) := by
  rw [← coe_toEntire]
  change Complex.EntireFunction.sinePi z = Complex.sin (Real.pi * z)
  exact Complex.EntireFunction.sinePi_apply z

@[simp, grind =]
theorem intVal_sinePi (n : ℤ) : sinePi.intVal n = 0 :=
  intVal_eq_iff.mpr (by
    simpa [sinePi_apply] using Complex.EntireFunction.sinePi_eq_zero_iff.mpr ⟨n, rfl⟩)

@[simp]
theorem zeroSet_sinePi : sinePi.zeroSet = Set.range ((↑) : ℤ → ℂ) := by
  rw [zeroSet_def]
  exact Complex.EntireFunction.zeroSet_sinePi

@[simp]
theorem orderAt_sinePi_int (k : ℤ) : sinePi.orderAt (k : ℂ) = 1 := by
  rw [orderAt_def]
  exact Complex.EntireFunction.orderAt_sinePi_int k

/-- `IntValuedEntire.sinePi` is nonzero. -/
theorem sinePi_ne_zero : sinePi ≠ 0 := by
  intro h0
  have h1 : sinePi (1 / 2 : ℂ) = 0 := by rw [h0, zero_apply]
  obtain ⟨k, hk⟩ := Complex.EntireFunction.sinePi_eq_zero_iff.mp (by
    rw [Complex.EntireFunction.sinePi_apply]
    simpa [sinePi_apply] using h1)
  have hre := congrArg Complex.re hk
  norm_num at hre
  have : (1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast this
  omega

end ZerosAndElements

section Interpolation

/-- **Entire interpolation on $\mathbb{Z}$** (Lemma 2.1 of `arXiv:2110.12872`): for any sequence
$(a_k)_{k \in \mathbb{Z}}$ of complex numbers, there exists an entire function $f$ satisfying
$f(k) = a_k$ for all $k \in \mathbb{Z}$. -/
theorem exists_entire_apply_int_eq (a : ℤ → ℂ) :
    ∃ f : Complex.EntireFunction, ∀ k : ℤ, f (k : ℂ) = a k :=
  Complex.EntireFunction.exists_int_eq a

/-- **Integer interpolation in $\mathfrak{A}$**: for any sequence $a : \mathbb{Z} \to \mathbb{Z}$,
there exists $f \in \mathfrak{A}$ with $f(k) = a(k)$ for all $k \in \mathbb{Z}$. -/
theorem exists_intVal_eq (a : ℤ → ℤ) :
    ∃ f : IntValuedEntire, ∀ k : ℤ, f.intVal k = a k := by
  obtain ⟨f, hf⟩ := exists_entire_apply_int_eq (fun k ↦ (a k : ℂ))
  exact ⟨⟨f, fun k ↦ ⟨a k, hf k⟩⟩, fun k ↦ intVal_eq_iff.mpr (hf k)⟩

/-- **Nonvanishing entire interpolation on $\mathbb{Z}$** (Corollary 2.2 of `arXiv:2110.12872`):
for any sequence $(a_k)_{k \in \mathbb{Z}}$ of nonzero complex numbers, there exists a
nowhere-vanishing entire function $f$ satisfying $f(k) = a_k$ for all $k \in \mathbb{Z}$. -/
theorem exists_isUnit_entire_apply_int_eq {a : ℤ → ℂ} (ha : ∀ k : ℤ, a k ≠ 0) :
    ∃ f : Complex.EntireFunction, (∀ z : ℂ, f z ≠ 0) ∧ ∀ k : ℤ, f (k : ℂ) = a k := by
  obtain ⟨f, hfu, hf⟩ := Complex.EntireFunction.exists_isUnit_int_eq ha
  exact ⟨f, Complex.EntireFunction.isUnit_iff.mp hfu, hf⟩

/-- Every entire function $f \in \mathcal{O}(\mathbb{C})$ can be multiplied by a nowhere-vanishing
entire function $v \in \mathcal{O}(\mathbb{C})^\times$ so that $v f \in \mathfrak{A}$. -/
theorem exists_isUnit_entire_mul_mem (f : Complex.EntireFunction) :
    ∃ v : Complex.EntireFunction, IsUnit v ∧ ∃ g : IntValuedEntire, g.toEntire = v * f := by
  classical
  let a : ℤ → ℂ := fun k ↦ if f (k : ℂ) = 0 then 1 else (f (k : ℂ))⁻¹
  have ha : ∀ k : ℤ, a k ≠ 0 := fun k ↦ by
    dsimp only [a]
    split_ifs with hk
    · exact one_ne_zero
    · exact inv_ne_zero hk
  obtain ⟨v, hvu, hv⟩ := Complex.EntireFunction.exists_isUnit_int_eq ha
  refine ⟨v, hvu, ⟨v * f, fun k ↦ ?_⟩, rfl⟩
  rw [Complex.EntireFunction.mul_apply, hv k]
  dsimp only [a]
  split_ifs with hk
  · exact ⟨0, by simp [hk]⟩
  · exact ⟨1, by simp [inv_mul_cancel₀ hk]⟩

end Interpolation

section UnitsAndDivisibility

/-- **Unit characterization** (`arXiv:2110.12872`, Section 2): an element $f \in \mathfrak{A}$ is a
unit if and only if $f$ is nowhere vanishing on $\mathbb{C}$ and $f(k) \in \{1, -1\}$ for all
$k \in \mathbb{Z}$. -/
theorem isUnit_iff {f : IntValuedEntire} :
    IsUnit f ↔ (∀ z : ℂ, f z ≠ 0) ∧ ∀ k : ℤ, f.intVal k = 1 ∨ f.intVal k = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun z hz ↦ ?_, fun k ↦ ?_⟩
    · have h1 : ((u : IntValuedEntire) * (u⁻¹ : Units IntValuedEntire)) z = 1 := by simp
      rw [mul_apply, hz, zero_mul] at h1
      exact zero_ne_one h1
    · have h1 :
          (u : IntValuedEntire).intVal k *
            ((u⁻¹ : Units IntValuedEntire) : IntValuedEntire).intVal k = 1 := by
        rw [← intVal_mul, Units.mul_inv, intVal_one]
      exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  · rintro ⟨hfz, hfk⟩
    obtain ⟨g₀, hgu⟩ := Complex.EntireFunction.isUnit_iff.mpr hfz
    have hv₀ : f.toEntire * ((g₀⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction) =
        1 := by
      rw [← hgu, Units.mul_inv]
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨((g₀⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction), fun k ↦ ?_⟩,
        toEntire_injective hv₀⟩
    have hmul :
        f (k : ℂ) * ((g₀⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction) (k : ℂ) =
          1 := by
      have := congrArg (fun h : Complex.EntireFunction ↦ h (k : ℂ)) hv₀
      simpa using this
    rcases hfk k with hk1 | hk1
    · refine ⟨1, ?_⟩
      have hfk' : f (k : ℂ) = 1 := by rw [← coe_intVal, hk1, Int.cast_one]
      rw [hfk', one_mul] at hmul
      simpa using hmul
    · refine ⟨-1, ?_⟩
      have hfk' : f (k : ℂ) = -1 := by rw [← coe_intVal, hk1, Int.cast_neg, Int.cast_one]
      rw [hfk', neg_one_mul, neg_eq_iff_eq_neg] at hmul
      simpa using hmul

/-- Set-membership variant of `IntValuedEntire.isUnit_iff`. -/
theorem isUnit_iff_mem_pair {f : IntValuedEntire} :
    IsUnit f ↔ (∀ z : ℂ, f z ≠ 0) ∧ ∀ k : ℤ, f.intVal k ∈ ({1, -1} : Set ℤ) :=
  isUnit_iff

/-- If $g \in \mathfrak{A}$ does not vanish on $\mathbb{Z}$, then $g \mid f$ in $\mathfrak{A}$ if
and only if $g.\mathrm{orderAt}\ z \le f.\mathrm{orderAt}\ z$ for all $z \in \mathbb{C}$ and
$g(k) \mid f(k)$ in $\mathbb{Z}$ for all $k \in \mathbb{Z}$. -/
theorem dvd_iff_of_forall_intVal_ne_zero {g f : IntValuedEntire} (hg : ∀ k : ℤ, g.intVal k ≠ 0) :
    g ∣ f ↔ (∀ z : ℂ, g.orderAt z ≤ f.orderAt z) ∧ ∀ k : ℤ, g.intVal k ∣ f.intVal k := by
  have hg0 : g ≠ 0 := fun h0 ↦ hg 0 (by simp [h0])
  have hg0' : g.toEntire ≠ 0 := fun h0 ↦ hg0 (toEntire_injective h0)
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨fun z ↦ ?_, fun k ↦ ⟨q.intVal k, intVal_mul g q k⟩⟩
    rw [orderAt_mul]
    exact le_self_add
  · rintro ⟨hord, hdvd_int⟩
    obtain ⟨q₀, hq₀⟩ :=
      (Complex.EntireFunction.dvd_iff_forall_orderAt_le hg0').mpr fun z ↦ by
        simpa only [orderAt_def] using hord z
    have hq_mem : ∀ k : ℤ, ∃ m : ℤ, q₀ (k : ℂ) = m := by
      intro k
      obtain ⟨m, hm⟩ := hdvd_int k
      refine ⟨m, ?_⟩
      have hgk_ne : (g.intVal k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hg k)
      have hev : g.toEntire (k : ℂ) * q₀ (k : ℂ) = f (k : ℂ) := by
        have := congrArg (fun h : Complex.EntireFunction ↦ h (k : ℂ)) hq₀
        simpa using this.symm
      rw [coe_toEntire, ← coe_intVal, ← coe_intVal, hm, Int.cast_mul] at hev
      exact mul_left_cancel₀ hgk_ne hev
    exact ⟨⟨q₀, hq_mem⟩, toEntire_injective hq₀⟩

/-- If $g \in \mathfrak{A}$ takes only unit values $\pm 1$ on $\mathbb{Z}$, then $g \mid f$ in
$\mathfrak{A}$ if and only if $g.\mathrm{orderAt}\ z \le f.\mathrm{orderAt}\ z$ for all
$z \in \mathbb{C}$. -/
theorem dvd_iff_of_forall_intVal_isUnit {g f : IntValuedEntire}
    (hg : ∀ k : ℤ, g.intVal k = 1 ∨ g.intVal k = -1) :
    g ∣ f ↔ ∀ z : ℂ, g.orderAt z ≤ f.orderAt z := by
  have hnz : ∀ k : ℤ, g.intVal k ≠ 0 := fun k h0 ↦ by
    rcases hg k with h | h <;> omega
  rw [dvd_iff_of_forall_intVal_ne_zero hnz]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k ↦ ?_⟩⟩
  rcases hg k with h1 | h1
  · rw [h1]; exact one_dvd _
  · rw [h1]; exact neg_dvd.mpr (one_dvd _)

end UnitsAndDivisibility

end IntValuedEntire

end Papers.arxiv_2110_12872
