module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe, "Proximal
   Decoding for LDPC-coded Massive MIMO Channels", arXiv:2102.05256 (v1),
   https://arxiv.org/abs/2102.05256. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Code-Constraint Polynomials and Proximal Decoding Definitions

Core definitions and elementary properties for Wadayama and Takabe's proximal decoding framework
(`arXiv:2102.05256v1`). Given a binary parity-check matrix `H : Matrix ρ ι (ZMod 2)`, the binary
linear code `H.checkedBy` embeds into `EuclideanSpace ℝ ι` via the binary-to-bipolar transform
`b(0) = 1`, `b(1) = -1`. The code-constraint polynomial
`h(x) = ∑ j, (x j ^ 2 - 1) ^ 2 + ∑ i, (∏ j ∈ A(i), x j - 1) ^ 2`
is a sum of squares vanishing precisely on the bipolar code `bipolarCode H`, and is invariant under
coordinatewise Hadamard multiplication by any codeword.

## Main declarations

- `Papers.«arxiv-2102.05256».bipolar`, `bipolarVec`, `bipolarCode`: binary-to-bipolar map and
  bipolar linear code `C(H)`.
- `Papers.«arxiv-2102.05256».rowSupport`, `colSupport`, `parityProd`: parity-check index sets
  `A(i)`, `B(j)` and check monomials `Q(i)`.
- `Papers.«arxiv-2102.05256».codeConstraintPoly`, `codeConstraintGradCoord`, `codeConstraintGrad`:
  code-constraint polynomial `h(x)` and its explicit gradient vector.
- `Papers.«arxiv-2102.05256».codeProxOp`, `hypercubeBox`, `boxProj`, `proximalDecodeSeq`,
  `boxProximalDecodeSeq`: code-proximal operator `P_γ`, hypercube box `B_η`, box projection `Π_η`,
  and proximal decoding iterations.
- `Papers.«arxiv-2102.05256».codeConstraintPoly_nonneg`, `codeConstraintPoly_eq_zero_iff`,
  `codeConstraintPoly_hadamard_eq`: sum-of-squares nonnegativity, exact codeword zero-locus, and
  codeword symmetry.
- `Papers.«arxiv-2102.05256».rep2ParityCheck`: parity-check matrix for the length-2 repetition
  code `TauCeti.repetitionCode (ZMod 2) (Fin 2)`.

## Source correspondence

- `arXiv.tex` (`arXiv:2102.05256v1`), Sections 2.1–2.4 and 3.2–3.3.

## Formalization notes

None in this module (see `README.md#formalization-notes` for stationary-point notes in
Sections 2.3 and 2.4).
-/

public section

namespace Papers.arxiv_2102_05256

noncomputable section

open Finset Matrix

section Bipolar

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h a

/-- Binary-to-bipolar transform `b : 𝔽₂ → ℝ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def bipolar (a : ZMod 2) : ℝ :=
  if a = 0 then 1 else -1

/-- Unfolding lemma for `bipolar`. -/
theorem bipolar_def (a : ZMod 2) : bipolar a = if a = 0 then 1 else -1 := by rfl

@[simp]
theorem bipolar_zero : bipolar 0 = 1 := by
  simp [bipolar_def]

@[simp]
theorem bipolar_one : bipolar 1 = -1 := by
  simp [bipolar_def]

/-- `bipolar` maps `𝔽₂` into `{1, -1}`. -/
theorem bipolar_eq_one_or_neg_one (a : ZMod 2) : bipolar a = 1 ∨ bipolar a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact Or.inl bipolar_zero
  · exact Or.inr bipolar_one

@[simp]
theorem bipolar_sq (a : ZMod 2) : bipolar a ^ 2 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

@[simp]
theorem bipolar_ne_zero (a : ZMod 2) : bipolar a ≠ 0 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

/-- `bipolar` is a group homomorphism from `(𝔽₂, +)` to `(ℝˣ, *)`. -/
@[simp]
theorem bipolar_add (a b : ZMod 2) : bipolar (a + b) = bipolar a * bipolar b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]; norm_num

/-- `bipolar` takes value `1` iff the binary bit is `0`. -/
@[simp]
theorem bipolar_eq_one_iff {a : ZMod 2} : bipolar a = 1 ↔ a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

/-- `bipolar` takes value `-1` iff the binary bit is `1`. -/
@[simp]
theorem bipolar_eq_neg_one_iff {a : ZMod 2} : bipolar a = -1 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> norm_num

/-- `bipolar` is injective on `𝔽₂`. -/
theorem bipolar_injective : Function.Injective bipolar := by
  intro a b h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [bipolar_zero, bipolar_one] at h; linarith
  · rw [bipolar_one, bipolar_zero] at h; linarith
  · rfl

/-- Any real number squaring to `1` is the bipolar image of a unique `𝔽₂` element. -/
theorem exists_bipolar_eq_of_sq_eq_one {r : ℝ} (hr : r ^ 2 = 1) : ∃ a : ZMod 2, bipolar a = r := by
  rcases sq_eq_one_iff.mp hr with rfl | rfl
  · exact ⟨0, bipolar_zero⟩
  · exact ⟨1, bipolar_one⟩

/-- Product of `bipolar` over a finset equals `bipolar` of the `𝔽₂`-sum. -/
theorem prod_bipolar {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) :
    ∏ j ∈ s, bipolar (f j) = bipolar (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bipolar_add, ih]

/-- Lift of `bipolar` to vectors in `EuclideanSpace ℝ ι`. -/
def bipolarVec {ι : Type*} (x : ι → ZMod 2) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ bipolar (x j))

/-- Unfolding lemma for `bipolarVec`. -/
theorem bipolarVec_def {ι : Type*} (x : ι → ZMod 2) :
    bipolarVec x = WithLp.toLp 2 (fun j ↦ bipolar (x j)) := by rfl

@[simp]
theorem bipolarVec_apply {ι : Type*} (x : ι → ZMod 2) (j : ι) :
    bipolarVec x j = bipolar (x j) := by rfl

/-- `bipolarVec` is injective. -/
theorem bipolarVec_injective {ι : Type*} : Function.Injective (bipolarVec (ι := ι)) := by
  intro x y h
  ext j
  exact bipolar_injective (congrFun (congrArg WithLp.ofLp h) j)

/-- Bipolar linear code `C(H)` associated with parity-check matrix `H`. -/
def bipolarCode {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    Set (EuclideanSpace ℝ ι) :=
  bipolarVec '' (H.checkedBy : Set (ι → ZMod 2))

/-- Unfolding lemma for `bipolarCode`. -/
theorem bipolarCode_def {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    bipolarCode H = bipolarVec '' (H.checkedBy : Set (ι → ZMod 2)) := by rfl

@[simp]
theorem mem_bipolarCode_iff {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {x : EuclideanSpace ℝ ι} :
    x ∈ bipolarCode H ↔ ∃ u : ι → ZMod 2, H *ᵥ u = 0 ∧ bipolarVec u = x := by
  simp [bipolarCode_def, Matrix.mem_checkedBy_iff]

/-- Every vector in `bipolarCode H` is bipolar (coordinates in `{1, -1}`). -/
theorem sq_eq_one_of_mem_bipolarCode {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ bipolarCode H) (j : ι) : x j ^ 2 = 1 := by
  rcases mem_bipolarCode_iff.mp hx with ⟨u, _, rfl⟩
  simp

/-- The all-ones vector `1` always lies in `bipolarCode H`. -/
theorem ones_mem_bipolarCode {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) ∈ bipolarCode H := by
  refine mem_bipolarCode_iff.mpr ⟨0, Matrix.mulVec_zero H, ?_⟩
  ext j
  simp

/-- `bipolarCode H` is always nonempty because it contains the all-ones codeword. -/
theorem bipolarCode_nonempty {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    (bipolarCode H).Nonempty :=
  ⟨_, ones_mem_bipolarCode H⟩

/-- In finite dimensions, `bipolarCode H` is finite. -/
theorem finite_bipolarCode {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    (bipolarCode H).Finite :=
  (Set.toFinite (H.checkedBy : Set (ι → ZMod 2))).image bipolarVec

end Bipolar

section Supports

/-- Column index set `A(i) = {j | H i j = 1}` of parity-check row `i`. -/
def rowSupport {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (i : ρ) : Finset ι :=
  Finset.univ.filter (fun j ↦ H i j = 1)

/-- Row index set `B(j) = {i | H i j = 1}` of variable column `j`. -/
def colSupport {ρ ι : Type*} [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (j : ι) : Finset ρ :=
  Finset.univ.filter (fun i ↦ H i j = 1)

/-- Unfolding lemma for `rowSupport`. -/
theorem rowSupport_def {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (i : ρ) :
    rowSupport H i = Finset.univ.filter (fun j ↦ H i j = 1) := by rfl

/-- Unfolding lemma for `colSupport`. -/
theorem colSupport_def {ρ ι : Type*} [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (j : ι) :
    colSupport H j = Finset.univ.filter (fun i ↦ H i j = 1) := by rfl

@[simp]
theorem mem_rowSupport_iff {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {i : ρ} {j : ι} : j ∈ rowSupport H i ↔ H i j = 1 := by
  simp [rowSupport_def]

@[simp]
theorem mem_colSupport_iff {ρ ι : Type*} [Fintype ρ] {H : Matrix ρ ι (ZMod 2)}
    {i : ρ} {j : ι} : i ∈ colSupport H j ↔ H i j = 1 := by
  simp [colSupport_def]

/-- `i ∈ B(j)` iff `j ∈ A(i)`. -/
theorem mem_colSupport_iff_mem_rowSupport {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {H : Matrix ρ ι (ZMod 2)} {i : ρ} {j : ι} :
    i ∈ colSupport H j ↔ j ∈ rowSupport H i := by
  simp

/-- Check monomial `Q(i)(x) = ∏ j ∈ A(i), x j`. -/
def parityProd {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (i : ρ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ j ∈ rowSupport H i, x j

/-- Unfolding lemma for `parityProd`. -/
theorem parityProd_def {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (i : ρ)
    (x : EuclideanSpace ℝ ι) : parityProd H i x = ∏ j ∈ rowSupport H i, x j := by rfl

/-- Over `𝔽₂`, the `i`-th syndrome entry `(H *ᵥ u) i` equals `∑ j ∈ A(i), u j`. -/
theorem mulVec_apply_eq_sum_rowSupport {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (u : ι → ZMod 2) (i : ρ) : (H *ᵥ u) i = ∑ j ∈ rowSupport H i, u j := by
  rw [Matrix.mulVec, dotProduct, rowSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases zmod2_cases (H i j) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a binary word `u`, `Q(i)(bipolarVec u) = bipolar ((H *ᵥ u) i)`. -/
@[simp]
theorem parityProd_bipolarVec {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (u : ι → ZMod 2) (i : ρ) :
    parityProd H i (bipolarVec u) = bipolar ((H *ᵥ u) i) := by
  rw [parityProd_def, mulVec_apply_eq_sum_rowSupport, ← prod_bipolar]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Bipolar check characterization: `bipolarVec u ∈ bipolarCode H ↔ ∀ i, Q(i)(bipolarVec u) = 1`. -/
theorem bipolarVec_mem_bipolarCode_iff {ρ ι : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    (u : ι → ZMod 2) :
    bipolarVec u ∈ bipolarCode H ↔ ∀ i, parityProd H i (bipolarVec u) = 1 := by
  rw [mem_bipolarCode_iff]
  constructor
  · rintro ⟨v, hv, hvu⟩ i
    have hv' : v = u := bipolarVec_injective hvu
    subst hv'
    simp [hv]
  · intro h
    refine ⟨u, ?_, rfl⟩
    ext i
    simpa [bipolar_eq_one_iff] using h i

end Supports

section Polynomial

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- Code-constraint polynomial `h(x) = ∑ j, (x_j^2 - 1)^2 + ∑ i, (Q(i)(x) - 1)^2`. -/
def codeConstraintPoly (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, (x j ^ 2 - 1) ^ 2 + ∑ i, (parityProd H i x - 1) ^ 2

/-- Unfolding lemma for `codeConstraintPoly`. -/
theorem codeConstraintPoly_def (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    codeConstraintPoly H x =
      ∑ j, (x j ^ 2 - 1) ^ 2 + ∑ i, (parityProd H i x - 1) ^ 2 := by rfl

omit [Fintype ρ] in
/-- Every parity-check factor `Q(i)(x) - 1` vanishes on `bipolarCode H`. -/
theorem parityProd_sub_one_eq_zero_of_mem {H : Matrix ρ ι (ZMod 2)} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ bipolarCode H) (i : ρ) : parityProd H i x - 1 = 0 := by
  rcases mem_bipolarCode_iff.mp hx with ⟨u, hu, rfl⟩
  simp [hu]

/-- The code-constraint polynomial is everywhere nonnegative. -/
theorem codeConstraintPoly_nonneg (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    0 ≤ codeConstraintPoly H x := by
  rw [codeConstraintPoly_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `codeConstraintPoly H x = 0` iff `x` belongs to the bipolar code `C(H)`. -/
@[simp]
theorem codeConstraintPoly_eq_zero_iff (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    codeConstraintPoly H x = 0 ↔ x ∈ bipolarCode H := by
  rw [codeConstraintPoly_def,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · rintro ⟨hxj, hxi⟩
    have hbit : ∀ j, ∃ a : ZMod 2, bipolar a = x j := fun j ↦
      exists_bipolar_eq_of_sq_eq_one (sub_eq_zero.mp (sq_eq_zero_iff.mp (hxj j (mem_univ j))))
    choose u hu using hbit
    have hvec : bipolarVec u = x := by ext j; exact hu j
    rw [← hvec]
    refine (bipolarVec_mem_bipolarCode_iff H u).mpr fun i ↦ ?_
    rw [hvec]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hxi i (mem_univ i)))
  · intro hx
    refine ⟨fun j _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [sq_eq_one_of_mem_bipolarCode hx j, sub_self, sq, zero_mul]
    · rw [parityProd_sub_one_eq_zero_of_mem hx i, sq, zero_mul]

/-- Coordinatewise Hadamard symmetry: multiplying `x` coordinatewise by a codeword `c ∈ C(H)`
leaves `codeConstraintPoly H` invariant. -/
theorem codeConstraintPoly_hadamard_eq {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι}
    (hc : c ∈ bipolarCode H) (x : EuclideanSpace ℝ ι) :
    codeConstraintPoly H (WithLp.toLp 2 (fun j ↦ c j * x j)) = codeConstraintPoly H x := by
  rw [codeConstraintPoly_def, codeConstraintPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : c j ^ 2 = 1 := sq_eq_one_of_mem_bipolarCode hc j
    simp [mul_pow, hcj]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : parityProd H i c = 1 :=
      sub_eq_zero.mp (parityProd_sub_one_eq_zero_of_mem hc i)
    have hprod : parityProd H i (WithLp.toLp 2 (fun j ↦ c j * x j)) = parityProd H i x := by
      simp only [parityProd_def]
      rw [Finset.prod_mul_distrib]
      change parityProd H i c * parityProd H i x = parityProd H i x
      rw [hci, one_mul]
    rw [hprod]

end Polynomial

section Operators

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- Explicit `k`-th partial derivative of `codeConstraintPoly H` at `x`:
`4(x_k^2 - 1)x_k + 2 ∑_{i ∈ B(k)} (Q(i)(x) - 1) ∏_{j ∈ A(i) \ {k}} x_j`. -/
def codeConstraintGradCoord (H : Matrix ρ ι (ZMod 2))
    (x : EuclideanSpace ℝ ι) (k : ι) : ℝ :=
  4 * (x k ^ 2 - 1) * x k +
    2 * ∑ i ∈ colSupport H k,
      (parityProd H i x - 1) * ∏ j ∈ (rowSupport H i).erase k, x j

/-- Unfolding lemma for `codeConstraintGradCoord`. -/
theorem codeConstraintGradCoord_def (H : Matrix ρ ι (ZMod 2))
    (x : EuclideanSpace ℝ ι) (k : ι) :
    codeConstraintGradCoord H x k =
      4 * (x k ^ 2 - 1) * x k +
        2 * ∑ i ∈ colSupport H k,
          (parityProd H i x - 1) * ∏ j ∈ (rowSupport H i).erase k, x j := by rfl

/-- Explicit gradient vector `∇h(x)` in `EuclideanSpace ℝ ι`. -/
def codeConstraintGrad (H : Matrix ρ ι (ZMod 2))
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (codeConstraintGradCoord H x)

/-- Unfolding lemma for `codeConstraintGrad`. -/
theorem codeConstraintGrad_def (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) :
    codeConstraintGrad H x = WithLp.toLp 2 (codeConstraintGradCoord H x) := by rfl

@[simp]
theorem codeConstraintGrad_apply (H : Matrix ρ ι (ZMod 2)) (x : EuclideanSpace ℝ ι) (k : ι) :
    codeConstraintGrad H x k = codeConstraintGradCoord H x k := by rfl

end Operators

section Proximal

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- Code-proximal operator `P_γ(x) := x - γ ∇h(x)` approximating `prox_{γ h}(x)`. -/
def codeProxOp (H : Matrix ρ ι (ZMod 2)) (γ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - γ • gradient (codeConstraintPoly H) x

/-- Unfolding lemma for `codeProxOp`. -/
theorem codeProxOp_def (H : Matrix ρ ι (ZMod 2)) (γ : ℝ) (x : EuclideanSpace ℝ ι) :
    codeProxOp H γ x = x - γ • gradient (codeConstraintPoly H) x := by rfl

/-- Hypercube box `B_η = [-η, η]^n` in `EuclideanSpace ℝ ι`. -/
def hypercubeBox (ι : Type*) (η : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, x j ∈ Set.Icc (-η) η}

/-- Unfolding lemma for `hypercubeBox`. -/
theorem hypercubeBox_def (ι : Type*) (η : ℝ) :
    hypercubeBox ι η = {x | ∀ j, x j ∈ Set.Icc (-η) η} := by rfl

@[simp]
theorem mem_hypercubeBox_iff {ι : Type*} {η : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ hypercubeBox ι η ↔ ∀ j, -η ≤ x j ∧ x j ≤ η := by
  simp [hypercubeBox_def, Set.mem_Icc]

/-- Coordinatewise Euclidean projection `Π_η : ℝ^n → B_η` onto `[-η, η]^n` for `0 ≤ η`. -/
def boxProj {ι : Type*} (η : ℝ) (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ (Set.projIcc (-η) η (neg_le_self hη) (x j) : ℝ))

/-- Unfolding lemma for `boxProj`. -/
theorem boxProj_def {ι : Type*} (η : ℝ) (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι) :
    boxProj η hη x =
      WithLp.toLp 2 (fun j ↦ (Set.projIcc (-η) η (neg_le_self hη) (x j) : ℝ)) := by rfl

@[simp]
theorem boxProj_apply {ι : Type*} (η : ℝ) (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι) (j : ι) :
    boxProj η hη x j = (Set.projIcc (-η) η (neg_le_self hη) (x j) : ℝ) := by rfl

/-- One step `(r_{k+1}, s_{k+1})` of proximal decoding given negative log-likelihood gradient
`gradL` and step sizes `ω, γ`. -/
def proximalDecodeStep (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ : ℝ)
    (s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let r := s - ω • gradL s
  (r, codeProxOp H γ r)

/-- Unfolding lemma for `proximalDecodeStep`. -/
theorem proximalDecodeStep_def (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ : ℝ)
    (s : EuclideanSpace ℝ ι) :
    proximalDecodeStep H gradL ω γ s =
      (s - ω • gradL s, codeProxOp H γ (s - ω • gradL s)) := by rfl

/-- Trajectory `s^(k)` of proximal decoding starting from `s₀`. -/
def proximalDecodeSeq (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ : ℝ)
    (s₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => s₀
  | k + 1 => (proximalDecodeStep H gradL ω γ (proximalDecodeSeq H gradL ω γ s₀ k)).2

@[simp]
theorem proximalDecodeSeq_zero (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ : ℝ)
    (s₀ : EuclideanSpace ℝ ι) :
    proximalDecodeSeq H gradL ω γ s₀ 0 = s₀ := by rfl

@[simp]
theorem proximalDecodeSeq_succ (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ : ℝ)
    (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    proximalDecodeSeq H gradL ω γ s₀ (k + 1) =
      codeProxOp H γ
        (proximalDecodeSeq H gradL ω γ s₀ k -
          ω • gradL (proximalDecodeSeq H gradL ω γ s₀ k)) := by
  rfl

/-- Trajectory `s^(k)` of box-projected proximal decoding onto `[-η, η]^n`. -/
def boxProximalDecodeSeq (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ η : ℝ) (hη : 0 ≤ η)
    (s₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => s₀
  | k + 1 =>
    let r := boxProximalDecodeSeq H gradL ω γ η hη s₀ k -
      ω • gradL (boxProximalDecodeSeq H gradL ω γ η hη s₀ k)
    boxProj η hη (codeProxOp H γ r)

@[simp]
theorem boxProximalDecodeSeq_zero (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ η : ℝ) (hη : 0 ≤ η)
    (s₀ : EuclideanSpace ℝ ι) :
    boxProximalDecodeSeq H gradL ω γ η hη s₀ 0 = s₀ := by rfl

@[simp]
theorem boxProximalDecodeSeq_succ (H : Matrix ρ ι (ZMod 2))
    (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (ω γ η : ℝ) (hη : 0 ≤ η)
    (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    boxProximalDecodeSeq H gradL ω γ η hη s₀ (k + 1) =
      boxProj η hη (codeProxOp H γ
        (boxProximalDecodeSeq H gradL ω γ η hη s₀ k -
          ω • gradL (boxProximalDecodeSeq H gradL ω γ η hη s₀ k))) := by
  rfl

end Proximal

section RepetitionCode

/-- Parity-check matrix `H = [1, 1]` for the length-2 binary repetition code. -/
def rep2ParityCheck : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Unfolding lemma for `rep2ParityCheck`. -/
theorem rep2ParityCheck_apply (i : Fin 1) (j : Fin 2) : rep2ParityCheck i j = 1 := by rfl

/-- The binary code checked by `rep2ParityCheck` is `TauCeti.repetitionCode (ZMod 2) (Fin 2)`. -/
theorem checkedBy_rep2ParityCheck :
    rep2ParityCheck.checkedBy = TauCeti.repetitionCode (ZMod 2) (Fin 2) := by
  ext u
  rw [Matrix.mem_checkedBy_iff, TauCeti.mem_repetitionCode]
  constructor
  · intro h
    have h0 : u 0 + u 1 = 0 := by
      simpa [rep2ParityCheck_apply, Matrix.mulVec, dotProduct] using congrFun h 0
    refine ⟨u 0, funext fun i ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rcases zmod2_cases (u 0) with h00 | h01 <;> rcases zmod2_cases (u 1) with h10 | h11
      · simp [h00, h10]
      · rw [h00, h11] at h0; cases (by decide : (0 : ZMod 2) + 1 ≠ 0) h0
      · rw [h01, h10] at h0; cases (by decide : (1 : ZMod 2) + 0 ≠ 0) h0
      · simp [h01, h11]
  · rintro ⟨a, rfl⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [rep2ParityCheck_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Function.const_apply, one_mul, Pi.zero_apply]
    rcases zmod2_cases a with rfl | rfl <;> decide

end RepetitionCode

end

end Papers.arxiv_2102_05256
