module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm

/-!
# Section 5 Examples 1 and 2: Symbolic Operator Tables and Commutator Reductions

Symbolic Laurent polynomial coefficients, `SlepianPolyTerm` representations, and fast structural
decidability proofs for Section 5.1 (Example 1) and Section 5.2 (Example 2) of `arXiv:2107.00688`.

## Main declarations

* Example 1 symbolic data and identities: `Papers.arxiv_2107_00688.dDenom₁`, `dDenom₁_def`,
  `ex1PertBiv`, `ex1PertBiv_def`, `ex1NiceTerms`, `ex1NiceTerms_def`, `ex1NiceTerms_even_orders`,
  `ex1DivLPolys`, `ex1DivLPolys_def`, `ex1DivLPolys_even_and_deg`, `ex1DivLPolys_eq_nice`,
  `ex1Nice_comm_zero`.
* Example 2 symbolic data and identities: `Papers.arxiv_2107_00688.dDenom₂`, `dDenom₂_def`,
  `ex2PertBiv`, `ex2PertBiv_def`, `ex2NiceTerms`, `ex2NiceTerms_def`, `ex2NiceTerms_odd_orders`,
  `ex2DivLPolys`, `ex2DivLPolys_def`, `ex2DivLPolys_even_and_deg`, `ex2DivLPolys_eq_nice`,
  `ex2Nice_comm_zero`, `ex2_a1_comm_eq`.

## Source correspondence

* Symbolic operator identities supporting Section 5.1 (`main.tex` L998–1083) and Section 5.2
  (`main.tex` L1174–1227) of `main.tex` (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

/-- Denominator polynomial `T t₁ + T³` (`p₁ = t₁, p₂ = 0`) for the rank-one term of `K₁`. -/
def dDenom₁ : SPoly :=
  [(⟨0, 1, 1, 0⟩, 1), (⟨0, 3, 0, 0⟩, 1)]

theorem dDenom₁_def : dDenom₁ = [(⟨0, 1, 1, 0⟩, 1), (⟨0, 3, 0, 0⟩, 1)] := by simp [dDenom₁]

/-- Bivariate perturbation module element `2 t₁ z₁⁻¹ z₂⁻¹ f₁(T, z₁) f₁(T, z₂)` for `K₁`. -/
def ex1PertBiv : BivMod :=
  ([(⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 2)], [], [], [])

theorem ex1PertBiv_def : ex1PertBiv = ([(⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 2)], [], [], []) := by
  simp [ex1PertBiv]

/-- Polynomial-in-`4 𝔸_ν` terms for the first deformed Bessel differential operator. -/
def ex1NiceTerms : List SlepianPolyTerm :=
  [(SPoly.const 1, 2, 2), (SPoly.const (-6), 2, 1),
   (SPoly.mono ⟨2, 2, 0, 0⟩ (-88), 0, 0), (SPoly.mono ⟨2, 0, 1, 0⟩ 8, 0, 1)]

theorem ex1NiceTerms_def :
    ex1NiceTerms = [(SPoly.const 1, 2, 2), (SPoly.const (-6), 2, 1),
      (SPoly.mono ⟨2, 2, 0, 0⟩ (-88), 0, 0), (SPoly.mono ⟨2, 0, 1, 0⟩ 8, 0, 1)] := by
  simp [ex1NiceTerms]

/-- Only even Slepian orders `ν ∈ {0, 2}` appear in `ex1NiceTerms`. -/
theorem ex1NiceTerms_even_orders :
    ex1NiceTerms.Forall (fun t ↦ Even t.2.1 ∧ (t.2.1 = 0 ∨ t.2.1 = 2)) := by
  decide

private def ex1_c0 : LPoly :=
  [(⟨-4, ⟨4, 0, 0, 0⟩⟩, -135), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 30), (⟨-2, ⟨4, 0, 1, 0⟩⟩, -8),
   (⟨2, ⟨0, 2, 0, 0⟩⟩, 72), (⟨2, ⟨2, 2, 1, 0⟩⟩, 32), (⟨4, ⟨0, 4, 0, 0⟩⟩, 16)]

private def ex1_c1 : LPoly :=
  [(⟨-2, ⟨2, 0, 0, 0⟩⟩, 30), (⟨0, ⟨0, 0, 0, 0⟩⟩, 2), (⟨0, ⟨2, 0, 1, 0⟩⟩, 8),
   (⟨2, ⟨0, 2, 0, 0⟩⟩, 8)]

private def ex1_c2 : LPoly :=
  [(⟨0, ⟨0, 0, 0, 0⟩⟩, 1)]

/-- Scaled divergence-form Laurent polynomial coefficients `4^(2 - k) a_k`. -/
def ex1DivLPolys : List LPoly :=
  [ex1_c0, ex1_c1, ex1_c2]

theorem ex1DivLPolys_def :
    ex1DivLPolys =
      [ [(⟨-4, ⟨4, 0, 0, 0⟩⟩, -135), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 30), (⟨-2, ⟨4, 0, 1, 0⟩⟩, -8),
         (⟨2, ⟨0, 2, 0, 0⟩⟩, 72), (⟨2, ⟨2, 2, 1, 0⟩⟩, 32), (⟨4, ⟨0, 4, 0, 0⟩⟩, 16)],
        [(⟨-2, ⟨2, 0, 0, 0⟩⟩, 30), (⟨0, ⟨0, 0, 0, 0⟩⟩, 2), (⟨0, ⟨2, 0, 1, 0⟩⟩, 8),
         (⟨2, ⟨0, 2, 0, 0⟩⟩, 8)],
        [(⟨0, ⟨0, 0, 0, 0⟩⟩, 1)] ] := by
  simp only [ex1DivLPolys, ex1_c0, ex1_c1, ex1_c2]

/-- Evenness and Laurent degree `≤ 4 - 2k` for each coefficient `k ≤ 2` in `ex1DivLPolys`. -/
theorem ex1DivLPolys_even_and_deg :
    ∀ k ≤ 2, ∀ x ∈ ex1DivLPolys.getD k LPoly.zero,
      x.1.zExp % 2 = 0 ∧ -(4 - 2 * (k : ℤ)) ≤ x.1.zExp ∧ x.1.zExp ≤ 4 - 2 * (k : ℤ) := by
  intro k hk; interval_cases k <;> rw [ex1DivLPolys_def] <;> decide

/-- Denominator polynomial `4 T t₂ + 3 T⁵` (`p₁ = t₂, p₂ = 0`) for the rank-one term of `K₂`. -/
def dDenom₂ : SPoly := [(⟨0, 1, 1, 0⟩, 4), (⟨0, 5, 0, 0⟩, 3)]

theorem dDenom₂_def : dDenom₂ = [(⟨0, 1, 1, 0⟩, 4), (⟨0, 5, 0, 0⟩, 3)] := by simp [dDenom₂]

/-- Bivariate perturbation module element `16 t₂ z₁⁻¹ z₂⁻¹ f₂(T, z₁) f₂(T, z₂)` for `K₂`. -/
def ex2PertBiv : BivMod := ([(⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 16)], [], [], [])

theorem ex2PertBiv_def : ex2PertBiv = ([(⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 16)], [], [], []) := by
  simp [ex2PertBiv]

/-- Polynomial-in-`4 𝔸_ν` terms for the second deformed Bessel differential operator. -/
def ex2NiceTerms : List SlepianPolyTerm :=
  [(SPoly.const 1, 3, 3), (SPoly.const (-29), 3, 2), (SPoly.const 195, 3, 1),
   (SPoly.mono ⟨2, 2, 0, 0⟩ (-256), 3, 1), (SPoly.mono ⟨2, 2, 0, 0⟩ 3480, 0, 0),
   (SPoly.mono ⟨4, 0, 1, 0⟩ 64, 1, 1)]

theorem ex2NiceTerms_def :
    ex2NiceTerms =
      [(SPoly.const 1, 3, 3), (SPoly.const (-29), 3, 2), (SPoly.const 195, 3, 1),
       (SPoly.mono ⟨2, 2, 0, 0⟩ (-256), 3, 1), (SPoly.mono ⟨2, 2, 0, 0⟩ 3480, 0, 0),
       (SPoly.mono ⟨4, 0, 1, 0⟩ 64, 1, 1)] := by simp [ex2NiceTerms]

/-- Only odd Slepian orders `ν ∈ {1, 3}` (plus order-`0` constant) appear in
`ex2NiceTerms`. -/
theorem ex2NiceTerms_odd_orders :
    ex2NiceTerms.Forall (fun t ↦ t.2.2 = 0 ∨ (Odd t.2.1 ∧ (t.2.1 = 1 ∨ t.2.1 = 3))) := by
  decide

private def ex2_c0 : LPoly :=
  [(⟨-6, ⟨6, 0, 0, 0⟩⟩, -17325), (⟨-4, ⟨4, 0, 0, 0⟩⟩, 10395), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 945),
   (⟨-2, ⟨4, 2, 0, 0⟩⟩, 1260), (⟨-2, ⟨6, 0, 1, 0⟩⟩, 192), (⟨2, ⟨0, 2, 0, 0⟩⟩, 300),
   (⟨2, ⟨2, 4, 0, 0⟩⟩, -240), (⟨2, ⟨4, 2, 1, 0⟩⟩, 256), (⟨4, ⟨0, 4, 0, 0⟩⟩, 1200),
   (⟨6, ⟨0, 6, 0, 0⟩⟩, 64)]

private def ex2_c1 : LPoly :=
  [(⟨-4, ⟨4, 0, 0, 0⟩⟩, 315), (⟨-2, ⟨2, 0, 0, 0⟩⟩, -630), (⟨0, ⟨0, 0, 0, 0⟩⟩, 27),
   (⟨0, ⟨2, 2, 0, 0⟩⟩, 456), (⟨0, ⟨4, 0, 1, 0⟩⟩, 64), (⟨2, ⟨0, 2, 0, 0⟩⟩, 312),
   (⟨4, ⟨0, 4, 0, 0⟩⟩, 48)]

private def ex2_c2 : LPoly :=
  [(⟨-2, ⟨2, 0, 0, 0⟩⟩, 105), (⟨0, ⟨0, 0, 0, 0⟩⟩, 3), (⟨2, ⟨0, 2, 0, 0⟩⟩, 12)]

private def ex2_c3 : LPoly := [(⟨0, ⟨0, 0, 0, 0⟩⟩, 1)]

/-- Scaled divergence-form Laurent polynomial coefficients `4^(3 - k) a_k`. -/
def ex2DivLPolys : List LPoly := [ex2_c0, ex2_c1, ex2_c2, ex2_c3]

theorem ex2DivLPolys_def :
    ex2DivLPolys =
      [[(⟨-6, ⟨6, 0, 0, 0⟩⟩, -17325), (⟨-4, ⟨4, 0, 0, 0⟩⟩, 10395), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 945),
        (⟨-2, ⟨4, 2, 0, 0⟩⟩, 1260), (⟨-2, ⟨6, 0, 1, 0⟩⟩, 192), (⟨2, ⟨0, 2, 0, 0⟩⟩, 300),
        (⟨2, ⟨2, 4, 0, 0⟩⟩, -240), (⟨2, ⟨4, 2, 1, 0⟩⟩, 256), (⟨4, ⟨0, 4, 0, 0⟩⟩, 1200),
        (⟨6, ⟨0, 6, 0, 0⟩⟩, 64)],
       [(⟨-4, ⟨4, 0, 0, 0⟩⟩, 315), (⟨-2, ⟨2, 0, 0, 0⟩⟩, -630), (⟨0, ⟨0, 0, 0, 0⟩⟩, 27),
        (⟨0, ⟨2, 2, 0, 0⟩⟩, 456), (⟨0, ⟨4, 0, 1, 0⟩⟩, 64), (⟨2, ⟨0, 2, 0, 0⟩⟩, 312),
        (⟨4, ⟨0, 4, 0, 0⟩⟩, 48)],
       [(⟨-2, ⟨2, 0, 0, 0⟩⟩, 105), (⟨0, ⟨0, 0, 0, 0⟩⟩, 3), (⟨2, ⟨0, 2, 0, 0⟩⟩, 12)],
       [(⟨0, ⟨0, 0, 0, 0⟩⟩, 1)]] := by
  simp only [ex2DivLPolys, ex2_c0, ex2_c1, ex2_c2, ex2_c3]

/-- Evenness and Laurent degree `≤ 6 - 2k` for each coefficient `k ≤ 3` in `ex2DivLPolys`. -/
theorem ex2DivLPolys_even_and_deg :
    ∀ k ≤ 3, ∀ x ∈ ex2DivLPolys.getD k LPoly.zero,
      x.1.zExp % 2 = 0 ∧ -(6 - 2 * (k : ℤ)) ≤ x.1.zExp ∧ x.1.zExp ≤ 6 - 2 * (k : ℤ) := by
  intro k hk; interval_cases k <;> rw [ex2DivLPolys_def] <;> decide

/-! ### Fast Structural Reduction and Symbolic Commutation Proofs -/

private def mergeAddCons {K : Type} (cmpK : K → K → Ordering) (k₁ : K) (c₁ : ℤ)
    (t₁ : List (K × ℤ)) (recXs : List (K × ℤ) → List (K × ℤ)) : List (K × ℤ) → List (K × ℤ)
  | [] => (k₁, c₁) :: t₁
  | (k₂, c₂) :: t₂ => match cmpK k₁ k₂ with
    | .lt => (k₁, c₁) :: recXs ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddCons cmpK k₁ c₁ t₁ recXs t₂
    | .eq => let c := c₁ + c₂; if c = 0 then recXs t₂ else (k₁, c) :: recXs t₂

private def mergeAddF {K : Type} (cmpK : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], b => b
  | (k₁, c₁) :: t₁, b => mergeAddCons cmpK k₁ c₁ t₁ (mergeAddF cmpK t₁) b

private theorem mergeAddF_eq {K : Type} (cmpK : K → K → Ordering) :
    ∀ l₁ l₂ : List (K × ℤ), mergeAddGen cmpK l₁ l₂ = mergeAddF cmpK l₁ l₂
  | [], _ => by rw [mergeAddGen.eq_1]; rfl
  | (k₁, c₁) :: t₁, l₂ => by
    induction l₂ with
    | nil => rw [mergeAddGen.eq_2 _ _ (by simp)]; rfl
    | cons x t₂ ih₂ =>
      rcases x with ⟨k₂, c₂⟩; rw [mergeAddGen.eq_3]
      change (match cmpK k₁ k₂ with
        | .lt => (k₁, c₁) :: mergeAddGen cmpK t₁ ((k₂, c₂) :: t₂)
        | .gt => (k₂, c₂) :: mergeAddGen cmpK ((k₁, c₁) :: t₁) t₂
        | .eq => let c := c₁ + c₂
          if c = 0 then mergeAddGen cmpK t₁ t₂ else (k₁, c) :: mergeAddGen cmpK t₁ t₂) =
        mergeAddCons cmpK k₁ c₁ t₁ (mergeAddF cmpK t₁) ((k₂, c₂) :: t₂)
      dsimp only [mergeAddCons]; cases cmpK k₁ k₂
      · simp [mergeAddF_eq cmpK t₁ ((k₂, c₂) :: t₂)]
      · dsimp only; split_ifs
        · exact mergeAddF_eq cmpK t₁ t₂
        · simp [mergeAddF_eq cmpK t₁ t₂]
      · simp only [ih₂]; rfl

private def lpAddF : LPoly → LPoly → LPoly := mergeAddF LKey.cmp
private def lpMulF (a b : LPoly) : LPoly :=
  a.foldl (fun acc (k, c) ↦ lpAddF acc (LPoly.mulTerm k c b)) []
private theorem lpAddF_eq (a b : LPoly) : LPoly.add a b = lpAddF a b := mergeAddF_eq LKey.cmp a b
private theorem lpMulF_eq (a b : LPoly) : LPoly.mul a b = lpMulF a b := by
  suffices h : ∀ acc, a.foldl (fun acc (k, c) ↦ LPoly.add acc (LPoly.mulTerm k c b)) acc =
      a.foldl (fun acc (k, c) ↦ lpAddF acc (LPoly.mulTerm k c b)) acc from h []
  induction a with
  | nil => intro _; rfl
  | cons x xs _ => intro _; rcases x with ⟨k, c⟩; simp only [List.foldl_cons, lpAddF_eq]

private def lopAddF : LOp → LOp → LOp
  | [], b => b | a, [] => a | a :: t₁, b :: t₂ => lpAddF a b :: lopAddF t₁ t₂
private def lopSmulLPF (c : LPoly) : LOp → LOp
  | [] => [] | a :: t => lpMulF c a :: lopSmulLPF c t
private def lopDLeftF : LOp → LOp
  | [] => [] | a :: t => lopAddF [LPoly.deriv₂ a, a] (LPoly.zero :: lopDLeftF t)
private def lopMulF : LOp → LOp → LOp
  | [], _ => [] | a :: t, B => lopAddF (lopSmulLPF a B) (lopMulF t (lopDLeftF B))
private def lopPowF (A : LOp) : ℕ → LOp
  | 0 => [LPoly.term 0 1] | k + 1 => lopMulF A (lopPowF A k)
private def lopSlepian4F (ν : ℕ) : LOp :=
  [lpAddF (LPoly.ofSPoly 2 (SPoly.mono ⟨0, 2, 0, 0⟩ 4))
     (LPoly.ofSPoly (-2) (SPoly.mono ⟨2, 0, 0, 0⟩ (4 * (ν : ℤ) ^ 2 - 1))),
   LPoly.term 1 4,
   lpAddF (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))]
private def lopGpowF : ℕ → LPoly
  | 0 => LPoly.term 0 1
  | k + 1 => lpMulF (lpAddF (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1))))
      (lopGpowF k)
private def lopDPowF : ℕ → LOp
  | 0 => [LPoly.term 0 1] | k + 1 => lopDLeftF (lopDPowF k)
private def lopDivTermScaledF (k : ℕ) (ak : LPoly) : LOp :=
  let dk := lopDPowF k; lopMulF dk (lopMulF [lpMulF (lopGpowF k) ak] dk)
private def lopDivOpScaledGoF (k : ℕ) (acc : LOp) : List LPoly → LOp
  | [] => acc | ak :: r => lopDivOpScaledGoF (k + 1) (lopAddF acc (lopDivTermScaledF k ak)) r
private def lopDivOpScaledF (coeffs : List LPoly) : LOp := lopDivOpScaledGoF 0 [] coeffs
private def slepianPolyToLOpGoF (acc : LOp) : List SlepianPolyTerm → LOp
  | [] => acc
  | (c, μ, j) :: r => slepianPolyToLOpGoF
      (lopAddF acc (lopSmulLPF (LPoly.ofSPoly 0 c) (lopPowF (lopSlepian4F μ) j))) r
private def slepianPolyToLOpF (terms : List SlepianPolyTerm) : LOp := slepianPolyToLOpGoF [] terms

private theorem lopAddF_eq : ∀ A B : LOp, LOp.add A B = lopAddF A B
  | [], _ => rfl | _ :: _, [] => rfl
  | a :: t₁, b :: t₂ => by
    change LPoly.add a b :: LOp.add t₁ t₂ = lpAddF a b :: lopAddF t₁ t₂
    rw [lpAddF_eq, lopAddF_eq t₁ t₂]
private theorem lopSmulLPF_eq (c : LPoly) : ∀ A : LOp, LOp.smulLP c A = lopSmulLPF c A
  | [] => rfl
  | a :: t => by
    change LPoly.mul c a :: LOp.smulLP c t = lpMulF c a :: lopSmulLPF c t
    rw [lpMulF_eq, lopSmulLPF_eq c t]
private theorem lopDLeftF_eq : ∀ A : LOp, LOp.dLeft A = lopDLeftF A
  | [] => rfl
  | a :: t => by
    change LOp.add [LPoly.deriv₂ a, a] (LPoly.zero :: LOp.dLeft t) = _
    rw [lopAddF_eq, lopDLeftF_eq t]; rfl
private theorem lopMulF_eq : ∀ A B : LOp, LOp.mul A B = lopMulF A B
  | [], _ => rfl
  | a :: t, B => by
    change LOp.add (LOp.smulLP a B) (LOp.mul t (LOp.dLeft B)) = _
    rw [lopAddF_eq, lopSmulLPF_eq, lopDLeftF_eq, lopMulF_eq t]; rfl
private theorem lopPowF_eq (A : LOp) : ∀ k : ℕ, LOp.pow A k = lopPowF A k
  | 0 => rfl
  | k + 1 => by
    change LOp.mul A (LOp.pow A k) = lopMulF A (lopPowF A k); rw [lopMulF_eq, lopPowF_eq A k]
private theorem lopSlepian4F_eq (ν : ℕ) : LOp.slepian4 ν = lopSlepian4F ν := by
  change [LPoly.add _ _, LPoly.term 1 4, LPoly.add _ _] = _; rw [lpAddF_eq, lpAddF_eq]; rfl
private theorem lopGpowF_eq : ∀ k : ℕ, LOp.gpow k = lopGpowF k
  | 0 => rfl
  | k + 1 => by
    change LPoly.mul (LPoly.add _ _) (LOp.gpow k) = _
    rw [lpMulF_eq, lpAddF_eq, lopGpowF_eq k]; rfl
private theorem lopDPowF_eq : ∀ k : ℕ, LOp.dPow k = lopDPowF k
  | 0 => rfl
  | k + 1 => by change LOp.dLeft (LOp.dPow k) = _; rw [lopDLeftF_eq, lopDPowF_eq k]; rfl
private theorem lopDivTermScaledF_eq (k : ℕ) (ak : LPoly) :
    LOp.divTermScaled k ak = lopDivTermScaledF k ak := by
  change LOp.mul (LOp.dPow k) (LOp.mul [LPoly.mul (LOp.gpow k) ak] (LOp.dPow k)) = _
  rw [lopMulF_eq, lopMulF_eq, lopDPowF_eq, lpMulF_eq, lopGpowF_eq]; rfl
private theorem lopDivOpScaledGoF_eq : ∀ (coeffs : List LPoly) (k : ℕ) (acc : LOp),
    (coeffs.mapIdx fun i ak ↦ LOp.divTermScaled (k + i) ak).foldl LOp.add acc =
      lopDivOpScaledGoF k acc coeffs
  | [], _, _ => rfl
  | ak :: rest, k, acc => by
    simp only [List.mapIdx_cons, Nat.add_zero, List.foldl_cons, lopDivOpScaledGoF]
    have hmap : List.mapIdx (fun i x ↦ LOp.divTermScaled (k + (i + 1)) x) rest =
        List.mapIdx (fun i x ↦ LOp.divTermScaled ((k + 1) + i) x) rest := by
      congr 1; funext i x; rw [show k + (i + 1) = (k + 1) + i by omega]
    rw [hmap, lopAddF_eq, lopDivTermScaledF_eq]; exact lopDivOpScaledGoF_eq rest (k + 1) _
private theorem lopDivOpScaledF_eq (coeffs : List LPoly) :
    LOp.divOpScaled coeffs = lopDivOpScaledF coeffs := by
  change (coeffs.mapIdx fun k ak ↦ LOp.divTermScaled k ak).foldl LOp.add [] = _
  have hm : (coeffs.mapIdx fun k ak ↦ LOp.divTermScaled k ak) =
      coeffs.mapIdx fun i ak ↦ LOp.divTermScaled (0 + i) ak := by
    congr 1; funext i ak; rw [Nat.zero_add]
  rw [hm]; exact lopDivOpScaledGoF_eq coeffs 0 []
private theorem slepianPolyToLOpGoF_eq : ∀ (terms : List SlepianPolyTerm) (acc : LOp),
    (terms.map fun (c, μ, j) ↦
      LOp.smulLP (LPoly.ofSPoly 0 c) (LOp.pow (LOp.slepian4 μ) j)).foldl LOp.add acc =
      slepianPolyToLOpGoF acc terms
  | [], _ => rfl
  | (c, μ, j) :: rest, acc => by
    simp only [List.map_cons, List.foldl_cons, slepianPolyToLOpGoF]
    rw [lopAddF_eq, lopSmulLPF_eq, lopPowF_eq, lopSlepian4F_eq]
    exact slepianPolyToLOpGoF_eq rest _
private theorem slepianPolyToLOpF_eq (terms : List SlepianPolyTerm) :
    slepianPolyToLOp terms = slepianPolyToLOpF terms := slepianPolyToLOpGoF_eq terms []

private def blpAddF : BivLPoly → BivLPoly → BivLPoly := mergeAddF BivKey.cmp
private def blpSubF (a b : BivLPoly) : BivLPoly := blpAddF a (BivLPoly.neg b)
private def blpMul₁F (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₁Term k c b)) []
private def blpMul₂F (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₂Term k c b)) []
private theorem blpAddF_eq (a b : BivLPoly) : BivLPoly.add a b = blpAddF a b :=
  mergeAddF_eq BivKey.cmp a b
private theorem blpSubF_eq (a b : BivLPoly) : BivLPoly.sub a b = blpSubF a b :=
  blpAddF_eq a (BivLPoly.neg b)
private theorem blpMul₁F_eq (a : LPoly) (b : BivLPoly) : BivLPoly.mul₁ a b = blpMul₁F a b := by
  suffices h : ∀ acc, a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₁Term k c b)) acc =
      a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₁Term k c b)) acc from h []
  induction a with
  | nil => intro _; rfl
  | cons x _ _ => intro _; rcases x with ⟨k, c⟩; simp only [List.foldl_cons, blpAddF_eq]
private theorem blpMul₂F_eq (a : LPoly) (b : BivLPoly) : BivLPoly.mul₂ a b = blpMul₂F a b := by
  suffices h : ∀ acc, a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₂Term k c b)) acc =
      a.foldl (fun acc (k, c) ↦ blpAddF acc (BivLPoly.mul₂Term k c b)) acc from h []
  induction a with
  | nil => intro _; rfl
  | cons x _ _ => intro _; rcases x with ⟨k, c⟩; simp only [List.foldl_cons, blpAddF_eq]

private def bmAddF (a b : BivMod) : BivMod :=
  (blpAddF a.1 b.1, blpAddF a.2.1 b.2.1, blpAddF a.2.2.1 b.2.2.1, blpAddF a.2.2.2 b.2.2.2)
private def bmSubF (a b : BivMod) : BivMod := bmAddF a (BivMod.neg b)
private def bmSmul₁F (a : LPoly) (b : BivMod) : BivMod :=
  (blpMul₁F a b.1, blpMul₁F a b.2.1, blpMul₁F a b.2.2.1, blpMul₁F a b.2.2.2)
private def bmSmul₂F (a : LPoly) (b : BivMod) : BivMod :=
  (blpMul₂F a b.1, blpMul₂F a b.2.1, blpMul₂F a b.2.2.1, blpMul₂F a b.2.2.2)
private def bmStep₁F (n : ℕ) (b : BivMod) : BivMod :=
  let zP := LPoly.term (-1) (2 * (n : ℤ) + 1); let zM := LPoly.term (-1) (-(2 * (n : ℤ) + 1))
  let tP := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let tM := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (blpAddF (blpAddF (BivLPoly.deriv₁ b.1) (blpMul₁F zP b.1)) (blpMul₁F tP b.2.2.1),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.1) (blpMul₁F zP b.2.1)) (blpMul₁F tP b.2.2.2),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.2.1) (blpMul₁F zM b.2.2.1)) (blpMul₁F tM b.1),
   blpAddF (blpAddF (BivLPoly.deriv₁ b.2.2.2) (blpMul₁F zM b.2.2.2)) (blpMul₁F tM b.2.1))
private def bmStep₂F (n : ℕ) (b : BivMod) : BivMod :=
  let zP := LPoly.term (-1) (2 * (n : ℤ) + 1); let zM := LPoly.term (-1) (-(2 * (n : ℤ) + 1))
  let tP := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let tM := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (blpAddF (blpAddF (BivLPoly.deriv₂ b.1) (blpMul₂F zP b.1)) (blpMul₂F tP b.2.1),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.1) (blpMul₂F zM b.2.1)) (blpMul₂F tM b.1),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.2.1) (blpMul₂F zP b.2.2.1)) (blpMul₂F tP b.2.2.2),
   blpAddF (blpAddF (BivLPoly.deriv₂ b.2.2.2) (blpMul₂F zM b.2.2.2)) (blpMul₂F tM b.2.2.1))
private def bmApplyOp₁F (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero | a :: t, b => bmAddF (bmSmul₁F a b) (bmApplyOp₁F n t (bmStep₁F n b))
private def bmApplyOp₂F (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero | a :: t, b => bmAddF (bmSmul₂F a b) (bmApplyOp₂F n t (bmStep₂F n b))
private def bmApplyOp₁PowF (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b | k + 1, b => bmApplyOp₁F n op (bmApplyOp₁PowF n op k b)
private def bmApplyOp₂PowF (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b | k + 1, b => bmApplyOp₂F n op (bmApplyOp₂PowF n op k b)
private def bmCommPow4F (n ν₀ μ : ℕ) (useNext : Bool) : ℕ → BivMod
  | 0 => BivMod.zero
  | k + 1 => let Aμ := lopSlepian4F μ
    bmAddF (bmApplyOp₁F n Aμ (bmCommPow4F n ν₀ μ useNext k))
      (bmApplyOp₂PowF n Aμ k (BivMod.slepianCommBase ν₀ μ useNext))
private def slepianPolyCommTermF (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (t : SlepianPolyTerm) : BivMod :=
  let (c, μ, j) := t; let Aμ := lopSlepian4F μ
  let sPart := BivMod.scale s (bmSmul₁F (LPoly.ofSPoly 0 dDenom) (bmCommPow4F n ν₀ μ useNext j))
  bmSmul₁F (LPoly.ofSPoly 0 c)
    (bmAddF sPart (bmSubF (bmApplyOp₁PowF n Aμ j P) (bmApplyOp₂PowF n Aμ j P)))
private def slepianPolyCommF (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (terms : List SlepianPolyTerm) : BivMod :=
  (terms.map (slepianPolyCommTermF n ν₀ useNext s dDenom P)).foldl bmAddF BivMod.zero

private theorem bmAddF_eq (a b : BivMod) : BivMod.add a b = bmAddF a b := by
  change (BivLPoly.add _ _, BivLPoly.add _ _, BivLPoly.add _ _, BivLPoly.add _ _) = _
  rw [blpAddF_eq, blpAddF_eq, blpAddF_eq, blpAddF_eq]; rfl
private theorem bmSubF_eq (a b : BivMod) : BivMod.sub a b = bmSubF a b := bmAddF_eq a (BivMod.neg b)
private theorem bmSmul₁F_eq (a : LPoly) (b : BivMod) : BivMod.smul₁ a b = bmSmul₁F a b := by
  change (BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _, BivLPoly.mul₁ _ _) = _
  rw [blpMul₁F_eq, blpMul₁F_eq, blpMul₁F_eq, blpMul₁F_eq]; rfl
private theorem bmSmul₂F_eq (a : LPoly) (b : BivMod) : BivMod.smul₂ a b = bmSmul₂F a b := by
  change (BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _, BivLPoly.mul₂ _ _) = _
  rw [blpMul₂F_eq, blpMul₂F_eq, blpMul₂F_eq, blpMul₂F_eq]; rfl
private theorem bmStep₁F_eq (n : ℕ) (b : BivMod) : BivMod.step₁ n b = bmStep₁F n b := by
  change (BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₁ _ _)) (BivLPoly.mul₁ _ _)) = _
  simp only [blpAddF_eq, blpMul₁F_eq]; rfl
private theorem bmStep₂F_eq (n : ℕ) (b : BivMod) : BivMod.step₂ n b = bmStep₂F n b := by
  change (BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _),
      BivLPoly.add (BivLPoly.add _ (BivLPoly.mul₂ _ _)) (BivLPoly.mul₂ _ _)) = _
  simp only [blpAddF_eq, blpMul₂F_eq]; rfl
private theorem bmApplyOp₁F_eq (n : ℕ) : ∀ op b, BivMod.applyOp₁ n op b = bmApplyOp₁F n op b
  | [], _ => rfl
  | a :: t, b => by
    change BivMod.add (BivMod.smul₁ a b) (BivMod.applyOp₁ n t (BivMod.step₁ n b)) = _
    rw [bmAddF_eq, bmSmul₁F_eq, bmStep₁F_eq, bmApplyOp₁F_eq n t]; rfl
private theorem bmApplyOp₂F_eq (n : ℕ) : ∀ op b, BivMod.applyOp₂ n op b = bmApplyOp₂F n op b
  | [], _ => rfl
  | a :: t, b => by
    change BivMod.add (BivMod.smul₂ a b) (BivMod.applyOp₂ n t (BivMod.step₂ n b)) = _
    rw [bmAddF_eq, bmSmul₂F_eq, bmStep₂F_eq, bmApplyOp₂F_eq n t]; rfl
private theorem bmApplyOp₁PowF_eq (n : ℕ) (op : LOp) :
    ∀ k b, BivMod.applyOp₁Pow n op k b = bmApplyOp₁PowF n op k b
  | 0, _ => rfl
  | k + 1, b => by
    change BivMod.applyOp₁ n op (BivMod.applyOp₁Pow n op k b) = _
    rw [bmApplyOp₁F_eq, bmApplyOp₁PowF_eq n op k]; rfl
private theorem bmApplyOp₂PowF_eq (n : ℕ) (op : LOp) :
    ∀ k b, BivMod.applyOp₂Pow n op k b = bmApplyOp₂PowF n op k b
  | 0, _ => rfl
  | k + 1, b => by
    change BivMod.applyOp₂ n op (BivMod.applyOp₂Pow n op k b) = _
    rw [bmApplyOp₂F_eq, bmApplyOp₂PowF_eq n op k]; rfl
private theorem bmCommPow4F_eq (n ν₀ μ : ℕ) (useNext : Bool) :
    ∀ k : ℕ, BivMod.commPow4 n ν₀ μ useNext k = bmCommPow4F n ν₀ μ useNext k
  | 0 => rfl
  | k + 1 => by
    change BivMod.add (BivMod.applyOp₁ n (LOp.slepian4 μ) (BivMod.commPow4 n ν₀ μ useNext k))
        (BivMod.applyOp₂Pow n (LOp.slepian4 μ) k (BivMod.slepianCommBase ν₀ μ useNext)) = _
    rw [bmAddF_eq, bmApplyOp₁F_eq, bmApplyOp₂PowF_eq, lopSlepian4F_eq,
      bmCommPow4F_eq n ν₀ μ useNext k]; rfl
private theorem slepianPolyCommTermF_eq (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (t : SlepianPolyTerm) :
    slepianPolyCommTerm n ν₀ useNext s dDenom P t =
      slepianPolyCommTermF n ν₀ useNext s dDenom P t := by
  rcases t with ⟨c, μ, j⟩
  change BivMod.smul₁ _ (BivMod.add (BivMod.scale s (BivMod.smul₁ _ (BivMod.commPow4 _ _ _ _ _)))
      (BivMod.sub (BivMod.applyOp₁Pow _ _ _ _) (BivMod.applyOp₂Pow _ _ _ _))) = _
  dsimp only [slepianPolyCommTermF]
  rw [bmSmul₁F_eq, bmAddF_eq, bmSmul₁F_eq, bmCommPow4F_eq, bmSubF_eq,
    bmApplyOp₁PowF_eq, bmApplyOp₂PowF_eq, lopSlepian4F_eq]
private theorem foldl_bmAddF_eq (l : List BivMod) :
    ∀ acc : BivMod, l.foldl BivMod.add acc = l.foldl bmAddF acc := by
  induction l with
  | nil => intro _; rfl
  | cons _ _ ih => intro _; simp only [List.foldl_cons, bmAddF_eq]; exact ih _
private theorem slepianPolyCommF_eq (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (terms : List SlepianPolyTerm) :
    slepianPolyComm n ν₀ useNext s dDenom P terms =
      slepianPolyCommF n ν₀ useNext s dDenom P terms := by
  change (terms.map (slepianPolyCommTerm n ν₀ useNext s dDenom P)).foldl BivMod.add BivMod.zero = _
  have hm : terms.map (slepianPolyCommTerm n ν₀ useNext s dDenom P) =
      terms.map (slepianPolyCommTermF n ν₀ useNext s dDenom P) :=
    List.map_congr_left fun t _ ↦ slepianPolyCommTermF_eq n ν₀ useNext s dDenom P t
  rw [hm, foldl_bmAddF_eq]; rfl

/-- Exact symbolic agreement between `ex1DivLPolys` and `ex1NiceTerms`. -/
theorem ex1DivLPolys_eq_nice :
    LOp.divOpScaled ex1DivLPolys = slepianPolyToLOp ex1NiceTerms := by
  rw [lopDivOpScaledF_eq, slepianPolyToLOpF_eq]; rfl

/-- Exact vanishing of the Example 1 split-kernel algebraic commutator in `BivMod`. -/
theorem ex1Nice_comm_zero :
    slepianPolyComm 1 2 true 1 dDenom₁ ex1PertBiv ex1NiceTerms = BivMod.zero := by
  rw [slepianPolyCommF_eq]; rfl

private theorem ex2_commPow4_zero : ∀ k : ℕ, bmCommPow4F 2 3 3 true k = BivMod.zero
  | 0 => rfl
  | k + 1 => by
    dsimp only [bmCommPow4F]
    have h1 : bmApplyOp₁F 2 (lopSlepian4F 3) BivMod.zero = BivMod.zero := rfl
    have h2 : BivMod.slepianCommBase 3 3 true = BivMod.zero := rfl
    have h3 : ∀ m, bmApplyOp₂PowF 2 (lopSlepian4F 3) m BivMod.zero = BivMod.zero := by
      intro m
      induction m with | zero => rfl | succ m ihm => dsimp only [bmApplyOp₂PowF]; rw [ihm]; rfl
    rw [ex2_commPow4_zero k, h1, h2, h3 k]; rfl

private def ex2_s4_2 : LOp :=
  [[(⟨-4, ⟨4, 0, 0, 0⟩⟩, 385), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 280), (⟨0, ⟨2, 2, 0, 0⟩⟩, 248),
    (⟨2, ⟨0, 2, 0, 0⟩⟩, 96), (⟨4, ⟨0, 4, 0, 0⟩⟩, 16)],
   [(⟨-3, ⟨4, 0, 0, 0⟩⟩, 280), (⟨1, ⟨0, 0, 0, 0⟩⟩, 32), (⟨1, ⟨2, 2, 0, 0⟩⟩, -32),
    (⟨3, ⟨0, 2, 0, 0⟩⟩, 64)],
   [(⟨-2, ⟨4, 0, 0, 0⟩⟩, -70), (⟨0, ⟨2, 0, 0, 0⟩⟩, 46), (⟨2, ⟨0, 0, 0, 0⟩⟩, 56),
    (⟨2, ⟨2, 2, 0, 0⟩⟩, -8), (⟨4, ⟨0, 2, 0, 0⟩⟩, 8)],
   [(⟨1, ⟨2, 0, 0, 0⟩⟩, -16), (⟨3, ⟨0, 0, 0, 0⟩⟩, 16)],
   [(⟨0, ⟨4, 0, 0, 0⟩⟩, 1), (⟨2, ⟨2, 0, 0, 0⟩⟩, -2), (⟨4, ⟨0, 0, 0, 0⟩⟩, 1)]]

private def ex2_s4_3 : LOp :=
  [[(⟨-6, ⟨6, 0, 0, 0⟩⟩, -17325), (⟨-4, ⟨4, 0, 0, 0⟩⟩, 21560), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 2240),
    (⟨-2, ⟨4, 2, 0, 0⟩⟩, 10220), (⟨0, ⟨2, 2, 0, 0⟩⟩, 3712), (⟨2, ⟨0, 2, 0, 0⟩⟩, 2304),
    (⟨2, ⟨2, 4, 0, 0⟩⟩, 784), (⟨4, ⟨0, 4, 0, 0⟩⟩, 1664), (⟨6, ⟨0, 6, 0, 0⟩⟩, 64)],
   [(⟨-5, ⟨6, 0, 0, 0⟩⟩, 2520), (⟨-3, ⟨4, 0, 0, 0⟩⟩, 4340), (⟨1, ⟨0, 0, 0, 0⟩⟩, 256),
    (⟨1, ⟨2, 2, 0, 0⟩⟩, 672), (⟨3, ⟨0, 2, 0, 0⟩⟩, 4352), (⟨3, ⟨2, 4, 0, 0⟩⟩, -384),
    (⟨5, ⟨0, 4, 0, 0⟩⟩, 576)],
   [(⟨-4, ⟨6, 0, 0, 0⟩⟩, 2205), (⟨-2, ⟨4, 0, 0, 0⟩⟩, -1085), (⟨0, ⟨2, 0, 0, 0⟩⟩, 1664),
    (⟨0, ⟨4, 2, 0, 0⟩⟩, -616), (⟨2, ⟨0, 0, 0, 0⟩⟩, 1600), (⟨2, ⟨2, 2, 0, 0⟩⟩, -984),
    (⟨4, ⟨0, 2, 0, 0⟩⟩, 1984), (⟨4, ⟨2, 4, 0, 0⟩⟩, -48), (⟨6, ⟨0, 4, 0, 0⟩⟩, 48)],
   [(⟨-3, ⟨6, 0, 0, 0⟩⟩, -840), (⟨1, ⟨2, 0, 0, 0⟩⟩, -248), (⟨1, ⟨4, 2, 0, 0⟩⟩, 96),
    (⟨3, ⟨0, 0, 0, 0⟩⟩, 1472), (⟨3, ⟨2, 2, 0, 0⟩⟩, -384), (⟨5, ⟨0, 2, 0, 0⟩⟩, 288)],
   [(⟨-2, ⟨6, 0, 0, 0⟩⟩, 105), (⟨0, ⟨4, 0, 0, 0⟩⟩, -106), (⟨2, ⟨2, 0, 0, 0⟩⟩, -391),
    (⟨2, ⟨4, 2, 0, 0⟩⟩, 12), (⟨4, ⟨0, 0, 0, 0⟩⟩, 392), (⟨4, ⟨2, 2, 0, 0⟩⟩, -24),
    (⟨6, ⟨0, 2, 0, 0⟩⟩, 12)],
   [(⟨1, ⟨4, 0, 0, 0⟩⟩, 36), (⟨3, ⟨2, 0, 0, 0⟩⟩, -72), (⟨5, ⟨0, 0, 0, 0⟩⟩, 36)],
   [(⟨0, ⟨6, 0, 0, 0⟩⟩, -1), (⟨2, ⟨4, 0, 0, 0⟩⟩, 3), (⟨4, ⟨2, 0, 0, 0⟩⟩, -3),
    (⟨6, ⟨0, 0, 0, 0⟩⟩, 1)]]

private def ex2_div1 : LOp :=
  [[],
   [(⟨-5, ⟨6, 0, 0, 0⟩⟩, 2520), (⟨-3, ⟨4, 0, 0, 0⟩⟩, -3780), (⟨1, ⟨0, 0, 0, 0⟩⟩, 108),
    (⟨1, ⟨2, 2, 0, 0⟩⟩, 576), (⟨1, ⟨4, 0, 1, 0⟩⟩, 256), (⟨3, ⟨0, 2, 0, 0⟩⟩, 2496),
    (⟨3, ⟨2, 4, 0, 0⟩⟩, -384), (⟨5, ⟨0, 4, 0, 0⟩⟩, 576)],
   [(⟨-4, ⟨6, 0, 0, 0⟩⟩, -315), (⟨-2, ⟨4, 0, 0, 0⟩⟩, 945), (⟨0, ⟨2, 0, 0, 0⟩⟩, -657),
    (⟨0, ⟨4, 2, 0, 0⟩⟩, -456), (⟨0, ⟨6, 0, 1, 0⟩⟩, -64), (⟨2, ⟨0, 0, 0, 0⟩⟩, 27),
    (⟨2, ⟨2, 2, 0, 0⟩⟩, 144), (⟨2, ⟨4, 0, 1, 0⟩⟩, 64), (⟨4, ⟨0, 2, 0, 0⟩⟩, 312),
    (⟨4, ⟨2, 4, 0, 0⟩⟩, -48), (⟨6, ⟨0, 4, 0, 0⟩⟩, 48)]]

private def ex2_div2 : LOp :=
  [[], [],
   [(⟨-4, ⟨6, 0, 0, 0⟩⟩, 2520), (⟨0, ⟨2, 0, 0, 0⟩⟩, 792), (⟨0, ⟨4, 2, 0, 0⟩⟩, 96),
    (⟨2, ⟨0, 0, 0, 0⟩⟩, 144), (⟨2, ⟨2, 2, 0, 0⟩⟩, -1152), (⟨4, ⟨0, 2, 0, 0⟩⟩, 1440)],
   [(⟨-3, ⟨6, 0, 0, 0⟩⟩, -840), (⟨1, ⟨2, 0, 0, 0⟩⟩, 792), (⟨1, ⟨4, 2, 0, 0⟩⟩, 96),
    (⟨3, ⟨0, 0, 0, 0⟩⟩, 48), (⟨3, ⟨2, 2, 0, 0⟩⟩, -384), (⟨5, ⟨0, 2, 0, 0⟩⟩, 288)],
   [(⟨-2, ⟨6, 0, 0, 0⟩⟩, 105), (⟨0, ⟨4, 0, 0, 0⟩⟩, -207), (⟨2, ⟨2, 0, 0, 0⟩⟩, 99),
    (⟨2, ⟨4, 2, 0, 0⟩⟩, 12), (⟨4, ⟨0, 0, 0, 0⟩⟩, 3), (⟨4, ⟨2, 2, 0, 0⟩⟩, -24),
    (⟨6, ⟨0, 2, 0, 0⟩⟩, 12)]]

private def ex2_div3 : LOp :=
  [[], [], [], [(⟨1, ⟨2, 0, 0, 0⟩⟩, -576), (⟨3, ⟨0, 0, 0, 0⟩⟩, 960)],
   [(⟨0, ⟨4, 0, 0, 0⟩⟩, 72), (⟨2, ⟨2, 0, 0, 0⟩⟩, -432), (⟨4, ⟨0, 0, 0, 0⟩⟩, 360)],
   [(⟨1, ⟨4, 0, 0, 0⟩⟩, 36), (⟨3, ⟨2, 0, 0, 0⟩⟩, -72), (⟨5, ⟨0, 0, 0, 0⟩⟩, 36)],
   [(⟨0, ⟨6, 0, 0, 0⟩⟩, -1), (⟨2, ⟨4, 0, 0, 0⟩⟩, 3), (⟨4, ⟨2, 0, 0, 0⟩⟩, -3),
    (⟨6, ⟨0, 0, 0, 0⟩⟩, 1)]]

private theorem ex2_s4_2_eq : lopPowF (lopSlepian4F 3) 2 = ex2_s4_2 := rfl
private theorem ex2_s4_3_eq : lopPowF (lopSlepian4F 3) 3 = ex2_s4_3 := by
  change lopMulF (lopSlepian4F 3) (lopPowF (lopSlepian4F 3) 2) = ex2_s4_3; rw [ex2_s4_2_eq]; rfl
private theorem ex2_div1_eq : lopDivTermScaledF 1 ex2_c1 = ex2_div1 := rfl
private theorem ex2_div2_eq : lopDivTermScaledF 2 ex2_c2 = ex2_div2 := rfl
private theorem ex2_div3_eq : lopDivTermScaledF 3 ex2_c3 = ex2_div3 := rfl

/-- Exact symbolic agreement between `ex2DivLPolys` and `ex2NiceTerms`. -/
theorem ex2DivLPolys_eq_nice :
    LOp.divOpScaled ex2DivLPolys = slepianPolyToLOp ex2NiceTerms := by
  rw [lopDivOpScaledF_eq, slepianPolyToLOpF_eq]
  dsimp only [lopDivOpScaledF, lopDivOpScaledGoF, slepianPolyToLOpF, slepianPolyToLOpGoF,
    ex2DivLPolys, ex2NiceTerms]
  rw [ex2_div1_eq, ex2_div2_eq, ex2_div3_eq, ex2_s4_2_eq, ex2_s4_3_eq]; rfl

private def ex2_p1 : BivMod :=
  ([(⟨-3, -1, ⟨2, 0, 1, 0⟩⟩, 512), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 240), (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 64)],
   [], [(⟨-2, -1, ⟨2, 1, 1, 0⟩⟩, -128)], [])

private def ex2_p2 : BivMod :=
  ([(⟨-5, -1, ⟨4, 0, 1, 0⟩⟩, 16384), (⟨-3, -1, ⟨2, 0, 1, 0⟩⟩, 7168),
    (⟨-3, -1, ⟨4, 2, 1, 0⟩⟩, 2048), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 3600),
    (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 2944), (⟨-1, -1, ⟨4, 4, 1, 0⟩⟩, 256)],
   [], [(⟨-4, -1, ⟨4, 1, 1, 0⟩⟩, -4096), (⟨-2, -1, ⟨2, 1, 1, 0⟩⟩, -1792),
    (⟨-2, -1, ⟨4, 3, 1, 0⟩⟩, -1024)], [])

private def ex2_p3 : BivMod :=
  ([(⟨-5, -1, ⟨4, 0, 1, 0⟩⟩, 475136), (⟨-3, -1, ⟨2, 0, 1, 0⟩⟩, 108032),
    (⟨-3, -1, ⟨4, 2, 1, 0⟩⟩, 190464), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 54000),
    (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 72896), (⟨-1, -1, ⟨4, 4, 1, 0⟩⟩, 23808),
    (⟨-1, -1, ⟨6, 6, 1, 0⟩⟩, 1024)],
   [], [(⟨-4, -1, ⟨4, 1, 1, 0⟩⟩, -118784), (⟨-2, -1, ⟨2, 1, 1, 0⟩⟩, -27008),
    (⟨-2, -1, ⟨4, 3, 1, 0⟩⟩, -62464), (⟨-2, -1, ⟨6, 5, 1, 0⟩⟩, -6144)], [])

private def ex2_q1 : BivMod :=
  ([(⟨-1, -3, ⟨2, 0, 1, 0⟩⟩, 512), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 240), (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 64)],
   [(⟨-1, -2, ⟨2, 1, 1, 0⟩⟩, -128)], [], [])

private def ex2_q2 : BivMod :=
  ([(⟨-1, -5, ⟨4, 0, 1, 0⟩⟩, 16384), (⟨-1, -3, ⟨2, 0, 1, 0⟩⟩, 7168),
    (⟨-1, -3, ⟨4, 2, 1, 0⟩⟩, 2048), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 3600),
    (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 2944), (⟨-1, -1, ⟨4, 4, 1, 0⟩⟩, 256)],
   [(⟨-1, -4, ⟨4, 1, 1, 0⟩⟩, -4096), (⟨-1, -2, ⟨2, 1, 1, 0⟩⟩, -1792),
    (⟨-1, -2, ⟨4, 3, 1, 0⟩⟩, -1024)], [], [])

private def ex2_q3 : BivMod :=
  ([(⟨-1, -5, ⟨4, 0, 1, 0⟩⟩, 475136), (⟨-1, -3, ⟨2, 0, 1, 0⟩⟩, 108032),
    (⟨-1, -3, ⟨4, 2, 1, 0⟩⟩, 190464), (⟨-1, -1, ⟨0, 0, 1, 0⟩⟩, 54000),
    (⟨-1, -1, ⟨2, 2, 1, 0⟩⟩, 72896), (⟨-1, -1, ⟨4, 4, 1, 0⟩⟩, 23808),
    (⟨-1, -1, ⟨6, 6, 1, 0⟩⟩, 1024)],
   [(⟨-1, -4, ⟨4, 1, 1, 0⟩⟩, -118784), (⟨-1, -2, ⟨2, 1, 1, 0⟩⟩, -27008),
    (⟨-1, -2, ⟨4, 3, 1, 0⟩⟩, -62464), (⟨-1, -2, ⟨6, 5, 1, 0⟩⟩, -6144)], [], [])

private theorem ex2_p1_eq : bmApplyOp₁PowF 2 (lopSlepian4F 3) 1 ex2PertBiv = ex2_p1 := rfl
private theorem ex2_p2_eq : bmApplyOp₁PowF 2 (lopSlepian4F 3) 2 ex2PertBiv = ex2_p2 := by
  change bmApplyOp₁F 2 (lopSlepian4F 3) (bmApplyOp₁PowF 2 (lopSlepian4F 3) 1 ex2PertBiv) = _
  rw [ex2_p1_eq]; rfl
private theorem ex2_p3_eq : bmApplyOp₁PowF 2 (lopSlepian4F 3) 3 ex2PertBiv = ex2_p3 := by
  change bmApplyOp₁F 2 (lopSlepian4F 3) (bmApplyOp₁PowF 2 (lopSlepian4F 3) 2 ex2PertBiv) = _
  rw [ex2_p2_eq]; rfl
private theorem ex2_q1_eq : bmApplyOp₂PowF 2 (lopSlepian4F 3) 1 ex2PertBiv = ex2_q1 := rfl
private theorem ex2_q2_eq : bmApplyOp₂PowF 2 (lopSlepian4F 3) 2 ex2PertBiv = ex2_q2 := by
  change bmApplyOp₂F 2 (lopSlepian4F 3) (bmApplyOp₂PowF 2 (lopSlepian4F 3) 1 ex2PertBiv) = _
  rw [ex2_q1_eq]; rfl
private theorem ex2_q3_eq : bmApplyOp₂PowF 2 (lopSlepian4F 3) 3 ex2PertBiv = ex2_q3 := by
  change bmApplyOp₂F 2 (lopSlepian4F 3) (bmApplyOp₂PowF 2 (lopSlepian4F 3) 2 ex2PertBiv) = _
  rw [ex2_q2_eq]; rfl

/-- Exact vanishing of the Example 2 split-kernel algebraic commutator in `BivMod`. -/
theorem ex2Nice_comm_zero :
    slepianPolyComm 2 3 true 1 dDenom₂ ex2PertBiv ex2NiceTerms = BivMod.zero := by
  rw [slepianPolyCommF_eq]
  dsimp only [slepianPolyCommF, ex2NiceTerms, List.map, List.foldl, slepianPolyCommTermF]
  rw [ex2_commPow4_zero 3, ex2_commPow4_zero 2, ex2_commPow4_zero 1,
    ex2_p1_eq, ex2_p2_eq, ex2_p3_eq, ex2_q1_eq, ex2_q2_eq, ex2_q3_eq]; rfl

/-- Explicit nonzero commutator of the trailing operator `4 𝔸₁` on the Example 2 split kernel. -/
theorem ex2_a1_comm_eq :
    slepianPolyComm 2 3 true 1 dDenom₂ ex2PertBiv [(SPoly.const 1, 1, 1)] =
      ([], [(⟨-1, -2, ⟨2, 5, 0, 0⟩⟩, -96)], [(⟨-2, -1, ⟨2, 5, 0, 0⟩⟩, 96)], []) := by
  rw [slepianPolyCommF_eq]; rfl

end Papers.arxiv_2107_00688
