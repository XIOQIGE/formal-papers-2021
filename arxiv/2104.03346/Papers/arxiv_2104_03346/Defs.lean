module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2104_03346.SystemModel

import Mathlib.Tactic.Linarith

/-!
# Optimization Formulations and Search Structures (`arXiv:2104.03346v1`, Sections III-C & IV)

Core problem definitions, lifted allocation carrier + topology, optimization constraints/objectives
`(prob1)`–`(prob6)`, and Branch-and-Bound state structures for *Optimal Resource Allocation Design
for Large IRS-Assisted SWIPT Systems: A Scalable Optimization Framework* (`arXiv:2104.03346v1`):

- **Original problem `(prob1)`** (`Large_IRS_SWIPT.tex:330-346`, Eqs. (14)–(16)): `SwiptProblem`,
  `SwiptProblem.WellPosed`, `irSinr`, `erReceivedPower`, `prob1Obj`, `Prob1Feasible`.
- **Lifted carrier and topology**: `LiftedAllocation`, `LiftedAllocation.toProdEquiv`,
  `LiftedAllocation.instTopologicalSpace`, `LiftedAllocation.toProdHomeomorph`,
  `LiftedAllocation.instT2Space`, component continuity lemmas, and `LiftedAllocation.mix`.
- **Reformulated problems `(prob2)`–`(prob6)`** (`Large_IRS_SWIPT.tex:365-574`, Eqs. (19)–(36)):
  `channelTraceTerm`, `C1Hat`, `liftedErPower`, `C2Hat`, `C6`, `C7`, `C8`, `C9`,
  `Prob3RelaxedFeasible`, `Prob3Feasible`, `Prob2Feasible`, `prob2Obj`, `binaryPenalty`,
  `prob5Obj`, `scaSurrogateObj`, and `prob2Obj_nonneg`.
- **Branch-and-bound boxes, nodes, and frontiers** (`Large_IRS_SWIPT.tex:420-500`, Eqs. (30)–(31)):
  `BnbBox`, `BnbNode`, `BnbFrontier`, and basic box/fixing lemmas.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Section III-C: Problem `(prob1)` Data and Feasibility -/

/-- Instance data of the large IRS-assisted SWIPT transmit-power minimization problem
`(prob1)` in Section III-C of `arXiv:2104.03346v1`. -/
@[ext]
structure SwiptProblem (ιA ιI ιE ιS ιT : Type*) where
  /-- Extended BS-to-IR channel vectors `h_{I,k,s,t}` for `t ∈ T̂ = Option ιT`. -/
  hI : ιI → ιS → Option ιT → EuclideanSpace ℂ ιA
  /-- Extended BS-to-ER channel vectors `h_{E,j,s,t}` for `t ∈ T̂ = Option ιT`. -/
  hE : ιE → ιS → Option ιT → EuclideanSpace ℂ ιA
  /-- Minimum required SINR `Γ_{req_k}` at IR `k`. -/
  sinrReq : ιI → ℝ
  /-- Noise variance `σ_{I_k}^2` at IR `k`. -/
  noiseVar : ιI → ℝ
  /-- Non-linear energy harvesting circuit for ER `j`. -/
  ehCircuit : ιE → EhCircuit
  /-- Minimum required harvested power `E_{req_j}` at ER `j`. -/
  ehReq : ιE → ℝ
  /-- Maximum BS transmit power budget `P^{max}` used in big-M constraints `C7`–`C8`. -/
  pMax : ℝ

/-- Standing positivity/well-posedness assumptions on a `SwiptProblem`. -/
def SwiptProblem.WellPosed {ιA ιI ιE ιS ιT : Type*}
    (P : SwiptProblem ιA ιI ιE ιS ιT) : Prop :=
  (∀ k, 0 < P.sinrReq k) ∧
  (∀ k, 0 < P.noiseVar k) ∧
  (∀ j, 0 < (P.ehCircuit j).maxPower) ∧
  (∀ j, 0 < (P.ehCircuit j).sensitivity) ∧
  (∀ j, 0 ≤ P.ehReq j ∧ P.ehReq j < (P.ehCircuit j).maxPower) ∧
  0 < P.pMax

lemma SwiptProblem.wellPosed_def {ιA ιI ιE ιS ιT : Type*}
    (P : SwiptProblem ιA ιI ιE ιS ιT) :
    P.WellPosed =
      ((∀ k, 0 < P.sinrReq k) ∧
       (∀ k, 0 < P.noiseVar k) ∧
       (∀ j, 0 < (P.ehCircuit j).maxPower) ∧
       (∀ j, 0 < (P.ehCircuit j).sensitivity) ∧
       (∀ j, 0 ≤ P.ehReq j ∧ P.ehReq j < (P.ehCircuit j).maxPower) ∧
       0 < P.pMax) := by rfl

lemma SwiptProblem.wellPosed_iff {ιA ιI ιE ιS ιT : Type*}
    (P : SwiptProblem ιA ιI ιE ιS ιT) :
    P.WellPosed ↔
      (∀ k, 0 < P.sinrReq k) ∧
      (∀ k, 0 < P.noiseVar k) ∧
      (∀ j, 0 < (P.ehCircuit j).maxPower) ∧
      (∀ j, 0 < (P.ehCircuit j).sensitivity) ∧
      (∀ j, 0 ≤ P.ehReq j ∧ P.ehReq j < (P.ehCircuit j).maxPower) ∧
      0 < P.pMax := by rfl

/-- Received SINR `Γ_k` at IR `k` in Eq. (14). -/
noncomputable def irSinr {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) (k : ιI) : ℝ :=
  let h := effectiveChannel (P.hI k) b
  ‖inner ℂ h (w k)‖ ^ 2 /
    ((∑ r ∈ Finset.univ.erase k, ‖inner ℂ h (w r)‖ ^ 2) + (quadForm h h V).re + P.noiseVar k)

lemma irSinr_def {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) (k : ιI) :
    irSinr P w V b k =
      ‖inner ℂ (effectiveChannel (P.hI k) b) (w k)‖ ^ 2 /
        ((∑ r ∈ Finset.univ.erase k, ‖inner ℂ (effectiveChannel (P.hI k) b) (w r)‖ ^ 2) +
          (quadForm (effectiveChannel (P.hI k) b) (effectiveChannel (P.hI k) b) V).re +
          P.noiseVar k) := by rfl

/-- Received RF power `P_j^{ER}` at ER `j` in Eq. (15). -/
noncomputable def erReceivedPower {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) (j : ιE) : ℝ :=
  let h := effectiveChannel (P.hE j) b
  (∑ k : ιI, ‖inner ℂ h (w k)‖ ^ 2) + (quadForm h h V).re

lemma erReceivedPower_def {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) (j : ιE) :
    erReceivedPower P w V b j =
      (∑ k : ιI, ‖inner ℂ (effectiveChannel (P.hE j) b) (w k)‖ ^ 2) +
        (quadForm (effectiveChannel (P.hE j) b) (effectiveChannel (P.hE j) b) V).re := by rfl

/-- Total BS transmit power objective `∑_k ‖w_k‖² + Tr(V)` of `(prob1)` in Eq. (16). -/
noncomputable def prob1Obj {ιA ιI : Type*} [Fintype ιA] [Fintype ιI]
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) : ℝ :=
  (∑ k : ιI, ‖w k‖ ^ 2) + (V.trace).re

lemma prob1Obj_def {ιA ιI : Type*} [Fintype ιA] [Fintype ιI]
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) :
    prob1Obj w V = (∑ k : ιI, ‖w k‖ ^ 2) + (V.trace).re := by rfl

/-- Feasibility predicate for original mixed-integer non-convex problem `(prob1)` (Eq. (16),
constraints `C1`–`C5`). -/
def Prob1Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) : Prop :=
  (∀ k, P.sinrReq k ≤ irSinr P w V b k) ∧
  (∀ j, P.ehReq j ≤ (P.ehCircuit j).harvestedPower (erReceivedPower P w V b j)) ∧
  V.PosSemidef ∧
  (∀ t : Option ιT, Optimization.IsSos1 (fun s ↦ b s t))

lemma prob1Feasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) :
    Prob1Feasible P w V b ↔
      (∀ k, P.sinrReq k ≤ irSinr P w V b k) ∧
      (∀ j, P.ehReq j ≤ (P.ehCircuit j).harvestedPower (erReceivedPower P w V b j)) ∧
      V.PosSemidef ∧
      (∀ t : Option ιT, Optimization.IsSos1 (fun s ↦ b s t)) := by
  rfl

/-! ## Lifted Allocation Carrier, Topology, and Convex Mixing -/

/-- Lifted optimization variable tuple
`(W_k, Ŵ_{k,s,t,p,q}, V, V̂_{s,t,p,q}, b_{s,t}, β_{s,t,p,q})` shared by reformulated problems
`(prob2)`, `(prob3)`, `(prob4)`, `(prob5)`, and `(prob6)`. -/
@[ext]
structure LiftedAllocation (ιA ιI ιS ιT : Type*) where
  /-- Beamforming covariance matrices `W_k ∈ ℂ^{N_T×N_T}`. -/
  W : ιI → Matrix ιA ιA ℂ
  /-- Big-M auxiliary beamforming matrices `Ŵ_{k,s,t,p,q} ∈ ℂ^{N_T×N_T}`. -/
  W_hat : ιI → ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ
  /-- Energy signal covariance matrix `V ∈ ℂ^{N_T×N_T}`. -/
  V : Matrix ιA ιA ℂ
  /-- Big-M auxiliary energy matrices `V̂_{s,t,p,q} ∈ ℂ^{N_T×N_T}`. -/
  V_hat : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ
  /-- Transmission mode selection variables `b_{s,t} ∈ ℝ`. -/
  b : ιS → Option ιT → ℝ
  /-- Bilinear product auxiliary variables `β_{s,t,p,q} ∈ ℝ`. -/
  beta : ιS → Option ιT → ιS → Option ιT → ℝ

/-- Equivalence between `LiftedAllocation` and its flat product carrier, used to endow
`LiftedAllocation` with the standard product topology. -/
def LiftedAllocation.toProdEquiv (ιA ιI ιS ιT : Type*) :
    LiftedAllocation ιA ιI ιS ιT ≃
      ((ιI → Matrix ιA ιA ℂ) ×
       (ιI × ιS × Option ιT × ιS × Option ιT → Matrix ιA ιA ℂ) ×
       Matrix ιA ιA ℂ ×
       (ιS × Option ιT × ιS × Option ιT → Matrix ιA ιA ℂ) ×
       (ιS × Option ιT → ℝ) ×
       (ιS × Option ιT × ιS × Option ιT → ℝ)) where
  toFun x :=
    (x.W,
     fun p ↦ x.W_hat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
     x.V,
     fun p ↦ x.V_hat p.1 p.2.1 p.2.2.1 p.2.2.2,
     fun p ↦ x.b p.1 p.2,
     fun p ↦ x.beta p.1 p.2.1 p.2.2.1 p.2.2.2)
  invFun p :=
    ⟨p.1,
     fun k s t r q ↦ p.2.1 (k, s, t, r, q),
     p.2.2.1,
     fun s t r q ↦ p.2.2.2.1 (s, t, r, q),
     fun s t ↦ p.2.2.2.2.1 (s, t),
     fun s t r q ↦ p.2.2.2.2.2 (s, t, r, q)⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl

/-- Standard product topology on `LiftedAllocation`. -/
noncomputable instance LiftedAllocation.instTopologicalSpace (ιA ιI ιS ιT : Type*) :
    TopologicalSpace (LiftedAllocation ιA ιI ιS ιT) :=
  TopologicalSpace.induced (LiftedAllocation.toProdEquiv ιA ιI ιS ιT) inferInstance

/-- Homeomorphism between `LiftedAllocation` and its underlying product space. -/
noncomputable def LiftedAllocation.toProdHomeomorph (ιA ιI ιS ιT : Type*) :
    LiftedAllocation ιA ιI ιS ιT ≃ₜ
      ((ιI → Matrix ιA ιA ℂ) ×
       (ιI × ιS × Option ιT × ιS × Option ιT → Matrix ιA ιA ℂ) ×
       Matrix ιA ιA ℂ ×
       (ιS × Option ιT × ιS × Option ιT → Matrix ιA ιA ℂ) ×
       (ιS × Option ιT → ℝ) ×
       (ιS × Option ιT × ιS × Option ιT → ℝ)) where
  toEquiv := LiftedAllocation.toProdEquiv ιA ιI ιS ιT
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    have h : (LiftedAllocation.toProdEquiv ιA ιI ιS ιT) ∘
        (LiftedAllocation.toProdEquiv ιA ιI ιS ιT).invFun = id :=
      funext (LiftedAllocation.toProdEquiv ιA ιI ιS ιT).right_inv
    rw [h]
    exact continuous_id)

@[simp] lemma LiftedAllocation.toProdHomeomorph_apply {ιA ιI ιS ιT : Type*}
    (x : LiftedAllocation ιA ιI ιS ιT) :
    LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT x =
      (x.W, fun p ↦ x.W_hat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
       x.V, fun p ↦ x.V_hat p.1 p.2.1 p.2.2.1 p.2.2.2,
       fun p ↦ x.b p.1 p.2, fun p ↦ x.beta p.1 p.2.1 p.2.2.1 p.2.2.2) := by rfl

instance LiftedAllocation.instT2Space (ιA ιI ιS ιT : Type*) :
    T2Space (LiftedAllocation ιA ιI ιS ιT) :=
  (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).isEmbedding.t2Space

lemma LiftedAllocation.continuous_W_apply {ιA ιI ιS ιT : Type*} (k : ιI) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.W k) :=
  (continuous_apply k).comp
    (continuous_fst.comp (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous)

lemma LiftedAllocation.continuous_W_hat_apply {ιA ιI ιS ιT : Type*}
    (k : ιI) (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.W_hat k s t p q) :=
  (continuous_apply (k, s, t, p, q)).comp
    (continuous_fst.comp (continuous_snd.comp
      (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous))

lemma LiftedAllocation.continuous_V {ιA ιI ιS ιT : Type*} :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.V) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous))

lemma LiftedAllocation.continuous_V_hat_apply {ιA ιI ιS ιT : Type*}
    (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.V_hat s t p q) :=
  (continuous_apply (s, t, p, q)).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous))))

lemma LiftedAllocation.continuous_b_apply {ιA ιI ιS ιT : Type*} (s : ιS) (t : Option ιT) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.b s t) :=
  (continuous_apply (s, t)).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous)))))

lemma LiftedAllocation.continuous_beta_apply {ιA ιI ιS ιT : Type*}
    (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    Continuous (fun x : LiftedAllocation ιA ιI ιS ιT ↦ x.beta s t p q) :=
  (continuous_apply (s, t, p, q)).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (LiftedAllocation.toProdHomeomorph ιA ιI ιS ιT).continuous)))))

/-- Real linear/convex combination `a • x + c • y` of two lifted allocations. -/
def LiftedAllocation.mix {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) : LiftedAllocation ιA ιI ιS ιT where
  W k := (a : ℂ) • x.W k + (c : ℂ) • y.W k
  W_hat k s t p q := (a : ℂ) • x.W_hat k s t p q + (c : ℂ) • y.W_hat k s t p q
  V := (a : ℂ) • x.V + (c : ℂ) • y.V
  V_hat s t p q := (a : ℂ) • x.V_hat s t p q + (c : ℂ) • y.V_hat s t p q
  b s t := a * x.b s t + c * y.b s t
  beta s t p q := a * x.beta s t p q + c * y.beta s t p q

lemma LiftedAllocation.mix_def {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) : LiftedAllocation.mix a c x y =
      ⟨fun k ↦ (a : ℂ) • x.W k + (c : ℂ) • y.W k,
       fun k s t p q ↦ (a : ℂ) • x.W_hat k s t p q + (c : ℂ) • y.W_hat k s t p q,
       (a : ℂ) • x.V + (c : ℂ) • y.V,
       fun s t p q ↦ (a : ℂ) • x.V_hat s t p q + (c : ℂ) • y.V_hat s t p q,
       fun s t ↦ a * x.b s t + c * y.b s t,
       fun s t p q ↦ a * x.beta s t p q + c * y.beta s t p q⟩ := by rfl

@[simp] lemma LiftedAllocation.mix_W {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) (k : ιI) :
    (LiftedAllocation.mix a c x y).W k = (a : ℂ) • x.W k + (c : ℂ) • y.W k := by rfl

@[simp] lemma LiftedAllocation.mix_W_hat {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) (k : ιI) (s : ιS) (t : Option ιT) (p : ιS)
    (q : Option ιT) : (LiftedAllocation.mix a c x y).W_hat k s t p q =
      (a : ℂ) • x.W_hat k s t p q + (c : ℂ) • y.W_hat k s t p q := by rfl

@[simp] lemma LiftedAllocation.mix_V {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) :
    (LiftedAllocation.mix a c x y).V = (a : ℂ) • x.V + (c : ℂ) • y.V := by rfl

@[simp] lemma LiftedAllocation.mix_V_hat {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    (LiftedAllocation.mix a c x y).V_hat s t p q =
      (a : ℂ) • x.V_hat s t p q + (c : ℂ) • y.V_hat s t p q := by rfl

@[simp] lemma LiftedAllocation.mix_b {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) (s : ιS) (t : Option ιT) :
    (LiftedAllocation.mix a c x y).b s t = a * x.b s t + c * y.b s t := by rfl

@[simp] lemma LiftedAllocation.mix_beta {ιA ιI ιS ιT : Type*} (a c : ℝ)
    (x y : LiftedAllocation ιA ιI ιS ιT) (s : ιS) (t : Option ιT) (p : ιS)
    (q : Option ιT) :
    (LiftedAllocation.mix a c x y).beta s t p q = a * x.beta s t p q + c * y.beta s t p q := by
  rfl

/-! ## Section IV: Lifted Constraints, Problems `(prob2)`–`(prob6)`, and Objectives -/

/-- Real inner-product trace term `Re(Tr(h_{p,q} h_{s,t}^H M))` appearing in `Ĉ1` and `Ĉ2`. -/
noncomputable def channelTraceTerm {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) : ℝ :=
  ((Matrix.vecMulVec h₂.ofLp (star h₁.ofLp) * M).trace).re

lemma channelTraceTerm_def {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) :
    channelTraceTerm h₁ h₂ M =
      ((Matrix.vecMulVec h₂.ofLp (star h₁.ofLp) * M).trace).re := by rfl

lemma channelTraceTerm_eq_quadForm_re {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) :
    channelTraceTerm h₁ h₂ M = (quadForm h₁ h₂ M).re := by
  rw [channelTraceTerm_def, trace_outer_mul_eq_quadForm]

/-- Lifted SINR constraint `Ĉ1` / `C̃1` (Eqs. (25) and (28)). -/
def C1Hat {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  ∀ k : ιI,
    P.noiseVar k ≤
      (1 / P.sinrReq k) *
        (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
          channelTraceTerm (P.hI k s t) (P.hI k p q) (x.W_hat k s t p q)) -
      (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        channelTraceTerm (P.hI k s t) (P.hI k p q)
          ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q))

lemma c1Hat_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    C1Hat P x ↔
      ∀ k : ιI,
        P.noiseVar k ≤
          (1 / P.sinrReq k) *
            (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
              channelTraceTerm (P.hI k s t) (P.hI k p q) (x.W_hat k s t p q)) -
          (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
            channelTraceTerm (P.hI k s t) (P.hI k p q)
              ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q)) := by
  rfl

/-- Lifted received ER power `∑_{s,t,p,q} Re(Tr(h_{E,j,p,q} h_{E,j,s,t}^H (∑_k Ŵ + V̂)))`. -/
noncomputable def liftedErPower {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) (j : ιE) : ℝ :=
  ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
    channelTraceTerm (P.hE j s t) (P.hE j p q)
      ((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q)

lemma liftedErPower_def {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) (j : ιE) :
    liftedErPower P x j =
      ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        channelTraceTerm (P.hE j s t) (P.hE j p q)
          ((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q) := by rfl

/-- Lifted non-linear EH constraint `Ĉ2` / `C̃2` (Eqs. (26) and (28)). -/
def C2Hat {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  ∀ j : ιE,
    Real.exp (-(P.ehCircuit j).sensitivity * liftedErPower P x j) ≤
      (P.ehCircuit j).thresholdConst (P.ehReq j)

lemma c2Hat_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    C2Hat P x ↔
      ∀ j : ιE,
        Real.exp (-(P.ehCircuit j).sensitivity * liftedErPower P x j) ≤
          (P.ehCircuit j).thresholdConst (P.ehReq j) := by
  rfl

/-- Big-M bilinear product constraints `C6a`–`C6d` (Eqs. (19)–(20)), stated via canonical
`Optimization.IsMcCormickBound`. -/
def C6 {ιS ιT : Type*} (b : ιS → Option ιT → ℝ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) : Prop :=
  ∀ s t p q,
    Optimization.IsMcCormickBound 1 (b p q) (b s t) (beta s t p q) ∧ beta s t p q ≤ 1

lemma c6_iff {ιS ιT : Type*} (b : ιS → Option ιT → ℝ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) :
    C6 b beta ↔
      ∀ s t p q,
        Optimization.IsMcCormickBound 1 (b p q) (b s t) (beta s t p q) ∧
          beta s t p q ≤ 1 := by
  rfl

/-- Big-M matrix-scalar constraints `C7a`–`C7d` for beamforming matrices `W_k` (Eqs. (21)–(22)). -/
def C7 {ιA ιI ιS ιT : Type*} [DecidableEq ιA]
    (pMax : ℝ)
    (W : ιI → Matrix ιA ιA ℂ)
    (W_hat : ιI → ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) : Prop :=
  ∀ k s t p q,
    (((beta s t p q * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - W_hat k s t p q).PosSemidef ∧
    (W_hat k s t p q -
      (W k - (((1 - beta s t p q) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
    (W k - W_hat k s t p q).PosSemidef ∧
    (W_hat k s t p q).PosSemidef

lemma c7_iff {ιA ιI ιS ιT : Type*} [DecidableEq ιA]
    (pMax : ℝ)
    (W : ιI → Matrix ιA ιA ℂ)
    (W_hat : ιI → ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) :
    C7 pMax W W_hat beta ↔
      ∀ k s t p q,
        (((beta s t p q * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - W_hat k s t p q).PosSemidef ∧
        (W_hat k s t p q -
          (W k - (((1 - beta s t p q) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
        (W k - W_hat k s t p q).PosSemidef ∧
        (W_hat k s t p q).PosSemidef := by
  rfl

/-- Big-M matrix-scalar constraints `C8a`–`C8d` for energy covariance `V` (Eqs. (23)–(24)). -/
def C8 {ιA ιS ιT : Type*} [DecidableEq ιA]
    (pMax : ℝ)
    (V : Matrix ιA ιA ℂ)
    (V_hat : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) : Prop :=
  ∀ s t p q,
    (((beta s t p q * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V_hat s t p q).PosSemidef ∧
    (V_hat s t p q -
      (V - (((1 - beta s t p q) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
    (V - V_hat s t p q).PosSemidef ∧
    (V_hat s t p q).PosSemidef

lemma c8_iff {ιA ιS ιT : Type*} [DecidableEq ιA]
    (pMax : ℝ)
    (V : Matrix ιA ιA ℂ)
    (V_hat : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ)
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) :
    C8 pMax V V_hat beta ↔
      ∀ s t p q,
        (((beta s t p q * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V_hat s t p q).PosSemidef ∧
        (V_hat s t p q -
          (V - (((1 - beta s t p q) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
        (V - V_hat s t p q).PosSemidef ∧
        (V_hat s t p q).PosSemidef := by
  rfl

/-- Unit-rank beamforming constraint `C9`: `Rank(W_k) ≤ 1` for all `k ∈ K` (Eq. (27)). -/
def C9 {ιA ιI : Type*} [Fintype ιA] (W : ιI → Matrix ιA ιA ℂ) : Prop :=
  ∀ k : ιI, (W k).rank ≤ 1

lemma c9_iff {ιA ιI : Type*} [Fintype ιA] (W : ιI → Matrix ιA ιA ℂ) :
    C9 W ↔ ∀ k : ιI, (W k).rank ≤ 1 := by rfl

/-- Objective function `F_L` of lifted problems `(prob2)`, `(prob3)`, and `(prob4)` (Eqs. (27),
(28), (31)). -/
noncomputable def prob2Obj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (x : LiftedAllocation ιA ιI ιS ιT) : ℝ :=
  ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
    (((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q).trace).re

lemma prob2Obj_def {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (x : LiftedAllocation ιA ιI ιS ιT) :
    prob2Obj x =
      ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        (((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q).trace).re := by rfl

/-- Feasibility predicate for the rank-relaxed continuous convex problem `(prob3)` without `C9`
(Section IV-B, Eq. (28)). -/
def Prob3RelaxedFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  C1Hat P x ∧
  C2Hat P x ∧
  x.V.PosSemidef ∧
  (∀ k, (x.W k).IsHermitian) ∧
  (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧
  (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧
  C6 x.b x.beta ∧
  C7 P.pMax x.W x.W_hat x.beta ∧
  C8 P.pMax x.V x.V_hat x.beta

lemma prob3RelaxedFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob3RelaxedFeasible P x ↔
      C1Hat P x ∧
      C2Hat P x ∧
      x.V.PosSemidef ∧
      (∀ k, (x.W k).IsHermitian) ∧
      (∀ s t, 0 ≤ x.b s t ∧ x.b s t ≤ 1) ∧
      (∀ t : Option ιT, ∑ s : ιS, x.b s t = 1) ∧
      C6 x.b x.beta ∧
      C7 P.pMax x.W x.W_hat x.beta ∧
      C8 P.pMax x.V x.V_hat x.beta := by
  rfl

/-- Feasibility predicate for `(prob3)` (with `C9`, before SDR) and `(prob5)` (Eqs. (28), (33)). -/
def Prob3Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  Prob3RelaxedFeasible P x ∧ C9 x.W

lemma prob3Feasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob3Feasible P x ↔ Prob3RelaxedFeasible P x ∧ C9 x.W := by rfl

/-- Feasibility predicate for the exact reformulated mixed-integer problem `(prob2)` (Eq. (27)). -/
def Prob2Feasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  Prob3Feasible P x ∧ ∀ s t, Optimization.IsBinary (x.b s t)

lemma prob2Feasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (x : LiftedAllocation ιA ιI ιS ιT) :
    Prob2Feasible P x ↔ Prob3Feasible P x ∧ ∀ s t, Optimization.IsBinary (x.b s t) := by rfl

/-- Binary integrality penalty `∑_{s,t} (b_{s,t} - b_{s,t}²)` in `C4a` and `(prob5)` (Eq. (33)). -/
def binaryPenalty {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (x : LiftedAllocation ιA ιI ιS ιT) : ℝ :=
  ∑ s : ιS, ∑ t : Option ιT, (x.b s t - x.b s t ^ 2)

lemma binaryPenalty_def {ιA ιI ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (x : LiftedAllocation ιA ιI ιS ιT) :
    binaryPenalty x = ∑ s : ιS, ∑ t : Option ιT, (x.b s t - x.b s t ^ 2) := by rfl

/-- Penalized objective of `(prob5)` (Eq. (33)), defined via `Optimization.penalizedObj`. -/
noncomputable def prob5Obj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (x : LiftedAllocation ιA ιI ιS ιT) : ℝ :=
  PaperLib.Optimization.penalizedObj prob2Obj binaryPenalty χ x

lemma prob5Obj_def {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (x : LiftedAllocation ιA ιI ιS ιT) :
    prob5Obj χ x = prob2Obj x + χ * binaryPenalty x := by
  rw [prob5Obj, PaperLib.Optimization.penalizedObj_def]

/-- SCA majorizer objective `f(W_k, V, b_{s,t})` in `(prob6)` (Eq. (36)) centered at `bPrev`. -/
noncomputable def scaSurrogateObj {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (bPrev : ιS → Option ιT → ℝ) (x : LiftedAllocation ιA ιI ιS ιT) : ℝ :=
  prob2Obj x + χ * ∑ s : ιS, ∑ t : Option ιT,
    (x.b s t - 2 * x.b s t * bPrev s t + bPrev s t ^ 2)

lemma scaSurrogateObj_def {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (χ : ℝ) (bPrev : ιS → Option ιT → ℝ) (x : LiftedAllocation ιA ιI ιS ιT) :
    scaSurrogateObj χ bPrev x =
      prob2Obj x + χ * ∑ s : ιS, ∑ t : Option ιT,
        (x.b s t - 2 * x.b s t * bPrev s t + bPrev s t ^ 2) := by rfl

/-- Nonnegativity of `prob2Obj` on every `Prob3RelaxedFeasible` allocation. -/
theorem prob2Obj_nonneg {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob3RelaxedFeasible P x) : 0 ≤ prob2Obj x := by
  rw [prob2Obj_def]
  refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  have hW : ∀ k, (x.W_hat k s t p q).PosSemidef := fun k ↦ (hx.2.2.2.2.2.2.2.1 k s t p q).2.2.2
  have hV : (x.V_hat s t p q).PosSemidef := (hx.2.2.2.2.2.2.2.2 s t p q).2.2.2
  have hsum : ((∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q).PosSemidef := by
    refine Matrix.PosSemidef.add ?_ hV
    have haux : ∀ (S : Finset ιI), (∑ k ∈ S, x.W_hat k s t p q).PosSemidef := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons a s' ha ih =>
        rw [Finset.sum_cons]
        exact (hW a).add ih
    exact haux Finset.univ
  exact trace_re_nonneg_of_posSemidef hsum

/-! ## Section IV-B: Branch-and-Bound Boxes, Nodes, and Frontiers -/

/-- Search box `B` for BnB nodes: `none` denotes unfixed `[0, 1]`, `some false` fixes `0`, and
`some true` fixes `1`. -/
abbrev BnbBox (ιS ιT : Type*) := ιS × Option ιT → Option Bool

namespace BnbBox

/-- Root box leaving every mode-selection variable unfixed. -/
def root {ιS ιT : Type*} : BnbBox ιS ιT := fun _ ↦ none

lemma root_def {ιS ιT : Type*} : (root : BnbBox ιS ιT) = fun _ ↦ none := by rfl

@[simp] lemma root_apply {ιS ιT : Type*} (p : ιS × Option ιT) :
    (root : BnbBox ιS ιT) p = none := by rfl

/-- Finset of unfixed (`none`) coordinates in a BnB box `B`. -/
def freeVars {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (B : BnbBox ιS ιT) :
    Finset (ιS × Option ιT) :=
  Finset.univ.filter fun p ↦ B p = none

lemma freeVars_def {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (B : BnbBox ιS ιT) :
    B.freeVars = Finset.univ.filter fun p ↦ B p = none := by rfl

@[simp] lemma mem_freeVars_iff {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    (B : BnbBox ιS ιT) (p : ιS × Option ιT) : p ∈ B.freeVars ↔ B p = none := by
  simp [freeVars_def]

@[simp] lemma freeVars_root {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] :
    (root : BnbBox ιS ιT).freeVars = Finset.univ := by ext p; simp

/-- Number of remaining unfixed coordinates in a BnB box `B`. -/
def freeCount {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (B : BnbBox ιS ιT) : ℕ :=
  B.freeVars.card

lemma freeCount_def {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] (B : BnbBox ιS ιT) :
    B.freeCount = B.freeVars.card := by rfl

@[simp] lemma freeCount_root {ιS ιT : Type*} [Fintype ιS] [Fintype ιT] :
    (root : BnbBox ιS ιT).freeCount = Fintype.card ιS * (Fintype.card ιT + 1) := by
  rw [freeCount_def, freeVars_root, Finset.card_univ, Fintype.card_prod, Fintype.card_option]

/-- Box-admissibility predicate: `none` restricts `b s t ∈ [0, 1]`, `some false` fixes `b s t = 0`,
and `some true` fixes `b s t = 1`. -/
def Admits {ιS ιT : Type*} (B : BnbBox ιS ιT) (b : ιS → Option ιT → ℝ) : Prop :=
  ∀ p, match B p with
    | none => 0 ≤ b p.1 p.2 ∧ b p.1 p.2 ≤ 1
    | some false => b p.1 p.2 = 0
    | some true => b p.1 p.2 = 1

lemma admits_iff {ιS ιT : Type*} (B : BnbBox ιS ιT) (b : ιS → Option ιT → ℝ) :
    B.Admits b ↔ ∀ p, match B p with
      | none => 0 ≤ b p.1 p.2 ∧ b p.1 p.2 ≤ 1
      | some false => b p.1 p.2 = 0
      | some true => b p.1 p.2 = 1 := by rfl

/-- Fixing coordinate `idx` of box `B` to binary value `val` (constraint `C10` in Eq. (31)). -/
def fix {ιS ιT : Type*} [DecidableEq ιS] [DecidableEq ιT]
    (B : BnbBox ιS ιT) (idx : ιS × Option ιT) (val : Bool) : BnbBox ιS ιT :=
  Function.update B idx (some val)

lemma fix_def {ιS ιT : Type*} [DecidableEq ιS] [DecidableEq ιT]
    (B : BnbBox ιS ιT) (idx : ιS × Option ιT) (val : Bool) :
    B.fix idx val = Function.update B idx (some val) := by rfl

@[simp] lemma fix_apply {ιS ιT : Type*} [DecidableEq ιS] [DecidableEq ιT]
    (B : BnbBox ιS ιT) (idx p : ιS × Option ιT) (val : Bool) :
    B.fix idx val p = if p = idx then some val else B p := by rw [fix_def, Function.update_apply]

lemma Admits.bounds {ιS ιT : Type*} {B : BnbBox ιS ιT} {b : ιS → Option ιT → ℝ}
    (hB : B.Admits b) (s : ιS) (t : Option ιT) : 0 ≤ b s t ∧ b s t ≤ 1 := by
  have hp := hB (s, t)
  cases h : B (s, t) with
  | none => simpa [h] using hp
  | some v => cases v <;> simp only [h] at hp <;> exact ⟨by linarith, by linarith⟩

end BnbBox

/-- Node of the BnB search tree pairing a box `B` with a valid lower bound `lb`. -/
@[ext]
structure BnbNode (ιS ιT : Type*) where
  /-- Variable-fixing box `B` defining subproblem `(prob4)`. -/
  box : BnbBox ιS ιT
  /-- Valid lower bound `F_L` for all `(prob4)`-feasible allocations in `box`. -/
  lb : ℝ

/-- Frontier of the BnB algorithm storing active unexpanded nodes, the current best binary
feasible incumbent `incumbent`, and its upper bound `upperBound = incumbent.map prob2Obj`. -/
@[ext]
structure BnbFrontier (ιA ιI ιS ιT : Type*) where
  /-- Active unpruned frontier nodes of `T_BnB`. -/
  active : List (BnbNode ιS ιT)
  /-- Best `(prob2)`-feasible allocation found so far. -/
  incumbent : Option (LiftedAllocation ιA ιI ιS ιT)
  /-- Current upper bound `U = incumbent.map prob2Obj`. -/
  upperBound : Option ℝ

end Papers.arxiv_2104_03346
