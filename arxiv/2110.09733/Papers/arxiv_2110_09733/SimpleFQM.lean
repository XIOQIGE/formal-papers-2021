module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Papers.arxiv_2110_09733.DistinguishingGame
public import Papers.arxiv_2110_09733.FQMScheme
public import Papers.arxiv_2110_09733.GoodKeys
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple Construction of Franchised Quantum Money (Section 4)

This module formalizes the Simple FQM construction (`main.tex:326-396, 424-429, 491-504`):

* `SimpleSVK`, `extractSVK`, `advKeys`, and `simpleFQM (P : SimpleParams) : FQMScheme`.
* `simpleFQM_correct` (`main.tex:384-396`): exact acceptance probability `1` and trace distance `0`
  on the full support, yielding `(simpleFQM P).IsCorrect`.
* Quantum counterfeiting (`u` possibly entangled purported banknotes, `≥ 2` pass) and sabotage
  (`b₁ = 1 ∧ b₂ = 0`) security games `simpleH0WinProb`, `simpleH1WinProb`, `simpleSabH0WinProb`,
  `simpleSabH1WinProb`, together with `simpleSabH1WinProb_eq_zero` (`main.tex:498-502`).
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto
open scoped BigOperators NNReal ENNReal

/-! ### Simple FQM verification keys and scheme construction -/

/-- Secret verification key `svk_id = (I_id, J_id, {v_i}_{i ∈ I_id}, {w_j}_{j ∈ J_id})` in the
Simple FQM construction (`main.tex:361`). -/
@[ext]
structure SimpleSVK (n : ℕ) where
  /-- Pool indices for `V_id ≤ A`. -/
  I : Finset (Fin (n / 2))
  /-- Pool indices for `W_id ≤ A⊥`. -/
  J : Finset (Fin (n / 2))
  /-- Vectors `v_i` revealed for `i ∈ I`. -/
  vMap : Fin (n / 2) → Option (Vec n)
  /-- Vectors `w_j` revealed for `j ∈ J`. -/
  wMap : Fin (n / 2) → Option (Vec n)
  deriving DecidableEq

/-- Subspace `V := span({v_i}_{i ∈ I})` decoded from a `SimpleSVK` (`main.tex:374`). -/
def svkSubspaceV {n : ℕ} (svk : SimpleSVK n) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) {x : Vec n | ∃ i ∈ svk.I, svk.vMap i = some x}

/-- Subspace `W := span({w_j}_{j ∈ J})` decoded from a `SimpleSVK` (`main.tex:374`). -/
def svkSubspaceW {n : ℕ} (svk : SimpleSVK n) : SubspaceZ2 n :=
  Submodule.span (ZMod 2) {x : Vec n | ∃ j ∈ svk.J, svk.wMap j = some x}

/-- Extract user `id`'s secret verification key `svk_id` from `msk` (`main.tex:361`). -/
def extractSVK {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) : SimpleSVK n where
  I := userIdxI msk id
  J := userIdxJ msk id
  vMap i := if i ∈ userIdxI msk id then some (msk.v i) else none
  wMap j := if j ∈ userIdxJ msk id then some (msk.w j) else none

theorem extractSVK_I {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    (extractSVK msk id).I = userIdxI msk id := by rfl

theorem extractSVK_J {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    (extractSVK msk id).J = userIdxJ msk id := by rfl

theorem extractSVK_vMap {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) (i : Fin (n / 2)) :
    (extractSVK msk id).vMap i = if i ∈ userIdxI msk id then some (msk.v i) else none := by rfl

theorem extractSVK_wMap {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) (j : Fin (n / 2)) :
    (extractSVK msk id).wMap j = if j ∈ userIdxJ msk id then some (msk.w j) else none := by rfl

theorem svkSubspaceV_extractSVK {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    svkSubspaceV (extractSVK msk id) = userSubspaceV msk id := by
  rw [svkSubspaceV, userSubspaceV_eq]
  congr 1
  ext x
  simp only [extractSVK, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, userIdxI_eq]
  constructor
  · rintro ⟨i, hi, hsome⟩
    simp only [hi, ↓reduceIte, Option.some.injEq] at hsome
    exact ⟨i, hi, hsome⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩

theorem svkSubspaceW_extractSVK {N n t : ℕ} (msk : SimpleMSK N n t) (id : Fin N) :
    svkSubspaceW (extractSVK msk id) = userSubspaceW msk id := by
  rw [svkSubspaceW, userSubspaceW_eq]
  congr 1
  ext x
  simp only [extractSVK, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, userIdxJ_eq]
  constructor
  · rintro ⟨j, hj, hsome⟩
    simp only [hj, ↓reduceIte, Option.some.injEq] at hsome
    exact ⟨j, hj, hsome⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simp [hj]⟩

/-- The `C` corrupted verification keys `svk_{N-C}, …, svk_{N-1}` given to the adversary
(`main.tex:292, 407`). -/
def advKeys {N n t : ℕ} (C : ℕ) (hCN : C ≤ N) (msk : SimpleMSK N n t) :
    Fin C → SimpleSVK n :=
  fun k => extractSVK msk ⟨N - C + k.1, by omega⟩

theorem advKeys_apply {N n t : ℕ} (C : ℕ) (hCN : C ≤ N) (msk : SimpleMSK N n t) (k : Fin C) :
    advKeys C hCN msk k = extractSVK msk ⟨N - C + k.1, by omega⟩ := by rfl

theorem advKeys_applyMatrix {N n t C : ℕ} (hCN : C ≤ N) (msk : SimpleMSK N n t)
    (M : stabilizerGroup msk.A) :
    advKeys C hCN (applyMatrix C msk M) = advKeys C hCN msk := by
  funext k
  apply SimpleSVK.ext
  · exact userIdxI_applyMatrix C msk M ⟨N - C + k.1, by omega⟩
  · exact userIdxJ_applyMatrix C msk M ⟨N - C + k.1, by omega⟩
  · funext i
    simp only [advKeys, extractSVK, userIdxI_applyMatrix, applyMatrix_v]
    split_ifs with hi hmem
    · rfl
    · exfalso; apply hmem
      rw [mem_advIdxI_iff]
      exact ⟨⟨N - C + k.1, by omega⟩, by dsimp; omega, hi⟩
    · rfl
  · funext j
    simp only [advKeys, extractSVK, userIdxJ_applyMatrix, applyMatrix_w]
    split_ifs with hj hmem
    · rfl
    · exfalso; apply hmem
      rw [mem_advIdxJ_iff]
      exact ⟨⟨N - C + k.1, by omega⟩, by dsimp; omega, hj⟩
    · rfl

/-- The Simple FQM construction (`main.tex:344-380`) packaged as an `FQMScheme`. -/
@[expose] noncomputable def simpleFQM (P : SimpleParams) : FQMScheme where
  MSK lam N := SimpleMSK N (2 * P.m lam) (P.t lam)
  SVK lam _ := SimpleSVK (2 * P.m lam)
  NoteBasis lam := Vec (2 * P.m lam)
  VerOutcome _ := Bool × Bool
  verAccept _ b := b.1 && b.2
  setup lam N := simpleSetupPMF N (2 * P.m lam) (P.t lam) (by have := P.m_pos lam; omega)
  franchise _ _ msk id := PMF.pure (extractSVK msk id)
  mint _ _ msk := PMF.pure (subspaceState msk.A)
  mint_norm _ _ msk ψ hψ := by
    rw [PMF.mem_support_pure_iff] at hψ
    rw [hψ, norm_subspaceState]
  verOp _ _ svk b := verBranch (svkSubspaceV svk) (svkSubspaceW svk) b.1 b.2
  verOp_complete _ _ svk ψ := sum_norm_sq_verBranch (svkSubspaceV svk) (svkSubspaceW svk) ψ

/-- **Correctness of the Simple FQM construction** (`main.tex:384-396`): for every valid banknote
`|A⟩` and every verification key `svk_id`, `Ver(svk_id, |A⟩)` accepts with probability `1` and
leaves `|A⟩` at trace distance `0`. -/
theorem simpleFQM_correct (P : SimpleParams) : (simpleFQM P).IsCorrect := by
  have hacc : ∀ (lam N : ℕ) (id : Fin N) (msk : SimpleMSK N (2 * P.m lam) (P.t lam)),
      (∑ ω : Bool × Bool with (ω.1 && ω.2) = true,
        ‖verBranch (svkSubspaceV (extractSVK msk id))
          (svkSubspaceW (extractSVK msk id)) ω.1 ω.2 (subspaceState msk.A)‖ ^ 2) = 1 := by
    intro lam N id msk
    have hfilt : (Finset.univ.filter fun ω : Bool × Bool => (ω.1 && ω.2) = true) =
        {(true, true)} := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    rw [hfilt, sum_singleton, svkSubspaceV_extractSVK, svkSubspaceW_extractSVK,
      ← verAcceptOp_eq_verBranch,
      verAcceptOp_subspaceState_of_le (userSubspaceV_le msk id) (userSubspaceW_le msk id),
      norm_subspaceState, one_pow]
  have htd : ∀ (lam N : ℕ) (id : Fin N) (msk : SimpleMSK N (2 * P.m lam) (P.t lam)),
      traceDistance (pureState (subspaceState msk.A))
        (∑ ω : Bool × Bool,
          pureState (verBranch (svkSubspaceV (extractSVK msk id))
            (svkSubspaceW (extractSVK msk id)) ω.1 ω.2 (subspaceState msk.A))) = 0 := by
    intro lam N id msk
    have hsum : (∑ ω : Bool × Bool,
        pureState (verBranch (svkSubspaceV (extractSVK msk id))
          (svkSubspaceW (extractSVK msk id)) ω.1 ω.2 (subspaceState msk.A))) =
        pureState (subspaceState msk.A) := by
      rw [sum_eq_single (true, true)]
      · rw [svkSubspaceV_extractSVK, svkSubspaceW_extractSVK, ← verAcceptOp_eq_verBranch,
          verAcceptOp_subspaceState_of_le (userSubspaceV_le msk id) (userSubspaceW_le msk id)]
      · intro ω _ hne
        rw [svkSubspaceV_extractSVK, svkSubspaceW_extractSVK,
          verBranch_subspaceState_eq_zero_of_ne (userSubspaceV_le msk id)
            (userSubspaceW_le msk id) hne]
        ext i j; simp [pureState_apply]
      · intro h; exact absurd (mem_univ _) h
    rw [hsum, traceDistance_self]
  refine FQMScheme.isCorrect_of_perfect (simpleFQM P) ?_ ?_
  · intro lam N id msk _ svk hsvk ψ hψ
    have hsvk' : svk = extractSVK msk id := by
      have h : svk ∈ (PMF.pure (extractSVK msk id)).support := hsvk
      rw [PMF.support_pure] at h; exact Set.mem_singleton_iff.mp h
    have hψ' : ψ = subspaceState msk.A := by
      have h : ψ ∈ (PMF.pure (subspaceState msk.A)).support := hψ
      rw [PMF.support_pure] at h; exact Set.mem_singleton_iff.mp h
    rw [FQMScheme.verAcceptProb_eq, hsvk', hψ']
    exact hacc lam N id msk
  · intro lam N id msk _ svk hsvk ψ hψ
    have hsvk' : svk = extractSVK msk id := by
      have h : svk ∈ (PMF.pure (extractSVK msk id)).support := hsvk
      rw [PMF.support_pure] at h; exact Set.mem_singleton_iff.mp h
    have hψ' : ψ = subspaceState msk.A := by
      have h : ψ ∈ (PMF.pure (subspaceState msk.A)).support := hψ
      rw [PMF.support_pure] at h; exact Set.mem_singleton_iff.mp h
    rw [FQMScheme.verPostDensity_eq, hsvk', hψ']
    exact htd lam N id msk

/-! ### Full-verification multi-banknote operator and `h0`/`h1` security games -/

/-- Full-verification `u`-banknote branch operator applying `verBranch A A⊥ (ω k).1 (ω k).2` to
slot `k` for `k = 0, …, k' - 1`. -/
noncomputable def fullVerMultiOpAux {n u : ℕ} {W : Type*}
    (A : SubspaceZ2 n) (ω : Fin u → Bool × Bool) :
    ∀ k : ℕ, k ≤ u →
      EuclideanSpace ℂ ((Fin u → Vec n) × W) →ₗ[ℂ] EuclideanSpace ℂ ((Fin u → Vec n) × W)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    FQMScheme.liftSlotLin ⟨k, hk⟩ (verBranch A (orthComplement A) (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2) ∘ₗ
      fullVerMultiOpAux A ω k (Nat.le_of_succ_le hk)

theorem fullVerMultiOpAux_zero {n u : ℕ} {W : Type*}
    (A : SubspaceZ2 n) (ω : Fin u → Bool × Bool) :
    fullVerMultiOpAux (W := W) A ω 0 (Nat.zero_le u) = LinearMap.id := by rfl

theorem fullVerMultiOpAux_succ {n u : ℕ} {W : Type*}
    (A : SubspaceZ2 n) (ω : Fin u → Bool × Bool) (k : ℕ) (hk : k + 1 ≤ u) :
    fullVerMultiOpAux (W := W) A ω (k + 1) hk =
      FQMScheme.liftSlotLin ⟨k, hk⟩ (verBranch A (orthComplement A) (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2) ∘ₗ
        fullVerMultiOpAux A ω k (Nat.le_of_succ_le hk) := by rfl

/-- Full-verification `u`-banknote branch operator on `(Fin u → Vec n) × W`. -/
noncomputable def fullVerMultiOp {n u : ℕ} {W : Type*}
    (A : SubspaceZ2 n) (ω : Fin u → Bool × Bool) :
    EuclideanSpace ℂ ((Fin u → Vec n) × W) →ₗ[ℂ] EuclideanSpace ℂ ((Fin u → Vec n) × W) :=
  fullVerMultiOpAux A ω u le_rfl

theorem fullVerMultiOp_eq {n u : ℕ} {W : Type*}
    (A : SubspaceZ2 n) (ω : Fin u → Bool × Bool) :
    fullVerMultiOp (W := W) A ω = fullVerMultiOpAux A ω u le_rfl := by rfl

/-- Probability that at least `2` of the `u` possibly entangled banknotes in `Φ` pass full
verification (`verBranch A A⊥`). -/
noncomputable def fullMultiAcceptProb {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) : ℝ :=
  ∑ ω : Fin u → Bool × Bool with
      2 ≤ #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true),
    ‖fullVerMultiOp A ω Φ‖ ^ 2

theorem fullMultiAcceptProb_eq {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) :
    fullMultiAcceptProb A Φ =
      ∑ ω : Fin u → Bool × Bool with
          2 ≤ #(Finset.univ.filter fun k : Fin u => ((ω k).1 && (ω k).2) = true),
        ‖fullVerMultiOp A ω Φ‖ ^ 2 := by rfl

theorem fullMultiAcceptProb_nonneg {n u : ℕ} {W : Type*} [Fintype W]
    (A : SubspaceZ2 n) (Φ : EuclideanSpace ℂ ((Fin u → Vec n) × W)) :
    0 ≤ fullMultiAcceptProb A Φ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- State space of a `T`-query Simple FQM counterfeiting adversary producing `u` purported
banknotes and workspace `W₀`. -/
abbrev SimpleCounterfeitState (N C m u : ℕ) (W₀ : Type*) :=
  ValueState (DistQuery N C (2 * m)) Bool ((Fin u → Vec (2 * m)) × W₀)

/-- Reassociate `SimpleCounterfeitState` to `((Fin u → Vec (2 * m)) × (DistQuery × Bool × W₀))`. -/
noncomputable def reassocMultiState {N C m u : ℕ} {W₀ : Type*} [Fintype W₀] :
    SimpleCounterfeitState N C m u W₀ ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin u → Vec (2 * m)) × (DistQuery N C (2 * m) × Bool × W₀)) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, p.2.2.1, p.1, p.2.2.2)
  invFun φ := WithLp.toLp 2 fun q => φ.ofLp (q.2.2.1, q.1, q.2.1, q.2.2.2)
  left_inv ψ := by ext ⟨q, v, f, w⟩; rfl
  right_inv φ := by ext ⟨f, q, v, w⟩; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : ((Fin u → Vec (2 * m)) × (DistQuery N C (2 * m) × Bool × W₀)) ≃
        (DistQuery N C (2 * m) × Bool × (Fin u → Vec (2 * m)) × W₀) :=
      { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
        invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reassocMultiState_apply {N C m u : ℕ} {W₀ : Type*} [Fintype W₀]
    (ψ : SimpleCounterfeitState N C m u W₀) (f : Fin u → Vec (2 * m))
    (q : DistQuery N C (2 * m)) (v : Bool) (w : W₀) :
    (reassocMultiState ψ).ofLp (f, q, v, w) = ψ.ofLp (q, v, f, w) := by
  rfl

/-- Reassociate a single-banknote sabotage adversary state `ValueState ι Bool (Vec n × W₀)` into
`Vec n × (ι × Bool × W₀)`. -/
noncomputable def reassocSingleState {ι W₀ : Type*} {n : ℕ} [Fintype ι] [Fintype W₀] :
    ValueState ι Bool (Vec n × W₀) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Vec n × (ι × Bool × W₀)) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, p.2.2.1, p.1, p.2.2.2)
  invFun φ := WithLp.toLp 2 fun q => φ.ofLp (q.2.2.1, q.1, q.2.1, q.2.2.2)
  left_inv ψ := by ext ⟨q, v, x, w⟩; rfl
  right_inv φ := by ext ⟨x, q, v, w⟩; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Vec n × (ι × Bool × W₀)) ≃ (ι × Bool × Vec n × W₀) :=
      { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
        invFun := fun q => (q.2.2.1, q.1, q.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reassocSingleState_apply {ι W₀ : Type*} {n : ℕ} [Fintype ι] [Fintype W₀]
    (ψ : ValueState ι Bool (Vec n × W₀)) (x : Vec n) (q : ι) (v : Bool) (w : W₀) :
    (reassocSingleState ψ).ofLp (x, q, v, w) = ψ.ofLp (q, v, x, w) := by
  rfl

/-- A quantum counterfeiting adversary against the Simple FQM construction (`m = 1` banknote,
`u(λ)` possibly entangled challenge banknotes, `T(λ)` verification-oracle queries, receiving the
`C(λ)` corrupted verification keys `advKeys` and `1` valid banknote `|A⟩`). -/
structure SimpleCounterfeitAdv (P : SimpleParams) where
  /-- Number of purported challenge banknotes `u(λ)`. -/
  u : ℕ → ℕ
  /-- Number of quantum verification-oracle queries `T(λ)`. -/
  T : ℕ → ℕ
  u_poly : Cslib.PolynomiallyBounded u
  T_poly : Cslib.PolynomiallyBounded T
  /-- Auxiliary workspace register type. -/
  W₀ : ℕ → Type
  /-- Finiteness of the workspace register. -/
  [instFintypeW : ∀ lam, Fintype (W₀ lam)]
  /-- Adversary's step unitaries depending only on the `C(λ)` corrupted verification keys. -/
  U : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → ℕ →
    SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) (u lam) (W₀ lam) →ₗᵢ[ℂ]
    SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) (u lam) (W₀ lam)
  /-- Adversary's initial-state embedding of `|A⟩`, depending only on the corrupted keys. -/
  E : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
    EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗᵢ[ℂ]
    SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) (u lam) (W₀ lam)
  /-- Honest target verifier indices chosen for the `u(λ)` challenge banknotes. -/
  ids : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
    Fin (u lam) → Fin (P.N lam - P.C lam)

instance {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ) : Fintype (A.W₀ lam) :=
  A.instFintypeW lam

/-- Counterfeiting win probability in **`h0`** (franchised verifiers, `main.tex:426`) for fixed
`msk`. -/
noncomputable def simpleH0WinProb {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) : ℝ :=
  let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFran (P.C lam) msk) (A.T lam)
  (simpleFQM P).counterfeitWinProb lam (P.N lam) 1 (A.u lam)
    (fun k => extractSVK msk ⟨(A.ids lam keys k).1, by
      have := (A.ids lam keys k).isLt; omega⟩)
    (reassocMultiState Φ)

/-- Sequential `u`-banknote `verBranch` operator for verifier-indexed subspaces `V, W`. -/
noncomputable def branchMultiOpAux {N C m u : ℕ} {W₀ : Type*}
    (ids : Fin u → Fin (N - C)) (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (ω : Fin u → Bool × Bool) :
    ∀ k : ℕ, k ≤ u →
      EuclideanSpace ℂ ((Fin u → Vec (2 * m)) × (DistQuery N C (2 * m) × Bool × W₀)) →ₗ[ℂ]
      EuclideanSpace ℂ ((Fin u → Vec (2 * m)) × (DistQuery N C (2 * m) × Bool × W₀))
  | 0, _ => LinearMap.id
  | k + 1, hk =>
    FQMScheme.liftSlotLin ⟨k, hk⟩
      (verBranch (V (ids ⟨k, hk⟩)) (W (ids ⟨k, hk⟩)) (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2) ∘ₗ
      branchMultiOpAux ids V W ω k (Nat.le_of_succ_le hk)

theorem branchMultiOpAux_zero {N C m u : ℕ} {W₀ : Type*}
    (ids : Fin u → Fin (N - C)) (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (ω : Fin u → Bool × Bool) :
    branchMultiOpAux (W₀ := W₀) ids V W ω 0 (Nat.zero_le u) = LinearMap.id := by rfl

theorem branchMultiOpAux_succ {N C m u : ℕ} {W₀ : Type*}
    (ids : Fin u → Fin (N - C)) (V W : Fin (N - C) → SubspaceZ2 (2 * m))
    (ω : Fin u → Bool × Bool) (k : ℕ) (hk : k + 1 ≤ u) :
    branchMultiOpAux (W₀ := W₀) ids V W ω (k + 1) hk =
      FQMScheme.liftSlotLin ⟨k, hk⟩
        (verBranch (V (ids ⟨k, hk⟩)) (W (ids ⟨k, hk⟩)) (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2) ∘ₗ
        branchMultiOpAux ids V W ω k (Nat.le_of_succ_le hk) := by rfl

theorem simpleH0WinProb_eq {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    simpleH0WinProb A lam msk =
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
        (oFran (P.C lam) msk) (A.T lam)
      ∑ ω : Fin (A.u lam) → Bool × Bool with
          2 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) => ((ω k).1 && (ω k).2) = true),
        ‖branchMultiOpAux (A.ids lam keys)
          (fun id => userSubspaceV msk ⟨id.1, by have := id.isLt; omega⟩)
          (fun id => userSubspaceW msk ⟨id.1, by have := id.isLt; omega⟩)
          ω (A.u lam) le_rfl (reassocMultiState Φ)‖ ^ 2 := by
  unfold simpleH0WinProb
  dsimp only
  set keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  set Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFran (P.C lam) msk) (A.T lam)
  let svks : Fin (A.u lam) → SimpleSVK (2 * P.m lam) := fun j =>
    extractSVK msk ⟨(A.ids lam keys j).1, by have := (A.ids lam keys j).isLt; omega⟩
  trans (∑ ω : Fin (A.u lam) → Bool × Bool with
      2 ≤ #(Finset.univ.filter fun k : Fin (A.u lam) => ((ω k).1 && (ω k).2) = true),
    ‖(simpleFQM P).verMultiOp lam (P.N lam) (A.u lam) svks ω (reassocMultiState Φ)‖ ^ 2)
  · exact FQMScheme.counterfeitWinProb_eq (simpleFQM P) lam (P.N lam) 1 (A.u lam) svks _
  refine sum_congr rfl fun ω _ => ?_
  have hop : ∀ k (hk : k ≤ A.u lam),
      (simpleFQM P).verMultiOpAux lam (P.N lam) (A.u lam)
        (W := DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × A.W₀ lam) svks ω k hk =
      branchMultiOpAux (W₀ := A.W₀ lam) (A.ids lam keys)
        (fun id => userSubspaceV msk ⟨id.1, by have := id.isLt; omega⟩)
        (fun id => userSubspaceW msk ⟨id.1, by have := id.isLt; omega⟩) ω k hk := by
    intro k hk
    induction k with
    | zero => exact FQMScheme.verMultiOpAux_zero (simpleFQM P) _ _ _ svks _
    | succ k ih =>
      trans (FQMScheme.liftSlotLin ⟨k, hk⟩
          (verBranch (svkSubspaceV (svks ⟨k, hk⟩)) (svkSubspaceW (svks ⟨k, hk⟩))
            (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2) ∘ₗ
        (simpleFQM P).verMultiOpAux lam (P.N lam) (A.u lam)
          (W := DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × A.W₀ lam)
          svks ω k (Nat.le_of_succ_le hk))
      · exact FQMScheme.verMultiOpAux_succ (simpleFQM P) _ _ _ svks _ k hk
      · rw [ih (Nat.le_of_succ_le hk)]
        simp only [svks, svkSubspaceV_extractSVK, svkSubspaceW_extractSVK]
        rfl
  have htop : (simpleFQM P).verMultiOp lam (P.N lam) (A.u lam)
      (W := DistQuery (P.N lam) (P.C lam) (2 * P.m lam) × Bool × A.W₀ lam) svks ω =
      branchMultiOpAux (W₀ := A.W₀ lam) (A.ids lam keys)
        (fun id => userSubspaceV msk ⟨id.1, by have := id.isLt; omega⟩)
        (fun id => userSubspaceW msk ⟨id.1, by have := id.isLt; omega⟩) ω (A.u lam) le_rfl :=
    (FQMScheme.verMultiOp_eq (simpleFQM P) _ _ _ svks _).trans (hop (A.u lam) le_rfl)
  rw [htop]
  rfl

/-- Counterfeiting win probability in **`h1`** (full verifiers `O_Full[A]`, `main.tex:427`) for
fixed `msk`. -/
noncomputable def simpleH1WinProb {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) : ℝ :=
  let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFull msk.A) (A.T lam)
  fullMultiAcceptProb msk.A (reassocMultiState Φ)

theorem simpleH1WinProb_eq {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    simpleH1WinProb A lam msk =
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
        (oFull msk.A) (A.T lam)
      fullMultiAcceptProb msk.A (reassocMultiState Φ) := by rfl

/-- Expected counterfeiting win probability in `h0` over `msk ← simpleSetupPMF`. -/
noncomputable def simpleH0ExpectedWin {P : SimpleParams} (A : SimpleCounterfeitAdv P)
    (lam : ℕ) : ℝ :=
  ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
    (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
      (by have := P.m_pos lam; omega) msk).toReal * simpleH0WinProb A lam msk

theorem simpleH0ExpectedWin_eq {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ) :
    simpleH0ExpectedWin A lam =
      ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
          (by have := P.m_pos lam; omega) msk).toReal * simpleH0WinProb A lam msk := by rfl

/-- Expected counterfeiting win probability in `h1` over `msk ← simpleSetupPMF`. -/
noncomputable def simpleH1ExpectedWin {P : SimpleParams} (A : SimpleCounterfeitAdv P)
    (lam : ℕ) : ℝ :=
  ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
    (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
      (by have := P.m_pos lam; omega) msk).toReal * simpleH1WinProb A lam msk

theorem simpleH1ExpectedWin_eq {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ) :
    simpleH1ExpectedWin A lam =
      ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
          (by have := P.m_pos lam; omega) msk).toReal * simpleH1WinProb A lam msk := by rfl

theorem simpleH0ExpectedWin_nonneg {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ) :
    0 ≤ simpleH0ExpectedWin A lam := by
  refine tsum_nonneg fun msk => mul_nonneg ENNReal.toReal_nonneg ?_
  exact FQMScheme.counterfeitWinProb_nonneg _ _ _ _ _ _ _

theorem simpleH1ExpectedWin_nonneg {P : SimpleParams} (A : SimpleCounterfeitAdv P) (lam : ℕ) :
    0 ≤ simpleH1ExpectedWin A lam := by
  refine tsum_nonneg fun msk => mul_nonneg ENNReal.toReal_nonneg ?_
  exact fullMultiAcceptProb_nonneg _ _

/-- A quantum sabotage adversary against the Simple FQM construction
(`main.tex:310-324, 491-504`). -/
structure SimpleSabotageAdv (P : SimpleParams) where
  /-- Number of quantum verification-oracle queries `T(λ)`. -/
  T : ℕ → ℕ
  T_poly : Cslib.PolynomiallyBounded T
  /-- Auxiliary workspace register type. -/
  W₀ : ℕ → Type
  /-- Finiteness of the workspace register. -/
  [instFintypeW : ∀ lam, Fintype (W₀ lam)]
  /-- Adversary's step unitaries depending only on the `C(λ)` corrupted verification keys. -/
  U : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → ℕ →
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (Vec (2 * P.m lam) × W₀ lam) →ₗᵢ[ℂ]
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (Vec (2 * P.m lam) × W₀ lam)
  /-- Adversary's initial-state embedding of `|A⟩`, depending only on the corrupted keys. -/
  E : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
    EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗᵢ[ℂ]
    ValueState (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)) Bool
      (Vec (2 * P.m lam) × W₀ lam)
  /-- First honest target verifier `id₁` for the sabotage challenge. -/
  id₁ : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → Fin (P.N lam - P.C lam)
  /-- Second honest target verifier `id₂` for the sabotage challenge. -/
  id₂ : ∀ lam, (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → Fin (P.N lam - P.C lam)

instance {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ) : Fintype (A.W₀ lam) :=
  A.instFintypeW lam

/-- Sabotage win probability in `h0` (franchised verifiers) for fixed `msk`. -/
noncomputable def simpleSabH0WinProb {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) : ℝ :=
  let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFran (P.C lam) msk) (A.T lam)
  (simpleFQM P).sabotageWinProb lam (P.N lam)
    (extractSVK msk ⟨(A.id₁ lam keys).1, by have := (A.id₁ lam keys).isLt; omega⟩)
    (extractSVK msk ⟨(A.id₂ lam keys).1, by have := (A.id₂ lam keys).isLt; omega⟩)
    (reassocSingleState Φ)

theorem simpleSabH0WinProb_eq {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    simpleSabH0WinProb A lam msk =
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
        (oFran (P.C lam) msk) (A.T lam)
      ∑ ω₁ : Bool × Bool with (ω₁.1 && ω₁.2) = true,
        ∑ ω₂ : Bool × Bool with (ω₂.1 && ω₂.2) = false,
          ‖FQMScheme.liftLeftLin
            (verBranch (userSubspaceV msk ⟨(A.id₂ lam keys).1, by
                have := (A.id₂ lam keys).isLt; omega⟩)
              (userSubspaceW msk ⟨(A.id₂ lam keys).1, by
                have := (A.id₂ lam keys).isLt; omega⟩) ω₂.1 ω₂.2)
            (FQMScheme.liftLeftLin
              (verBranch (userSubspaceV msk ⟨(A.id₁ lam keys).1, by
                  have := (A.id₁ lam keys).isLt; omega⟩)
                (userSubspaceW msk ⟨(A.id₁ lam keys).1, by
                  have := (A.id₁ lam keys).isLt; omega⟩) ω₁.1 ω₁.2)
              (reassocSingleState Φ))‖ ^ 2 := by
  unfold simpleSabH0WinProb
  dsimp only
  set keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  set Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFran (P.C lam) msk) (A.T lam)
  let svk₁ : SimpleSVK (2 * P.m lam) :=
    extractSVK msk ⟨(A.id₁ lam keys).1, by have := (A.id₁ lam keys).isLt; omega⟩
  let svk₂ : SimpleSVK (2 * P.m lam) :=
    extractSVK msk ⟨(A.id₂ lam keys).1, by have := (A.id₂ lam keys).isLt; omega⟩
  trans (∑ ω₁ : Bool × Bool with (ω₁.1 && ω₁.2) = true,
      ∑ ω₂ : Bool × Bool with (ω₂.1 && ω₂.2) = false,
        ‖FQMScheme.liftLeftLin (verBranch (svkSubspaceV svk₂) (svkSubspaceW svk₂) ω₂.1 ω₂.2)
          (FQMScheme.liftLeftLin (verBranch (svkSubspaceV svk₁) (svkSubspaceW svk₁) ω₁.1 ω₁.2)
            (reassocSingleState Φ))‖ ^ 2)
  · exact FQMScheme.sabotageWinProb_eq (simpleFQM P) lam (P.N lam) svk₁ svk₂ _
  · simp only [svk₁, svk₂, svkSubspaceV_extractSVK, svkSubspaceW_extractSVK]
    rfl

/-- Sabotage win probability in `h1` (full verifiers `verBranch A A⊥`) for fixed `msk`. -/
noncomputable def simpleSabH1WinProb {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) : ℝ :=
  let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
  let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
    (oFull msk.A) (A.T lam)
  ∑ b₂ : Bool × Bool with (b₂.1 && b₂.2) = false,
    ‖FQMScheme.liftLeftLin (verBranch msk.A (orthComplement msk.A) b₂.1 b₂.2)
      (FQMScheme.liftLeftLin (verAcceptOp msk.A (orthComplement msk.A))
        (reassocSingleState Φ))‖ ^ 2

theorem simpleSabH1WinProb_eq {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    simpleSabH1WinProb A lam msk =
      let keys := advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk
      let Φ := runValue phaseStep (A.U lam keys) (A.E lam keys (subspaceState msk.A))
        (oFull msk.A) (A.T lam)
      ∑ b₂ : Bool × Bool with (b₂.1 && b₂.2) = false,
        ‖FQMScheme.liftLeftLin (verBranch msk.A (orthComplement msk.A) b₂.1 b₂.2)
          (FQMScheme.liftLeftLin (verAcceptOp msk.A (orthComplement msk.A))
            (reassocSingleState Φ))‖ ^ 2 := by rfl

/-- Expected sabotage win probability in `h0` over `msk ← simpleSetupPMF`. -/
noncomputable def simpleSabH0ExpectedWin {P : SimpleParams} (A : SimpleSabotageAdv P)
    (lam : ℕ) : ℝ :=
  ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
    (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
      (by have := P.m_pos lam; omega) msk).toReal * simpleSabH0WinProb A lam msk

theorem simpleSabH0ExpectedWin_eq {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ) :
    simpleSabH0ExpectedWin A lam =
      ∑' msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam),
        (simpleSetupPMF (P.N lam) (2 * P.m lam) (P.t lam)
          (by have := P.m_pos lam; omega) msk).toReal * simpleSabH0WinProb A lam msk := by rfl

theorem simpleSabH0ExpectedWin_nonneg {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ) :
    0 ≤ simpleSabH0ExpectedWin A lam := by
  refine tsum_nonneg fun msk => mul_nonneg ENNReal.toReal_nonneg ?_
  exact FQMScheme.sabotageWinProb_nonneg _ _ _ _ _ _

/-- Zero sabotage in `h1` (`main.tex:498-502`): by [AC12, Lemma 21] (`ac12_lemma21_no_sabotage`),
if full verification accepts a purported banknote, a second full verification accepts with zero
rejection probability. -/
theorem simpleSabH1WinProb_eq_zero {P : SimpleParams} (A : SimpleSabotageAdv P) (lam : ℕ)
    (msk : SimpleMSK (P.N lam) (2 * P.m lam) (P.t lam)) :
    simpleSabH1WinProb A lam msk = 0 := by
  unfold simpleSabH1WinProb
  refine sum_eq_zero fun b₂ hb₂ => ?_
  have hne : b₂ ≠ (true, true) := by
    intro heq
    have hmem := (mem_filter.mp hb₂).2
    simp [heq] at hmem
  have hzero : FQMScheme.liftLeftLin (verBranch msk.A (orthComplement msk.A) b₂.1 b₂.2)
      (FQMScheme.liftLeftLin (verAcceptOp msk.A (orthComplement msk.A))
        (reassocSingleState (runValue phaseStep
          (A.U lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
          (A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A))
          (oFull msk.A) (A.T lam)))) = 0 := by
    ext ⟨x, w⟩
    rw [FQMScheme.liftLeftLin_apply]
    have hvec : (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
        (FQMScheme.liftLeftLin (verAcceptOp msk.A (orthComplement msk.A))
          (reassocSingleState (runValue phaseStep
            (A.U lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
            (A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A))
            (oFull msk.A) (A.T lam)))).ofLp (y, w)) =
        verAcceptOp msk.A (orthComplement msk.A)
          (WithLp.toLp 2 fun y : Vec (2 * P.m lam) =>
            (reassocSingleState (runValue phaseStep
              (A.U lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk))
              (A.E lam (advKeys (P.C lam) (le_of_lt (P.C_lt_N lam)) msk) (subspaceState msk.A))
              (oFull msk.A) (A.T lam))).ofLp (y, w)) := by
      ext y; exact FQMScheme.liftLeftLin_apply _ _ y w
    rw [hvec, ac12_lemma21_no_sabotage msk.A _ (by rcases b₂ with ⟨b₂₁, b₂₂⟩; exact hne)]
    rfl
  rw [hzero, norm_zero, zero_pow two_ne_zero]

end Papers.arxiv_2110_09733
