module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_02525.Defs
public import Papers.arxiv_2102_02525.ModuloQuantizer
public import Papers.arxiv_2102_02525.RotationSubsampling
public import Papers.arxiv_2102_02525.Algorithms
public import Papers.arxiv_2102_02525.AnalyticBounds
public import Papers.arxiv_2102_02525.WynerZivProtocol

/-!
# Chain Quantizers and Bit-Packed Chain SMP Protocols

Formalization of the chain threshold parameters, recursive unsubsampled rotated modulo chain
quantizer (`chainMR`), recursive subsampled chain quantizer (`chainPro`) parameterized by scaling
`c` (covering both the unscaled `c = 1` formula of Eq. (9) and the rescaled `c = μ⁻¹` formula of
Appendix A), prefix-closed chain families, and bit-packed $r$-bit SMP protocols from Liang and Wu
(`arXiv:2102.02525v1`, Section IV-A).
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

/-! ### Chain Parameters and Reversed Chain Weights -/

/-- Side-information rotated coordinate threshold
$\Delta'_i = \sqrt{6 (\Delta_i^2 / d') \ln \sqrt{n}}$. -/
noncomputable def chainSideParam (n d' : ℕ) (Δi : ℝ) : ℝ :=
  Real.sqrt (6 * (Δi ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))

/-- Unfolding lemma for `chainSideParam`. -/
theorem chainSideParam_def (n d' : ℕ) (Δi : ℝ) :
    chainSideParam n d' Δi =
      Real.sqrt (6 * (Δi ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n)) := by rfl

/-- Edge rotated coordinate threshold
$\Delta'_{ij} = \sqrt{6 (\Delta_{ij}^2 / d') \ln \sqrt{n}}$. -/
noncomputable def chainEdgeParam (n d' : ℕ) (Δij : ℝ) : ℝ :=
  Real.sqrt (6 * (Δij ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))

/-- Unfolding lemma for `chainEdgeParam`. -/
theorem chainEdgeParam_def (n d' : ℕ) (Δij : ℝ) :
    chainEdgeParam n d' Δij =
      Real.sqrt (6 * (Δij ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n)) := by rfl

/-- Lattice step $\varepsilon = 2 w / (k - 2)$ associated with resolution $k$ and weight $w$. -/
noncomputable def chainEpsParam (k : ℕ) (w : ℝ) : ℝ := 2 * w / ((k : ℝ) - 2)

/-- Unfolding lemma for `chainEpsParam`. -/
theorem chainEpsParam_def (k : ℕ) (w : ℝ) :
    chainEpsParam k w = 2 * w / ((k : ℝ) - 2) := by rfl

/-- Nonnegativity of `chainSideParam`. -/
theorem chainSideParam_nonneg (n d' : ℕ) (Δi : ℝ) : 0 ≤ chainSideParam n d' Δi :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `chainEdgeParam`. -/
theorem chainEdgeParam_nonneg (n d' : ℕ) (Δij : ℝ) : 0 ≤ chainEdgeParam n d' Δij :=
  Real.sqrt_nonneg _

/-- Square identity for `chainSideParam` when `1 ≤ n`. -/
theorem chainSideParam_sq {n : ℕ} (hn : 1 ≤ n) (d' : ℕ) (Δi : ℝ) :
    chainSideParam n d' Δi ^ 2 = 6 * (Δi ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) := by
  have hlog : 0 ≤ Real.log (Real.sqrt n) :=
    Real.log_nonneg (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
  rw [chainSideParam_def, Real.sq_sqrt (by positivity)]

/-- Square identity for `chainEdgeParam` when `1 ≤ n`. -/
theorem chainEdgeParam_sq {n : ℕ} (hn : 1 ≤ n) (d' : ℕ) (Δij : ℝ) :
    chainEdgeParam n d' Δij ^ 2 = 6 * (Δij ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n) := by
  have hlog : 0 ≤ Real.log (Real.sqrt n) :=
    Real.log_nonneg (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
  rw [chainEdgeParam_def, Real.sq_sqrt (by positivity)]

/-- Nonnegativity of `chainEpsParam` when `3 ≤ k` and `0 ≤ w`. -/
theorem chainEpsParam_nonneg {k : ℕ} (hk : 3 ≤ k) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ chainEpsParam k w := by
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [chainEpsParam_def]; positivity

/-- Modulo spacing identity `2 * (chainEpsParam k w + w) = k * chainEpsParam k w` for `3 ≤ k`. -/
theorem two_mul_add_chainEpsParam_eq {k : ℕ} (hk : 3 ≤ k) (w : ℝ) :
    2 * (chainEpsParam k w + w) = (k : ℝ) * chainEpsParam k w := by
  have hk2 : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [chainEpsParam_def]; field_simp [hk2]; ring

/-- When `4 ≤ k` and `0 ≤ w`, `chainEpsParam k w ≤ w`. -/
theorem chainEpsParam_le_self {k : ℕ} (hk : 4 ≤ k) {w : ℝ} (hw : 0 ≤ w) :
    chainEpsParam k w ≤ w := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [chainEpsParam_def, div_le_iff₀ (by linarith)]; nlinarith

/-- Recursive weight along a reversed chain list `[i_t, ..., i_1]`: equals
$\Delta'_{i_1} + \sum_{s=1}^{t-1} \Delta'_{i_s i_{s+1}}$. -/
def revChainWeight {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) :
    List (Fin n) → ℝ
  | [] => 0
  | [i₁] => Δs' i₁
  | i_t :: i_prev :: rest => revChainWeight Δs' Δc' (i_prev :: rest) + Δc' i_prev i_t

@[simp] theorem revChainWeight_nil {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) :
    revChainWeight Δs' Δc' [] = 0 := by rfl

@[simp] theorem revChainWeight_singleton {n : ℕ} (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) (i₁ : Fin n) :
    revChainWeight Δs' Δc' [i₁] = Δs' i₁ := by rfl

@[simp] theorem revChainWeight_cons_cons {n : ℕ} (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) (i_t i_prev : Fin n) (rest : List (Fin n)) :
    revChainWeight Δs' Δc' (i_t :: i_prev :: rest) =
      revChainWeight Δs' Δc' (i_prev :: rest) + Δc' i_prev i_t := by rfl

private theorem edgeWeightSum_append_singleton {n : ℕ} (Δc' : Fin n → Fin n → ℝ) :
    ∀ (l : List (Fin n)) (hl : l ≠ []) (i : Fin n),
      edgeWeightSum Δc' (l ++ [i]) = edgeWeightSum Δc' l + Δc' (l.getLast hl) i
  | [], hl, _ => False.elim (hl rfl)
  | [a], _, i => by simp [edgeWeightSum_cons_cons, edgeWeightSum_singleton]
  | a :: b :: rest, _, i => by
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      have ih := edgeWeightSum_append_singleton Δc' (b :: rest) hne i
      have hcons : (a :: b :: rest) ++ [i] = a :: b :: (rest ++ [i]) := rfl
      rw [hcons, edgeWeightSum_cons_cons, ← List.cons_append, ih,
        edgeWeightSum_cons_cons, List.getLast_cons hne, add_assoc]

/-- Forward-sum formula for `revChainWeight` on a nonempty reversed node list. -/
theorem revChainWeight_eq_forward {n : ℕ} (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) :
    ∀ (rev : List (Fin n)) (hrev : rev ≠ []),
      revChainWeight Δs' Δc' rev =
        Δs' (rev.reverse.head (by simp [hrev])) + edgeWeightSum Δc' rev.reverse
  | [], hrev => False.elim (hrev rfl)
  | [i₁], _ => by simp
  | i_t :: i_prev :: rest, _ => by
      have hne : (i_prev :: rest) ≠ [] := List.cons_ne_nil i_prev rest
      have hrne : (i_prev :: rest).reverse ≠ [] := by simp
      have ih := revChainWeight_eq_forward Δs' Δc' (i_prev :: rest) hne
      have hlast : (i_prev :: rest).reverse.getLast hrne = i_prev := by
        simp [List.reverse_cons]
      have hrev_eq :
          (i_t :: i_prev :: rest).reverse = (i_prev :: rest).reverse ++ [i_t] := by
        simp [List.reverse_cons]
      have hhead : ((i_t :: i_prev :: rest).reverse).head (by simp) =
          (i_prev :: rest).reverse.head hrne := by
        simp_rw [hrev_eq]; exact List.head_append_of_ne_nil hrne
      rw [revChainWeight_cons_cons, ih, ← hhead, add_assoc]
      conv_rhs => rhs; rw [hrev_eq, edgeWeightSum_append_singleton Δc' _ hrne i_t, hlast]

/-- Reversed chain weight of `L.nodes.reverse` coincides with `chainWeight` of `L`. -/
@[simp] theorem revChainWeight_reverse {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) :
    revChainWeight Δs' Δc' L.nodes.reverse = chainWeight Δs' Δc' L := by
  have h := revChainWeight_eq_forward Δs' Δc' L.nodes.reverse (by simp [L.nonempty])
  simpa [chainWeight_def, ClientChain.head_def] using h

/-- Nonnegativity of `revChainWeight` when side and edge weights are nonnegative. -/
theorem revChainWeight_nonneg {n : ℕ} {Δs' : Fin n → ℝ} {Δc' : Fin n → Fin n → ℝ}
    (hΔs' : ∀ i, 0 ≤ Δs' i) (hΔc' : ∀ a b, 0 ≤ Δc' a b) :
    ∀ rev : List (Fin n), 0 ≤ revChainWeight Δs' Δc' rev
  | [] => le_rfl
  | [i₁] => hΔs' i₁
  | i_t :: i_prev :: rest =>
      add_nonneg (revChainWeight_nonneg hΔs' hΔc' (i_prev :: rest)) (hΔc' i_prev i_t)

/-- Cauchy-Schwarz bound on the square of `revChainWeight`. -/
theorem revChainWeight_sq_le {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) :
    ∀ rev : List (Fin n),
      revChainWeight Δs' Δc' rev ^ 2 ≤
        (rev.length : ℝ) *
          revChainWeight (fun a ↦ (Δs' a) ^ 2) (fun a b ↦ (Δc' a b) ^ 2) rev
  | [] => by simp
  | [i₁] => by simp
  | i_t :: i_prev :: rest => by
      have ih := revChainWeight_sq_le Δs' Δc' (i_prev :: rest)
      set m : ℕ := (i_prev :: rest).length
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by simp [m])
      set a : ℝ := revChainWeight Δs' Δc' (i_prev :: rest)
      set b : ℝ := Δc' i_prev i_t
      set Q : ℝ :=
        revChainWeight (fun u ↦ (Δs' u) ^ 2) (fun u v ↦ (Δc' u v) ^ 2) (i_prev :: rest)
      have hlen : ((i_t :: i_prev :: rest).length : ℝ) = (m : ℝ) + 1 := by
        simp [m, Nat.cast_add]
      rw [revChainWeight_cons_cons, revChainWeight_cons_cons, hlen]
      have hscaled : (m : ℝ) * (a + b) ^ 2 ≤
          (m : ℝ) * (((m : ℝ) + 1) * (Q + b ^ 2)) := by
        have h1 : (m : ℝ) * a ^ 2 + (m : ℝ) * b ^ 2 ≤ (m : ℝ) * ((m : ℝ) * Q + b ^ 2) := by
          nlinarith
        nlinarith [sq_nonneg (a - (m : ℝ) * b)]
      exact le_of_mul_le_mul_left hscaled hm_pos

/-- Closed form for `revChainWeight` of squared side/edge thresholds. -/
theorem revChainWeight_sq_param_eq {n d' : ℕ} (hn : 1 ≤ n) (hd' : 1 ≤ d')
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ rev : List (Fin n),
      revChainWeight (fun a ↦ chainSideParam n d' (Δs a) ^ 2)
          (fun a b ↦ chainEdgeParam n d' (Δc a b) ^ 2) rev =
        6 * (Real.log (Real.sqrt n) / (d' : ℝ)) *
          revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) rev
  | [] => by simp
  | [i₁] => by simp only [revChainWeight_singleton, chainSideParam_sq hn d']; ring
  | i_t :: i_prev :: rest => by
      have ih := revChainWeight_sq_param_eq hn hd' Δs Δc (i_prev :: rest)
      rw [revChainWeight_cons_cons, revChainWeight_cons_cons, ih, chainEdgeParam_sq hn d']; ring

/-! ### Recursive Chain Quantizers (`chainMR` and `chainPro`) -/

/-- Recursive unsubsampled rotated modulo chain quantizer along a reversed node list
`[i_t, ..., i_1]` using step-wise resolution `ε_t = chainEpsParam k w_t`. -/
noncomputable def chainMRRev {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ) :
    List (Fin n) → EuclideanSpace ℝ (Fin d')
  | [] => 0
  | [i₁] => rotatedModuloVec k (chainEpsParam k (Δs' i₁)) W rSign u (x i₁) (y i₁)
  | i_t :: i_prev :: rest =>
      let prev := chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)
      let ε := chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))
      rotatedModuloVec k ε W rSign u (x i_t) prev

@[simp] theorem chainMRRev_nil {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ) :
    chainMRRev k W Δs' Δc' x y rSign u [] = 0 := by rfl

@[simp] theorem chainMRRev_singleton {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ) (i₁ : Fin n) :
    chainMRRev k W Δs' Δc' x y rSign u [i₁] =
      rotatedModuloVec k (chainEpsParam k (Δs' i₁)) W rSign u (x i₁) (y i₁) := by rfl

@[simp] theorem chainMRRev_cons_cons {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ)
    (i_t i_prev : Fin n) (rest : List (Fin n)) :
    chainMRRev k W Δs' Δc' x y rSign u (i_t :: i_prev :: rest) =
      rotatedModuloVec k
        (chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))) W
        rSign u (x i_t) (chainMRRev k W Δs' Δc' x y rSign u (i_prev :: rest)) := by rfl

/-- Unsubsampled rotated modulo chain quantizer along a `ClientChain`. -/
noncomputable def chainMRVec {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ)
    {target : Fin n} (L : ClientChain n target) : EuclideanSpace ℝ (Fin d') :=
  chainMRRev k W Δs' Δc' x y rSign u L.nodes.reverse

/-- Unfolding lemma for `chainMRVec`. -/
theorem chainMRVec_def {n d' : ℕ} (k : ℕ) [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (rSign : Fin d' → ℝ) (u : ℝ)
    {target : Fin n} (L : ClientChain n target) :
    chainMRVec k W Δs' Δc' x y rSign u L =
      chainMRRev k W Δs' Δc' x y rSign u L.nodes.reverse := by rfl

/-- Per-client estimator in `ℝ^d` induced by `chainMRVec` via `zeroPadVec` and `unpadVec`. -/
noncomputable def chainMREstimator (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) : ClientEstimator n d ((Fin d' → ℝ) × ℝ) where
  estimate i x y p :=
    let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
    unpadVec (chainMRVec k W Δs' Δc' (fun a ↦ zeroPadVec hd (x a))
      (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i))

@[simp] theorem chainMREstimator_apply (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (p : (Fin d' → ℝ) × ℝ) :
    (chainMREstimator n d d' k hd Δs Δc W L).estimate i x y p =
      unpadVec (chainMRVec k W (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i)) := by rfl

/-- Recursive subsampled chain quantizer along a reversed node list `[i_t, ..., i_1]` with
scaling factor `c` and unselected fallback `y i_t`, parameterized by `ω`. -/
noncomputable def chainProRev {n d' : ℕ} (k : ℕ) [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d') :
    List (Fin n) → EuclideanSpace ℝ (Fin d')
  | [] => 0
  | [i₁] =>
      let ω₁ := ω i₁
      let ε₁ := chainEpsParam k (Δs' i₁)
      subsampleRotatedVec W ω₁.1 c ω₁.2.2
        (WithLp.toLp 2 fun j ↦
          moduloQuantize k ε₁ (hadamardRotate W ω₁.1 (y i₁) j)
            (hadamardRotate W ω₁.1 (x i₁) j) ω₁.2.1) (y i₁)
  | i_t :: i_prev :: rest =>
      let prev := chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)
      let ωt := ω i_t
      let ε := chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))
      subsampleRotatedVec W ωt.1 c ωt.2.2
        (WithLp.toLp 2 fun j ↦
          moduloQuantize k ε (hadamardRotate W ωt.1 prev j)
            (hadamardRotate W ωt.1 (x i_t) j) ωt.2.1) (y i_t)

@[simp] theorem chainProRev_nil {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d') :
    chainProRev k W c Δs' Δc' x y ω [] = 0 := by rfl

@[simp] theorem chainProRev_singleton {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d') (i₁ : Fin n) :
    chainProRev k W c Δs' Δc' x y ω [i₁] =
      subsampleRotatedVec W (ω i₁).1 c (ω i₁).2.2
        (WithLp.toLp 2 fun j ↦
          moduloQuantize k (chainEpsParam k (Δs' i₁))
            (hadamardRotate W (ω i₁).1 (y i₁) j)
            (hadamardRotate W (ω i₁).1 (x i₁) j) (ω i₁).2.1) (y i₁) := by rfl

@[simp] theorem chainProRev_cons_cons {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d')
    (i_t i_prev : Fin n) (rest : List (Fin n)) :
    chainProRev k W c Δs' Δc' x y ω (i_t :: i_prev :: rest) =
      subsampleRotatedVec W (ω i_t).1 c (ω i_t).2.2
        (WithLp.toLp 2 fun j ↦
          moduloQuantize k
            (chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest)))
            (hadamardRotate W (ω i_t).1
              (chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)) j)
            (hadamardRotate W (ω i_t).1 (x i_t) j) (ω i_t).2.1) (y i_t) := by rfl

/-- Subsampled chain quantizer evaluated along a `ClientChain`. -/
noncomputable def chainProVec {n d' : ℕ} (k : ℕ) [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d')
    {target : Fin n} (L : ClientChain n target) : EuclideanSpace ℝ (Fin d') :=
  chainProRev k W c Δs' Δc' x y ω L.nodes.reverse

/-- Unfolding lemma for `chainProVec`. -/
theorem chainProVec_def {n d' : ℕ} (k : ℕ) [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d')
    {target : Fin n} (L : ClientChain n target) :
    chainProVec k W c Δs' Δc' x y ω L =
      chainProRev k W c Δs' Δc' x y ω L.nodes.reverse := by rfl

/-- On a singleton chain with scaling `((s : ℝ) / (d' : ℝ))⁻¹`, `chainProVec` reduces to
`wynerZivVec`. -/
theorem chainProVec_singleton {n d' s k : ℕ} [NeZero k] (W : Matrix (Fin d') (Fin d') ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d') (i : Fin n) :
    chainProVec k W ((s : ℝ) / (d' : ℝ))⁻¹ Δs' Δc' x y ω (ClientChain.singleton i) =
      wynerZivVec s k (chainEpsParam k (Δs' i)) W (ω i) (x i) (y i) := by
  rw [chainProVec_def, ClientChain.singleton_nodes, List.reverse_singleton,
    chainProRev_singleton, wynerZivVec_def]

/-- Shared-randomness per-client chain estimator over `ClientRand d'`. -/
noncomputable def chainProSharedEstimator (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) : ClientEstimator n d (ClientRand d') where
  estimate i x y ω :=
    let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
    unpadVec (chainProVec k W c Δs' Δc' (fun a ↦ zeroPadVec hd (x a))
      (fun a ↦ zeroPadVec hd (y a)) (fun _ ↦ ω) (L i))

@[simp] theorem chainProSharedEstimator_apply (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : ClientRand d') :
    (chainProSharedEstimator n d d' k hd c Δs Δc W L).estimate i x y ω =
      unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a))
        (fun _ ↦ ω) (L i)) := by rfl

/-- Independent-randomness per-client chain estimator over `Fin n → ClientRand d'`. -/
noncomputable def chainProIndepEstimator (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) : ClientEstimator n d (Fin n → ClientRand d') where
  estimate i x y ω :=
    let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
    unpadVec (chainProVec k W c Δs' Δc' (fun a ↦ zeroPadVec hd (x a))
      (fun a ↦ zeroPadVec hd (y a)) ω (L i))

@[simp] theorem chainProIndepEstimator_apply (n d d' k : ℕ) [NeZero k] (hd : d ≤ d')
    (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (W : Matrix (Fin d') (Fin d') ℝ)
    (L : ∀ i : Fin n, ClientChain n i) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Fin n → ClientRand d') :
    (chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω =
      unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω (L i)) := by rfl

/-! ### Prefix-Closed Chain Families and $r$-Bit SMP Protocols -/

/-- A chain family `L` is prefix-closed if every nonempty prefix `pfx ++ [v]` of `(L i).nodes`
equals `(L v).nodes`. -/
def IsPrefixClosedChains {n : ℕ} (L : ∀ i : Fin n, ClientChain n i) : Prop :=
  ∀ (i : Fin n) (pfx : List (Fin n)) (v : Fin n),
    pfx ++ [v] <+: (L i).nodes → (L v).nodes = pfx ++ [v]

/-- Unfolding lemma for `IsPrefixClosedChains`. -/
theorem isPrefixClosedChains_def {n : ℕ} (L : ∀ i : Fin n, ClientChain n i) :
    IsPrefixClosedChains L ↔
      ∀ (i : Fin n) (pfx : List (Fin n)) (v : Fin n),
        pfx ++ [v] <+: (L i).nodes → (L v).nodes = pfx ++ [v] := Iff.rfl

private theorem prefix_append_singleton_eq_or_prefix {α : Type*} :
    ∀ {l l' : List α} {a b : α},
      l' ++ [b] <+: l ++ [a] → (l' = l ∧ b = a) ∨ l' ++ [b] <+: l := by
  intro l l' a b ⟨t, ht⟩
  induction t using List.reverseRecOn with
  | nil =>
      have hr := congrArg List.reverse ht
      simp only [List.append_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hr
      exact Or.inl ⟨List.reverse_injective hr.2, hr.1⟩
  | append_singleton t' c _ =>
      rw [← List.append_assoc] at ht
      have hr := congrArg List.reverse ht
      conv_lhs at hr => rw [List.reverse_append]
      conv_rhs at hr => rw [List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.cons.injEq] at hr
      exact Or.inr ⟨t', List.reverse_injective hr.2⟩

/-- Every chain family generated by a `ChainStrategy n` is prefix-closed. -/
theorem isPrefixClosedChains_chainStrategy {n : ℕ} (σ : ChainStrategy n) :
    IsPrefixClosedChains σ.toChains := by
  have hstep : ∀ k : ℕ, ∀ hk : k < n, ∀ (pfx : List (Fin n)) (v : Fin n),
      pfx ++ [v] <+: (σ.toChainsAtStep ⟨k, hk⟩).nodes → (σ.toChains v).nodes = pfx ++ [v] := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk pfx v hpfx
        by_cases hc : (σ.2 ⟨k, hk⟩).1 < k
        · rw [σ.toChainsAtStep_extend_nodes hc] at hpfx
          rcases prefix_append_singleton_eq_or_prefix hpfx with ⟨rfl, rfl⟩ | hsub
          · rw [ChainStrategy.toChains_nodes, Equiv.symm_apply_apply,
              σ.toChainsAtStep_extend_nodes hc]
          · exact ih _ hc (lt_trans hc hk) pfx v hsub
        · rw [σ.toChainsAtStep_singleton_nodes hc] at hpfx
          have hlen : pfx.length + 1 ≤ 1 := by simpa using hpfx.length_le
          have hpfx_nil : pfx = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hpfx_nil
          simp only [List.nil_append] at hpfx ⊢
          have hv_eq : v = σ.1 ⟨k, hk⟩ := by
            obtain ⟨t, ht⟩ := hpfx; cases t <;> simp_all
          subst hv_eq
          rw [ChainStrategy.toChains_nodes, Equiv.symm_apply_apply,
            σ.toChainsAtStep_singleton_nodes hc]
  intro i pfx v hpfx
  rw [ChainStrategy.toChains_nodes] at hpfx
  exact hstep (σ.1.symm i).1 (σ.1.symm i).2 pfx v hpfx

/-- The greedy chain family `algoOneChains` is prefix-closed. -/
theorem isPrefixClosedChains_algoOneChains (n : ℕ) (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) :
    IsPrefixClosedChains (algoOneChains n Δs' Δc') := by
  obtain ⟨σ, hσ⟩ := exists_chainStrategy_algoOneChains n Δs' Δc'
  exact hσ ▸ isPrefixClosedChains_chainStrategy σ

/-- Every length-at-most-two chain family `algoTwoChainsWith` is prefix-closed. -/
theorem isPrefixClosedChains_algoTwoChainsWith (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    IsPrefixClosedChains (algoTwoChainsWith n R Δs Δc) := by
  obtain ⟨σ, hσ⟩ := exists_chainStrategy_algoTwoChainsWith n R Δs Δc
  exact hσ ▸ isPrefixClosedChains_chainStrategy σ

/-- The Algorithm 2 chain family `algoTwoChains` is prefix-closed. -/
theorem isPrefixClosedChains_algoTwoChains (n : ℕ) (Δs : Fin n → ℝ)
    (Δc : Fin n → Fin n → ℝ) :
    IsPrefixClosedChains (algoTwoChains n Δs Δc) := by
  rw [show algoTwoChains n Δs Δc = algoTwoChainsWith n (pairRegionTwo n) Δs Δc from
    funext fun i ↦ algoTwoChains_def n Δs Δc i]
  exact isPrefixClosedChains_algoTwoChainsWith n (pairRegionTwo n) Δs Δc

private noncomputable def chainSMPEncodeClient {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (L : ∀ i : Fin n, ClientChain n i)
    (i : Fin n) (xi : EuclideanSpace ℝ (Fin d)) (ωi : ClientRand d') : Fin r → Bool :=
  let k := wynerZivK n
  let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
  let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
  let ε := chainEpsParam k (chainWeight Δs' Δc' (L i))
  if hS : ωi.2.2.card = s then
    let emb := ωi.2.2.orderEmbOfFin hS
    packBitBlocks hsr fun t : Fin s ↦ moduloFinToBits (wynerZivK_def n).le
      (moduloEncodeFin k ε (hadamardRotate W ωi.1 (zeroPadVec hd xi) (emb t)) ωi.2.1)
  else fun _ ↦ false

private noncomputable def chainSMPDecodeStep {n d' r s : ℕ} (hsr : s * wynerZivBits n ≤ r)
    (c ε : ℝ) (W : Matrix (Fin d') (Fin d') ℝ) (mi : Fin r → Bool)
    (hv yv : EuclideanSpace ℝ (Fin d')) (ωv : ClientRand d') : EuclideanSpace ℝ (Fin d') :=
  if hS : ωv.2.2.card = s then
    let iso := ωv.2.2.orderIsoOfFin hS
    subsampleRotatedVec W ωv.1 c ωv.2.2
      (WithLp.toLp 2 fun j ↦ if hj : j ∈ ωv.2.2 then
        moduloDecode (wynerZivK n) ε (hadamardRotate W ωv.1 hv j)
          ((bitsToModuloFin (wynerZivK_def n).le
            (unpackBitBlocks hsr mi (iso.symm ⟨j, hj⟩))).val : ℤ)
        else 0) yv
  else yv

/-- Recursive server-side decoder along a reversed node list `[i_t, ..., i_1]` recovering an
estimate in `ℝ^{d'}` from received `r`-bit client messages `m`. -/
noncomputable def chainSMPDecodeRev {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (m : Fin n → Fin r → Bool)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Fin n → ClientRand d') :
    List (Fin n) → EuclideanSpace ℝ (Fin d')
  | [] => 0
  | [i₁] =>
      let yi₁ := zeroPadVec hd (y i₁)
      chainSMPDecodeStep hsr c (chainEpsParam (wynerZivK n) (chainSideParam n d' (Δs i₁)))
        W (m i₁) yi₁ yi₁ (ω i₁)
  | i_t :: i_prev :: rest =>
      let prev := chainSMPDecodeRev hd hsr c Δs Δc W m y ω (i_prev :: rest)
      let ε := chainEpsParam (wynerZivK n)
        (revChainWeight (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (i_t :: i_prev :: rest))
      chainSMPDecodeStep hsr c ε W (m i_t) prev (zeroPadVec hd (y i_t)) (ω i_t)

@[simp] theorem chainSMPDecodeRev_nil {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (m : Fin n → Fin r → Bool)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Fin n → ClientRand d') :
    chainSMPDecodeRev hd hsr c Δs Δc W m y ω [] = 0 := by rfl

/-- Genuine $r$-bit SMP protocol implementing the subsampled chain quantizer with shared
randomness `(rSign, u, S) : ClientRand d'`. -/
noncomputable def chainSMPProtocolProShared (n d d' r s : ℕ) (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (L : ∀ i : Fin n, ClientChain n i) :
    SMPProtocol n d r (ClientRand d') where
  encode := fun i xi ω ↦ chainSMPEncodeClient hd hsr Δs Δc W L i xi ω
  decode := fun m y ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      unpadVec (chainSMPDecodeRev hd hsr c Δs Δc W m y (fun _ ↦ ω) (L i).nodes.reverse)

/-- Genuine $r$-bit SMP protocol implementing the subsampled chain quantizer with independent
per-client randomness `ω : Fin n → ClientRand d'`. -/
noncomputable def chainSMPProtocolProIndep (n d d' r s : ℕ) (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) (L : ∀ i : Fin n, ClientChain n i) :
    SMPProtocol n d r (Fin n → ClientRand d') where
  encode := fun i xi ω ↦ chainSMPEncodeClient hd hsr Δs Δc W L i xi (ω i)
  decode := fun m y ω ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      unpadVec (chainSMPDecodeRev hd hsr c Δs Δc W m y ω (L i).nodes.reverse)

private theorem chainSMPDecodeRev_step_eq {n d' r s : ℕ} (hsr : s * wynerZivBits n ≤ r)
    (c : ℝ) (W : Matrix (Fin d') (Fin d') ℝ) (ε : ℝ) (ωv : ClientRand d')
    (hS : ωv.2.2.card = s) (xv hv yv : EuclideanSpace ℝ (Fin d')) :
    chainSMPDecodeStep hsr c ε W
        (packBitBlocks hsr fun t : Fin s ↦ moduloFinToBits (wynerZivK_def n).le
          (moduloEncodeFin (wynerZivK n) ε
            (hadamardRotate W ωv.1 xv (ωv.2.2.orderEmbOfFin hS t)) ωv.2.1))
        hv yv ωv =
      subsampleRotatedVec W ωv.1 c ωv.2.2
        (WithLp.toLp 2 fun j ↦
          moduloQuantize (wynerZivK n) ε (hadamardRotate W ωv.1 hv j)
            (hadamardRotate W ωv.1 xv j) ωv.2.1) yv := by
  dsimp only [chainSMPDecodeStep]; rw [dite_eq_left hS]
  rw [subsampleRotatedVec_def, subsampleRotatedVec_def]
  congr 1; ext j; dsimp only; split_ifs with hj
  · have hidx : ωv.2.2.orderEmbOfFin hS ((ωv.2.2.orderIsoOfFin hS).symm ⟨j, hj⟩) = j := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [unpackBitBlocks_packBitBlocks, bitsToModuloFin_moduloFinToBits, hidx]
    by_cases hε : ε ≤ 0
    · rw [moduloDecode_of_nonpos hε, moduloQuantize_of_nonpos hε]
    · rw [moduloQuantize_of_pos (not_le.mp hε)]
  · simp

private theorem chainSMPDecodeRev_encode_eq {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) {L : ∀ i : Fin n, ClientChain n i}
    (hL : IsPrefixClosedChains L) (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : Fin n → ClientRand d') (hS : ∀ v, (ω v).2.2.card = s) (i : Fin n) :
    ∀ revNodes : List (Fin n), revNodes <:+ (L i).nodes.reverse →
      chainSMPDecodeRev hd hsr c Δs Δc W
          (fun v ↦ chainSMPEncodeClient hd hsr Δs Δc W L v (x v) (ω v)) y ω revNodes =
        chainProRev (wynerZivK n) W c (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b))
          (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω revNodes
  | [], _ => rfl
  | [v], hsuf => by
      have hpfx : [] ++ [v] <+: (L i).nodes := by
        obtain ⟨pre, hpre⟩ := hsuf
        have hr := congrArg List.reverse hpre
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.reverse_reverse] at hr
        exact ⟨pre.reverse, by simpa using hr⟩
      have hW : chainWeight (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (L v) = chainSideParam n d' (Δs v) := by
        rw [← revChainWeight_reverse, hL i [] v hpfx]; rfl
      dsimp only [chainSMPDecodeRev, chainSMPEncodeClient]
      rw [dite_eq_left (hS v), hW, chainProRev_singleton]
      exact chainSMPDecodeRev_step_eq hsr c W _ (ω v) (hS v) _ _ _
  | v :: u :: rest, hsuf => by
      have hpfx : (u :: rest).reverse ++ [v] <+: (L i).nodes := by
        obtain ⟨pre, hpre⟩ := hsuf
        have hr := congrArg List.reverse hpre
        simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse] at hr
        exact ⟨pre.reverse, by simpa [List.append_assoc] using hr⟩
      have hLv_rev : (L v).nodes.reverse = v :: u :: rest := by
        rw [hL i (u :: rest).reverse v hpfx, List.reverse_append]; simp
      have hW : chainWeight (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (L v) =
          revChainWeight (fun a ↦ chainSideParam n d' (Δs a))
            (fun a b ↦ chainEdgeParam n d' (Δc a b)) (v :: u :: rest) := by
        rw [← revChainWeight_reverse, hLv_rev]
      have ih := chainSMPDecodeRev_encode_eq hd hsr c Δs Δc W hL x y ω hS i
        (u :: rest) ((List.suffix_cons v (u :: rest)).trans hsuf)
      dsimp only [chainSMPDecodeRev]
      rw [ih]
      dsimp only [chainSMPEncodeClient]
      rw [dite_eq_left (hS v), hW, chainProRev_cons_cons]
      exact chainSMPDecodeRev_step_eq hsr c W _ (ω v) (hS v) _ _ _

/-- Under `IsPrefixClosedChains L` and `ω.2.2.card = s`, the shared-randomness SMP protocol
`chainSMPProtocolProShared` produces the empirical mean of `chainProSharedEstimator`. -/
theorem chainSMPProtocolProShared_estimate_eq_on {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) {L : ∀ i : Fin n, ClientChain n i}
    (hL : IsPrefixClosedChains L) (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : ClientRand d') (hS : ω.2.2.card = s) :
    (chainSMPProtocolProShared n d d' r s hd hsr c Δs Δc W L).estimate x y ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (chainProSharedEstimator n d d' (wynerZivK n) hd c Δs Δc W L).estimate i x y ω := by
  rw [SMPProtocol.estimate_def]; dsimp [chainSMPProtocolProShared]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [chainProSharedEstimator_apply, chainProVec_def]; congr 1
  exact chainSMPDecodeRev_encode_eq hd hsr c Δs Δc W hL x y (fun _ ↦ ω) (fun _ ↦ hS) i
    (L i).nodes.reverse List.suffix_rfl

/-- Under `IsPrefixClosedChains L` and `∀ i, (ω i).2.2.card = s`, the independent-randomness
SMP protocol `chainSMPProtocolProIndep` produces the empirical mean of
`chainProIndepEstimator`. -/
theorem chainSMPProtocolProIndep_estimate_eq_on {n d d' r s : ℕ} (hd : d ≤ d')
    (hsr : s * wynerZivBits n ≤ r) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (W : Matrix (Fin d') (Fin d') ℝ) {L : ∀ i : Fin n, ClientChain n i}
    (hL : IsPrefixClosedChains L) (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (ω : Fin n → ClientRand d') (hS : ∀ i, (ω i).2.2.card = s) :
    (chainSMPProtocolProIndep n d d' r s hd hsr c Δs Δc W L).estimate x y ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (chainProIndepEstimator n d d' (wynerZivK n) hd c Δs Δc W L).estimate i x y ω := by
  rw [SMPProtocol.estimate_def]; dsimp [chainSMPProtocolProIndep]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [chainProIndepEstimator_apply, chainProVec_def]; congr 1
  exact chainSMPDecodeRev_encode_eq hd hsr c Δs Δc W hL x y ω hS i
    (L i).nodes.reverse List.suffix_rfl


end Papers.arxiv_2102_02525
