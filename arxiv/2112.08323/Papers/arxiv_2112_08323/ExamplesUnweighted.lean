module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08323.BinaryTree
public import Papers.arxiv_2112_08323.Bounded
public import Papers.arxiv_2112_08323.CompactCriteria

/-!
# Operator Factorization and Unweighted Separation Constructions on $\mathbb{T}_p$

This module formalizes the operator factorization $W_{\psi,\varphi} = M_\psi C_\varphi$ (for
boundedness, operator quasi-norm submultiplicativity, and compactness) together with the three
unweighted separation constructions on $\mathbb{T}_p$ ($0 < p < \infty$) from P. Muthukumar,
Ajay K. Sharma, and Vivek Kumar, *Weighted composition operators between weighted Hardy spaces on
rooted trees* (`arXiv:2112.08323v1`), under standard Lean axioms, and instantiates all three
phenomena on the canonical infinite binary tree `(binaryTreeGraph, [])`.

## Main declarations

* `Papers.arxiv_2112_08323.isBoundedHardyOp_weightedComp_of_mul_of_comp`,
  `Papers.arxiv_2112_08323.clm_weightedComp_eq_comp`,
  `Papers.arxiv_2112_08323.quasiOpNorm_weightedComp_le_mul`: boundedness, operator identity
  $W_{\psi,\varphi} = M_\psi \circ C_\varphi$, and submultiplicative norm/quasi-norm bound
  $\|W_{\psi,\varphi}\| \le \|M_\psi\|\, \|C_\varphi\|$ when both factors are bounded.
* `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_of_compact_mul_of_bounded_comp`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_of_bounded_mul_of_compact_comp`,
  `Papers.arxiv_2112_08323.isCompactHardyOp_weightedComp_of_compact_or`: compactness of
  $W_{\psi,\varphi}$ when both factors are bounded and at least one of $M_\psi, C_\varphi$ is
  compact.
* `Papers.arxiv_2112_08323.radialRayIndicator`, `Papers.arxiv_2112_08323.radialRayCollapse`,
  `Papers.arxiv_2112_08323.radialRayPowerSymbol`: ray indicator symbol, radial ray collapse map,
  and level-cardinality power function along a geodesic sphere sequence; used to show that
  $W_{\psi,\varphi}$ and $M_\psi$ can be bounded on $\mathbb{T}_p$ while $C_\varphi$ is unbounded,
  and that $W_{\psi,\varphi}$ and $C_\varphi$ can be bounded on $\mathbb{T}_p$ while $M_\psi$ is
  unbounded.
* `Papers.arxiv_2112_08323.exists_strictMono_tendsto_levelCard_atTop`,
  `Papers.arxiv_2112_08323.oddSubseqRaySymbol`,
  `Papers.arxiv_2112_08323.evenSubseqRayCollapse`: divergent sphere-cardinality subsequence
  extraction and parity-split symbols showing that $W_{\psi,\varphi}$ can be bounded on
  $\mathbb{T}_p$ even when both $M_\psi$ and $C_\varphi$ fail to be bounded.
* `Papers.arxiv_2112_08323.binaryTree_bounded_mul_unbounded_comp_bounded_weightedComp`,
  `Papers.arxiv_2112_08323.binaryTree_unbounded_mul_bounded_comp_bounded_weightedComp`,
  `Papers.arxiv_2112_08323.binaryTree_unbounded_mul_unbounded_comp_bounded_weightedComp`:
  concrete separation witnesses on `(binaryTreeGraph, [])` for every $0 < p < \infty$.

## Source correspondence

* `main.tex`,  (lines 1323–1470):
  operator factorization $W_{\psi,\varphi} = M_\psi C_\varphi$ (lines 1324–1335),
  first unweighted example (lines 1340–1380),
  second unweighted example (lines 1382–1410), and
  third unweighted example (lines 1412–1470).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_08323

/-! ### Operator factorization $W_{\psi,\varphi} = M_\psi C_\varphi$ -/

section Factorization

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ₁ : V → ℝ} {hσ₁ : IsWeight σ₁} {p : ℝ≥0∞}
  {σ₂ : V → ℝ} {hσ₂ : IsWeight σ₂} {q : ℝ≥0∞}
  {σ₃ : V → ℝ} {hσ₃ : IsWeight σ₃} {r : ℝ≥0∞}

/-- If $C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ and
$M_\psi : \mathbb{T}_{\sigma_2,q} \to \mathbb{T}_{\sigma_3,r}$ are bounded operators, then
$W_{\psi,\varphi} = M_\psi C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_3,r}$ is a
bounded operator. -/
theorem isBoundedHardyOp_weightedComp_of_mul_of_comp {ψ : V → ℂ} {φ : V → V}
    (hC : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ))
    (hM : IsBoundedHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ)) :
    IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ) := by
  rw [isBoundedHardyOp_def]
  refine ⟨hM.clm.comp hC.clm, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, hM.coe_clm_apply, hC.coe_clm_apply,
    weightedCompMap_eq_mulMap_comp_compMap, LinearMap.comp_apply]

/-- The continuous linear operator induced by $W_{\psi,\varphi}$ equals $M_\psi \circ C_\varphi$
whenever $C_\varphi$ and $M_\psi$ are bounded. -/
theorem clm_weightedComp_eq_comp {ψ : V → ℂ} {φ : V → V}
    (hC : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ))
    (hM : IsBoundedHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ)) :
    (isBoundedHardyOp_weightedComp_of_mul_of_comp hC hM).clm = hM.clm.comp hC.clm := by
  symm
  refine (isBoundedHardyOp_weightedComp_of_mul_of_comp hC hM).clm_unique fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hM.coe_clm_apply, hC.coe_clm_apply,
    weightedCompMap_eq_mulMap_comp_compMap, LinearMap.comp_apply]

/-- Submultiplicative operator quasi-norm bound
$\|W_{\psi,\varphi}\| \le \|M_\psi\|\, \|C_\varphi\|$ for bounded factors
$C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ and
$M_\psi : \mathbb{T}_{\sigma_2,q} \to \mathbb{T}_{\sigma_3,r}$ ($0 < p, q, r \le \infty$). -/
theorem quasiOpNorm_weightedComp_le_mul (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {ψ : V → ℂ} {φ : V → V}
    (hC : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ))
    (hM : IsBoundedHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ))
    (hW : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ)) :
    quasiOpNorm hW.clm ≤ quasiOpNorm hM.clm * quasiOpNorm hC.clm := by
  have hclm : hW.clm = hM.clm.comp hC.clm := clm_weightedComp_eq_comp hC hM
  rw [hclm]
  exact quasiOpNorm_comp_le hp hq hr hM.clm hC.clm

/-- If $M_\psi : \mathbb{T}_{\sigma_2,q} \to \mathbb{T}_{\sigma_3,r}$ is compact and
$C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ is bounded, then
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_3,r}$ is compact. -/
theorem isCompactHardyOp_weightedComp_of_compact_mul_of_bounded_comp {ψ : V → ℂ} {φ : V → V}
    (hM : IsCompactHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ))
    (hC : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ) := by
  have hMb : IsBoundedHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ) := hM.isBoundedHardyOp
  have hWb : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ) :=
    isBoundedHardyOp_weightedComp_of_mul_of_comp hC hMb
  rw [isCompactHardyOp_iff_of_isBounded hWb, clm_weightedComp_eq_comp hC hMb]
  exact ((isCompactHardyOp_iff_of_isBounded hMb).mp hM).comp_clm hC.clm

/-- If $M_\psi : \mathbb{T}_{\sigma_2,q} \to \mathbb{T}_{\sigma_3,r}$ is bounded and
$C_\varphi : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_2,q}$ is compact, then
$W_{\psi,\varphi} : \mathbb{T}_{\sigma_1,p} \to \mathbb{T}_{\sigma_3,r}$ is compact. -/
theorem isCompactHardyOp_weightedComp_of_bounded_mul_of_compact_comp {ψ : V → ℂ} {φ : V → V}
    (hM : IsBoundedHardyOp T hT o σ₂ hσ₂ q σ₃ hσ₃ r (mulMap ψ))
    (hC : IsCompactHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ)) :
    IsCompactHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ) := by
  have hCb : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₂ hσ₂ q (compMap φ) := hC.isBoundedHardyOp
  have hWb : IsBoundedHardyOp T hT o σ₁ hσ₁ p σ₃ hσ₃ r (weightedCompMap ψ φ) :=
    isBoundedHardyOp_weightedComp_of_mul_of_comp hCb hM
  rw [isCompactHardyOp_iff_of_isBounded hWb, clm_weightedComp_eq_comp hCb hM]
  exact ((isCompactHardyOp_iff_of_isBounded hCb).mp hC).clm_comp hM.clm

/-- On $\mathbb{T}_{\sigma,p}$, if $M_\psi$ and $C_\varphi$ are both bounded and at least one of
them is compact, then $W_{\psi,\varphi}$ is compact. -/
theorem isCompactHardyOp_weightedComp_of_compact_or
    {σ : V → ℝ} {hσ : IsWeight σ} {ψ : V → ℂ} {φ : V → V}
    (hM : IsBoundedHardyOp T hT o σ hσ p σ hσ p (mulMap ψ))
    (hC : IsBoundedHardyOp T hT o σ hσ p σ hσ p (compMap φ))
    (h : IsCompactHardyOp T hT o σ hσ p σ hσ p (mulMap ψ) ∨
      IsCompactHardyOp T hT o σ hσ p σ hσ p (compMap φ)) :
    IsCompactHardyOp T hT o σ hσ p σ hσ p (weightedCompMap ψ φ) :=
  h.elim (fun hMc ↦ isCompactHardyOp_weightedComp_of_compact_mul_of_bounded_comp hMc hC)
    (fun hCc ↦ isCompactHardyOp_weightedComp_of_bounded_mul_of_compact_comp hM hCc)

end Factorization

/-! ### Internal sphere-ray and root-evaluation helpers -/

section RayHelpers

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]

private theorem dist_ray_eq {hT : T.IsTree} {o : V} {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    T.dist o (x_ray n) = n :=
  (mem_levelSphere hT o n).mp (hx n)

private theorem injective_of_mem_levelSphere {hT : T.IsTree} {o : V} {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    Function.Injective x_ray := fun m n hmn ↦ by
  have hm := dist_ray_eq (hT := hT) hx m
  have hn := dist_ray_eq (hT := hT) hx n
  rw [hmn] at hm
  exact hm.symm.trans hn

private theorem infinite_of_not_bddAbove_levelCard {o : V}
    (hc : ¬ BddAbove (Set.range (levelCard T o))) :
    Infinite V := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let _ : Fintype V := Fintype.ofFinite V
  refine hc ⟨Fintype.card V, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [levelCard_def]
  exact Finset.card_le_univ _

private theorem norm_apply_root_le {hT : T.IsTree} {o : V} {p : ℝ≥0∞} (hp0 : 0 < p)
    (f : TreeHardy T hT o p) :
    ‖f o‖ ≤ ‖f‖ := by
  have h := norm_apply_le hp0 f o
  simpa [SimpleGraph.dist_self, levelCard_zero] using h

private theorem not_bddAbove_real_levelCard {o : V}
    (hc : ¬ BddAbove (Set.range (levelCard T o))) {M : ℝ} (_hM : 0 ≤ M) {r : ℝ} (_hr : 0 < r)
    (hle : ∀ n : ℕ, (levelCard T o n : ℝ) ≤ M ^ r) : False := by
  refine hc ⟨Nat.ceil (M ^ r), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact_mod_cast (hle n).trans (Nat.le_ceil _)

end RayHelpers

/-! ### First unweighted separation: $C_\varphi$ unbounded while $M_\psi$ and $W_{\psi,\varphi}$
are bounded -/

/-- Indicator function $\psi : V \to \mathbb{C}$ of the range of a vertex sequence
$x : \mathbb{N} \to V$, equal to $1$ on $\{x_n \mid n \in \mathbb{N}\}$ and $0$ elsewhere. -/
noncomputable def radialRayIndicator {V : Type*} (x_ray : ℕ → V) (v : V) : ℂ := by
  classical
  exact if ∃ n : ℕ, v = x_ray n then 1 else 0

/-- Unapplied definitional equality for `radialRayIndicator`. -/
theorem radialRayIndicator_def {V : Type*} (x_ray : ℕ → V) :
    radialRayIndicator x_ray = fun v ↦
      by classical exact if ∃ n : ℕ, v = x_ray n then 1 else 0 := by rfl

/-- Pointwise evaluation formula for `radialRayIndicator`. -/
theorem radialRayIndicator_apply {V : Type*} (x_ray : ℕ → V) (v : V) :
    radialRayIndicator x_ray v =
      by classical exact if ∃ n : ℕ, v = x_ray n then 1 else 0 := by rfl

/-- `radialRayIndicator` evaluates to $1$ at every vertex $x_n$ along the sequence. -/
@[simp]
theorem radialRayIndicator_ray {V : Type*} (x_ray : ℕ → V) (n : ℕ) :
    radialRayIndicator x_ray (x_ray n) = 1 := by
  classical
  rw [radialRayIndicator_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨n, rfl⟩ h

/-- When each $x_n$ lies on the $n$-th level sphere $D_n$, membership in the range of $x$ is
equivalent to $v = x_{\mathrm{dist}_T(o, v)}$. -/
theorem exists_eq_ray_iff {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (v : V) :
    (∃ n : ℕ, v = x_ray n) ↔ v = x_ray (T.dist o v) := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [dist_ray_eq (hT := hT) hx n]
  · intro hv
    exact ⟨T.dist o v, hv⟩

/-- Characterization of `radialRayIndicator` via root distance when $x_n \in D_n$ for all $n$. -/
theorem radialRayIndicator_eq_ite_dist {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {o : V} {x_ray : ℕ → V}
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (v : V) :
    radialRayIndicator x_ray v =
      by classical exact if v = x_ray (T.dist o v) then 1 else 0 := by
  classical
  simp only [radialRayIndicator_apply, exists_eq_ray_iff hT hx v]

/-- Radial collapse map $\varphi : V \to V$ sending every vertex $v$ at distance $n$ from $o$ to
$x_n$. -/
noncomputable def radialRayCollapse {V : Type*} (T : SimpleGraph V) (o : V)
    (x_ray : ℕ → V) (v : V) : V :=
  x_ray (T.dist o v)

/-- Unapplied definitional equality for `radialRayCollapse`. -/
theorem radialRayCollapse_def {V : Type*} (T : SimpleGraph V) (o : V) (x_ray : ℕ → V) :
    radialRayCollapse T o x_ray = fun v ↦ x_ray (T.dist o v) := by rfl

/-- Pointwise evaluation formula for `radialRayCollapse`. -/
@[simp]
theorem radialRayCollapse_apply {V : Type*} (T : SimpleGraph V) (o : V) (x_ray : ℕ → V) (v : V) :
    radialRayCollapse T o x_ray v = x_ray (T.dist o v) := by rfl

/-- Radial ray power function $V \to \mathbb{C}$ taking the value $c_n^{1/p}$ at $v = x_n$ and
$0$ off the sequence $(x_n)_{n \in \mathbb{N}}$. -/
noncomputable def radialRayPowerSymbol {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (x_ray : ℕ → V) (p : ℝ≥0∞) (v : V) : ℂ := by
  classical
  exact if h : ∃ n : ℕ, v = x_ray n then
    (((levelCard T o h.choose : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ)
  else 0

/-- Unapplied definitional equality for `radialRayPowerSymbol`. -/
theorem radialRayPowerSymbol_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (x_ray : ℕ → V) (p : ℝ≥0∞) :
    radialRayPowerSymbol T o x_ray p = fun v ↦
      by
        classical
        exact if h : ∃ n : ℕ, v = x_ray n then
          (((levelCard T o h.choose : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ)
        else 0 := by rfl

section FirstSeparation

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {x_ray : ℕ → V} {p : ℝ≥0∞}

/-- Evaluation of `radialRayPowerSymbol` at $x_n$ when $x_m \in D_m$ for all $m \in \mathbb{N}$. -/
theorem radialRayPowerSymbol_ray (hT : T.IsTree)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (p : ℝ≥0∞) (n : ℕ) :
    radialRayPowerSymbol T o x_ray p (x_ray n) =
      (((levelCard T o n : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ) := by
  classical
  have hex : ∃ m : ℕ, x_ray n = x_ray m := ⟨n, rfl⟩
  rw [radialRayPowerSymbol, dite_eq_left hex]
  have heq : hex.choose = n :=
    (injective_of_mem_levelSphere (hT := hT) hx hex.choose_spec).symm
  rw [heq]

/-- Vanishing of `radialRayPowerSymbol` off the sphere ray. -/
theorem radialRayPowerSymbol_of_ne_ray (hT : T.IsTree)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (p : ℝ≥0∞) {v : V}
    (hv : v ≠ x_ray (T.dist o v)) :
    radialRayPowerSymbol T o x_ray p v = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, v = x_ray n := by
    rwa [exists_eq_ray_iff hT hx v]
  rw [radialRayPowerSymbol, dite_eq_right hnot]

/-- Multiplication by `radialRayIndicator x_ray` defines a bounded operator on $\mathbb{T}_p$ for
all $0 < p \le \infty$. -/
theorem isBoundedHardyOp_mul_radialRayIndicator (hp0 : 0 < p) :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (mulMap (radialRayIndicator x_ray)) := by
  rw [isBoundedHardyOp_mul_iff hp0, memWeightedTreeHardy_top_iff]
  refine ⟨1, ?_⟩
  rintro _ ⟨v, rfl⟩
  classical
  dsimp only
  rw [Pi.one_apply, Complex.ofReal_one, div_one, one_mul, radialRayIndicator_apply]
  split_ifs <;> simp

/-- Every level $p$-mean of `radialRayPowerSymbol` equals $1$ when $0 < p < \infty$ and
$x_n \in D_n$ for all $n \in \mathbb{N}$. -/
theorem levelMean_radialRayPowerSymbol (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    levelMean T o 1 p.toReal n (radialRayPowerSymbol T o x_ray p) = 1 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hc_pos : 0 < (levelCard T o n : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x_ray n, hx n⟩
  have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
  have hsum : (∑ v ∈ levelSphere T o n,
      (1 : V → ℝ) v ^ p.toReal * ‖radialRayPowerSymbol T o x_ray p v‖ ^ p.toReal) =
      levelCard T o n := by
    rw [Finset.sum_eq_single (x_ray n)]
    · rw [Pi.one_apply, Real.one_rpow, one_mul, radialRayPowerSymbol_ray hT hx p n,
        Complex.norm_real, Real.norm_of_nonneg hcr_nn, ← Real.rpow_mul hc_pos.le,
        one_div_mul_cancel hpr.ne', Real.rpow_one]
    · intro v hv hne
      have hdist : T.dist o v = n := (mem_levelSphere hT o n).mp hv
      have hv_ne : v ≠ x_ray (T.dist o v) := by rwa [hdist]
      rw [radialRayPowerSymbol_of_ne_ray hT hx p hv_ne, norm_zero, Real.zero_rpow hpr.ne',
        mul_zero]
    · intro hnot
      exact absurd (hx n) hnot
  rw [levelMean_def, hsum, one_div_mul_cancel hc_pos.ne', Real.one_rpow]

/-- The ray test function `radialRayPowerSymbol` belongs to the unweighted discrete Hardy space
$\mathbb{T}_p$ for $0 < p < \infty$. -/
theorem memWeightedTreeHardy_radialRayPowerSymbol (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    MemWeightedTreeHardy T o 1 p (radialRayPowerSymbol T o x_ray p) := by
  rw [memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top]
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp [levelMean_radialRayPowerSymbol hT hp0 hp_top hx n]

/-- The ray test function `radialRayPowerSymbol` has unit norm/quasi-norm in $\mathbb{T}_p$ for
$0 < p < \infty$. -/
theorem hardyNorm_radialRayPowerSymbol (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    hardyNorm T o 1 p (radialRayPowerSymbol T o x_ray p) = 1 := by
  rw [hardyNorm_of_ne_zero_of_ne_top T o 1 hp0.ne' hp_top]
  simp_rw [levelMean_radialRayPowerSymbol hT hp0 hp_top hx]
  exact ciSup_const

/-- Applying $C_\varphi$ (for $\varphi = \mathrm{radialRayCollapse}$) to `radialRayPowerSymbol`
yields $M_p^p(n, C_\varphi f) = c_n$ for every $n \in \mathbb{N}$. -/
theorem levelMean_rpow_compMap_radialRayCollapse (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    levelMean T o 1 p.toReal n
        (compMap (radialRayCollapse T o x_ray) (radialRayPowerSymbol T o x_ray p)) ^ p.toReal =
      levelCard T o n := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hc_pos : 0 < (levelCard T o n : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x_ray n, hx n⟩
  have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
  rw [levelMean_rpow T o isWeight_one hpr n]
  have hterm : ∀ v ∈ levelSphere T o n,
      (1 : V → ℝ) v ^ p.toReal *
        ‖compMap (radialRayCollapse T o x_ray) (radialRayPowerSymbol T o x_ray p) v‖ ^ p.toReal =
      levelCard T o n := by
    intro v hv
    have hdist : T.dist o v = n := (mem_levelSphere hT o n).mp hv
    rw [Pi.one_apply, Real.one_rpow, one_mul, compMap_apply, radialRayCollapse_apply, hdist,
      radialRayPowerSymbol_ray hT hx p n, Complex.norm_real, Real.norm_of_nonneg hcr_nn,
      ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hpr.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← levelCard_def, ← mul_assoc,
    one_div_mul_cancel hc_pos.ne', one_mul]

/-- When $(c_n)_{n \in \mathbb{N}}$ is unbounded above, $C_\varphi f \notin \mathbb{T}_p$ for the
radial collapse map $\varphi$ and unit-norm ray function $f$ ($0 < p < \infty$). -/
theorem not_memWeightedTreeHardy_compMap_radialRayCollapse (hT : T.IsTree)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    ¬ MemWeightedTreeHardy T o 1 p
        (compMap (radialRayCollapse T o x_ray) (radialRayPowerSymbol T o x_ray p)) := by
  intro hmem
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  obtain ⟨M, hM⟩ := (memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top).mp hmem
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  refine not_bddAbove_real_levelCard hc hM'_nn hpr fun n ↦ ?_
  rw [← levelMean_rpow_compMap_radialRayCollapse hT hp0 hp_top hx n]
  exact Real.rpow_le_rpow (levelMean_nonneg T o isWeight_one p.toReal n _)
    ((hM ⟨n, rfl⟩).trans (le_max_left M 0)) hpr.le

/-- When $(c_n)_{n \in \mathbb{N}}$ is unbounded above, the composition operator $C_\varphi$
induced by `radialRayCollapse` is not bounded on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem not_isBoundedHardyOp_comp_radialRayCollapse
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
        (compMap (radialRayCollapse T o x_ray)) := by
  intro hC
  let F : TreeHardy T hT o p :=
    ⟨radialRayPowerSymbol T o x_ray p, memWeightedTreeHardy_radialRayPowerSymbol hT hp0 hp_top hx⟩
  have hmem := mem_hardy (hC.clm F)
  rw [hC.coe_clm_apply F] at hmem
  exact not_memWeightedTreeHardy_compMap_radialRayCollapse hT hp0 hp_top hc hx hmem

private theorem weightedComp_radialRayIndicator_collapse_bound
    (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (f : TreeHardy T hT o p) :
    MemWeightedTreeHardy T o 1 p
      (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray) ⇑f) ∧
    hardyNorm T o 1 p
      (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray) ⇑f) ≤ ‖f‖ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hmean_le : ∀ n : ℕ,
      levelMean T o 1 p.toReal n
        (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray) ⇑f) ≤ ‖f‖ := by
    intro n
    have hsum_le :
        (∑ v ∈ levelSphere T o n,
          (1 : V → ℝ) v ^ p.toReal *
            ‖weightedCompMap (radialRayIndicator x_ray)
              (radialRayCollapse T o x_ray) ⇑f v‖ ^ p.toReal) ≤
        ∑ v ∈ levelSphere T o n, (1 : V → ℝ) v ^ p.toReal * ‖f v‖ ^ p.toReal := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hdist : T.dist o v = n := (mem_levelSphere hT o n).mp hv
      classical
      rw [Pi.one_apply, Real.one_rpow, one_mul, weightedCompMap_apply, radialRayCollapse_apply,
        radialRayIndicator_eq_ite_dist hT hx v, hdist]
      by_cases hvn : v = x_ray n
      · subst hvn
        simp
      · simp [hvn, Real.zero_rpow hpr.ne', Real.rpow_nonneg (norm_nonneg _) _]
    have hc_nn : 0 ≤ (1 / (levelCard T o n : ℝ)) := by positivity
    have hlhs_nn : 0 ≤ (1 / (levelCard T o n : ℝ)) *
        ∑ v ∈ levelSphere T o n,
          (1 : V → ℝ) v ^ p.toReal *
            ‖weightedCompMap (radialRayIndicator x_ray)
              (radialRayCollapse T o x_ray) ⇑f v‖ ^ p.toReal :=
      mul_nonneg hc_nn (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (Real.rpow_nonneg (isWeight_one.nonneg v) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      levelMean T o 1 p.toReal n
          (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray) ⇑f)
        ≤ levelMean T o 1 p.toReal n ⇑f := by
          rw [levelMean_def, levelMean_def]
          exact Real.rpow_le_rpow hlhs_nn (mul_le_mul_of_nonneg_left hsum_le hc_nn) (by positivity)
      _ ≤ ‖f‖ := levelMean_le_norm hp0.ne' hp_top f n
  refine ⟨(memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top).mpr
    ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩, ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o 1 hp0.ne' hp_top]
  exact ciSup_le hmean_le

/-- Despite $C_\varphi$ being unbounded when $(c_n)$ is unbounded, the weighted composition
operator $W_{\psi,\varphi}$ for `radialRayIndicator` and `radialRayCollapse` is bounded on
$\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem isBoundedHardyOp_weightedComp_radialRayIndicator_collapse
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp0 hp0]
  exact ⟨fun f ↦ (weightedComp_radialRayIndicator_collapse_bound hT hp0 hp_top hx f).1,
    1, zero_le_one, fun f ↦ by
      simpa [one_mul] using (weightedComp_radialRayIndicator_collapse_bound hT hp0 hp_top hx f).2⟩

/-- The weighted composition operator $W_{\psi,\varphi}$ for `radialRayIndicator` and
`radialRayCollapse` satisfies $\|W_{\psi,\varphi}\| \le 1$ on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem quasiOpNorm_weightedComp_radialRayIndicator_collapse_le_one
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hW : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (radialRayIndicator x_ray) (radialRayCollapse T o x_ray))) :
    quasiOpNorm hW.clm ≤ 1 := by
  refine quasiOpNorm_le_bound hp0 hp0 hW.clm zero_le_one fun f ↦ ?_
  rw [one_mul, norm_def, hW.coe_clm_apply]
  exact (weightedComp_radialRayIndicator_collapse_bound hT hp0 hp_top hx f).2

end FirstSeparation

/-! ### Second unweighted separation: $M_\psi$ unbounded while $C_\varphi$ and $W_{\psi,\varphi}$
are bounded -/

section SecondSeparation

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {x_ray : ℕ → V} {p : ℝ≥0∞}

/-- When $(c_n)_{n \in \mathbb{N}}$ is unbounded above, the multiplication operator $M_\psi$
induced by `radialRayPowerSymbol` is not bounded on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem not_isBoundedHardyOp_mul_radialRayPowerSymbol
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
        (mulMap (radialRayPowerSymbol T o x_ray p)) := by
  intro hM
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  obtain ⟨B, hB⟩ :=
    (memWeightedTreeHardy_top_iff T o 1).mp ((isBoundedHardyOp_mul_iff hp0).mp hM)
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  refine not_bddAbove_real_levelCard hc hB'_nn hpr fun n ↦ ?_
  have hc_nn : 0 ≤ (levelCard T o n : ℝ) := by positivity
  have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
  have hpt : (levelCard T o n : ℝ) ^ (1 / p.toReal) ≤ B' := by
    have h1 := (hB ⟨x_ray n, rfl⟩).trans (le_max_left B 0)
    dsimp only at h1
    rw [Pi.one_apply, Complex.ofReal_one, div_one, one_mul, radialRayPowerSymbol_ray hT hx p n,
      Complex.norm_real, Real.norm_of_nonneg hcr_nn] at h1
    exact h1
  calc
    (levelCard T o n : ℝ) = ((levelCard T o n : ℝ) ^ (1 / p.toReal)) ^ p.toReal := by
      rw [← Real.rpow_mul hc_nn, one_div_mul_cancel hpr.ne', Real.rpow_one]
    _ ≤ B' ^ p.toReal := Real.rpow_le_rpow hcr_nn hpt hpr.le

private theorem comp_const_root_bound (hT : T.IsTree) (hp0 : 0 < p) (f : TreeHardy T hT o p) :
    MemWeightedTreeHardy T o 1 p (compMap (fun _ : V ↦ o) ⇑f) ∧
      hardyNorm T o 1 p (compMap (fun _ : V ↦ o) ⇑f) ≤ ‖f‖ := by
  have hfo : ‖f o‖ ≤ ‖f‖ := norm_apply_root_le hp0 f
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hpt : ∀ v : V, (1 : V → ℝ) v * ‖compMap (fun _ : V ↦ o) ⇑f v‖ ≤ ‖f‖ := fun v ↦ by
      simpa using hfo
    refine ⟨(memWeightedTreeHardy_top_iff T o 1).mpr
      ⟨‖f‖, by rintro _ ⟨v, rfl⟩; exact hpt v⟩, ?_⟩
    have : Nonempty V := ⟨o⟩
    rw [hardyNorm_top]
    exact ciSup_le hpt
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
    have hmean_le : ∀ n : ℕ, levelMean T o 1 p.toReal n (compMap (fun _ : V ↦ o) ⇑f) ≤ ‖f‖ := by
      intro n
      by_cases hne : (levelSphere T o n).Nonempty
      · have hc_pos : 0 < (levelCard T o n : ℝ) := by
          rw [levelCard_def]
          exact_mod_cast Finset.card_pos.mpr hne
        rw [levelMean_def]
        have hsum : (∑ v ∈ levelSphere T o n,
            (1 : V → ℝ) v ^ p.toReal * ‖compMap (fun _ : V ↦ o) ⇑f v‖ ^ p.toReal) =
            (levelCard T o n : ℝ) * ‖f o‖ ^ p.toReal := by
          simp [← levelCard_def]
        rw [hsum, ← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul,
          ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one]
        exact hfo
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [levelMean_def, hne, Finset.sum_empty, mul_zero,
          Real.zero_rpow (one_div_ne_zero hpr.ne')]
        exact norm_nonneg' f
    refine ⟨(memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top).mpr
      ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩, ?_⟩
    rw [hardyNorm_of_ne_zero_of_ne_top T o 1 hp0.ne' hp_top]
    exact ciSup_le hmean_le

/-- The constant root-collapse composition operator $C_{\varphi}$ ($\varphi \equiv o$, i.e., root
evaluation) is bounded on $\mathbb{T}_p$ for all $0 < p \le \infty$. -/
theorem isBoundedHardyOp_comp_const_root (hp0 : 0 < p) :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (compMap (fun _ : V ↦ o)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp0 hp0]
  exact ⟨fun f ↦ (comp_const_root_bound hT hp0 f).1, 1, zero_le_one,
    fun f ↦ by simpa [one_mul] using (comp_const_root_bound hT hp0 f).2⟩

private theorem weightedComp_radialRayPowerSymbol_const_root_bound
    (hT : T.IsTree) (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (f : TreeHardy T hT o p) :
    MemWeightedTreeHardy T o 1 p
      (weightedCompMap (radialRayPowerSymbol T o x_ray p) (fun _ : V ↦ o) ⇑f) ∧
    hardyNorm T o 1 p
      (weightedCompMap (radialRayPowerSymbol T o x_ray p) (fun _ : V ↦ o) ⇑f) ≤ ‖f‖ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hsmul : weightedCompMap (radialRayPowerSymbol T o x_ray p) (fun _ : V ↦ o) ⇑f =
      f o • radialRayPowerSymbol T o x_ray p := by
    ext v
    simp [mul_comm]
  rw [hsmul]
  refine ⟨memWeightedTreeHardy_smul T o isWeight_one p (f o)
    (memWeightedTreeHardy_radialRayPowerSymbol hT hp0 hp_top hx), ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o 1 hp0.ne' hp_top]
  refine ciSup_le fun n ↦ ?_
  rw [levelMean_smul T o isWeight_one hpr n (f o) (radialRayPowerSymbol T o x_ray p),
    levelMean_radialRayPowerSymbol hT hp0 hp_top hx n, mul_one]
  exact norm_apply_root_le hp0 f

/-- Despite $M_\psi$ being unbounded when $(c_n)$ is unbounded, the weighted composition operator
$W_{\psi,\varphi}$ for $\psi = \mathrm{radialRayPowerSymbol}$ and $\varphi \equiv o$ is bounded on
$\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem isBoundedHardyOp_weightedComp_radialRayPowerSymbol_const_root
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (radialRayPowerSymbol T o x_ray p) (fun _ : V ↦ o)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp0 hp0]
  exact ⟨fun f ↦ (weightedComp_radialRayPowerSymbol_const_root_bound hT hp0 hp_top hx f).1,
    1, zero_le_one, fun f ↦ by
      simpa [one_mul] using
        (weightedComp_radialRayPowerSymbol_const_root_bound hT hp0 hp_top hx f).2⟩

/-- The weighted composition operator $W_{\psi,\varphi}$ for `radialRayPowerSymbol` and
$\varphi \equiv o$ satisfies $\|W_{\psi,\varphi}\| \le 1$ on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem quasiOpNorm_weightedComp_radialRayPowerSymbol_const_root_le_one
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hW : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (radialRayPowerSymbol T o x_ray p) (fun _ : V ↦ o))) :
    quasiOpNorm hW.clm ≤ 1 := by
  refine quasiOpNorm_le_bound hp0 hp0 hW.clm zero_le_one fun f ↦ ?_
  rw [one_mul, norm_def, hW.coe_clm_apply]
  exact (weightedComp_radialRayPowerSymbol_const_root_bound hT hp0 hp_top hx f).2

end SecondSeparation

/-! ### Third unweighted separation: both $M_\psi$ and $C_\varphi$ unbounded while
$W_{\psi,\varphi}$ is bounded -/

/-- When the sphere-cardinality sequence $(c_n)_{n \in \mathbb{N}}$ is unbounded above, it admits a
strictly increasing subsequence $(n_k)_{k \in \mathbb{N}}$ with $c_{n_k} \to \infty$ as
$k \to \infty$. -/
theorem exists_strictMono_tendsto_levelCard_atTop {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {o : V} (hc : ¬ BddAbove (Set.range (levelCard T o))) :
    ∃ nseq : ℕ → ℕ, StrictMono nseq ∧
      Tendsto (fun k : ℕ ↦ levelCard T o (nseq k)) atTop atTop := by
  have hex : ∀ N M : ℕ, ∃ m : ℕ, N < m ∧ M ≤ levelCard T o m := by
    intro N M
    by_contra hnot
    push Not at hnot
    let B : ℕ := max M ((Finset.range (N + 1)).sup (levelCard T o))
    refine hc ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ≤ N
    · exact (Finset.le_sup (f := levelCard T o)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _)
    · exact (Nat.le_of_lt (hnot m (Nat.lt_of_not_ge hm))).trans (le_max_left _ _)
  choose next hnext_gt hnext_ge using hex
  let nseq : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next prev (k + 1)
  have hmono : StrictMono nseq := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (nseq k) (k + 1)
  have hge : ∀ k : ℕ, k ≤ levelCard T o (nseq k) := by
    intro k
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact hnext_ge (nseq k) (k + 1)
  exact ⟨nseq, hmono, Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ hk.trans (hge k)⟩⟩

/-- Odd-subsequence ray symbol $\psi : V \to \mathbb{C}$ taking the value $c_{n_{2k+1}}^{1/p}$ when
$v = x_{n_{2k+1}}$ for some positive integer $k \ge 1$, and $0$ otherwise. -/
noncomputable def oddSubseqRaySymbol {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (x_ray : ℕ → V) (nseq : ℕ → ℕ) (p : ℝ≥0∞) (v : V) : ℂ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ v = x_ray (nseq (2 * k + 1)) then
    (((levelCard T o (nseq (2 * h.choose + 1)) : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ)
  else 0

/-- Unapplied definitional equality for `oddSubseqRaySymbol`. -/
theorem oddSubseqRaySymbol_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (x_ray : ℕ → V) (nseq : ℕ → ℕ) (p : ℝ≥0∞) :
    oddSubseqRaySymbol T o x_ray nseq p = fun v ↦
      by
        classical
        exact if h : ∃ k : ℕ, 1 ≤ k ∧ v = x_ray (nseq (2 * k + 1)) then
          (((levelCard T o (nseq (2 * h.choose + 1)) : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ)
        else 0 := by rfl

/-- Even-subsequence radial collapse $\varphi : V \to V$ sending $v$ to $x_{n_{2k}}$ whenever
$\mathrm{dist}_T(o, v) = n_{2k}$ for some $k \in \mathbb{N}$, and to the root $o$ otherwise. -/
noncomputable def evenSubseqRayCollapse {V : Type*} (T : SimpleGraph V) (o : V)
    (x_ray : ℕ → V) (nseq : ℕ → ℕ) (v : V) : V := by
  classical
  exact if h : ∃ k : ℕ, T.dist o v = nseq (2 * k) then
    x_ray (nseq (2 * h.choose))
  else o

/-- Unapplied definitional equality for `evenSubseqRayCollapse`. -/
theorem evenSubseqRayCollapse_def {V : Type*} (T : SimpleGraph V) (o : V)
    (x_ray : ℕ → V) (nseq : ℕ → ℕ) :
    evenSubseqRayCollapse T o x_ray nseq = fun v ↦
      by
        classical
        exact if h : ∃ k : ℕ, T.dist o v = nseq (2 * k) then
          x_ray (nseq (2 * h.choose))
        else o := by rfl

/-- Evaluation of `evenSubseqRayCollapse` on the $n_{2k}$-th level sphere. -/
theorem evenSubseqRayCollapse_of_dist_eq {V : Type*} {T : SimpleGraph V} {o : V}
    {x_ray : ℕ → V} {nseq : ℕ → ℕ} {v : V} {k : ℕ}
    (hv : T.dist o v = nseq (2 * k)) :
    evenSubseqRayCollapse T o x_ray nseq v = x_ray (nseq (2 * k)) := by
  classical
  have hex : ∃ j : ℕ, T.dist o v = nseq (2 * j) := ⟨k, hv⟩
  rw [evenSubseqRayCollapse, dite_eq_left hex, ← hex.choose_spec, hv]

/-- Evaluation of `evenSubseqRayCollapse` outside all even-indexed subsequence levels. -/
theorem evenSubseqRayCollapse_of_forall_dist_ne {V : Type*} {T : SimpleGraph V} {o : V}
    {x_ray : ℕ → V} {nseq : ℕ → ℕ} {v : V}
    (hv : ∀ k : ℕ, T.dist o v ≠ nseq (2 * k)) :
    evenSubseqRayCollapse T o x_ray nseq v = o := by
  classical
  have hnot : ¬ ∃ k : ℕ, T.dist o v = nseq (2 * k) := fun ⟨k, hk⟩ ↦ hv k hk
  rw [evenSubseqRayCollapse, dite_eq_right hnot]

section ThirdSeparation

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {x_ray : ℕ → V} {nseq : ℕ → ℕ} {p : ℝ≥0∞}

/-- Evaluation of `oddSubseqRaySymbol` at $x_{n_{2k+1}}$ for $k \ge 1$. -/
theorem oddSubseqRaySymbol_ray_odd (hT : T.IsTree)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) {k : ℕ} (hk : 1 ≤ k) :
    oddSubseqRaySymbol T o x_ray nseq p (x_ray (nseq (2 * k + 1))) =
      (((levelCard T o (nseq (2 * k + 1)) : ℝ) ^ (1 / p.toReal) : ℝ) : ℂ) := by
  classical
  have hex : ∃ j : ℕ, 1 ≤ j ∧ x_ray (nseq (2 * k + 1)) = x_ray (nseq (2 * j + 1)) :=
    ⟨k, hk, rfl⟩
  rw [oddSubseqRaySymbol, dite_eq_left hex]
  have heq : nseq (2 * hex.choose + 1) = nseq (2 * k + 1) :=
    (injective_of_mem_levelSphere (hT := hT) hx hex.choose_spec.2).symm
  rw [heq]

/-- When $c_{n_k} \to \infty$, the multiplication operator $M_\psi$ induced by
`oddSubseqRaySymbol` is not bounded on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem not_isBoundedHardyOp_mul_oddSubseqRaySymbol
    (hp0 : 0 < p) (hp_top : p ≠ ∞)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_lim : Tendsto (fun k : ℕ ↦ levelCard T o (nseq k)) atTop atTop) :
    ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
        (mulMap (oddSubseqRaySymbol T o x_ray nseq p)) := by
  intro hM
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  obtain ⟨B, hB⟩ :=
    (memWeightedTreeHardy_top_iff T o 1).mp ((isBoundedHardyOp_mul_iff hp0).mp hM)
  let B' : ℝ := max B 0
  let M : ℕ := Nat.ceil (B' ^ p.toReal)
  have hidx_mono : StrictMono (fun k : ℕ ↦ 2 * (k + 1) + 1) := fun a b hab ↦ by
    dsimp only; omega
  have hsub_lim : Tendsto (fun k : ℕ ↦ levelCard T o (nseq (2 * (k + 1) + 1))) atTop atTop :=
    hn_lim.comp hidx_mono.tendsto_atTop
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hsub_lim (M + 1))
  have hge := hk k le_rfl
  have hc_nn : 0 ≤ (levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ) := by positivity
  have hcr_nn : 0 ≤ (levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ) ^ (1 / p.toReal) := by
    positivity
  have hpt : (levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ) ^ (1 / p.toReal) ≤ B' := by
    have h1 := (hB ⟨x_ray (nseq (2 * (k + 1) + 1)), rfl⟩).trans (le_max_left B 0)
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    dsimp only at h1
    rw [Pi.one_apply, Complex.ofReal_one, div_one, one_mul,
      oddSubseqRaySymbol_ray_odd hT hx hk1, Complex.norm_real,
      Real.norm_of_nonneg hcr_nn] at h1
    exact h1
  have hle_M : levelCard T o (nseq (2 * (k + 1) + 1)) ≤ M := by
    have hreal : (levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ) ≤ B' ^ p.toReal := by
      calc
        (levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ)
          = ((levelCard T o (nseq (2 * (k + 1) + 1)) : ℝ) ^ (1 / p.toReal)) ^ p.toReal := by
            rw [← Real.rpow_mul hc_nn, one_div_mul_cancel hpr.ne', Real.rpow_one]
        _ ≤ B' ^ p.toReal := Real.rpow_le_rpow hcr_nn hpt hpr.le
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  omega

/-- On every even-indexed subsequence sphere $D_{n_{2k}}$, applying $C_\varphi$ (for
$\varphi = \mathrm{evenSubseqRayCollapse}$) to `radialRayPowerSymbol` yields
$M_p^p(n_{2k}, C_\varphi f) = c_{n_{2k}}$. -/
theorem levelMean_rpow_compMap_evenSubseqRayCollapse (hT : T.IsTree)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (k : ℕ) :
    levelMean T o 1 p.toReal (nseq (2 * k))
        (compMap (evenSubseqRayCollapse T o x_ray nseq)
          (radialRayPowerSymbol T o x_ray p)) ^ p.toReal =
      levelCard T o (nseq (2 * k)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let m := nseq (2 * k)
  have hc_pos : 0 < (levelCard T o m : ℝ) := by
    rw [levelCard_def]
    exact_mod_cast Finset.card_pos.mpr ⟨x_ray m, hx m⟩
  have hcr_nn : 0 ≤ (levelCard T o m : ℝ) ^ (1 / p.toReal) := by positivity
  rw [levelMean_rpow T o isWeight_one hpr m]
  have hterm : ∀ v ∈ levelSphere T o m,
      (1 : V → ℝ) v ^ p.toReal *
        ‖compMap (evenSubseqRayCollapse T o x_ray nseq)
          (radialRayPowerSymbol T o x_ray p) v‖ ^ p.toReal =
      levelCard T o m := by
    intro v hv
    have hdist : T.dist o v = nseq (2 * k) := (mem_levelSphere hT o m).mp hv
    rw [Pi.one_apply, Real.one_rpow, one_mul, compMap_apply,
      evenSubseqRayCollapse_of_dist_eq hdist, radialRayPowerSymbol_ray hT hx p m,
      Complex.norm_real, Real.norm_of_nonneg hcr_nn, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel hpr.ne', Real.rpow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← levelCard_def, ← mul_assoc,
    one_div_mul_cancel hc_pos.ne', one_mul]

/-- When $c_{n_k} \to \infty$, $C_\varphi f \notin \mathbb{T}_p$ for
$\varphi = \mathrm{evenSubseqRayCollapse}$ and $f = \mathrm{radialRayPowerSymbol}$
($0 < p < \infty$). -/
theorem not_memWeightedTreeHardy_compMap_evenSubseqRayCollapse (hT : T.IsTree)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_lim : Tendsto (fun k : ℕ ↦ levelCard T o (nseq k)) atTop atTop) :
    ¬ MemWeightedTreeHardy T o 1 p
        (compMap (evenSubseqRayCollapse T o x_ray nseq)
          (radialRayPowerSymbol T o x_ray p)) := by
  intro hmem
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  obtain ⟨B, hB⟩ := (memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top).mp hmem
  let B' : ℝ := max B 0
  let M : ℕ := Nat.ceil (B' ^ p.toReal)
  have heven_mono : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp only; omega
  have hsub_lim : Tendsto (fun k : ℕ ↦ levelCard T o (nseq (2 * k))) atTop atTop :=
    hn_lim.comp heven_mono.tendsto_atTop
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hsub_lim (M + 1))
  have hge := hk k le_rfl
  have hle_M : levelCard T o (nseq (2 * k)) ≤ M := by
    have hreal : (levelCard T o (nseq (2 * k)) : ℝ) ≤ B' ^ p.toReal := by
      rw [← levelMean_rpow_compMap_evenSubseqRayCollapse hT hp0 hp_top hx k]
      exact Real.rpow_le_rpow (levelMean_nonneg T o isWeight_one p.toReal _ _)
        ((hB ⟨nseq (2 * k), rfl⟩).trans (le_max_left B 0)) hpr.le
    exact_mod_cast hreal.trans (Nat.le_ceil _)
  omega

/-- When $c_{n_k} \to \infty$, the composition operator $C_\varphi$ induced by
`evenSubseqRayCollapse` is not bounded on $\mathbb{T}_p$ ($0 < p < \infty$). -/
theorem not_isBoundedHardyOp_comp_evenSubseqRayCollapse
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_lim : Tendsto (fun k : ℕ ↦ levelCard T o (nseq k)) atTop atTop) :
    ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
        (compMap (evenSubseqRayCollapse T o x_ray nseq)) := by
  intro hC
  let F : TreeHardy T hT o p :=
    ⟨radialRayPowerSymbol T o x_ray p, memWeightedTreeHardy_radialRayPowerSymbol hT hp0 hp_top hx⟩
  have hmem := mem_hardy (hC.clm F)
  rw [hC.coe_clm_apply F] at hmem
  exact not_memWeightedTreeHardy_compMap_evenSubseqRayCollapse hT hp0 hp_top hx hn_lim hmem

private theorem oddSubseqRaySymbol_eq_zero_of_even_sphere (hT : T.IsTree)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (hn_mono : StrictMono nseq)
    {k : ℕ} {v : V} (hv : v ∈ levelSphere T o (nseq (2 * k))) :
    oddSubseqRaySymbol T o x_ray nseq p v = 0 := by
  classical
  have hdist : T.dist o v = nseq (2 * k) := (mem_levelSphere hT o _).mp hv
  have hnot : ¬ ∃ j : ℕ, 1 ≤ j ∧ v = x_ray (nseq (2 * j + 1)) := by
    rintro ⟨j, _, rfl⟩
    rw [dist_ray_eq (hT := hT) hx (nseq (2 * j + 1))] at hdist
    have hinj := hn_mono.injective hdist
    omega
  rw [oddSubseqRaySymbol, dite_eq_right hnot]

private theorem oddSubseqRaySymbol_eq_zero_of_ne_ray (hT : T.IsTree)
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) {n : ℕ} {v : V}
    (hv : v ∈ levelSphere T o n) (hne : v ≠ x_ray n) :
    oddSubseqRaySymbol T o x_ray nseq p v = 0 := by
  classical
  have hdist : T.dist o v = n := (mem_levelSphere hT o n).mp hv
  have hnot : ¬ ∃ j : ℕ, 1 ≤ j ∧ v = x_ray (nseq (2 * j + 1)) := by
    rintro ⟨j, _, rfl⟩
    rw [dist_ray_eq (hT := hT) hx (nseq (2 * j + 1))] at hdist
    exact hne (hdist ▸ rfl)
  rw [oddSubseqRaySymbol, dite_eq_right hnot]

private theorem norm_oddSubseqRaySymbol_rpow_le (hT : T.IsTree)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) (n : ℕ) :
    ‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal ≤ levelCard T o n := by
  classical
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  rw [oddSubseqRaySymbol]
  split_ifs with hex
  · have heq : nseq (2 * hex.choose + 1) = n :=
      (injective_of_mem_levelSphere (hT := hT) hx hex.choose_spec.2).symm
    have hc_nn : 0 ≤ (levelCard T o n : ℝ) := by positivity
    have hcr_nn : 0 ≤ (levelCard T o n : ℝ) ^ (1 / p.toReal) := by positivity
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hcr_nn, ← Real.rpow_mul hc_nn,
      one_div_mul_cancel hpr.ne', Real.rpow_one]
  · rw [norm_zero, Real.zero_rpow hpr.ne']
    positivity

private theorem weightedComp_odd_even_subseq_bound (hT : T.IsTree)
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_mono : StrictMono nseq) (f : TreeHardy T hT o p) :
    MemWeightedTreeHardy T o 1 p
      (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
        (evenSubseqRayCollapse T o x_ray nseq) ⇑f) ∧
    hardyNorm T o 1 p
      (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
        (evenSubseqRayCollapse T o x_ray nseq) ⇑f) ≤ ‖f‖ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hmean_le : ∀ n : ℕ,
      levelMean T o 1 p.toReal n
        (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
          (evenSubseqRayCollapse T o x_ray nseq) ⇑f) ≤ ‖f‖ := by
    intro n
    by_cases heven : ∃ k : ℕ, n = nseq (2 * k)
    · obtain ⟨k, rfl⟩ := heven
      have hsum : (∑ v ∈ levelSphere T o (nseq (2 * k)),
          (1 : V → ℝ) v ^ p.toReal *
            ‖weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
              (evenSubseqRayCollapse T o x_ray nseq) ⇑f v‖ ^ p.toReal) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [weightedCompMap_apply,
          oddSubseqRaySymbol_eq_zero_of_even_sphere hT hx hn_mono hv, zero_mul, norm_zero,
          Real.zero_rpow hpr.ne', mul_zero]
      rw [levelMean_def, hsum, mul_zero, Real.zero_rpow (one_div_ne_zero hpr.ne')]
      exact norm_nonneg' f
    · have hnot_even : ∀ k : ℕ, n ≠ nseq (2 * k) := fun k hk ↦ heven ⟨k, hk⟩
      have hc_pos : 0 < (levelCard T o n : ℝ) := by
        rw [levelCard_def]
        exact_mod_cast Finset.card_pos.mpr ⟨x_ray n, hx n⟩
      have hsum : (∑ v ∈ levelSphere T o n,
          (1 : V → ℝ) v ^ p.toReal *
            ‖weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
              (evenSubseqRayCollapse T o x_ray nseq) ⇑f v‖ ^ p.toReal) =
          ‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal * ‖f o‖ ^ p.toReal := by
        rw [Finset.sum_eq_single (x_ray n)]
        · have hcollapse : evenSubseqRayCollapse T o x_ray nseq (x_ray n) = o :=
            evenSubseqRayCollapse_of_forall_dist_ne fun k ↦ by
              rw [dist_ray_eq (hT := hT) hx n]
              exact hnot_even k
          rw [Pi.one_apply, Real.one_rpow, one_mul, weightedCompMap_apply, hcollapse, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        · intro v hv hne
          rw [weightedCompMap_apply, oddSubseqRaySymbol_eq_zero_of_ne_ray hT hx hv hne,
            zero_mul, norm_zero, Real.zero_rpow hpr.ne', mul_zero]
        · intro hnot
          exact absurd (hx n) hnot
      have hprod_le :
          (1 / (levelCard T o n : ℝ)) *
            (‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal * ‖f o‖ ^ p.toReal) ≤
          ‖f o‖ ^ p.toReal := by
        calc
          (1 / (levelCard T o n : ℝ)) *
              (‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal * ‖f o‖ ^ p.toReal)
            ≤ (1 / (levelCard T o n : ℝ)) * ((levelCard T o n : ℝ) * ‖f o‖ ^ p.toReal) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (norm_oddSubseqRaySymbol_rpow_le hT hp0 hp_top hx n) (by positivity))
                (by positivity)
          _ = ‖f o‖ ^ p.toReal := by
              rw [← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]
      have hlhs_nn : 0 ≤ (1 / (levelCard T o n : ℝ)) *
          (‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal * ‖f o‖ ^ p.toReal) := by
        positivity
      calc
        levelMean T o 1 p.toReal n
            (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
              (evenSubseqRayCollapse T o x_ray nseq) ⇑f)
          = ((1 / (levelCard T o n : ℝ)) *
              (‖oddSubseqRaySymbol T o x_ray nseq p (x_ray n)‖ ^ p.toReal *
                ‖f o‖ ^ p.toReal)) ^ (1 / p.toReal) := by
            rw [levelMean_def, hsum]
        _ ≤ (‖f o‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow hlhs_nn hprod_le (by positivity)
        _ = ‖f o‖ := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ ≤ ‖f‖ := norm_apply_root_le hp0 f
  refine ⟨(memWeightedTreeHardy_iff_bddAbove T o 1 hp0.ne' hp_top).mpr
    ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact hmean_le n⟩, ?_⟩
  rw [hardyNorm_of_ne_zero_of_ne_top T o 1 hp0.ne' hp_top]
  exact ciSup_le hmean_le

/-- Even when both $M_\psi$ and $C_\varphi$ are unbounded, the weighted composition operator
$W_{\psi,\varphi}$ for `oddSubseqRaySymbol` and `evenSubseqRayCollapse` is bounded on
$\mathbb{T}_p$ ($0 < p < \infty$) for every strictly increasing subsequence `nseq`. -/
theorem isBoundedHardyOp_weightedComp_odd_even_subseq
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_mono : StrictMono nseq) :
    IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
        (evenSubseqRayCollapse T o x_ray nseq)) := by
  rw [isBoundedHardyOp_iff_exists_bound hp0 hp0]
  exact ⟨fun f ↦ (weightedComp_odd_even_subseq_bound hT hp0 hp_top hx hn_mono f).1,
    1, zero_le_one, fun f ↦ by
      simpa [one_mul] using (weightedComp_odd_even_subseq_bound hT hp0 hp_top hx hn_mono f).2⟩

/-- The weighted composition operator $W_{\psi,\varphi}$ for `oddSubseqRaySymbol` and
`evenSubseqRayCollapse` satisfies $\|W_{\psi,\varphi}\| \le 1$ on $\mathbb{T}_p$
($0 < p < \infty$). -/
theorem quasiOpNorm_weightedComp_odd_even_subseq_le_one
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n)
    (hn_mono : StrictMono nseq)
    (hW : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p
      (weightedCompMap (oddSubseqRaySymbol T o x_ray nseq p)
        (evenSubseqRayCollapse T o x_ray nseq))) :
    quasiOpNorm hW.clm ≤ 1 := by
  refine quasiOpNorm_le_bound hp0 hp0 hW.clm zero_le_one fun f ↦ ?_
  rw [one_mul, norm_def, hW.coe_clm_apply]
  exact (weightedComp_odd_even_subseq_bound hT hp0 hp_top hx hn_mono f).2

/-- On any locally finite tree $(T, o)$ with unbounded sphere cardinalities and a geodesic sphere
ray $(x_n)_{n \in \mathbb{N}}$, there exist $\psi : V \to \mathbb{C}$ and $\varphi : V \to V$ such
that neither $M_\psi$ nor $C_\varphi$ is bounded on $\mathbb{T}_p$ ($0 < p < \infty$), while
$W_{\psi,\varphi}$ is bounded with $\|W_{\psi,\varphi}\| \le 1$. -/
theorem exists_unbounded_mul_and_comp_bounded_weightedComp
    (hp0 : 0 < p) (hp_top : p ≠ ∞) (hc : ¬ BddAbove (Set.range (levelCard T o)))
    (hx : ∀ n : ℕ, x_ray n ∈ levelSphere T o n) :
    ∃ (ψ : V → ℂ) (φ : V → V),
      ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (mulMap ψ) ∧
      ¬ IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (compMap φ) ∧
      ∃ hW : IsBoundedHardyOp T hT o 1 isWeight_one p 1 isWeight_one p (weightedCompMap ψ φ),
        quasiOpNorm hW.clm ≤ 1 := by
  obtain ⟨nseq, hn_mono, hn_lim⟩ := exists_strictMono_tendsto_levelCard_atTop hc
  refine ⟨oddSubseqRaySymbol T o x_ray nseq p, evenSubseqRayCollapse T o x_ray nseq,
    not_isBoundedHardyOp_mul_oddSubseqRaySymbol hp0 hp_top hx hn_lim,
    not_isBoundedHardyOp_comp_evenSubseqRayCollapse hp0 hp_top hx hn_lim,
    isBoundedHardyOp_weightedComp_odd_even_subseq hp0 hp_top hx hn_mono,
    quasiOpNorm_weightedComp_odd_even_subseq_le_one hp0 hp_top hx hn_mono _⟩

end ThirdSeparation

/-! ### Concrete instantiations on `(binaryTreeGraph, [])` (`List Bool`) -/

section BinaryTreeSeparations

variable {p : ℝ≥0∞}

private theorem tendsto_levelCard_binaryTreeGraph_atTop :
    Tendsto (levelCard binaryTreeGraph []) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by
    rw [levelCard_binaryTreeGraph]
    exact hk.trans k.lt_two_pow_self.le⟩

/-- Concrete witness on `(binaryTreeGraph, [])` ($0 < p < \infty$): $M_\psi$ and $W_{\psi,\varphi}$
are bounded on $\mathbb{T}_p$ (with $\|W_{\psi,\varphi}\| \le 1$), whereas $C_\varphi$ is not
bounded on $\mathbb{T}_p$. -/
theorem binaryTree_bounded_mul_unbounded_comp_bounded_weightedComp
    (hp0 : 0 < p) (hp_top : p ≠ ∞) :
    IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (mulMap (radialRayIndicator binaryTreeRay)) ∧
    ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (compMap (radialRayCollapse binaryTreeGraph [] binaryTreeRay)) ∧
    ∃ hW : IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p
        1 isWeight_one p
        (weightedCompMap (radialRayIndicator binaryTreeRay)
          (radialRayCollapse binaryTreeGraph [] binaryTreeRay)),
      quasiOpNorm hW.clm ≤ 1 :=
  ⟨isBoundedHardyOp_mul_radialRayIndicator hp0,
    not_isBoundedHardyOp_comp_radialRayCollapse hp0 hp_top
      not_bddAbove_levelCard_binaryTreeGraph mem_levelSphere_binaryTreeRay,
    isBoundedHardyOp_weightedComp_radialRayIndicator_collapse hp0 hp_top
      mem_levelSphere_binaryTreeRay,
    quasiOpNorm_weightedComp_radialRayIndicator_collapse_le_one hp0 hp_top
      mem_levelSphere_binaryTreeRay _⟩

/-- Concrete witness on `(binaryTreeGraph, [])` ($0 < p < \infty$): $C_\varphi$ and
$W_{\psi,\varphi}$ are bounded on $\mathbb{T}_p$ (with $\|W_{\psi,\varphi}\| \le 1$), whereas
$M_\psi$ is not bounded on $\mathbb{T}_p$. -/
theorem binaryTree_unbounded_mul_bounded_comp_bounded_weightedComp
    (hp0 : 0 < p) (hp_top : p ≠ ∞) :
    ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (mulMap (radialRayPowerSymbol binaryTreeGraph [] binaryTreeRay p)) ∧
    IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (compMap (fun _ : List Bool ↦ [])) ∧
    ∃ hW : IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p
        1 isWeight_one p
        (weightedCompMap (radialRayPowerSymbol binaryTreeGraph [] binaryTreeRay p)
          (fun _ : List Bool ↦ [])),
      quasiOpNorm hW.clm ≤ 1 :=
  ⟨not_isBoundedHardyOp_mul_radialRayPowerSymbol hp0 hp_top
      not_bddAbove_levelCard_binaryTreeGraph mem_levelSphere_binaryTreeRay,
    isBoundedHardyOp_comp_const_root hp0,
    isBoundedHardyOp_weightedComp_radialRayPowerSymbol_const_root hp0 hp_top
      mem_levelSphere_binaryTreeRay,
    quasiOpNorm_weightedComp_radialRayPowerSymbol_const_root_le_one hp0 hp_top
      mem_levelSphere_binaryTreeRay _⟩

/-- Concrete witness on `(binaryTreeGraph, [])` ($0 < p < \infty$): neither $M_\psi$ nor
$C_\varphi$ is bounded on $\mathbb{T}_p$, yet $W_{\psi,\varphi}$ is bounded on $\mathbb{T}_p$ with
$\|W_{\psi,\varphi}\| \le 1$. -/
theorem binaryTree_unbounded_mul_unbounded_comp_bounded_weightedComp
    (hp0 : 0 < p) (hp_top : p ≠ ∞) :
    ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (mulMap (oddSubseqRaySymbol binaryTreeGraph [] binaryTreeRay id p)) ∧
    ¬ IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p 1 isWeight_one p
      (compMap (evenSubseqRayCollapse binaryTreeGraph [] binaryTreeRay id)) ∧
    ∃ hW : IsBoundedHardyOp binaryTreeGraph isTree_binaryTreeGraph [] 1 isWeight_one p
        1 isWeight_one p
        (weightedCompMap (oddSubseqRaySymbol binaryTreeGraph [] binaryTreeRay id p)
          (evenSubseqRayCollapse binaryTreeGraph [] binaryTreeRay id)),
      quasiOpNorm hW.clm ≤ 1 :=
  ⟨not_isBoundedHardyOp_mul_oddSubseqRaySymbol hp0 hp_top mem_levelSphere_binaryTreeRay
      tendsto_levelCard_binaryTreeGraph_atTop,
    not_isBoundedHardyOp_comp_evenSubseqRayCollapse hp0 hp_top mem_levelSphere_binaryTreeRay
      tendsto_levelCard_binaryTreeGraph_atTop,
    isBoundedHardyOp_weightedComp_odd_even_subseq hp0 hp_top mem_levelSphere_binaryTreeRay
      strictMono_id,
    quasiOpNorm_weightedComp_odd_even_subseq_le_one hp0 hp_top mem_levelSphere_binaryTreeRay
      strictMono_id _⟩

end BinaryTreeSeparations

end Papers.arxiv_2112_08323
