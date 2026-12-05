module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Krandel, Raanan Schul, "Iterating the
   Big‐Pieces operator and larger sets", arXiv:2108.01581, https://arxiv.org/abs/2108.01581,
   DOI: https://doi.org/10.1112/blms.12683. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01581.Defs
import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Ahlfors–David Regular Extension of Bounded Subsets

This module formalizes the quantitative Ahlfors–David regular extension theorem for bounded
nontrivial subsets of a $k$-Ahlfors–David regular set in a metric space, together with preservation
of the quantitative Big-Pieces property, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_01581.extensionBallRatio`, `Papers.arxiv_2108_01581.extensionADRConst`,
  `Papers.arxiv_2108_01581.extensionBPConst`: explicit quantitative constants for the small-ball
  ratio, Ahlfors–David regularity constant, and Big-Pieces constant of the extended set.
* `Papers.arxiv_2108_01581.exists_adr_extension`: for a $k$-Ahlfors–David regular set $E$ with
  constant $C_E$, a bounded nontrivial subset $G \subseteq E$, and any $A \ge 1$, constructs a
  closed extension $\tilde{G}$ with $G \subseteq \tilde{G} \subseteq E$,
  $\mathrm{infDist}(x, G) < 3 \mathrm{diam}(G) / A$ for all $x \in \tilde{G}$,
  `IsADRWith k (extensionADRConst k C_E A) G̃`, and preservation of `HasBigPiecesWith` with constant
  `extensionBPConst k C_E θ_E A`.
* `Papers.arxiv_2108_01581.exists_adr_extension_ball_subset`: corollary recording the small-ball
  inclusion `∃ y ∈ E, Metric.ball y (extensionBallRatio A * R) ∩ E ⊆ Metric.ball x R ∩ G̃`.
* `Papers.arxiv_2108_01581.exists_adr_extension_Icc_real`: concrete witness applying the extension
  theorem to `[0, 1] ⊆ ℝ`.

## Implementation notes

* Following Section 1 ("with more than one point"), `exists_adr_extension` makes `G.Nontrivial`
  ($\mathrm{diam}(G) > 0$) explicit so the net scales $4^{-n} D / A$ are strictly positive.
* In the small-ball inclusion proof for $n > 4$, the intermediate scale range
  $4^{-n} D / A \le R < 4^{-(n-3)} D / A$ is handled directly with $y = x$, and the net-chain
  bound accounts for the $4^{-(p-1)}$ radius index of $X_p$.

## Source correspondence

* `\label{l:lem-2}` (`BP_-_FINAL.tex`, Section 3, `arXiv:2108.01581`) —
  `Papers.arxiv_2108_01581.exists_adr_extension`,
  `Papers.arxiv_2108_01581.exists_adr_extension_ball_subset`,
  `Papers.arxiv_2108_01581.extensionBallRatio`,
  `Papers.arxiv_2108_01581.extensionADRConst`,
  `Papers.arxiv_2108_01581.extensionBPConst`.

## Formalization Notes

* In the concluding sentence of `\label{l:lem-2}` in `arXiv:2108.01581`, the Big-Pieces constant
  for $\tilde{G}$ is written $\theta(k, \theta_E, A)$ without $C_E$, whereas the proof combines the
  lower regularity bound for $E$ with the upper regularity bound for $\tilde{G}$ and requires $C_E$
  (see `Papers.arxiv_2108_01581.exists_counterexample_extension_bp_indep_of_adrConst` and
  `README.md#formalization-notes`); `Papers.arxiv_2108_01581.extensionBPConst` records the
  explicit dependence on
  $(k, C_E, \theta_E, A)$.
-/

@[expose] public section

namespace Papers.arxiv_2108_01581

open MeasureTheory Set
open scoped ENNReal MeasureTheory

section Constants

/-- Small-ball radius ratio `1 / (5120 * A)` in the Ahlfors–David regular extension lemma. -/
noncomputable def extensionBallRatio (A : ℝ) : ℝ :=
  1 / (20 * (4 : ℝ) ^ 4 * A)

/-- Explicit equational unfolding of `extensionBallRatio`. -/
lemma extensionBallRatio_def (A : ℝ) :
    extensionBallRatio A = 1 / (20 * (4 : ℝ) ^ 4 * A) :=
  rfl

/-- `extensionBallRatio A` is strictly positive whenever `0 < A`. -/
lemma extensionBallRatio_pos {A : ℝ} (hA : 0 < A) : 0 < extensionBallRatio A := by
  rw [extensionBallRatio_def]
  positivity

/-- `extensionBallRatio A` is strictly less than `1` whenever `1 ≤ A`. -/
lemma extensionBallRatio_lt_one {A : ℝ} (hA : 1 ≤ A) : extensionBallRatio A < 1 := by
  rw [extensionBallRatio_def]
  rw [div_lt_one (by positivity)]
  linarith

/-- Explicit Ahlfors–David regularity constant for the extended set in `exists_adr_extension`. -/
noncomputable def extensionADRConst (k C_E A : ℝ) : ℝ :=
  max C_E (C_E / (extensionBallRatio A) ^ k) + 1

/-- Explicit equational unfolding of `extensionADRConst`. -/
lemma extensionADRConst_def (k C_E A : ℝ) :
    extensionADRConst k C_E A = max C_E (C_E / (extensionBallRatio A) ^ k) + 1 :=
  rfl

/-- `1 < extensionADRConst k C_E A` whenever `1 < C_E`. -/
lemma one_lt_extensionADRConst {k C_E A : ℝ} (hCE : 1 < C_E) :
    1 < extensionADRConst k C_E A := by
  rw [extensionADRConst_def]
  linarith [le_max_left C_E (C_E / (extensionBallRatio A) ^ k)]

/-- `C_E < extensionADRConst k C_E A`. -/
lemma lt_extensionADRConst {k C_E A : ℝ} : C_E < extensionADRConst k C_E A := by
  rw [extensionADRConst_def]
  linarith [le_max_left C_E (C_E / (extensionBallRatio A) ^ k)]

/-- Explicit Big-Pieces constant for the extended set in `exists_adr_extension`. -/
noncomputable def extensionBPConst (k C_E θ_E A : ℝ) : ℝ :=
  θ_E * (extensionBallRatio A) ^ k / (C_E ^ 2 * (4 : ℝ) ^ k)

/-- Explicit equational unfolding of `extensionBPConst`. -/
lemma extensionBPConst_def (k C_E θ_E A : ℝ) :
    extensionBPConst k C_E θ_E A =
      θ_E * (extensionBallRatio A) ^ k / (C_E ^ 2 * (4 : ℝ) ^ k) :=
  rfl

/-- `extensionBPConst k C_E θ_E A` is strictly positive whenever `0 < C_E`, `0 < θ_E`, and
`0 < A`. -/
lemma extensionBPConst_pos {k C_E θ_E A : ℝ} (hCE : 0 < C_E) (hθ : 0 < θ_E) (hA : 0 < A) :
    0 < extensionBPConst k C_E θ_E A := by
  rw [extensionBPConst_def]
  have hc : 0 < extensionBallRatio A := extensionBallRatio_pos hA
  positivity

end Constants

section Construction

variable {X : Type*} [MetricSpace X]

/-- The `δ`-interior of a subset `S ⊆ E`: points of `S` whose open `δ`-ball inside `E` stays
within `S`. Equivalently, `x ∈ S` and `∀ z ∈ E \ S, δ ≤ dist x z`. -/
private def extInterior (E S : Set X) (δ : ℝ) : Set X :=
  {x ∈ S | ∀ z ∈ E \ S, δ ≤ dist x z}

private lemma mem_extInterior_iff {E S : Set X} {δ : ℝ} {x : X} :
    x ∈ extInterior E S δ ↔ x ∈ S ∧ ∀ z ∈ E \ S, δ ≤ dist x z :=
  Iff.rfl

private lemma extInterior_subset {E S : Set X} {δ : ℝ} : extInterior E S δ ⊆ S :=
  fun _ hx ↦ hx.1

private lemma ball_inter_subset_of_mem_extInterior {E S : Set X} {δ R : ℝ} {x : X}
    (hx : x ∈ extInterior E S δ) (hR : R ≤ δ) :
    Metric.ball x R ∩ E ⊆ S := by
  intro z ⟨hzb, hzE⟩
  by_contra hzS
  have h1 : δ ≤ dist x z := hx.2 z ⟨hzE, hzS⟩
  have h2 : dist x z < R := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hzb
  linarith

private lemma extInterior_mono {E S₁ S₂ : Set X} {δ₁ δ₂ : ℝ}
    (hS : S₁ ⊆ S₂) (hδ : δ₂ ≤ δ₁) :
    extInterior E S₁ δ₁ ⊆ extInterior E S₂ δ₂ := by
  intro x hx
  refine ⟨hS hx.1, fun z hz ↦ hδ.trans (hx.2 z ⟨hz.1, fun hz1 ↦ hz.2 (hS hz1)⟩)⟩

/-- Geometric sum bound `∑ i ∈ Finset.range n, (4 : ℝ)⁻¹ ^ i < 4 / 3`. -/
private lemma sum_inv_four_pow_lt (n : ℕ) :
    ∑ i ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ i < 4 / 3 := by
  have hgeom := geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1) n
  rw [hgeom]
  have hpos : (0 : ℝ) < ((4 : ℝ)⁻¹) ^ n := by positivity
  have heq : (((4 : ℝ)⁻¹) ^ n - 1) / ((4 : ℝ)⁻¹ - 1) = (4 / 3) * (1 - ((4 : ℝ)⁻¹) ^ n) := by ring
  rw [heq]
  nlinarith

/-- One inductive net step in the Ahlfors–David regular extension construction. -/
private structure ExtStage (X : Type*) where
  /-- The enlarged subset `G_n ⊆ E`. -/
  set : Set X
  /-- The maximal net `X_n` chosen to build `G_n` from `G_{n-1}` (empty at stage `0`). -/
  net : Set X

/-- Core inductive construction of `Gt` and its small-ball and distance estimates. -/
private lemma exists_extension_core {E G : Set X} {A : ℝ}
    (hE_closed : IsClosed E) (hGE : G ⊆ E) (hG_nt : G.Nontrivial)
    (hG_bd : Bornology.IsBounded G) (hA : 1 ≤ A) :
    ∃ Gt : Set X, G ⊆ Gt ∧ Gt ⊆ E ∧ IsClosed Gt ∧
      (∀ x ∈ Gt, Metric.infDist x G < 3 * Metric.diam G / A) ∧
      (∀ x ∈ Gt, ∀ R : ℝ, 0 < R → R < Metric.diam Gt →
        ∃ y ∈ E, Metric.ball y (extensionBallRatio A * R) ∩ E ⊆ Metric.ball x R ∩ Gt) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hD_pos : 0 < Metric.diam G := by
    obtain ⟨a, ha, b, hb, hne⟩ := hG_nt
    exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem hG_bd ha hb)
  let D : ℝ := Metric.diam G
  let δ : ℕ → ℝ := fun n ↦ ((4 : ℝ)⁻¹) ^ n * (D / A)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    dsimp only [δ]
    positivity
  have hδ_succ : ∀ n, δ (n + 1) = δ n / 4 := fun n ↦ by
    dsimp only [δ]
    rw [pow_succ]
    ring
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun n ↦ by
    rw [hδ_succ]
    linarith [hδ_pos n]
  let chooseNet : ∀ (n : ℕ) (S : Set X),
      {N : Set X // N ⊆ S \ extInterior E S (δ n) ∧
        Metric.IsSeparatedBy (δ n) N ∧
        S \ extInterior E S (δ n) ⊆ ⋃ t ∈ N, Metric.ball t (δ n)} :=
    fun n S ↦
      let hex := Metric.exists_maximal_isSeparatedBy (C := S \ extInterior E S (δ n)) (hδ_pos n)
      ⟨Classical.choose hex,
        (Classical.choose_spec hex).1,
        (Classical.choose_spec hex).2.1,
        (Classical.choose_spec hex).2.2.1⟩
  let stage : ℕ → ExtStage X := Nat.rec ⟨G, ∅⟩ fun n st ↦
    let net := (chooseNet n st.set).1
    ⟨st.set ∪ ⋃ t ∈ net, Metric.ball t (2 * δ n) ∩ E, net⟩
  let Gs : ℕ → Set X := fun n ↦ (stage n).set
  let Xs : ℕ → Set X := fun n ↦ (stage n).net
  have hGs_zero : Gs 0 = G := rfl
  have hGs_succ : ∀ n, Gs (n + 1) = Gs n ∪ ⋃ t ∈ Xs (n + 1), Metric.ball t (2 * δ n) ∩ E :=
    fun _ ↦ rfl
  have hXs_sub : ∀ n, Xs (n + 1) ⊆ Gs n \ extInterior E (Gs n) (δ n) :=
    fun n ↦ (chooseNet n (Gs n)).2.1
  have hXs_cov : ∀ n, Gs n \ extInterior E (Gs n) (δ n) ⊆ ⋃ t ∈ Xs (n + 1), Metric.ball t (δ n) :=
    fun n ↦ (chooseNet n (Gs n)).2.2.2
  have hGs_mono : Monotone Gs := monotone_nat_of_le_succ fun n ↦ by
    rw [hGs_succ]
    exact subset_union_left
  have hGs_sub_E : ∀ n, Gs n ⊆ E := by
    intro n
    induction n with
    | zero => exact hGE
    | succ n ih =>
      rw [hGs_succ]
      exact union_subset ih (iUnion₂_subset fun _ _ ↦ inter_subset_right)
  have hXs_sub_E : ∀ n, Xs (n + 1) ⊆ E := fun n ↦
    (hXs_sub n).trans (sdiff_subset.trans (hGs_sub_E n))
  -- Every point of `Gs n` enters `extInterior E (Gs (n + 1)) (δ (n + 1))`
  have hGs_sub_int_succ : ∀ n, Gs n ⊆ extInterior E (Gs (n + 1)) (δ (n + 1)) := by
    intro n x hx
    by_cases hint : x ∈ extInterior E (Gs n) (δ n)
    · exact extInterior_mono (hGs_mono (Nat.le_succ n)) (hδ_anti (Nat.le_succ n)) hint
    · refine ⟨hGs_mono (Nat.le_succ n) hx, fun z hz ↦ ?_⟩
      rcases mem_iUnion₂.mp (hXs_cov n ⟨hx, hint⟩) with ⟨t, ht, hxt⟩
      have hxt_lt : dist x t < δ n := Metric.mem_ball.mp hxt
      have htz_ge : 2 * δ n ≤ dist z t := by
        by_contra hlt
        push Not at hlt
        have hz_in : z ∈ Gs (n + 1) := by
          rw [hGs_succ]
          exact Or.inr (mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball.mpr hlt, hz.1⟩)
        exact hz.2 hz_in
      have htri : dist z t ≤ dist z x + dist x t := dist_triangle z x t
      rw [dist_comm z x] at htri
      rw [hδ_succ]
      linarith [hδ_pos n]
  -- Distance of every point in `Gs n` to `G`
  have hGs_dist : ∀ n, ∀ x ∈ Gs n,
      ∃ g ∈ G, dist x g ≤ (2 * D / A) * ∑ i ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨x, hx, by simp⟩
    | succ n ih =>
      intro x hx
      rw [hGs_succ] at hx
      rcases hx with hx | hx
      · obtain ⟨g, hg, hdist⟩ := ih x hx
        refine ⟨g, hg, hdist.trans ?_⟩
        rw [Finset.sum_range_succ]
        have hterm : 0 ≤ (2 * D / A) * ((4 : ℝ)⁻¹) ^ n := by positivity
        linarith [mul_add (2 * D / A) (∑ i ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ i) (((4 : ℝ)⁻¹) ^ n)]
      · rcases mem_iUnion₂.mp hx with ⟨t, ht, hxt, -⟩
        have ht_in : t ∈ Gs n := (hXs_sub n ht).1
        obtain ⟨g, hg, htg⟩ := ih t ht_in
        refine ⟨g, hg, ?_⟩
        have hxt_lt : dist x t < 2 * δ n := Metric.mem_ball.mp hxt
        have h2δ : 2 * δ n = (2 * D / A) * ((4 : ℝ)⁻¹) ^ n := by
          dsimp only [δ]
          ring
        calc dist x g
          _ ≤ dist x t + dist t g := dist_triangle x t g
          _ ≤ 2 * δ n + (2 * D / A) * ∑ i ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ i := by linarith
          _ = (2 * D / A) * ∑ i ∈ Finset.range (n + 1), ((4 : ℝ)⁻¹) ^ i := by
            rw [Finset.sum_range_succ, mul_add, h2δ]
            ring
  -- Define `Gt`
  let U : Set X := ⋃ n, Gs n
  let Gt : Set X := closure U
  have hG_sub_U : G ⊆ U := fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩
  have hU_sub_Gt : U ⊆ Gt := subset_closure
  have hG_sub_Gt : G ⊆ Gt := hG_sub_U.trans hU_sub_Gt
  have hU_sub_E : U ⊆ E := iUnion_subset hGs_sub_E
  have hGt_sub_E : Gt ⊆ E := closure_minimal hU_sub_E hE_closed
  -- Distance of every point in `Gt` to `G`
  have hU_infDist : ∀ x ∈ U, Metric.infDist x G ≤ (8 / 3) * (D / A) := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨n, hxn⟩
    obtain ⟨g, hg, hdist⟩ := hGs_dist n x hxn
    have hsum := sum_inv_four_pow_lt n
    have hcoeff : 0 < 2 * D / A := by positivity
    calc Metric.infDist x G
      _ ≤ dist x g := Metric.infDist_le_dist_of_mem hg
      _ ≤ (2 * D / A) * ∑ i ∈ Finset.range n, ((4 : ℝ)⁻¹) ^ i := hdist
      _ ≤ (2 * D / A) * (4 / 3) := (mul_le_mul_of_nonneg_left hsum.le hcoeff.le)
      _ = (8 / 3) * (D / A) := by ring
  have hGt_infDist : ∀ x ∈ Gt, Metric.infDist x G ≤ (8 / 3) * (D / A) := by
    intro x hx
    have hclosed : IsClosed {y : X | Metric.infDist y G ≤ (8 / 3) * (D / A)} :=
      isClosed_le (Metric.continuous_infDist_pt G) continuous_const
    exact closure_minimal (fun y hy ↦ hU_infDist y hy) hclosed hx
  have hGt_infDist_lt : ∀ x ∈ Gt, Metric.infDist x G < 3 * D / A := by
    intro x hx
    have h := hGt_infDist x hx
    have hDA : 0 < D / A := div_pos hD_pos hA_pos
    have hlt : (8 / 3) * (D / A) < 3 * D / A := by
      rw [show 3 * D / A = 3 * (D / A) by ring]
      linarith
    exact h.trans_lt hlt
  -- Diameter bound `diam Gt < 10 * D`
  have hGt_bd : Bornology.IsBounded Gt := by
    obtain ⟨g₀, hg₀⟩ := hG_nt.nonempty
    refine Metric.isBounded_iff_subset_closedBall g₀ |>.mpr ⟨D + 3 * D / A, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    obtain ⟨g, hg, hxg⟩ : ∃ g ∈ G, dist x g < 3 * D / A :=
      (Metric.infDist_lt_iff hG_nt.nonempty).mp (hGt_infDist_lt x hx)
    have hgg₀ : dist g g₀ ≤ D := Metric.dist_le_diam_of_mem hG_bd hg hg₀
    linarith [dist_triangle x g g₀]
  have hGt_diam_lt : Metric.diam Gt < 10 * D := by
    have hle : Metric.diam Gt ≤ D + 6 * D / A := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      obtain ⟨gx, hgx, hdistx⟩ := (Metric.infDist_lt_iff hG_nt.nonempty).mp (hGt_infDist_lt x hx)
      obtain ⟨gy, hgy, hdisty⟩ := (Metric.infDist_lt_iff hG_nt.nonempty).mp (hGt_infDist_lt y hy)
      have hgxgy : dist gx gy ≤ D := Metric.dist_le_diam_of_mem hG_bd hgx hgy
      have h1 : dist x y ≤ dist x gx + dist gx y := dist_triangle x gx y
      have h2 : dist gx y ≤ dist gx gy + dist gy y := dist_triangle gx gy y
      rw [dist_comm gy y] at h2
      have h6eq : 6 * D / A = 3 * D / A + 3 * D / A := by ring
      rw [h6eq]
      linarith
    have hDA : D / A ≤ D := div_le_self hD_pos.le hA
    have h6DA : 6 * D / A ≤ 6 * D := by
      rw [show 6 * D / A = 6 * (D / A) by ring]
      linarith
    linarith
  -- Net-chain lemma: for `p ≥ 1`, any `w ∈ Gs p \ extInterior E (Gs (p - 1)) (δ (p - 1))`
  -- lies within `2 * δ (p - 1)` of some `t ∈ Xs p`.
  have hstep_net : ∀ (p : ℕ), ∀ w ∈ Gs (p + 1), w ∉ extInterior E (Gs p) (δ p) →
      ∃ t ∈ Xs (p + 1), dist w t < 2 * δ p := by
    intro p w hw hnot
    rw [hGs_succ] at hw
    rcases hw with hw | hw
    · rcases mem_iUnion₂.mp (hXs_cov p ⟨hw, hnot⟩) with ⟨t, ht, hwt⟩
      exact ⟨t, ht, (Metric.mem_ball.mp hwt).trans (by linarith [hδ_pos p])⟩
    · rcases mem_iUnion₂.mp hw with ⟨t, ht, hwt, -⟩
      exact ⟨t, ht, Metric.mem_ball.mp hwt⟩
  -- For `q ≥ 1`, `Xs (q + 1) ⊆ Gs q \ extInterior E (Gs (q - 1)) (δ (q - 1))`
  -- because `Gs (q - 1) ⊆ extInterior E (Gs q) (δ q)`!
  have hnet_prev : ∀ (q : ℕ), ∀ t ∈ Xs (q + 2),
      ∃ s ∈ Xs (q + 1), dist t s < 2 * δ q := by
    intro q t ht
    have ht_diff := hXs_sub (q + 1) ht
    have ht_not_prev : t ∉ Gs q := fun hq ↦ ht_diff.2 (hGs_sub_int_succ q hq)
    have ht_not_int : t ∉ extInterior E (Gs q) (δ q) :=
      fun hi ↦ ht_not_prev (extInterior_subset hi)
    exact hstep_net q t ht_diff.1 ht_not_int
  -- Iterated chain bound: from `x ∈ Xs (n + 1)` down to `k ≤ n`, find `y ∈ Xs (k + 1)` with
  -- `dist x y < (8 / 3) * δ k`
  have hnet_chain : ∀ (k d : ℕ), ∀ x ∈ Xs (k + d + 1),
      ∃ y ∈ Xs (k + 1), dist x y ≤ (2 * D / A) * ∑ i ∈ Finset.Ico k (k + d), ((4 : ℝ)⁻¹) ^ i := by
    intro k d
    induction d with
    | zero =>
      intro x hx
      exact ⟨x, hx, by simp⟩
    | succ d ih =>
      intro x hx
      have hx' : x ∈ Xs ((k + d) + 2) := by
        simpa [Nat.add_assoc] using hx
      obtain ⟨s, hs, hxs⟩ := hnet_prev (k + d) x hx'
      obtain ⟨y, hy, hsy⟩ := ih s hs
      refine ⟨y, hy, ?_⟩
      have h2δ : 2 * δ (k + d) = (2 * D / A) * ((4 : ℝ)⁻¹) ^ (k + d) := by
        dsimp only [δ]
        ring
      have hsum :
          ∑ i ∈ Finset.Ico k (k + (d + 1)), ((4 : ℝ)⁻¹) ^ i =
            ∑ i ∈ Finset.Ico k (k + d), ((4 : ℝ)⁻¹) ^ i + ((4 : ℝ)⁻¹) ^ (k + d) := by
        rw [show k + (d + 1) = (k + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      calc dist x y
        _ ≤ dist x s + dist s y := dist_triangle x s y
        _ ≤ 2 * δ (k + d) + (2 * D / A) * ∑ i ∈ Finset.Ico k (k + d), ((4 : ℝ)⁻¹) ^ i := by
          linarith
        _ = (2 * D / A) * ∑ i ∈ Finset.Ico k (k + (d + 1)), ((4 : ℝ)⁻¹) ^ i := by
          rw [hsum, mul_add, h2δ]
          ring
  -- Helper: geometric tail sum `∑ i ∈ Finset.Ico k (k + d), (4⁻¹)^i < (4/3) * (4⁻¹)^k`
  have htail_sum : ∀ k d : ℕ,
      ∑ i ∈ Finset.Ico k (k + d), ((4 : ℝ)⁻¹) ^ i < (4 / 3) * ((4 : ℝ)⁻¹) ^ k := by
    intro k d
    have hshift :
        ∑ i ∈ Finset.Ico k (k + d), ((4 : ℝ)⁻¹) ^ i =
          ((4 : ℝ)⁻¹) ^ k * ∑ j ∈ Finset.range d, ((4 : ℝ)⁻¹) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, show k + d - k = d by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
    rw [hshift]
    have hpos : (0 : ℝ) < ((4 : ℝ)⁻¹) ^ k := by positivity
    have hlt := sum_inv_four_pow_lt d
    nlinarith
  -- Small-ball lemma on `U = ⋃ n, Gs n` with ratio `c' = 1 / (10 * 4^4 * A)`
  let c' : ℝ := 1 / (10 * (4 : ℝ) ^ 4 * A)
  have hc'_pos : 0 < c' := by dsimp only [c']; positivity
  have hc'_le_one : c' ≤ 1 := by
    dsimp only [c']
    rw [div_le_one (by positivity)]
    linarith
  have hsmall_U : ∀ x ∈ U, ∀ R : ℝ, 0 < R → R < Metric.diam Gt →
      ∃ y ∈ E, Metric.ball y (c' * R) ∩ E ⊆ Metric.ball x R ∩ Gt := by
    intro x hx R hR hR_diam
    have hR_lt_10D : R < 10 * D := hR_diam.trans hGt_diam_lt
    -- Existence of `n` such that `x ∈ extInterior E (Gs n) (δ n)`
    have hex_n : ∃ n : ℕ, x ∈ extInterior E (Gs n) (δ n) := by
      rcases mem_iUnion.mp hx with ⟨m, hxm⟩
      exact ⟨m + 1, hGs_sub_int_succ m hxm⟩
    classical
    let n : ℕ := Nat.find hex_n
    have hn_mem : x ∈ extInterior E (Gs n) (δ n) := Nat.find_spec hex_n
    have hn_min : ∀ j < n, x ∉ extInterior E (Gs j) (δ j) := fun j hj ↦ Nat.find_min hex_n hj
    have hball_at_n : Metric.ball x (δ n) ∩ E ⊆ Gt :=
      (ball_inter_subset_of_mem_extInterior hn_mem le_rfl).trans
        (fun z hz ↦ hU_sub_Gt (mem_iUnion.mpr ⟨n, hz⟩))
    -- Case 1: `n ≤ 4`
    by_cases hn4 : n ≤ 4
    · refine ⟨x, hU_sub_E hx, fun z ⟨hzb, hzE⟩ ↦ ?_⟩
      have hδ4_le : δ 4 ≤ δ n := hδ_anti hn4
      have hc'R_lt : c' * R < δ 4 := by
        dsimp only [c', δ]
        have h1 : 1 / (10 * (4 : ℝ) ^ 4 * A) * R < 1 / (10 * (4 : ℝ) ^ 4 * A) * (10 * D) :=
          mul_lt_mul_of_pos_left hR_lt_10D (by positivity)
        have h2 : 1 / (10 * (4 : ℝ) ^ 4 * A) * (10 * D) = ((4 : ℝ)⁻¹) ^ 4 * (D / A) := by
          field_simp
        linarith
      have hzc' : dist z x < c' * R := Metric.mem_ball.mp hzb
      have hz_in_n : z ∈ Metric.ball x (δ n) ∩ E :=
        ⟨Metric.mem_ball.mpr (hzc'.trans (hc'R_lt.trans_le hδ4_le)), hzE⟩
      refine ⟨Metric.mem_ball.mpr (hzc'.trans_le (mul_le_of_le_one_left hR.le hc'_le_one)),
        hball_at_n hz_in_n⟩
    · -- Case 2: `n > 4`, i.e., `5 ≤ n`
      push Not at hn4
      -- Subcase 2a: `R < δ (n - 3)` (covers both `R < δ n` and `δ n ≤ R < δ (n - 3)`!)
      by_cases hR_small : R < δ (n - 3)
      · refine ⟨x, hU_sub_E hx, fun z ⟨hzb, hzE⟩ ↦ ?_⟩
        have hc'R_lt : c' * R < δ n := by
          have hpow : δ (n - 3) = (4 : ℝ) ^ 3 * δ n := by
            dsimp only [δ]
            have hsub : n = (n - 3) + 3 := by omega
            conv_rhs => rw [hsub, pow_add]
            field_simp
          have h1 : c' * R < c' * δ (n - 3) := mul_lt_mul_of_pos_left hR_small hc'_pos
          have h2 : c' * δ (n - 3) ≤ δ n := by
            rw [hpow]
            dsimp only [c']
            have hδn_pos : 0 < δ n := hδ_pos n
            have hcoeff : 1 / (10 * (4 : ℝ) ^ 4 * A) * (4 : ℝ) ^ 3 ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one (by positivity)]
              nlinarith [hA]
            nlinarith
          exact h1.trans_le h2
        have hzc' : dist z x < c' * R := Metric.mem_ball.mp hzb
        refine ⟨Metric.mem_ball.mpr (hzc'.trans_le (mul_le_of_le_one_left hR.le hc'_le_one)),
          hball_at_n ⟨Metric.mem_ball.mpr (hzc'.trans hc'R_lt), hzE⟩⟩
      · -- Subcase 2b: `δ (n - 3) ≤ R < 10 * D`
        push Not at hR_small
        -- First step: from `x ∈ Gs n \ extInterior E (Gs (n - 1)) (δ (n - 1))` to `x_n ∈ Xs n`
        have hn_pos : 1 ≤ n := by omega
        have hx_Gs : x ∈ Gs ((n - 1) + 1) := by
          simpa [Nat.sub_add_cancel hn_pos] using extInterior_subset hn_mem
        have hx_not : x ∉ extInterior E (Gs (n - 1)) (δ (n - 1)) := hn_min (n - 1) (by omega)
        obtain ⟨xn, hxn_mem, hxxn⟩ := hstep_net (n - 1) x hx_Gs hx_not
        -- Subcase 2b-i: `D / A ≤ R < 10 * D`: chain down to `Xs 3` (index `k = 2`)
        by_cases hR_big : D / A ≤ R
        · have hxn_eq : xn ∈ Xs (2 + (n - 3) + 1) := by
            have : 2 + (n - 3) + 1 = (n - 1) + 1 := by omega
            rwa [this]
          obtain ⟨y, hy_mem, hxny⟩ := hnet_chain 2 (n - 3) xn hxn_eq
          refine ⟨y, hXs_sub_E 2 hy_mem, fun z ⟨hzb, hzE⟩ ↦ ?_⟩
          have hy_ball : Metric.ball y (2 * δ 2) ∩ E ⊆ Gt := by
            intro w hw
            have hw3 : w ∈ Gs (2 + 1) := by
              rw [hGs_succ 2]
              exact Or.inr (mem_iUnion₂.mpr ⟨y, hy_mem, hw⟩)
            exact hU_sub_Gt (mem_iUnion.mpr ⟨3, hw3⟩)
          have hc'R_lt_δ4 : c' * R < δ 4 := by
            dsimp only [c', δ]
            have h1 : 1 / (10 * (4 : ℝ) ^ 4 * A) * R < 1 / (10 * (4 : ℝ) ^ 4 * A) * (10 * D) :=
              mul_lt_mul_of_pos_left hR_lt_10D (by positivity)
            have h2 : 1 / (10 * (4 : ℝ) ^ 4 * A) * (10 * D) = ((4 : ℝ)⁻¹) ^ 4 * (D / A) := by
              field_simp
            linarith
          have hδ4_le_2δ2 : δ 4 ≤ 2 * δ 2 := by
            dsimp only [δ]
            have hDA : 0 < D / A := div_pos hD_pos hA_pos
            nlinarith
          have hzy : dist z y < c' * R := Metric.mem_ball.mp hzb
          have hz_in_Gt : z ∈ Gt :=
            hy_ball ⟨Metric.mem_ball.mpr (hzy.trans (hc'R_lt_δ4.trans_le hδ4_le_2δ2)), hzE⟩
          -- Distance `dist x y`: `dist x xn < 2 * δ (n - 1)` and `dist xn y < (8/3) * δ 2`
          have hxn_y_lt : dist xn y < (8 / 3) * δ 2 := by
            have ht := htail_sum 2 (n - 3)
            have hcoeff : 0 < 2 * D / A := by positivity
            have h1 : (2 * D / A) * ∑ i ∈ Finset.Ico 2 (2 + (n - 3)), ((4 : ℝ)⁻¹) ^ i <
                (2 * D / A) * ((4 / 3) * ((4 : ℝ)⁻¹) ^ 2) :=
              mul_lt_mul_of_pos_left ht hcoeff
            have h2 : (2 * D / A) * ((4 / 3) * ((4 : ℝ)⁻¹) ^ 2) = (8 / 3) * δ 2 := by
              dsimp only [δ]
              ring
            linarith
          have hδn1_le : δ (n - 1) ≤ δ 4 := hδ_anti (by omega)
          have hxy_lt : dist x y < (1 / 2) * (D / A) := by
            have htri : dist x y ≤ dist x xn + dist xn y := dist_triangle x xn y
            have hnum : 2 * δ 4 + (8 / 3) * δ 2 < (1 / 2) * (D / A) := by
              dsimp only [δ]
              have hDA : 0 < D / A := div_pos hD_pos hA_pos
              nlinarith
            linarith
          have hzx_lt : dist z x < R := by
            have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
            rw [dist_comm y x] at htri
            have hδ4_lt : δ 4 < (1 / 2) * (D / A) := by
              dsimp only [δ]
              have hDA : 0 < D / A := div_pos hD_pos hA_pos
              nlinarith
            linarith
          exact ⟨Metric.mem_ball.mpr hzx_lt, hz_in_Gt⟩
        · -- Subcase 2b-ii: `δ (n - 3) ≤ R < D / A = δ 0`
          push Not at hR_big
          -- Pick the minimal `m ≤ n - 3` such that `δ m ≤ R`
          have hex_m : ∃ m : ℕ, δ m ≤ R := ⟨n - 3, hR_small⟩
          let m : ℕ := Nat.find hex_m
          have hm_le_R : δ m ≤ R := Nat.find_spec hex_m
          have hm_le_n3 : m ≤ n - 3 := Nat.find_min' hex_m hR_small
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0] at hm_le_R
            dsimp only [δ] at hm_le_R
            rw [pow_zero, one_mul] at hm_le_R
            linarith
          have hR_lt_prev : R < δ (m - 1) := by
            have hnot := Nat.find_min hex_m (show m - 1 < m by omega)
            push Not at hnot
            exact hnot
          -- Note `R < 4 * δ m`
          have hR_lt_4δm : R < 4 * δ m := by
            have hstep : δ m = δ (m - 1) / 4 := by
              have h := hδ_succ (m - 1)
              rwa [Nat.sub_add_cancel hm_pos] at h
            linarith
          -- Chain from `xn ∈ Xs n` down to `Xs (m + 3)`
          -- (index `k = m + 2`, steps `d = n - (m + 3)`)
          have hxn_eq : xn ∈ Xs ((m + 2) + (n - (m + 3)) + 1) := by
            have : (m + 2) + (n - (m + 3)) + 1 = (n - 1) + 1 := by omega
            rwa [this]
          obtain ⟨y, hy_mem, hxny⟩ := hnet_chain (m + 2) (n - (m + 3)) xn hxn_eq
          refine ⟨y, hXs_sub_E (m + 2) hy_mem, fun z ⟨hzb, hzE⟩ ↦ ?_⟩
          have hy_ball : Metric.ball y (2 * δ (m + 2)) ∩ E ⊆ Gt := by
            intro w hw
            have hw_in : w ∈ Gs ((m + 2) + 1) := by
              rw [hGs_succ (m + 2)]
              exact Or.inr (mem_iUnion₂.mpr ⟨y, hy_mem, hw⟩)
            exact hU_sub_Gt (mem_iUnion.mpr ⟨m + 3, hw_in⟩)
          have hc'R_lt_δm3 : c' * R < δ (m + 3) := by
            have h1 : c' * R < c' * (4 * δ m) := mul_lt_mul_of_pos_left hR_lt_4δm hc'_pos
            have h2 : c' * (4 * δ m) ≤ δ (m + 3) := by
              dsimp only [c', δ]
              rw [pow_add]
              have hDA : 0 < D / A := div_pos hD_pos hA_pos
              have hpow_pos : 0 < ((4 : ℝ)⁻¹) ^ m := by positivity
              have hcoeff : 1 / (10 * (4 : ℝ) ^ 4 * A) * 4 ≤ ((4 : ℝ)⁻¹) ^ 3 := by
                have hA1 : (1 : ℝ) ≤ A := hA
                have hden : (0 : ℝ) < 10 * (4 : ℝ) ^ 4 * A := by positivity
                rw [one_div_mul_eq_div, div_le_iff₀ hden]
                nlinarith
              nlinarith [mul_pos hpow_pos hDA]
            exact h1.trans_le h2
          have hδm3_le_2δm2 : δ (m + 3) ≤ 2 * δ (m + 2) := by
            rw [hδ_succ]
            linarith [hδ_pos (m + 2)]
          have hzy : dist z y < c' * R := Metric.mem_ball.mp hzb
          have hz_in_Gt : z ∈ Gt :=
            hy_ball ⟨Metric.mem_ball.mpr (hzy.trans (hc'R_lt_δm3.trans_le hδm3_le_2δm2)), hzE⟩
          have hxn_y_lt : dist xn y < (8 / 3) * δ (m + 2) := by
            have ht := htail_sum (m + 2) (n - (m + 3))
            have hcoeff : 0 < 2 * D / A := by positivity
            have h1 : (2 * D / A) * ∑ i ∈ Finset.Ico (m + 2) ((m + 2) + (n - (m + 3))),
                ((4 : ℝ)⁻¹) ^ i < (2 * D / A) * ((4 / 3) * ((4 : ℝ)⁻¹) ^ (m + 2)) :=
              mul_lt_mul_of_pos_left ht hcoeff
            have h2 : (2 * D / A) * ((4 / 3) * ((4 : ℝ)⁻¹) ^ (m + 2)) = (8 / 3) * δ (m + 2) := by
              dsimp only [δ]
              ring
            linarith
          have hδn1_le : δ (n - 1) ≤ δ (m + 2) := hδ_anti (by omega)
          have hδm2_eq : δ (m + 2) = δ m / 16 := by
            rw [hδ_succ, hδ_succ]
            ring
          have hδm3_eq : δ (m + 3) = δ m / 64 := by
            rw [hδ_succ, hδm2_eq]
            ring
          have hzx_lt : dist z x < R := by
            have h1 : dist z x ≤ dist z y + dist y x := dist_triangle z y x
            have h2 : dist y x ≤ dist y xn + dist xn x := dist_triangle y xn x
            rw [dist_comm y xn, dist_comm xn x] at h2
            have hδm_pos : 0 < δ m := hδ_pos m
            linarith
          exact ⟨Metric.mem_ball.mpr hzx_lt, hz_in_Gt⟩
  -- Extend small-ball lemma from `U` to `Gt = closure U` by halving `c'`
  refine ⟨Gt, hG_sub_Gt, hGt_sub_E, isClosed_closure, hGt_infDist_lt, fun x hx R hR hR_diam ↦ ?_⟩
  obtain ⟨t, htU, hxt⟩ := Metric.mem_closure_iff.mp hx (R / 4) (by positivity)
  have hR2_pos : 0 < R / 2 := half_pos hR
  have hR2_diam : R / 2 < Metric.diam Gt := (half_lt_self hR).trans hR_diam
  obtain ⟨y, hyE, hy_sub⟩ := hsmall_U t htU (R / 2) hR2_pos hR2_diam
  have hratio : extensionBallRatio A * R = c' * (R / 2) := by
    rw [extensionBallRatio_def]
    dsimp only [c']
    ring
  refine ⟨y, hyE, fun z hz ↦ ?_⟩
  rw [hratio] at hz
  have hzt := hy_sub hz
  refine ⟨Metric.mem_ball.mpr ?_, hzt.2⟩
  have h1 : dist z t < R / 2 := Metric.mem_ball.mp hzt.1
  have h2 : dist t x < R / 4 := by
    rw [dist_comm]
    exact hxt
  linarith [dist_triangle z t x]

end Construction

section MainTheorem

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Quantitative Ahlfors–David regular extension with small-ball inclusion: given a
`k`-Ahlfors–David regular set `E` with constant `C_E`, a bounded nontrivial subset `G ⊆ E`, and
`1 ≤ A`, there exists a closed set `Gt` with `G ⊆ Gt ⊆ E`, `infDist x G < 3 * diam G / A` for all
`x ∈ Gt`, the small-ball inclusion at ratio `extensionBallRatio A`, Ahlfors–David regularity with
constant `extensionADRConst k C_E A`, and preservation of `HasBigPiecesWith` with constant
`extensionBPConst k C_E θ_E A`. -/
theorem exists_adr_extension_ball_subset
    {k C_E A : ℝ} {E G : Set X}
    (hE : IsADRWith k C_E E) (hGE : G ⊆ E) (hG_nt : G.Nontrivial)
    (hG_bd : Bornology.IsBounded G) (hA : 1 ≤ A) :
    ∃ Gt : Set X, G ⊆ Gt ∧ Gt ⊆ E ∧
      (∀ x ∈ Gt, Metric.infDist x G < 3 * Metric.diam G / A) ∧
      (∀ x ∈ Gt, ∀ R : ℝ, 0 < R → R < Metric.diam Gt →
        ∃ y ∈ E, Metric.ball y (extensionBallRatio A * R) ∩ E ⊆ Metric.ball x R ∩ Gt) ∧
      IsADRWith k (extensionADRConst k C_E A) Gt ∧
      (∀ {ℱ : Set (Set X)} {θ_E : ℝ}, HasBigPiecesWith k θ_E ℱ E →
        HasBigPiecesWith k (extensionBPConst k C_E θ_E A) ℱ Gt) := by
  obtain ⟨Gt, hGGt, hGtE, hGt_closed, hdist, hsmall⟩ :=
    exists_extension_core hE.isClosed hGE hG_nt hG_bd hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hCE_pos : 0 < C_E := hE.C_pos
  have hc_pos : 0 < extensionBallRatio A := extensionBallRatio_pos hA_pos
  have hc_lt_one : extensionBallRatio A < 1 := extensionBallRatio_lt_one hA
  have hGt_nt : Gt.Nontrivial := hG_nt.mono hGGt
  have hD_pos : 0 < Metric.diam G := by
    obtain ⟨a, ha, b, hb, hne⟩ := hG_nt
    exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem hG_bd ha hb)
  have hGt_bd : Bornology.IsBounded Gt := by
    obtain ⟨g₀, hg₀⟩ := hG_nt.nonempty
    refine Metric.isBounded_iff_subset_closedBall g₀ |>.mpr ⟨Metric.diam G + 3 * Metric.diam G / A,
      fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    obtain ⟨g, hg, hxg⟩ := (Metric.infDist_lt_iff hG_nt.nonempty).mp (hdist x hx)
    have hgg₀ : dist g g₀ ≤ Metric.diam G := Metric.dist_le_diam_of_mem hG_bd hg hg₀
    linarith [dist_triangle x g g₀]
  have hGt_diam_pos : 0 < Metric.diam Gt := by
    obtain ⟨a, ha, b, hb, hne⟩ := hGt_nt
    exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem hGt_bd ha hb)
  have hGt_ediam : Metric.ediam Gt = ENNReal.ofReal (Metric.diam Gt) :=
    (ENNReal.ofReal_toReal (Bornology.IsBounded.ediam_ne_top hGt_bd)).symm
  have hGt_ediam_le_E : Metric.ediam Gt ≤ Metric.ediam E := Metric.ediam_mono hGtE
  have hGt_ADR : IsADRWith k (extensionADRConst k C_E A) Gt := by
    refine ⟨hGt_closed, hGt_nt, one_lt_extensionADRConst hE.one_lt_C, ?_, ?_⟩
    · intro x hx R hR hRd
      rw [hGt_ediam] at hRd
      have hR_lt : R < Metric.diam Gt := (ENNReal.ofReal_lt_ofReal_iff hGt_diam_pos).mp hRd
      obtain ⟨y, hyE, hy_sub⟩ := hsmall x hx R hR hR_lt
      have hcR_pos : 0 < extensionBallRatio A * R := mul_pos hc_pos hR
      have hcR_ediam : ENNReal.ofReal (extensionBallRatio A * R) < Metric.ediam E := by
        calc ENNReal.ofReal (extensionBallRatio A * R)
          _ < ENNReal.ofReal R :=
            (ENNReal.ofReal_lt_ofReal_iff hR).mpr (mul_lt_of_lt_one_left hR hc_lt_one)
          _ < Metric.ediam Gt := by rwa [hGt_ediam]
          _ ≤ Metric.ediam E := hGt_ediam_le_E
      have hlow_E := hE.lt_hausdorffMeasure_inter_ball hyE hcR_pos hcR_ediam
      have hcoeff_le : (extensionADRConst k C_E A)⁻¹ ≤
          C_E⁻¹ * (extensionBallRatio A) ^ k := by
        have hC_ge : C_E / (extensionBallRatio A) ^ k ≤ extensionADRConst k C_E A := by
          rw [extensionADRConst_def]
          linarith [le_max_right C_E (C_E / (extensionBallRatio A) ^ k)]
        have hpos_lhs : 0 < C_E / (extensionBallRatio A) ^ k :=
          div_pos hCE_pos (Real.rpow_pos_of_pos hc_pos k)
        have hinv := inv_anti₀ hpos_lhs hC_ge
        have heq : (C_E / (extensionBallRatio A) ^ k)⁻¹ = C_E⁻¹ * (extensionBallRatio A) ^ k := by
          rw [inv_div, div_eq_inv_mul]
        rwa [heq] at hinv
      have hle_real : (extensionADRConst k C_E A)⁻¹ * R ^ k ≤
          C_E⁻¹ * (extensionBallRatio A * R) ^ k := by
        rw [Real.mul_rpow hc_pos.le hR.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hR.le k)
      calc ENNReal.ofReal ((extensionADRConst k C_E A)⁻¹ * R ^ k)
        _ ≤ ENNReal.ofReal (C_E⁻¹ * (extensionBallRatio A * R) ^ k) :=
          ENNReal.ofReal_le_ofReal hle_real
        _ < μH[k] (E ∩ Metric.ball y (extensionBallRatio A * R)) := hlow_E
        _ = μH[k] (Metric.ball y (extensionBallRatio A * R) ∩ E) := by rw [inter_comm]
        _ ≤ μH[k] (Metric.ball x R ∩ Gt) := measure_mono hy_sub
        _ = μH[k] (Gt ∩ Metric.ball x R) := by rw [inter_comm]
    · intro x hx R hR
      have hlt_C : C_E < extensionADRConst k C_E A := lt_extensionADRConst
      have hle_real : C_E * R ^ k ≤ extensionADRConst k C_E A * R ^ k :=
        mul_le_mul_of_nonneg_right hlt_C.le (Real.rpow_nonneg hR.le k)
      calc μH[k] (Gt ∩ Metric.ball x R)
        _ ≤ μH[k] (E ∩ Metric.ball x R) := measure_mono (inter_subset_inter_left _ hGtE)
        _ < ENNReal.ofReal (C_E * R ^ k) := hE.hausdorffMeasure_inter_ball_lt (hGtE hx) hR
        _ ≤ ENNReal.ofReal (extensionADRConst k C_E A * R ^ k) :=
          ENNReal.ofReal_le_ofReal hle_real
  refine ⟨Gt, hGGt, hGtE, hdist, hsmall, hGt_ADR, fun {ℱ} {θ_E} hBP ↦ ?_⟩
  have hθ_pos : 0 < θ_E := hBP.θ_pos
  have hk_nonneg : 0 ≤ k := hE.nonneg_dim
  have h4k_ge_one : (1 : ℝ) ≤ (4 : ℝ) ^ k := Real.one_le_rpow (by norm_num) hk_nonneg
  refine ⟨extensionBPConst_pos hCE_pos hθ_pos hA_pos, fun x hx R hR ↦ ?_⟩
  -- Choose `R' < diam Gt` with `R' ≤ R` and
  -- `μH[k](B(x, R) ∩ Gt) ≤ ENNReal.ofReal (C_E * 4^k * R'^k)`
  have hR'_exists : ∃ R' : ℝ, 0 < R' ∧ R' ≤ R ∧ R' < Metric.diam Gt ∧
      μH[k] (Metric.ball x R ∩ Gt) ≤ ENNReal.ofReal (C_E * (4 : ℝ) ^ k * R' ^ k) := by
    by_cases hR_lt : R < Metric.diam Gt
    · refine ⟨R, hR, le_rfl, hR_lt, ?_⟩
      calc μH[k] (Metric.ball x R ∩ Gt)
        _ = μH[k] (Gt ∩ Metric.ball x R) := by rw [inter_comm]
        _ ≤ μH[k] (E ∩ Metric.ball x R) := measure_mono (inter_subset_inter_left _ hGtE)
        _ ≤ ENNReal.ofReal (C_E * R ^ k) := (hE.hausdorffMeasure_inter_ball_lt (hGtE hx) hR).le
        _ ≤ ENNReal.ofReal (C_E * (4 : ℝ) ^ k * R ^ k) := by
          apply ENNReal.ofReal_le_ofReal
          have hR_pow : 0 ≤ R ^ k := Real.rpow_nonneg hR.le k
          have h1 : C_E ≤ C_E * (4 : ℝ) ^ k := le_mul_of_one_le_right hCE_pos.le h4k_ge_one
          exact mul_le_mul_of_nonneg_right h1 hR_pow
    · push Not at hR_lt
      let R' : ℝ := Metric.diam Gt / 2
      have hR'_pos : 0 < R' := half_pos hGt_diam_pos
      have hR'_lt : R' < Metric.diam Gt := half_lt_self hGt_diam_pos
      have hR'_le : R' ≤ R := hR'_lt.le.trans hR_lt
      have hGt_sub_ball : Gt ⊆ E ∩ Metric.ball x (4 * R') := by
        intro z hz
        refine ⟨hGtE hz, Metric.mem_ball.mpr ?_⟩
        have hzx : dist z x ≤ Metric.diam Gt := Metric.dist_le_diam_of_mem hGt_bd hz hx
        dsimp only [R']
        linarith
      refine ⟨R', hR'_pos, hR'_le, hR'_lt, ?_⟩
      calc μH[k] (Metric.ball x R ∩ Gt)
        _ ≤ μH[k] Gt := measure_mono inter_subset_right
        _ ≤ μH[k] (E ∩ Metric.ball x (4 * R')) := measure_mono hGt_sub_ball
        _ ≤ ENNReal.ofReal (C_E * (4 * R') ^ k) :=
          (hE.hausdorffMeasure_inter_ball_lt (hGtE hx) (by positivity)).le
        _ = ENNReal.ofReal (C_E * (4 : ℝ) ^ k * R' ^ k) := by
          rw [Real.mul_rpow (by positivity) hR'_pos.le, mul_assoc]
  obtain ⟨R', hR'_pos, hR'_le, hR'_lt, hupper⟩ := hR'_exists
  obtain ⟨y, hyE, hy_sub⟩ := hsmall x hx R' hR'_pos hR'_lt
  have hcR'_pos : 0 < extensionBallRatio A * R' := mul_pos hc_pos hR'_pos
  obtain ⟨H, hHℱ, hH_meas⟩ := hBP.2 y hyE (extensionBallRatio A * R') hcR'_pos
  refine ⟨H, hHℱ, ?_⟩
  have hcR'_ediam : ENNReal.ofReal (extensionBallRatio A * R') < Metric.ediam E := by
    calc ENNReal.ofReal (extensionBallRatio A * R')
      _ < ENNReal.ofReal R' :=
        (ENNReal.ofReal_lt_ofReal_iff hR'_pos).mpr (mul_lt_of_lt_one_left hR'_pos hc_lt_one)
      _ < Metric.ediam Gt := by
        rw [hGt_ediam]
        exact (ENNReal.ofReal_lt_ofReal_iff hGt_diam_pos).mpr hR'_lt
      _ ≤ Metric.ediam E := hGt_ediam_le_E
  have hlow_y : ENNReal.ofReal (C_E⁻¹ * (extensionBallRatio A * R') ^ k) ≤
      μH[k] (Metric.ball y (extensionBallRatio A * R') ∩ E) := by
    rw [inter_comm]
    exact (hE.lt_hausdorffMeasure_inter_ball hyE hcR'_pos hcR'_ediam).le
  have hsub_H : Metric.ball y (extensionBallRatio A * R') ∩ E ∩ H ⊆
      Metric.ball x R ∩ Gt ∩ H :=
    inter_subset_inter_left H
      (hy_sub.trans (inter_subset_inter_left Gt (Metric.ball_subset_ball hR'_le)))
  have hprod_eq :
      extensionBPConst k C_E θ_E A * (C_E * (4 : ℝ) ^ k * R' ^ k) =
        θ_E * (C_E⁻¹ * (extensionBallRatio A * R') ^ k) := by
    rw [extensionBPConst_def, Real.mul_rpow hc_pos.le hR'_pos.le]
    have h4k_ne : (4 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) k).ne'
    have hCE_ne : C_E ≠ 0 := hCE_pos.ne'
    field_simp
  calc ENNReal.ofReal (extensionBPConst k C_E θ_E A) * μH[k] (Metric.ball x R ∩ Gt)
    _ ≤ ENNReal.ofReal (extensionBPConst k C_E θ_E A) *
          ENNReal.ofReal (C_E * (4 : ℝ) ^ k * R' ^ k) :=
      mul_le_mul_of_nonneg_left hupper bot_le
    _ = ENNReal.ofReal (extensionBPConst k C_E θ_E A * (C_E * (4 : ℝ) ^ k * R' ^ k)) :=
      (ENNReal.ofReal_mul (extensionBPConst_pos hCE_pos hθ_pos hA_pos).le).symm
    _ = ENNReal.ofReal (θ_E * (C_E⁻¹ * (extensionBallRatio A * R') ^ k)) := by rw [hprod_eq]
    _ = ENNReal.ofReal θ_E * ENNReal.ofReal (C_E⁻¹ * (extensionBallRatio A * R') ^ k) :=
      ENNReal.ofReal_mul hθ_pos.le
    _ ≤ ENNReal.ofReal θ_E * μH[k] (Metric.ball y (extensionBallRatio A * R') ∩ E) :=
      mul_le_mul_of_nonneg_left hlow_y bot_le
    _ ≤ μH[k] (Metric.ball y (extensionBallRatio A * R') ∩ E ∩ H) := hH_meas
    _ ≤ μH[k] (Metric.ball x R ∩ Gt ∩ H) := measure_mono hsub_H

/-- **Quantitative Ahlfors–David regular extension theorem**: every bounded nontrivial subset `G`
of a `k`-Ahlfors–David regular set `E` with constant `C_E` extends, for any `1 ≤ A`, to a closed
`k`-Ahlfors–David regular set `Gt` inside `E` within distance `< 3 * Metric.diam G / A` of `G`,
with regularity constant `extensionADRConst k C_E A`, and preserving `HasBigPiecesWith` with
constant `extensionBPConst k C_E θ_E A`. -/
theorem exists_adr_extension
    {k C_E A : ℝ} {E G : Set X}
    (hE : IsADRWith k C_E E) (hGE : G ⊆ E) (hG_nt : G.Nontrivial)
    (hG_bd : Bornology.IsBounded G) (hA : 1 ≤ A) :
    ∃ Gt : Set X, G ⊆ Gt ∧ Gt ⊆ E ∧
      (∀ x ∈ Gt, Metric.infDist x G < 3 * Metric.diam G / A) ∧
      IsADRWith k (extensionADRConst k C_E A) Gt ∧
      (∀ {ℱ : Set (Set X)} {θ_E : ℝ}, HasBigPiecesWith k θ_E ℱ E →
        HasBigPiecesWith k (extensionBPConst k C_E θ_E A) ℱ Gt) := by
  obtain ⟨Gt, hGGt, hGtE, hdist, -, hADR, hBP⟩ :=
    exists_adr_extension_ball_subset hE hGE hG_nt hG_bd hA
  exact ⟨Gt, hGGt, hGtE, hdist, hADR, hBP⟩

/-- Concrete witness of `exists_adr_extension` for `[0, 1] ⊆ ℝ` with `A = 1`. -/
theorem exists_adr_extension_Icc_real :
    ∃ Gt : Set ℝ, Set.Icc (0 : ℝ) 1 ⊆ Gt ∧
      (∀ x ∈ Gt, Metric.infDist x (Set.Icc (0 : ℝ) 1) < 3) ∧
      IsADRWith 1 (extensionADRConst 1 3 1) Gt := by
  have hnt : (Set.Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
  have hbd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  obtain ⟨Gt, hsub, -, hdist, hADR, -⟩ :=
    exists_adr_extension isADRWith_univ_real (subset_univ _) hnt hbd le_rfl
  refine ⟨Gt, hsub, fun x hx ↦ ?_, hADR⟩
  have h := hdist x hx
  simpa [Real.diam_Icc] using h

end MainTheorem

end Papers.arxiv_2108_01581

