module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Taghavi, "Simplified Quantum
   Algorithm for the Oracle Identification Problem", arXiv:2109.03902,
   https://arxiv.org/abs/2109.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.QueryComplexity.Quantum.BitQuery
import CslibFrontier.Computability.QueryComplexity.Quantum.Composition

/-!
# Core Definitions for Oracle Identification and G-Colored Decision Trees

This module formalizes the foundational definitions of Sections 1 and 2 of Leila Taghavi,
*Simplified Quantum Algorithm for the Oracle Identification Problem* (`arXiv:2109.03902v1`),
on top of the canonical `Cslib.BitString`, `Cslib.DecisionTree`, and `Cslib.Quantum` carriers,
under standard Lean axioms:

* **Bounded-error quantum query complexity** (`HasBoundedErrorQuantumQueryAlg`,
  `quantumQueryComplexity`) and worst-case **Oracle Identification Problem** query complexity
  `Q(OIP(M, n))` (`oipQueryComplexity`, `OIP-PRA.tex:71-76`).
* **Graph structure of a classical decision tree** (`Vertex`, `InternalVertex`, `LeafVertex`,
  `rootVertex`, `queryIndex`, `child`, `evalLeaf`, `onPath`, `OIP-PRA.tex:97-99, 130, 171-172`).
* **Guessing colorings (G-colorings)** (`EdgeColor`, `GColoring`, `blackStreak`, `redCount`,
  `maxRedEdges`, `blackRuns`, `blackRunLength`, `literalGColorCost`, `repairedGColorCost`,
  `shiftedGColorCost`, `OIP-PRA.tex:100-119, 130`).

## Main definitions

* `Papers.arxiv_2109_03902.HasBoundedErrorQuantumQueryAlg`: existence of a `q`-query quantum
  algorithm in `Cslib.Quantum.run` (and zero-bit state preparation for `n = 0`) computing `f` on
  promise domain `D` with success probability at least `2 / 3`.
* `Papers.arxiv_2109_03902.quantumQueryComplexity`: minimum bounded-error quantum query count
  on `(D, f)`.
* `Papers.arxiv_2109_03902.oipQueryComplexity`: worst-case bounded-error quantum query
  complexity `Q(OIP(M, n))` over subsets `C ⊆ {0, 1}^n` of cardinality `M`.
* `Papers.arxiv_2109_03902.GColoring`: edge coloring of a decision tree into `.black` and
  `.red` with a unique outgoing `.black` edge at every internal vertex.
* `Papers.arxiv_2109_03902.blackStreak`: number `b(v)` of consecutive `.black` edges after the
  last `.red` edge along the root-to-`v` path.
* `Papers.arxiv_2109_03902.redCount`, `Papers.arxiv_2109_03902.blackRunLength`: the red-edge
  count `G_x` and `g`-th black-edge segment length `T_{g, x}` along `P_x`.

## Main results

* `Papers.arxiv_2109_03902.hasBoundedErrorQuantumQueryAlg_iff_fintype`: equivalence between
  `Fin d`-workspace and arbitrary finite-type `[Fintype W]` workspace algorithms (`0 < n`).
* `Papers.arxiv_2109_03902.exists_exactQuantumQueryAlg_le_n`: querying all `n` input bits
  computes any `f` on `D` with certainty in `n` queries.
* `Papers.arxiv_2109_03902.onPath_child`: an edge `(v, q)` stays on `P_x` if and only if
  `v ∈ P_x` and `q = x_{J(v)}`.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset Function

/-! ### Bounded-error quantum query complexity and OIP -/

/-- Existence of a `q`-query quantum query algorithm (`Cslib.Quantum.run` for `0 < n`, and
zero-bit state preparation and measurement for `n = 0`) computing `f` on promise domain
`D ⊆ {0, 1}^n` with success probability at least `2 / 3` (`OIP-PRA.tex:74-75`,
Footnote 1 at `OIP-PRA.tex:121`). -/
def HasBoundedErrorQuantumQueryAlg {n : ℕ} {α : Type*} (D : Set (Cslib.BitString n))
    (f : Cslib.BitString n → α) (q : ℕ) : Prop :=
  if 0 < n then
    ∃ (d : ℕ) (U : ℕ → Cslib.Quantum.State n (Fin d) →ₗᵢ[ℂ] Cslib.Quantum.State n (Fin d))
      (ψ₀ : Cslib.Quantum.State n (Fin d)) (_ : ‖ψ₀‖ = 1)
      (S_out : α → Finset (Fin n × Bool × Fin d)),
      Pairwise (Disjoint on S_out) ∧
        ∀ x ∈ D, 2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out (f x))
  else
    ∃ (d : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) (_ : ‖ψ‖ = 1)
      (S_out : α → Finset (Fin d)),
      Pairwise (Disjoint on S_out) ∧
        ∀ x ∈ D, 2 / 3 ≤ Cslib.Quantum.measureProb ψ (S_out (f x))

/-- Transport a `Cslib.Quantum.State` algorithm across a workspace equivalence `e : W₁ ≃ W₂`. -/
private noncomputable def transportStateIso {n : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) : Cslib.Quantum.State n W₁ ≃ₗᵢ[ℂ] Cslib.Quantum.State n W₂ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((Equiv.refl (Fin n)).prodCongr
    ((Equiv.refl Bool).prodCongr e))

private theorem phaseOracle_transportStateIso {n : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (x : Cslib.BitString n) (ψ : Cslib.Quantum.State n W₁) :
    Cslib.Quantum.phaseOracle x (transportStateIso e ψ) =
      transportStateIso e (Cslib.Quantum.phaseOracle x ψ) := by
  ext ⟨i, b, w₂⟩
  rfl

private theorem run_transportStateIso {n : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (e : W₁ ≃ W₂) (U : ℕ → Cslib.Quantum.State n W₁ →ₗᵢ[ℂ] Cslib.Quantum.State n W₁)
    (ψ₀ : Cslib.Quantum.State n W₁) (x : Cslib.BitString n) (t : ℕ) :
    Cslib.Quantum.run
        (fun s ↦ (transportStateIso e).toLinearIsometry.comp
          ((U s).comp (transportStateIso e).symm.toLinearIsometry))
        (transportStateIso e ψ₀) x t =
      transportStateIso e (Cslib.Quantum.run U ψ₀ x t) := by
  induction t with
  | zero =>
    simp only [Cslib.Quantum.run, LinearIsometry.coe_comp, Function.comp_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
  | succ t ih =>
    simp only [Cslib.Quantum.run, ih, phaseOracle_transportStateIso, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply]

/-- Equivalence between `HasBoundedErrorQuantumQueryAlg` (with workspace `Fin d`) and existence of
an algorithm over an arbitrary finite workspace `W` with `[Fintype W]` for `0 < n`. -/
theorem hasBoundedErrorQuantumQueryAlg_iff_fintype {n : ℕ} {α : Type*} (hn : 0 < n)
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) (q : ℕ) :
    HasBoundedErrorQuantumQueryAlg D f q ↔
      ∃ (W : Type) (_ : Fintype W)
        (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
        (ψ₀ : Cslib.Quantum.State n W) (_ : ‖ψ₀‖ = 1)
        (S_out : α → Finset (Fin n × Bool × W)),
        Pairwise (Disjoint on S_out) ∧
          ∀ x ∈ D,
            2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out (f x)) := by
  simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte]
  constructor
  · rintro ⟨d, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩
    exact ⟨Fin d, inferInstance, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩
  · rintro ⟨W, hFW, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩
    let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let pEquiv : (Fin n × Bool × W) ≃ (Fin n × Bool × Fin (Fintype.card W)) :=
      (Equiv.refl (Fin n)).prodCongr ((Equiv.refl Bool).prodCongr e)
    let U' : ℕ → Cslib.Quantum.State n (Fin (Fintype.card W)) →ₗᵢ[ℂ]
        Cslib.Quantum.State n (Fin (Fintype.card W)) :=
      fun s ↦ (transportStateIso e).toLinearIsometry.comp
        ((U s).comp (transportStateIso e).symm.toLinearIsometry)
    let S_out' : α → Finset (Fin n × Bool × Fin (Fintype.card W)) :=
      fun a ↦ (S_out a).map pEquiv.toEmbedding
    refine ⟨Fintype.card W, U', transportStateIso e ψ₀,
      (LinearIsometryEquiv.norm_map _ ψ₀).trans hψ₀, S_out', ?_, ?_⟩
    · intro a₁ a₂ hne
      change Disjoint (S_out' a₁) (S_out' a₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨q₂, hq₂, heq⟩ := Finset.mem_map.mp hp₂
      cases pEquiv.toEmbedding.inj' heq
      exact Finset.disjoint_left.mp (hdisj hne) hq₁ hq₂
    · intro x hx
      rw [run_transportStateIso]
      have hmeas : Cslib.Quantum.measureProb
          (transportStateIso e (Cslib.Quantum.run U ψ₀ x q)) (S_out' (f x)) =
          Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out (f x)) := by
        simp only [Cslib.Quantum.measureProb, S_out', Finset.sum_map, Equiv.coe_toEmbedding]
        refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ ↦ ?_
        change ‖(Cslib.Quantum.run U ψ₀ x q).ofLp (i, b, e.symm (e w))‖ ^ 2 = _
        rw [e.symm_apply_apply]
      rw [hmeas]
      exact hprob x hx

/-- Construct `HasBoundedErrorQuantumQueryAlg` from a finite-workspace algorithm equipped with a
partial classical readout `out : Fin n × Bool × W → Option α`. -/
theorem hasBoundedErrorQuantumQueryAlg_of_optionReadout {n : ℕ} {α : Type*} {W : Type}
    [Fintype W] (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) (q : ℕ)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W) (hψ₀ : ‖ψ₀‖ = 1)
    (out : Fin n × Bool × W → Option α)
    (hprob : ∀ x ∈ D, ∀ S : Finset (Fin n × Bool × W),
      (∀ p, p ∈ S ↔ out p = some (f x)) →
        2 / 3 ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) S) :
    HasBoundedErrorQuantumQueryAlg D f q := by
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    have hzero : ψ₀ = 0 := by ext ⟨i, _, _⟩; exact i.elim0
    simp [hzero] at hψ₀
  classical
  rw [hasBoundedErrorQuantumQueryAlg_iff_fintype hn]
  refine ⟨W, inferInstance, U, ψ₀, hψ₀,
    fun a ↦ Finset.univ.filter (fun p ↦ out p = some a), ?_, ?_⟩
  · intro a₁ a₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    exact hne (Option.some.inj (h₁.symm.trans h₂))
  · intro x hx
    exact hprob x hx _ (fun p ↦ by simp)

/-- Zero queries suffice whenever `f` is constant on `D` (or `D` is empty). -/
theorem hasBoundedErrorQuantumQueryAlg_zero_of_subsingleton_image {n : ℕ} {α : Type*}
    {D : Set (Cslib.BitString n)} {f : Cslib.BitString n → α}
    (hconst : ∀ x ∈ D, ∀ y ∈ D, f x = f y) :
    HasBoundedErrorQuantumQueryAlg D f 0 := by
  classical
  by_cases hn : 0 < n
  · by_cases hD : D.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hD
      refine hasBoundedErrorQuantumQueryAlg_of_optionReadout D f 0
        (W := Unit) (fun _ ↦ LinearIsometry.id)
        (Cslib.Quantum.ket (⟨0, hn⟩, false, ())) (Cslib.Quantum.norm_ket _)
        (fun _ ↦ some (f x₀)) ?_
      intro x hx S hS
      have hfx : f x = f x₀ := hconst x hx x₀ hx₀
      have hmem : (⟨0, hn⟩, false, ()) ∈ S := (hS _).mpr (congrArg some hfx.symm)
      simp only [Cslib.Quantum.run, LinearIsometry.id_apply, Cslib.Quantum.measureProb_ket,
        hmem, ↓reduceIte]
      norm_num
    · rw [Set.not_nonempty_iff_eq_empty] at hD
      subst hD
      simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte]
      exact ⟨1, fun _ ↦ LinearIsometry.id, Cslib.Quantum.ket (⟨0, hn⟩, false, 0),
        Cslib.Quantum.norm_ket _, fun _ ↦ ∅,
        fun _ _ _ ↦ Finset.disjoint_left.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ hx ↦ False.elim hx⟩
  · simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte]
    by_cases hD : D.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hD
      refine ⟨1, Cslib.Quantum.ket (0 : Fin 1), Cslib.Quantum.norm_ket _,
        fun a ↦ if a = f x₀ then {0} else ∅, ?_, ?_⟩
      · intro a₁ a₂ hne
        change Disjoint ((fun a ↦ if a = f x₀ then {0} else ∅) a₁)
          ((fun a ↦ if a = f x₀ then {0} else ∅) a₂)
        dsimp only
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hne
        · simp
        · simp
        · simp
      · intro x hx
        have hfx : f x = f x₀ := hconst x hx x₀ hx₀
        simp only [hfx, ↓reduceIte, Cslib.Quantum.measureProb_ket, Finset.mem_singleton]
        norm_num
    · rw [Set.not_nonempty_iff_eq_empty] at hD
      subst hD
      exact ⟨1, Cslib.Quantum.ket (0 : Fin 1), Cslib.Quantum.norm_ket _, fun _ ↦ ∅,
        fun _ _ _ ↦ Finset.disjoint_left.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ hx ↦ False.elim hx⟩

/-- Monotonicity of `HasBoundedErrorQuantumQueryAlg` in the query budget `q`: an algorithm making
`q` queries can be parked for `q' - q` idle steps using an auxiliary `Bool` register. -/
theorem HasBoundedErrorQuantumQueryAlg.mono {n : ℕ} {α : Type*}
    {D : Set (Cslib.BitString n)} {f : Cslib.BitString n → α} {q q' : ℕ}
    (hqq' : q ≤ q') (halg : HasBoundedErrorQuantumQueryAlg D f q) :
    HasBoundedErrorQuantumQueryAlg D f q' := by
  by_cases hn : 0 < n
  swap
  · simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte] at halg ⊢
    exact halg
  simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte] at halg
  obtain ⟨d, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩ := halg
  rcases hqq'.eq_or_lt with rfl | hlt
  · simp only [HasBoundedErrorQuantumQueryAlg, hn, ↓reduceIte]
    exact ⟨d, U, ψ₀, hψ₀, S_out, hdisj, hprob⟩
  rw [hasBoundedErrorQuantumQueryAlg_iff_fintype hn]
  let swapPark : Equiv.Perm (Fin n × Bool × (Fin d × Bool)) :=
    { toFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      invFun := fun (i, b, w, sv) ↦ (i, sv, w, b)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  let liftU (s : ℕ) : Cslib.Quantum.State n (Fin d × Bool) →ₗᵢ[ℂ]
      Cslib.Quantum.State n (Fin d × Bool) :=
    Cslib.Quantum.controlled fun sv : Bool ↦ if sv then LinearIsometry.id else U s
  let V : ℕ → Cslib.Quantum.State n (Fin d × Bool) →ₗᵢ[ℂ]
      Cslib.Quantum.State n (Fin d × Bool) := fun s ↦
    if s < q then liftU s
    else if s = q then (Cslib.Quantum.permute swapPark).toLinearIsometry.comp (liftU q)
    else if s = q' then (Cslib.Quantum.permute swapPark).toLinearIsometry
    else LinearIsometry.id
  let emb (ψ : Cslib.Quantum.State n (Fin d)) : Cslib.Quantum.State n (Fin d × Bool) :=
    WithLp.toLp 2 fun (i, b, w, sv) ↦ if sv then 0 else ψ.ofLp (i, b, w)
  have hemb_slice (ψ : Cslib.Quantum.State n (Fin d)) (sv : Bool) :
      Cslib.Quantum.slice sv (emb ψ) = if sv then 0 else ψ := by
    ext ⟨i, b, w⟩
    cases sv <;> rfl
  have hemb_norm (ψ : Cslib.Quantum.State n (Fin d)) : ‖emb ψ‖ = ‖ψ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Cslib.Quantum.norm_sq_eq_sum_slice, Fintype.sum_bool, hemb_slice, hemb_slice]
    simp
  have hlift_emb (s : ℕ) (ψ : Cslib.Quantum.State n (Fin d)) :
      liftU s (emb ψ) = emb (U s ψ) := by
    ext ⟨i, b, w, sv⟩
    change (Cslib.Quantum.slice sv (liftU s (emb ψ))).ofLp (i, b, w) = _
    rw [Cslib.Quantum.slice_controlled, hemb_slice]
    cases sv <;> rfl
  have horacle_emb (x : Cslib.BitString n) (ψ : Cslib.Quantum.State n (Fin d)) :
      Cslib.Quantum.phaseOracle x (emb ψ) = emb (Cslib.Quantum.phaseOracle x ψ) := by
    ext ⟨i, b, w, sv⟩
    cases sv <;> simp [emb]
  have hbefore (x : Cslib.BitString n) (s : ℕ) (hs : s < q) :
      Cslib.Quantum.run V (emb ψ₀) x s = emb (Cslib.Quantum.run U ψ₀ x s) := by
    induction s with
    | zero =>
      simpa only [Cslib.Quantum.run, V, hs, ↓reduceIte] using hlift_emb 0 ψ₀
    | succ s ih =>
      simp only [Cslib.Quantum.run, V, hs, ↓reduceIte, ih (by omega), horacle_emb, hlift_emb]
  have hatq (x : Cslib.BitString n) :
      Cslib.Quantum.run V (emb ψ₀) x q =
        Cslib.Quantum.permute swapPark (emb (Cslib.Quantum.run U ψ₀ x q)) := by
    cases q with
    | zero =>
      simp only [Cslib.Quantum.run, V, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [hlift_emb 0 ψ₀]
    | succ q₀ =>
      simp only [Cslib.Quantum.run, V, lt_self_iff_false, ↓reduceIte, hbefore x q₀ (by omega),
        horacle_emb, LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, hlift_emb]
  have hparked (x : Cslib.BitString n) (s : ℕ) (hqs : q ≤ s) (hsq : s < q') :
      Cslib.Quantum.run V (emb ψ₀) x s =
        Cslib.Quantum.permute swapPark (emb (Cslib.Quantum.run U ψ₀ x q)) := by
    induction s, hqs using Nat.le_induction with
    | base => exact hatq x
    | succ s _ ih =>
      have hlt' : ¬ s + 1 < q := by omega
      have hne₁ : s + 1 ≠ q := by omega
      have hne₂ : s + 1 ≠ q' := by omega
      simp only [Cslib.Quantum.run, V, hlt', hne₁, hne₂, ↓reduceIte, LinearIsometry.id_apply,
        ih (by omega)]
      refine Cslib.Quantum.phaseOracle_eq_self fun i ⟨w, sv⟩ ↦ ?_
      simp [Cslib.Quantum.permute_apply, swapPark, emb]
  have hatq' (x : Cslib.BitString n) :
      Cslib.Quantum.run V (emb ψ₀) x q' = emb (Cslib.Quantum.run U ψ₀ x q) := by
    obtain ⟨q₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q' ≠ 0)
    have hlt' : ¬ q₁ + 1 < q := by omega
    have hne₁ : q₁ + 1 ≠ q := by omega
    simp only [Cslib.Quantum.run, V, hlt', hne₁, ↓reduceIte,
      hparked x q₁ (by omega) (by omega), LinearIsometryEquiv.coe_toLinearIsometry]
    have hctrl0 : Cslib.Quantum.phaseOracle x
        (Cslib.Quantum.permute swapPark (emb (Cslib.Quantum.run U ψ₀ x q))) =
        Cslib.Quantum.permute swapPark (emb (Cslib.Quantum.run U ψ₀ x q)) :=
      Cslib.Quantum.phaseOracle_eq_self fun i ⟨w, sv⟩ ↦ by
        simp [Cslib.Quantum.permute_apply, swapPark, emb]
    rw [hctrl0]
    ext ⟨i, b, w, sv⟩
    simp [Cslib.Quantum.permute_apply, swapPark]
  let embFin : (Fin n × Bool × Fin d) ↪ (Fin n × Bool × (Fin d × Bool)) :=
    ⟨fun (i, b, w) ↦ (i, b, w, false), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      injection h with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 _
      subst h1 h2 h3
      rfl⟩
  refine ⟨Fin d × Bool, inferInstance, V, emb ψ₀, (hemb_norm ψ₀).trans hψ₀,
    fun a ↦ (S_out a).map embFin, ?_, fun x hx ↦ ?_⟩
  · intro a₁ a₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_map.mp hp₁
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_map.mp hp₂
    cases embFin.inj' heq
    exact Finset.disjoint_left.mp (hdisj hne) hr₁ hr₂
  · rw [hatq' x]
    have hsum : Cslib.Quantum.measureProb (emb (Cslib.Quantum.run U ψ₀ x q))
        ((S_out (f x)).map embFin) =
        Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x q) (S_out (f x)) := by
      simp only [Cslib.Quantum.measureProb, Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ ↦ ?_
      rfl
    rw [hsum]
    exact hprob x hx

/-- Querying all `n` positions via `Cslib.Quantum.bitQueryAlg` (and preparing a fixed state when
`n = 0`) recovers `x` with certainty, so `n` queries suffice to compute any function `f` on any
domain `D`. -/
theorem exists_exactQuantumQueryAlg_le_n {n : ℕ} {α : Type*}
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) :
    HasBoundedErrorQuantumQueryAlg D f n := by
  by_cases hn : 0 < n
  swap
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact hasBoundedErrorQuantumQueryAlg_zero_of_subsingleton_image
      fun x _ y _ ↦ congrArg f (Subsingleton.elim x y)
  let setIdx (j : Fin n) : Equiv.Perm (Fin n × Bool × Cslib.BitString n) :=
    (Equiv.swap ⟨0, hn⟩ j).prodCongr (Equiv.refl _)
  let saveBit (j : Fin n) : Equiv.Perm (Fin n × Bool × Cslib.BitString n) :=
    { toFun := fun (i, b, y) ↦ (i, y j, Function.update y j b)
      invFun := fun (i, b, y) ↦ (i, y j, Function.update y j b)
      left_inv := fun ⟨i, b, y⟩ ↦
        Prod.ext rfl (Prod.ext (by simp) (by ext k; by_cases hk : k = j <;> simp [hk]))
      right_inv := fun ⟨i, b, y⟩ ↦
        Prod.ext rfl (Prod.ext (by simp) (by ext k; by_cases hk : k = j <;> simp [hk])) }
  let stepPerm (t : ℕ) : Equiv.Perm (Fin n × Bool × Cslib.BitString n) :=
    if ht0 : t = 0 then Equiv.refl _
    else if htn : t < n then
      setIdx ⟨t, htn⟩ * saveBit ⟨t - 1, by omega⟩ * setIdx ⟨t - 1, by omega⟩
    else if hteq : t = n then
      saveBit ⟨n - 1, by omega⟩ * setIdx ⟨n - 1, by omega⟩
    else Equiv.refl _
  let U := Cslib.Quantum.bitQueryAlg n stepPerm LinearIsometry.id LinearIsometry.id
  let z₀ : Cslib.BitString n := fun _ ↦ false
  let ψ₀ : Cslib.Quantum.State n (Cslib.BitString n) :=
    Cslib.Quantum.ket (⟨0, hn⟩, false, z₀)
  have hperm (x : Cslib.BitString n) :
      ∀ t ≤ n, Cslib.Quantum.bitQueryPerm stepPerm x t (⟨0, hn⟩, false, z₀) =
        if ht : t < n then (⟨t, ht⟩, false, fun j : Fin n ↦ if (j : ℕ) < t then x j else false)
        else (⟨0, hn⟩, false, x) := by
    intro t htn
    induction t with
    | zero =>
      simp only [Cslib.Quantum.bitQueryPerm_zero, stepPerm, ↓reduceDIte, Equiv.refl_apply, hn,
        Nat.not_lt_zero, ↓reduceIte, z₀]
    | succ t ih =>
      rw [Cslib.Quantum.bitQueryPerm_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        ih (by omega)]
      have htlt : t < n := by omega
      simp only [htlt, ↓reduceDIte, Cslib.Quantum.bitFlip_apply, Bool.false_xor]
      by_cases htsucc : t + 1 < n
      · have hne0 : t + 1 ≠ 0 := by omega
        simp only [stepPerm, hne0, htsucc, ↓reduceDIte, Nat.add_sub_cancel,
          Equiv.Perm.mul_apply, setIdx, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Equiv.swap_apply_right, saveBit, Equiv.coe_fn_mk, Equiv.swap_apply_left]
        refine Prod.ext rfl (Prod.ext (by simp) ?_)
        ext j
        by_cases hjt : j = ⟨t, htlt⟩
        · subst hjt; simp
        · have hjne : (j : ℕ) ≠ t := fun h ↦ hjt (Fin.ext h)
          have hiff : ((j : ℕ) < t) = ((j : ℕ) < t + 1) := propext ⟨by omega, by omega⟩
          simp only [Function.update_of_ne hjt, hiff]
      · have hteq : n = t + 1 := by omega
        subst hteq
        have hne0 : t + 1 ≠ 0 := by omega
        have hirr : ¬ t + 1 < t + 1 := lt_irrefl (t + 1)
        simp only [stepPerm, hne0, hirr, ↓reduceDIte, Nat.add_sub_cancel,
          Equiv.Perm.mul_apply, setIdx, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
          Equiv.swap_apply_right, saveBit, Equiv.coe_fn_mk]
        refine Prod.ext rfl (Prod.ext (by simp) ?_)
        ext j
        by_cases hjt : j = ⟨t, htlt⟩
        · subst hjt; simp
        · have hjne : (j : ℕ) ≠ t := fun h ↦ hjt (Fin.ext h)
          have hjlt : (j : ℕ) < t := by have := j.isLt; omega
          simp [Function.update_of_ne hjt, hjlt]
  refine hasBoundedErrorQuantumQueryAlg_of_optionReadout D f n U ψ₀
    (Cslib.Quantum.norm_ket _) (fun (_, _, y) ↦ some (f y)) ?_
  intro x _ S hS
  have hrun : Cslib.Quantum.run U ψ₀ x n = Cslib.Quantum.ket (⟨0, hn⟩, false, x) := by
    rw [Cslib.Quantum.run_bitQueryAlg]
    simp only [LinearIsometry.id_apply, ψ₀, Cslib.Quantum.permute_ket]
    have hp := hperm x n le_rfl
    simp only [lt_self_iff_false, ↓reduceDIte] at hp
    rw [hp]
  rw [hrun, Cslib.Quantum.measureProb_ket]
  have hmem : (⟨0, hn⟩, false, x) ∈ S := (hS _).mpr rfl
  simp only [hmem, ↓reduceIte]
  norm_num

/-- Minimum bounded-error quantum query complexity of `f` on promise domain `D ⊆ {0, 1}^n`
(`OIP-PRA.tex:73-76, 116-119`). -/
noncomputable def quantumQueryComplexity {n : ℕ} {α : Type*}
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) : ℕ :=
  sInf { q : ℕ | HasBoundedErrorQuantumQueryAlg D f q }

/-- An explicit `q`-query bounded-error algorithm bounds `quantumQueryComplexity` by `q`. -/
theorem quantumQueryComplexity_le_of_alg {n : ℕ} {α : Type*}
    {D : Set (Cslib.BitString n)} {f : Cslib.BitString n → α} {q : ℕ}
    (h : HasBoundedErrorQuantumQueryAlg D f q) :
    quantumQueryComplexity D f ≤ q :=
  Nat.sInf_le h

/-- `quantumQueryComplexity D f ≤ n` for every `D` and `f`. -/
theorem quantumQueryComplexity_le_n {n : ℕ} {α : Type*}
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) :
    quantumQueryComplexity D f ≤ n :=
  quantumQueryComplexity_le_of_alg (exists_exactQuantumQueryAlg_le_n D f)

/-- There exists a bounded-error quantum query algorithm achieving
`quantumQueryComplexity D f`. -/
theorem hasBoundedErrorQuantumQueryAlg_quantumQueryComplexity {n : ℕ} {α : Type*}
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → α) :
    HasBoundedErrorQuantumQueryAlg D f (quantumQueryComplexity D f) :=
  show quantumQueryComplexity D f ∈ { q : ℕ | HasBoundedErrorQuantumQueryAlg D f q } from
    Nat.sInf_mem ⟨n, exists_exactQuantumQueryAlg_le_n D f⟩

/-- Characterization `quantumQueryComplexity D f ≤ q ↔ HasBoundedErrorQuantumQueryAlg D f q`. -/
theorem quantumQueryComplexity_le_iff {n : ℕ} {α : Type*}
    {D : Set (Cslib.BitString n)} {f : Cslib.BitString n → α} {q : ℕ} :
    quantumQueryComplexity D f ≤ q ↔ HasBoundedErrorQuantumQueryAlg D f q :=
  ⟨fun hle ↦ (hasBoundedErrorQuantumQueryAlg_quantumQueryComplexity D f).mono hle,
    quantumQueryComplexity_le_of_alg⟩

/-- Worst-case bounded-error quantum query complexity `Q(OIP(M, n))` of the Oracle Identification
Problem over all candidate sets `C ⊆ {0, 1}^n` of size `|C| = M` (`OIP-PRA.tex:73-76`). -/
noncomputable def oipQueryComplexity (M n : ℕ) : ℕ :=
  sInf { q : ℕ | ∀ C : Finset (Cslib.BitString n), C.card = M →
    HasBoundedErrorQuantumQueryAlg (C : Set (Cslib.BitString n)) id q }

/-- Upper-bound introduction rule for `oipQueryComplexity M n`. -/
theorem oipQueryComplexity_le_of_forall {M n q : ℕ}
    (h : ∀ C : Finset (Cslib.BitString n), C.card = M →
      HasBoundedErrorQuantumQueryAlg (C : Set (Cslib.BitString n)) id q) :
    oipQueryComplexity M n ≤ q :=
  Nat.sInf_le h

/-! ### Decision-tree graph structure (`V(T)`, `J(v)`, `N(v, q)`, `P_x`) -/

/-- A decision tree `t` computes `f` on domain `D ⊆ (ι → Bool)` when `t.eval x = f x` for all
`x ∈ D` (`OIP-PRA.tex:97-99, 114`). -/
@[expose] def ComputesOn {ι β : Type*} (t : Cslib.DecisionTree ι β) (D : Set (ι → Bool))
    (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ D, t.eval x = f x

/-- Canonical vertex type `V(T)` of a decision tree `t`, distinguishing distinct structural nodes
even when two subtrees are equal as terms (`OIP-PRA.tex:130`). -/
@[expose] def Vertex {ι β : Type*} : Cslib.DecisionTree ι β → Type
  | .leaf _ => Unit
  | .node _ t₀ t₁ => Option (Vertex t₀ ⊕ Vertex t₁)

instance instFintypeVertex {ι β : Type*} : (t : Cslib.DecisionTree ι β) → Fintype (Vertex t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node _ t₀ t₁ =>
      let _ := instFintypeVertex t₀
      let _ := instFintypeVertex t₁
      inferInstanceAs (Fintype (Option (Vertex t₀ ⊕ Vertex t₁)))

instance instDecidableEqVertex {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → DecidableEq (Vertex t)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node _ t₀ t₁ =>
      let _ := instDecidableEqVertex t₀
      let _ := instDecidableEqVertex t₁
      inferInstanceAs (DecidableEq (Option (Vertex t₀ ⊕ Vertex t₁)))

/-- Internal (query) vertices of a decision tree `t` (`OIP-PRA.tex:97, 130`). -/
@[expose] def InternalVertex {ι β : Type*} : Cslib.DecisionTree ι β → Type
  | .leaf _ => Empty
  | .node _ t₀ t₁ => Option (InternalVertex t₀ ⊕ InternalVertex t₁)

instance instFintypeInternalVertex {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → Fintype (InternalVertex t)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .node _ t₀ t₁ =>
      let _ := instFintypeInternalVertex t₀
      let _ := instFintypeInternalVertex t₁
      inferInstanceAs (Fintype (Option (InternalVertex t₀ ⊕ InternalVertex t₁)))

instance instDecidableEqInternalVertex {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → DecidableEq (InternalVertex t)
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .node _ t₀ t₁ =>
      let _ := instDecidableEqInternalVertex t₀
      let _ := instDecidableEqInternalVertex t₁
      inferInstanceAs (DecidableEq (Option (InternalVertex t₀ ⊕ InternalVertex t₁)))

/-- Structural leaf vertices of a decision tree `t` (`OIP-PRA.tex:98, 142`). -/
@[expose] def LeafVertex {ι β : Type*} : Cslib.DecisionTree ι β → Type
  | .leaf _ => Unit
  | .node _ t₀ t₁ => LeafVertex t₀ ⊕ LeafVertex t₁

instance instFintypeLeafVertex {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → Fintype (LeafVertex t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node _ t₀ t₁ =>
      let _ := instFintypeLeafVertex t₀
      let _ := instFintypeLeafVertex t₁
      inferInstanceAs (Fintype (LeafVertex t₀ ⊕ LeafVertex t₁))

instance instDecidableEqLeafVertex {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → DecidableEq (LeafVertex t)
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node _ t₀ t₁ =>
      let _ := instDecidableEqLeafVertex t₀
      let _ := instDecidableEqLeafVertex t₁
      inferInstanceAs (DecidableEq (LeafVertex t₀ ⊕ LeafVertex t₁))

/-- Root vertex `r ∈ V(T)` (`OIP-PRA.tex:146`). -/
@[expose] def rootVertex {ι β : Type*} : (t : Cslib.DecisionTree ι β) → Vertex t
  | .leaf _ => ()
  | .node _ _ _ => none

/-- Inclusion of an internal vertex into `Vertex t`. -/
@[expose] def InternalVertex.toVertex {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → InternalVertex t → Vertex t
  | .leaf _, v => v.elim
  | .node _ _ _, none => none
  | .node _ _ _, some (.inl v₀) => some (.inl v₀.toVertex)
  | .node _ _ _, some (.inr v₁) => some (.inr v₁.toVertex)

@[simp] theorem InternalVertex.toVertex_none {ι β : Type*} (i : ι)
    (t₀ t₁ : Cslib.DecisionTree ι β) :
    InternalVertex.toVertex (t := .node i t₀ t₁) none = none :=
  rfl

@[simp] theorem InternalVertex.toVertex_some_inl {ι β : Type*} (i : ι)
    (t₀ t₁ : Cslib.DecisionTree ι β) (v₀ : InternalVertex t₀) :
    InternalVertex.toVertex (t := .node i t₀ t₁) (some (.inl v₀)) = some (.inl v₀.toVertex) :=
  rfl

@[simp] theorem InternalVertex.toVertex_some_inr {ι β : Type*} (i : ι)
    (t₀ t₁ : Cslib.DecisionTree ι β) (v₁ : InternalVertex t₁) :
    InternalVertex.toVertex (t := .node i t₀ t₁) (some (.inr v₁)) = some (.inr v₁.toVertex) :=
  rfl

theorem InternalVertex.toVertex_injective {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → Function.Injective (InternalVertex.toVertex (t := t))
  | .leaf _, v, _, _ => v.elim
  | .node _ _ _, none, none, _ => rfl
  | .node _ t₀ _, some (.inl _), some (.inl _), h =>
      congrArg (some ∘ Sum.inl)
        (InternalVertex.toVertex_injective t₀ (Sum.inl.inj (Option.some.inj h)))
  | .node _ _ t₁, some (.inr _), some (.inr _), h =>
      congrArg (some ∘ Sum.inr)
        (InternalVertex.toVertex_injective t₁ (Sum.inr.inj (Option.some.inj h)))

/-- Inclusion of a leaf vertex into `Vertex t`. -/
@[expose] def LeafVertex.toVertex {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → LeafVertex t → Vertex t
  | .leaf _, () => ()
  | .node _ _ _, .inl u₀ => some (.inl u₀.toVertex)
  | .node _ _ _, .inr u₁ => some (.inr u₁.toVertex)

@[simp] theorem LeafVertex.toVertex_inl {ι β : Type*} (i : ι)
    (t₀ t₁ : Cslib.DecisionTree ι β) (u₀ : LeafVertex t₀) :
    LeafVertex.toVertex (t := .node i t₀ t₁) (.inl u₀) = some (.inl u₀.toVertex) :=
  rfl

@[simp] theorem LeafVertex.toVertex_inr {ι β : Type*} (i : ι)
    (t₀ t₁ : Cslib.DecisionTree ι β) (u₁ : LeafVertex t₁) :
    LeafVertex.toVertex (t := .node i t₀ t₁) (.inr u₁) = some (.inr u₁.toVertex) :=
  rfl

theorem LeafVertex.toVertex_injective {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → Function.Injective (LeafVertex.toVertex (t := t))
  | .leaf _, (), (), _ => rfl
  | .node _ t₀ _, .inl _, .inl _, h =>
      congrArg Sum.inl (LeafVertex.toVertex_injective t₀ (Sum.inl.inj (Option.some.inj h)))
  | .node _ _ t₁, .inr _, .inr _, h =>
      congrArg Sum.inr (LeafVertex.toVertex_injective t₁ (Sum.inr.inj (Option.some.inj h)))

theorem InternalVertex.toVertex_ne_leaf {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (v : InternalVertex t) (u : LeafVertex t) : v.toVertex ≠ u.toVertex := by
  induction t with
  | leaf _ => exact v.elim
  | node _ _ _ ih₀ ih₁ =>
    rcases v with _ | (v₀ | v₁) <;> rcases u with u₀ | u₁ <;> intro h
    · cases h
    · cases h
    · injection h with h'; injection h' with h''; exact ih₀ v₀ u₀ h''
    · cases h
    · cases h
    · injection h with h'; injection h' with h''; exact ih₁ v₁ u₁ h''

/-- Output value labeling a leaf `u` of `t` (`OIP-PRA.tex:98`). -/
@[expose] def LeafVertex.label {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → LeafVertex t → β
  | .leaf b, () => b
  | .node _ _ _, .inl u₀ => u₀.label
  | .node _ _ _, .inr u₁ => u₁.label

/-- Queried coordinate `J(v)` at internal vertex `v` (`OIP-PRA.tex:130`). -/
@[expose] def queryIndex {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → InternalVertex t → ι
  | .leaf _, v => v.elim
  | .node i _ _, none => i
  | .node _ _ _, some (.inl v₀) => queryIndex v₀
  | .node _ _ _, some (.inr v₁) => queryIndex v₁

@[simp] theorem queryIndex_none {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β) :
    queryIndex (t := .node i t₀ t₁) none = i :=
  rfl

@[simp] theorem queryIndex_some_inl {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (v₀ : InternalVertex t₀) :
    queryIndex (t := .node i t₀ t₁) (some (.inl v₀)) = queryIndex v₀ :=
  rfl

@[simp] theorem queryIndex_some_inr {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (v₁ : InternalVertex t₁) :
    queryIndex (t := .node i t₀ t₁) (some (.inr v₁)) = queryIndex v₁ :=
  rfl

/-- Child vertex `N(v, q)` reached from internal vertex `v` along outgoing edge `q : Bool`
(`OIP-PRA.tex:130`). -/
@[expose] def child {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → InternalVertex t → Bool → Vertex t
  | .leaf _, v, _ => v.elim
  | .node _ t₀ t₁, none, q => if q then some (.inr (rootVertex t₁)) else some (.inl (rootVertex t₀))
  | .node _ _ _, some (.inl v₀), q => some (.inl (child v₀ q))
  | .node _ _ _, some (.inr v₁), q => some (.inr (child v₁ q))

@[simp] theorem child_none {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β) (q : Bool) :
    child (t := .node i t₀ t₁) none q =
      if q then some (.inr (rootVertex t₁)) else some (.inl (rootVertex t₀)) :=
  rfl

@[simp] theorem child_some_inl {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (v₀ : InternalVertex t₀) (q : Bool) :
    child (t := .node i t₀ t₁) (some (.inl v₀)) q = some (.inl (child v₀ q)) :=
  rfl

@[simp] theorem child_some_inr {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (v₁ : InternalVertex t₁) (q : Bool) :
    child (t := .node i t₀ t₁) (some (.inr v₁)) q = some (.inr (child v₁ q)) :=
  rfl

/-- Unique leaf `f̃(x)` reached by input `x` from `rootVertex t` (`OIP-PRA.tex:134`). -/
@[expose] def evalLeaf {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → (ι → Bool) → LeafVertex t
  | .leaf _, _ => ()
  | .node i t₀ t₁, x => if x i then .inr (evalLeaf t₁ x) else .inl (evalLeaf t₀ x)

/-- Reading the label of `evalLeaf t x` recovers `t.eval x` (`OIP-PRA.tex:134`). -/
@[simp] theorem label_evalLeaf {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool) :
    (evalLeaf t x).label = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x i <;> simp [evalLeaf, LeafVertex.label, hx, ih₀, ih₁]

/-- Boolean membership predicate `v ∈ P_x` for the root-to-leaf path `P_x` taken on input `x`
(`OIP-PRA.tex:98, 171-172`). -/
@[expose] def onPath {ι β : Type*} :
    (t : Cslib.DecisionTree ι β) → (ι → Bool) → Vertex t → Bool
  | .leaf _, _, () => true
  | .node _ _ _, _, none => true
  | .node i t₀ _, x, some (.inl v₀) => (!x i) && onPath t₀ x v₀
  | .node i _ t₁, x, some (.inr v₁) => x i && onPath t₁ x v₁

@[simp] theorem onPath_leaf {ι β : Type*} (b : β) (x : ι → Bool) (w : Vertex (.leaf b)) :
    onPath (.leaf b) x w = true := by
  cases w; rfl

@[simp] theorem onPath_node_none {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (x : ι → Bool) :
    onPath (.node i t₀ t₁) x none = true :=
  rfl

@[simp] theorem onPath_node_some_inl {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (x : ι → Bool) (v₀ : Vertex t₀) :
    onPath (.node i t₀ t₁) x (some (.inl v₀)) = ((!x i) && onPath t₀ x v₀) :=
  rfl

@[simp] theorem onPath_node_some_inr {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β)
    (x : ι → Bool) (v₁ : Vertex t₁) :
    onPath (.node i t₀ t₁) x (some (.inr v₁)) = (x i && onPath t₁ x v₁) :=
  rfl

/-- The root vertex always lies on `P_x`. -/
@[simp] theorem onPath_rootVertex {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool) :
    onPath t x (rootVertex t) = true := by
  cases t <;> rfl

/-- A child `N(v, q)` lies on `P_x` if and only if `v` lies on `P_x` and `q = x_{J(v)}`. -/
theorem onPath_child {ι β : Type*} {t : Cslib.DecisionTree ι β} (x : ι → Bool)
    (v : InternalVertex t) (q : Bool) :
    onPath t x (child v q) = (onPath t x v.toVertex && (q == x (queryIndex v))) := by
  induction t with
  | leaf _ => exact v.elim
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases v with _ | (v₀ | v₁)
    · cases q <;> cases hx : x i <;> simp [child, queryIndex, InternalVertex.toVertex, hx]
    · simp only [child, onPath, queryIndex, InternalVertex.toVertex, ih₀ v₀, Bool.and_assoc]
    · simp only [child, onPath, queryIndex, InternalVertex.toVertex, ih₁ v₁, Bool.and_assoc]

/-- A leaf `u` lies on `P_x` if and only if `u = evalLeaf t x` (`OIP-PRA.tex:183-184`). -/
theorem onPath_leafVertex {ι β : Type*} {t : Cslib.DecisionTree ι β} (x : ι → Bool)
    (u : LeafVertex t) :
    onPath t x u.toVertex = decide (u = evalLeaf t x) := by
  suffices hiff : onPath t x u.toVertex = true ↔ u = evalLeaf t x by
    by_cases h : u = evalLeaf t x
    · subst h
      simpa using hiff.mpr rfl
    · simp only [h, decide_false, Bool.eq_false_iff, ne_eq]
      exact mt hiff.mp h
  induction t with
  | leaf _ => cases u; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases u with u₀ | u₁ <;> cases hx : x i <;>
      simp only [LeafVertex.toVertex, onPath, evalLeaf, hx, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih₀, ih₁]
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim, fun h ↦ by cases h⟩
    · exact ⟨False.elim, fun h ↦ by cases h⟩
    · exact ⟨congrArg Sum.inr, Sum.inr.inj⟩

/-- Equivalence decomposing `InternalVertex (.node i t₀ t₁)` into root `none` and child sums. -/
@[expose] def internalVertexNodeEquiv {ι β : Type*} (i : ι) (t₀ t₁ : Cslib.DecisionTree ι β) :
    InternalVertex (.node i t₀ t₁) ≃ Option (InternalVertex t₀ ⊕ InternalVertex t₁) :=
  Equiv.refl _

/-- Left-subtree embedding of vertices into `Vertex (.node i t₀ t₁)`. -/
@[expose] def Vertex.inl {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β} (w : Vertex t₀) :
    Vertex (.node i t₀ t₁) :=
  some (Sum.inl w)

/-- Right-subtree embedding of vertices into `Vertex (.node i t₀ t₁)`. -/
@[expose] def Vertex.inr {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β} (w : Vertex t₁) :
    Vertex (.node i t₀ t₁) :=
  some (Sum.inr w)

/-- Telescoping sum identity along `P_x`: summing `η(v) - η(N(v, x_{J(v)}))` over internal
vertices on `P_x` yields `η(r) - η(f̃(x))` (`OIP-PRA.tex:176`). -/
theorem sum_onPath_sub_child {ι β M : Type*} [AddCommGroup M] (t : Cslib.DecisionTree ι β)
    (x : ι → Bool) (η : Vertex t → M) :
    (∑ v : InternalVertex t with onPath t x v.toVertex = true,
      (η v.toVertex - η (child v (x (queryIndex v))))) =
      η (rootVertex t) - η (evalLeaf t x).toVertex := by
  induction t with
  | leaf b =>
    rw [Finset.sum_filter]
    have hempty : InternalVertex (ι := ι) (.leaf b) ≃ Empty := Equiv.refl Empty
    rw [Fintype.sum_equiv hempty _ (fun _ ↦ (0 : M)) (fun v ↦ v.elim)]
    simp [rootVertex, evalLeaf, LeafVertex.toVertex]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [Finset.sum_filter]
    let term (v : InternalVertex (.node i t₀ t₁)) : M :=
      if onPath (.node i t₀ t₁) x v.toVertex = true then
        η v.toVertex - η (child v (x (queryIndex v)))
      else 0
    change (∑ v, term v) = _
    rw [Fintype.sum_equiv (internalVertexNodeEquiv i t₀ t₁) term
      (fun a ↦ term ((internalVertexNodeEquiv i t₀ t₁).symm a)) (fun _ ↦ rfl)]
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnone : term ((internalVertexNodeEquiv i t₀ t₁).symm none) =
        η (rootVertex (.node i t₀ t₁)) -
          η (if x i then Vertex.inr (rootVertex t₁) else Vertex.inl (rootVertex t₀)) := rfl
    have hinl (v₀ : InternalVertex t₀) :
        term ((internalVertexNodeEquiv i t₀ t₁).symm (some (.inl v₀))) =
          if (!x i) && onPath t₀ x v₀.toVertex then
            η (Vertex.inl v₀.toVertex) - η (Vertex.inl (child v₀ (x (queryIndex v₀))))
          else 0 := rfl
    have hinr (v₁ : InternalVertex t₁) :
        term ((internalVertexNodeEquiv i t₀ t₁).symm (some (.inr v₁))) =
          if x i && onPath t₁ x v₁.toVertex then
            η (Vertex.inr v₁.toVertex) - η (Vertex.inr (child v₁ (x (queryIndex v₁))))
          else 0 := rfl
    simp only [hnone, hinl, hinr]
    cases hx : x i
    · have h₀ := ih₀ (fun w ↦ η (Vertex.inl w))
      rw [Finset.sum_filter] at h₀
      have leaf_eq : (evalLeaf (.node i t₀ t₁) x).toVertex =
          Vertex.inl (evalLeaf t₀ x).toVertex := by
        simp only [evalLeaf, hx, Bool.false_eq_true, ↓reduceIte]
        rfl
      simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Finset.sum_const_zero, add_zero, h₀, leaf_eq]
      abel
    · have h₁ := ih₁ (fun w ↦ η (Vertex.inr w))
      rw [Finset.sum_filter] at h₁
      have leaf_eq : (evalLeaf (.node i t₀ t₁) x).toVertex =
          Vertex.inr (evalLeaf t₁ x).toVertex := by
        simp only [evalLeaf, hx, ↓reduceIte]
        rfl
      simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, Finset.sum_const_zero, zero_add, h₁, leaf_eq]
      abel

/-! ### Guessing algorithms and G-colorings (`C(v, q)`, `b(v)`, `G_x`, `T_{g, x}`) -/

/-- Edge colors `.black` (predicted outcome of the guessing algorithm) and `.red` (prediction
mistake) of a G-coloring (`OIP-PRA.tex:100-102`). -/
inductive EdgeColor where
  /-- Predicted query answer of the guessing algorithm. -/
  | black
  /-- Unexpected query answer (mistake of the guessing algorithm). -/
  | red
  deriving DecidableEq

instance instFintypeEdgeColor : Fintype EdgeColor where
  elems := {.black, .red}
  complete := by rintro (_ | _) <;> simp

/-- A **G-coloring** of a decision tree `t` colors each outgoing edge `(v, q)` with `.black` or
`.red` such that every internal vertex `v` has a unique outgoing `.black` edge
(`OIP-PRA.tex:101-102, 130`). -/
@[ext] structure GColoring {ι β : Type*} (t : Cslib.DecisionTree ι β) where
  /-- Color `C(v, q) ∈ {black, red}` of the outgoing edge of `v` labeled `q`. -/
  color : InternalVertex t → Bool → EdgeColor
  /-- Every internal vertex has a unique outgoing `.black` edge. -/
  existsUnique_black : ∀ v : InternalVertex t, ∃! q : Bool, color v q = .black

/-- Construct a `GColoring` from the predicted bit `guess v : Bool` at each internal vertex `v`. -/
def GColoring.ofGuess {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (guess : InternalVertex t → Bool) : GColoring t where
  color v q := if q = guess v then .black else .red
  existsUnique_black v := ⟨guess v, by simp, fun q hq ↦ by by_contra hne; simp [hne] at hq⟩

/-- The unique predicted bit `q` at internal vertex `v` whose outgoing edge is `.black`. -/
def GColoring.guess {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (v : InternalVertex t) : Bool :=
  if c.color v true = .black then true else false

theorem GColoring.color_eq_black_iff {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (v : InternalVertex t) (q : Bool) :
    c.color v q = .black ↔ q = c.guess v := by
  obtain ⟨q₀, hq₀, huniq⟩ := c.existsUnique_black v
  rcases q₀ with _ | _
  · have hnot : c.color v true ≠ .black := fun ht ↦ Bool.noConfusion (huniq true ht)
    have hg : c.guess v = false := by simp [GColoring.guess, hnot]
    rw [hg]
    cases q <;> simp [hq₀, hnot]
  · have hg : c.guess v = true := by simp [GColoring.guess, hq₀]
    have hnot : c.color v false ≠ .black := fun hf ↦ Bool.noConfusion (huniq false hf)
    rw [hg]
    cases q <;> simp [hq₀, hnot]

theorem GColoring.color_eq_red_iff {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (v : InternalVertex t) (q : Bool) :
    c.color v q = .red ↔ q ≠ c.guess v := by
  constructor
  · intro hred hq
    have hblk := (c.color_eq_black_iff v q).mpr hq
    rw [hred] at hblk
    exact EdgeColor.noConfusion hblk
  · intro hne
    have hnot : c.color v q ≠ .black := mt (c.color_eq_black_iff v q).mp hne
    cases hc : c.color v q
    · exact absurd hc hnot
    · rfl

/-- Opposite outgoing edges at any internal vertex have opposite colors. -/
theorem GColoring.color_not {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (v : InternalVertex t) (q : Bool) :
    c.color v (!q) = match c.color v q with | .black => .red | .red => .black := by
  rcases hc : c.color v q with _ | _
  · have hq := (c.color_eq_black_iff v q).mp hc
    exact (c.color_eq_red_iff v (!q)).mpr (by subst hq; simp)
  · have hq := (c.color_eq_red_iff v q).mp hc
    apply (c.color_eq_black_iff v (!q)).mpr
    cases q <;> cases hg : c.guess v <;> simp_all

/-- Restrict a `GColoring` on `.node i t₀ t₁` to the `false` (`t₀`) subtree. -/
@[expose] def GColoring.left {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β}
    (c : GColoring (.node i t₀ t₁)) : GColoring t₀ where
  color v₀ q := c.color (some (.inl v₀)) q
  existsUnique_black v₀ := c.existsUnique_black (some (.inl v₀))

/-- Restrict a `GColoring` on `.node i t₀ t₁` to the `true` (`t₁`) subtree. -/
@[expose] def GColoring.right {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β}
    (c : GColoring (.node i t₀ t₁)) : GColoring t₁ where
  color v₁ q := c.color (some (.inr v₁)) q
  existsUnique_black v₁ := c.existsUnique_black (some (.inr v₁))

/-- Auxiliary black-edge streak counter starting from `acc` black edges at the subtree root. -/
@[expose] def blackStreakAux {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → GColoring t → ℕ → Vertex t → ℕ
  | .leaf _, _, acc, () => acc
  | .node _ _ _, _, acc, none => acc
  | .node _ _ _, c, acc, some (.inl v₀) =>
      blackStreakAux c.left
        (match c.color none false with | .black => acc + 1 | .red => 0) v₀
  | .node _ _ _, c, acc, some (.inr v₁) =>
      blackStreakAux c.right
        (match c.color none true with | .black => acc + 1 | .red => 0) v₁

@[simp] theorem blackStreakAux_node_none {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β}
    (c : GColoring (.node i t₀ t₁)) (acc : ℕ) :
    blackStreakAux c acc none = acc :=
  rfl

/-- Number `b(v)` of `.black` edges after the last `.red` edge along the unique path from
`rootVertex t` to `v` (`OIP-PRA.tex:130`). -/
@[expose] def blackStreak {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (v : Vertex t) : ℕ :=
  blackStreakAux c 0 v

@[simp] theorem blackStreak_rootVertex {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) : blackStreak c (rootVertex t) = 0 := by
  cases t with
  | leaf _ => rfl
  | node _ _ _ => exact blackStreakAux_node_none c 0

theorem blackStreakAux_child {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (acc : ℕ) (v : InternalVertex t) (q : Bool) :
    blackStreakAux c acc (child v q) =
      match c.color v q with
      | .black => blackStreakAux c acc v.toVertex + 1
      | .red => 0 := by
  induction t generalizing acc with
  | leaf _ => exact v.elim
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases v with _ | (v₀ | v₁)
    · cases q <;> simp [child, blackStreakAux, InternalVertex.toVertex, rootVertex] <;>
        cases t₀ <;> cases t₁ <;> rfl
    · exact ih₀ c.left _ v₀
    · exact ih₁ c.right _ v₁

/-- Stepping from `v` to `N(v, q)` increments `b(v)` on `.black` and resets to `0` on `.red`. -/
theorem blackStreak_child {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (v : InternalVertex t) (q : Bool) :
    blackStreak c (child v q) =
      match c.color v q with
      | .black => blackStreak c v.toVertex + 1
      | .red => 0 :=
  blackStreakAux_child c 0 v q

/-- Sequence of edge colors traversed along `P_x` from `rootVertex t` to `evalLeaf t x`. -/
@[expose] def pathColors {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → GColoring t → (ι → Bool) → List EdgeColor
  | .leaf _, _, _ => []
  | .node i _ _, c, x =>
      c.color none (x i) ::
        if x i then pathColors c.right x else pathColors c.left x

@[simp] theorem pathColors_leaf {ι β : Type*} (b : β) (c : GColoring (.leaf b)) (x : ι → Bool) :
    pathColors c x = [] :=
  rfl

@[simp] theorem pathColors_node {ι β : Type*} {i : ι} {t₀ t₁ : Cslib.DecisionTree ι β}
    (c : GColoring (.node i t₀ t₁)) (x : ι → Bool) :
    pathColors c x =
      c.color none (x i) :: if x i then pathColors c.right x else pathColors c.left x :=
  rfl

/-- Number `G_x` of `.red` edges in `P_x` (`OIP-PRA.tex:115`). -/
@[expose] def redCount {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : ℕ :=
  (pathColors c x).count .red

@[simp] theorem redCount_leaf {ι β : Type*} (b : β) (c : GColoring (.leaf b)) (x : ι → Bool) :
    redCount c x = 0 :=
  rfl

theorem redCount_eq_zero_of_pathColors_replicate_black {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) {b : ℕ} (h : pathColors c x = List.replicate b .black) :
    redCount c x = 0 := by
  rw [show redCount c x = (pathColors c x).count .red from rfl, h, List.count_replicate]
  simp

/-- Structural upper bound `G` on the number of `.red` edges along every root-to-leaf path of `t`
(`OIP-PRA.tex:114`). -/
@[expose] def maxRedEdges {ι β : Type*} : {t : Cslib.DecisionTree ι β} → GColoring t → ℕ
  | .leaf _, _ => 0
  | .node _ _ _, c =>
      max ((if c.color none false = .red then 1 else 0) + maxRedEdges c.left)
        ((if c.color none true = .red then 1 else 0) + maxRedEdges c.right)

/-- Every root-to-leaf path `P_x` has at most `maxRedEdges c` red edges. -/
theorem redCount_le_maxRedEdges {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : redCount c x ≤ maxRedEdges c := by
  induction t with
  | leaf _ => simp [redCount, pathColors, maxRedEdges]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h₀ : (pathColors c.left x).count .red ≤ maxRedEdges c.left := ih₀ c.left
    have h₁ : (pathColors c.right x).count .red ≤ maxRedEdges c.right := ih₁ c.right
    have hb_ne : EdgeColor.black ≠ EdgeColor.red := by decide
    simp only [redCount, pathColors, maxRedEdges]
    cases hx : x i
    · cases hc : c.color none false
      · simp only [Bool.false_eq_true, ↓reduceIte, hb_ne, List.count_cons_of_ne hb_ne]
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons_self]
        omega
    · cases hc : c.color none true
      · simp only [↓reduceIte, hb_ne, List.count_cons_of_ne hb_ne]
        omega
      · simp only [↓reduceIte, List.count_cons_self]
        omega

/-- Partition a list of edge colors into lengths of maximal consecutive `.black` segments separated
by `.red` edges (`[T_{0, x}, T_{1, x}, ..., T_{G_x, x}]`, `OIP-PRA.tex:115-116`). -/
@[expose] def colorsToBlackRuns : List EdgeColor → List ℕ
  | [] => [0]
  | .black :: cs =>
      match colorsToBlackRuns cs with
      | [] => [1]
      | r :: rs => (r + 1) :: rs
  | .red :: cs => 0 :: colorsToBlackRuns cs

@[simp] theorem colorsToBlackRuns_nil : colorsToBlackRuns [] = [0] :=
  rfl

theorem colorsToBlackRuns_cons_black (cs : List EdgeColor) :
    colorsToBlackRuns (.black :: cs) =
      match colorsToBlackRuns cs with
      | [] => [1]
      | r :: rs => (r + 1) :: rs :=
  rfl

@[simp] theorem colorsToBlackRuns_cons_red (cs : List EdgeColor) :
    colorsToBlackRuns (.red :: cs) = 0 :: colorsToBlackRuns cs :=
  rfl

theorem colorsToBlackRuns_ne_nil (cs : List EdgeColor) : colorsToBlackRuns cs ≠ [] := by
  induction cs with
  | nil => simp [colorsToBlackRuns]
  | cons c cs _ =>
    cases c
    · simp only [colorsToBlackRuns]
      split <;> simp
    · simp [colorsToBlackRuns]

@[simp] theorem length_colorsToBlackRuns (cs : List EdgeColor) :
    (colorsToBlackRuns cs).length = cs.count .red + 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c
    · simp only [colorsToBlackRuns, List.count_cons_of_ne (by decide : EdgeColor.black ≠ .red)]
      rcases h : colorsToBlackRuns cs with _ | ⟨r, rs⟩
      · exact absurd h (colorsToBlackRuns_ne_nil cs)
      · rw [h] at ih
        simpa using ih
    · simp [colorsToBlackRuns, ih]

theorem count_red_add_sum_colorsToBlackRuns (cs : List EdgeColor) :
    cs.count .red + (colorsToBlackRuns cs).sum = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c
    · simp only [colorsToBlackRuns, List.count_cons_of_ne (by decide : EdgeColor.black ≠ .red),
        List.length_cons]
      rcases h : colorsToBlackRuns cs with _ | ⟨r, rs⟩
      · exact absurd h (colorsToBlackRuns_ne_nil cs)
      · rw [h] at ih
        simp only [List.sum_cons] at ih ⊢
        omega
    · simp only [colorsToBlackRuns, List.count_cons_self, List.sum_cons, zero_add,
        List.length_cons]
      omega

/-- List `[T_{0, x}, T_{1, x}, ..., T_{G_x, x}]` of black-edge run lengths along `P_x`
(`OIP-PRA.tex:115-116`). -/
@[expose] def blackRuns {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : List ℕ :=
  colorsToBlackRuns (pathColors c x)

/-- Number `T_{g, x}` of `.black` edges in the `g`-th segment of `P_x` (`0 ≤ g ≤ G_x`; `0` out of
range, `OIP-PRA.tex:115-116`). -/
@[expose] def blackRunLength {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) (g : ℕ) : ℕ :=
  (blackRuns c x).getD g 0

@[simp] theorem length_blackRuns {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : (blackRuns c x).length = redCount c x + 1 :=
  length_colorsToBlackRuns (pathColors c x)

theorem length_pathColors {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : (pathColors c x).length = t.cost x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x i <;> simp [pathColors, hx, ih₀ c.left, ih₁ c.right]

/-- Total queries `t.cost x` along `P_x` equals `G_x + ∑_{g = 0}^{G_x} T_{g, x}`. -/
theorem redCount_add_sum_blackRuns {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : redCount c x + (blackRuns c x).sum = t.cost x :=
  (count_red_add_sum_colorsToBlackRuns (pathColors c x)).trans (length_pathColors c x)

/-- Literal unshifted complexity expression `∑_{g = 0}^{G_x} √(T_{g, x})` printed in
`OIP-PRA.tex:118`. -/
@[expose] noncomputable def literalGColorCost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) : ℝ :=
  ∑ g ∈ Finset.range (redCount c x + 1), Real.sqrt (blackRunLength c x g)

/-- Repaired G-coloring complexity expression `G_x + ∑_{g = 0}^{G_x} √(T_{g, x})`, accounting for
segments with `T_{g, x} = 0` in `OIP-PRA.tex:207, 212-215`. -/
@[expose] noncomputable def repairedGColorCost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) : ℝ :=
  (redCount c x : ℝ) + literalGColorCost c x

/-- Equivalent segment-length form `∑_{g = 0}^{G_x - 1} √(T_{g, x} + 1) + √(T_{G_x, x})`, where
`T_{g, x} + 1` is the query count (black queries plus the terminating red query) of segment `g`. -/
@[expose] noncomputable def shiftedGColorCost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) : ℝ :=
  (∑ g ∈ Finset.range (redCount c x), Real.sqrt ((blackRunLength c x g : ℝ) + 1)) +
    Real.sqrt (blackRunLength c x (redCount c x))

theorem literalGColorCost_nonneg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : 0 ≤ literalGColorCost c x :=
  Finset.sum_nonneg fun g _ ↦ Real.sqrt_nonneg (blackRunLength c x g)

theorem repairedGColorCost_nonneg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : 0 ≤ repairedGColorCost c x :=
  add_nonneg (Nat.cast_nonneg _) (literalGColorCost_nonneg c x)

/-- Whenever `repairedGColorCost c x > 0`, it is at least `1` (since `G_x, T_{g, x} ∈ ℕ`). -/
theorem one_le_repairedGColorCost_of_pos {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (hpos : 0 < repairedGColorCost c x) :
    1 ≤ repairedGColorCost c x := by
  by_cases hred : 1 ≤ redCount c x
  · have h1 : (1 : ℝ) ≤ redCount c x := by exact_mod_cast hred
    rw [repairedGColorCost]
    linarith [literalGColorCost_nonneg c x]
  · have hred0 : redCount c x = 0 := by omega
    simp only [repairedGColorCost, literalGColorCost, hred0, Nat.cast_zero, zero_add,
      Finset.range_one, Finset.sum_singleton] at hpos ⊢
    have ht0 : 1 ≤ blackRunLength c x 0 := by
      by_contra h0
      have hz : blackRunLength c x 0 = 0 := by omega
      simp [hz] at hpos
    exact Real.one_le_sqrt.mpr (by exact_mod_cast ht0)

/-- `repairedGColorCost` and `shiftedGColorCost` agree within a factor of `2`. -/
theorem repairedGColorCost_le_two_mul_shiftedGColorCost {ι β : Type*}
    {t : Cslib.DecisionTree ι β} (c : GColoring t) (x : ι → Bool) :
    repairedGColorCost c x ≤ 2 * shiftedGColorCost c x := by
  rw [repairedGColorCost, literalGColorCost, Finset.sum_range_succ, shiftedGColorCost]
  have h1 : (redCount c x : ℝ) +
      ∑ g ∈ Finset.range (redCount c x), Real.sqrt (blackRunLength c x g) =
      ∑ g ∈ Finset.range (redCount c x), (1 + Real.sqrt (blackRunLength c x g)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← add_assoc, h1, mul_add, Finset.mul_sum]
  gcongr with g _
  · have ha : (1 : ℝ) ≤ Real.sqrt ((blackRunLength c x g : ℝ) + 1) :=
      Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ blackRunLength c x g)])
    have hb : Real.sqrt (blackRunLength c x g) ≤ Real.sqrt ((blackRunLength c x g : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  · linarith [Real.sqrt_nonneg (blackRunLength c x (redCount c x))]

theorem shiftedGColorCost_le_repairedGColorCost {ι β : Type*}
    {t : Cslib.DecisionTree ι β} (c : GColoring t) (x : ι → Bool) :
    shiftedGColorCost c x ≤ repairedGColorCost c x := by
  rw [repairedGColorCost, literalGColorCost, Finset.sum_range_succ, shiftedGColorCost]
  have h1 : (redCount c x : ℝ) +
      ∑ g ∈ Finset.range (redCount c x), Real.sqrt (blackRunLength c x g) =
      ∑ g ∈ Finset.range (redCount c x), (1 + Real.sqrt (blackRunLength c x g)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← add_assoc, h1]
  gcongr with g _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith [Real.sqrt_nonneg (blackRunLength c x g)], ?_⟩
  rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [Real.sqrt_nonneg (blackRunLength c x g)]

theorem blackRuns_of_pathColors_eq {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) {cs : List EdgeColor} (h : pathColors c x = cs) :
    blackRuns c x = colorsToBlackRuns cs :=
  congrArg colorsToBlackRuns h

theorem blackRunLength_of_blackRuns_eq_cons {ι β : Type*} {t t' : Cslib.DecisionTree ι β}
    (c : GColoring t) (c' : GColoring t') (x : ι → Bool) {b₀ : ℕ}
    (h : blackRuns c x = b₀ :: blackRuns c' x) :
    blackRunLength c x 0 = b₀ ∧ ∀ g, blackRunLength c x (g + 1) = blackRunLength c' x g := by
  exact ⟨by simp [blackRunLength, h], fun g ↦ by simp [blackRunLength, h]⟩

theorem literalGColorCost_eq_sum_map_blackRuns {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    literalGColorCost c x = ((blackRuns c x).map (fun T : ℕ ↦ Real.sqrt T)).sum := by
  have hgen : ∀ l : List ℕ, (∑ g ∈ Finset.range l.length, Real.sqrt (l.getD g 0)) =
      (l.map (fun T : ℕ ↦ Real.sqrt T)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
      simp [add_comm]
  rw [literalGColorCost, ← length_blackRuns]
  exact hgen (blackRuns c x)

theorem repairedGColorCost_le_cost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    repairedGColorCost c x ≤ t.cost x := by
  have hsqrt_nat : ∀ T : ℕ, Real.sqrt T ≤ T := fun T ↦ by
    rcases T with _ | T
    · simp
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) ≤ (T + 1 : ℕ) := by exact_mod_cast Nat.succ_pos T
      nlinarith
  have hmap_le : ∀ l : List ℕ, (l.map (fun T : ℕ ↦ Real.sqrt T)).sum ≤ (l.sum : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add]
      linarith [hsqrt_nat a]
  rw [repairedGColorCost, literalGColorCost_eq_sum_map_blackRuns]
  have hsum : (redCount c x : ℝ) + ((blackRuns c x).sum : ℝ) = t.cost x := by
    exact_mod_cast redCount_add_sum_blackRuns c x
  linarith [hmap_le (blackRuns c x)]

theorem one_le_repairedGColorCost_of_cost_pos {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (hcost : 1 ≤ t.cost x) :
    1 ≤ repairedGColorCost c x := by
  apply one_le_repairedGColorCost_of_pos
  have hsum := redCount_add_sum_blackRuns c x
  by_cases hred : 1 ≤ redCount c x
  · rw [repairedGColorCost]
    have hr : (1 : ℝ) ≤ redCount c x := by exact_mod_cast hred
    linarith [literalGColorCost_nonneg c x]
  · have hred0 : redCount c x = 0 := by omega
    have hblen : (blackRuns c x).length = 1 := by simp [hred0]
    rcases hbr : blackRuns c x with _ | ⟨T₀, _ | _⟩
    · simp [hbr] at hblen
    · rw [hred0, hbr, List.sum_singleton, zero_add] at hsum
      have hT0 : 1 ≤ T₀ := by omega
      rw [repairedGColorCost, literalGColorCost_eq_sum_map_blackRuns, hbr]
      simp only [hred0, Nat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Real.sqrt_pos, Nat.cast_pos]
      omega
    · simp [hbr] at hblen

theorem add_three_mul_literalGColorCost_le {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    (redCount c x : ℝ) + 3 * literalGColorCost c x ≤ 3 * repairedGColorCost c x := by
  rw [repairedGColorCost]
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ redCount c x)]

theorem repairedGColorCost_le_two_mul_literal_of_pos_runs {ι β : Type*}
    {t : Cslib.DecisionTree ι β} (c : GColoring t) (x : ι → Bool)
    (hpos : ∀ g < redCount c x, 1 ≤ blackRunLength c x g) :
    repairedGColorCost c x ≤ 2 * literalGColorCost c x := by
  have hred_le : (redCount c x : ℝ) ≤ literalGColorCost c x := by
    rw [literalGColorCost, Finset.sum_range_succ]
    have h1 : (redCount c x : ℝ) ≤
        ∑ g ∈ Finset.range (redCount c x), Real.sqrt (blackRunLength c x g) := by
      calc
        (redCount c x : ℝ) = ∑ _g ∈ Finset.range (redCount c x), (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ ∑ g ∈ Finset.range (redCount c x), Real.sqrt (blackRunLength c x g) :=
          Finset.sum_le_sum fun g hg ↦ Real.one_le_sqrt.mpr
            (by exact_mod_cast hpos g (Finset.mem_range.mp hg))
    linarith [Real.sqrt_nonneg (blackRunLength c x (redCount c x))]
  rw [repairedGColorCost]
  linarith

theorem shiftedGColorCost_eq_sum_nat_succ {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    shiftedGColorCost c x =
      (∑ g ∈ Finset.range (redCount c x), Real.sqrt ((blackRunLength c x g + 1 : ℕ) : ℝ)) +
        Real.sqrt (blackRunLength c x (redCount c x)) := by
  change (∑ g ∈ Finset.range (redCount c x), Real.sqrt ((blackRunLength c x g : ℝ) + 1)) +
      Real.sqrt (blackRunLength c x (redCount c x)) = _
  simp only [Nat.cast_add, Nat.cast_one]

end Papers.arxiv_2109_03902
