module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03409.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Section 2 Background and Classical ILP Models (`arXiv:2106.03409v1`)

Formalization of Section 2 of Emanuel Florentin Olariu and Cristian Frăsinaru,
*"Improving Lower Bounds for Equitable Chromatic Number"* (`arXiv:2106.03409v1`), on canonical
`SimpleGraph` carriers under standard Lean axioms:

1. **Structural background properties (Section 2)**: non-monotonicity of equitable colorability in
   the number of colors (`K_{3,3}`), induced subgraphs (`K_{1,3} ⊕_g ⊥`), and connected components
   (`K_3 ⊕_g K_{3,3}`), the Hajnal–Szemerédi degree bound `χ_=(G) ≤ Δ(G) + 1`, and the floor/ceil
   color-class cardinality dichotomy `|S_i| ∈ {⌊n / p⌋, ⌈n / p⌉}`.
2. **Classical assignment model (`AsgnEquitableSol`, `(1)`–`(5)`)**: telescoping identity
   `sum_sub_nextWeight_eq`, proper coloring extraction `AsgnEquitableSol.toColoring`, and exact
   equivalence `nonempty_asgnEquitableSol_iff_equitablyColorable`.
3. **Representatives model (`RepGCPSol` `(6)`–`(7)` and repaired `RepGCPRepairedSol`)**: literal
   diagonal collapse `RepGCPSol.diag_eq_one` with strict suboptimality counterexample on `C_5`,
   together with Jabrayilov–Mutzel (2018) soundness `RepGCPRepairedSol.chromaticNumber_le_sum_diag`,
   completeness `Colorable.exists_repGCPRepairedSol_sum_diag_le`, and exact attainment of
   `G.chromaticNumber`.
4. **Set-covering model (`SetCoverEquitableSol`, `(8)`–`(10)`)**: partition soundness and
   completeness (`equitablyColorable_of_partition`, `exists_setCoverEquitablePartition`,
   `nonempty_setCoverEquitableSol`), plus the `K_{3,3,3}` overlapping-cover separation showing why
   exact partition constraints are needed.
-/

public section

namespace Papers.arxiv_2106_03409
open scoped Finset
open SimpleGraph
/-! ### Private Helpers -/
private theorem exists_unique_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℤ}
    (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i : α, f i = 1) : ∃! i : α, f i = 1 := by
  classical
  have hex : ∃ i, f i = 1 := by
    by_contra! hall; simp [(fun i ↦ (hbin i).resolve_right (hall i))] at hsum
  obtain ⟨i₀, hi₀⟩ := hex; refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩; by_contra hne
  have hle : f i₀ + f j ≤ ∑ i : α, f i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
    have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase j, f i :=
      Finset.sum_nonneg fun i _ ↦ by rcases hbin i with h0 | h1 <;> omega
    linarith
  omega
private noncomputable def coloringOfBinary {V α : Type*} [Fintype α] {G : SimpleGraph V}
    (x : V → α → ℤ) (w : α → ℤ) (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1)
    (hw_bin : ∀ i, w i = 0 ∨ w i = 1) (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) : G.Coloring α :=
  SimpleGraph.Coloring.mk (fun u ↦ (exists_unique_of_sum_eq_one (hx_bin u) (hrow u)).choose)
    (fun {u₁ u₂} huv heq ↦ by
      set i := (exists_unique_of_sum_eq_one (hx_bin u₁) (hrow u₁)).choose
      have hu₁ : x u₁ i = 1 := (exists_unique_of_sum_eq_one (hx_bin u₁) (hrow u₁)).choose_spec.1
      have hu₂ : x u₂ i = 1 :=
        heq ▸ (exists_unique_of_sum_eq_one (hx_bin u₂) (hrow u₂)).choose_spec.1
      have hle := hadj huv i; rcases hw_bin i with hw0 | hw1 <;> omega)
private theorem coloringOfBinary_eq_iff {V α : Type*} [Fintype α] {G : SimpleGraph V}
    (x : V → α → ℤ) (w : α → ℤ) (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1)
    (hw_bin : ∀ i, w i = 0 ∨ w i = 1) (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) (u : V) (i : α) :
    coloringOfBinary x w hx_bin hw_bin hrow hadj u = i ↔ x u i = 1 := by
  have huniq := exists_unique_of_sum_eq_one (hx_bin u) (hrow u)
  exact ⟨fun h ↦ h ▸ huniq.choose_spec.1, fun h ↦ huniq.unique huniq.choose_spec.1 h⟩
private theorem card_fiber_coloringOfBinary {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} (x : V → α → ℤ) (w : α → ℤ) (hx_bin : ∀ u i, x u i = 0 ∨ x u i = 1)
    (hw_bin : ∀ i, w i = 0 ∨ w i = 1) (hrow : ∀ u, ∑ i : α, x u i = 1)
    (hadj : ∀ {u₁ u₂}, G.Adj u₁ u₂ → ∀ i, x u₁ i + x u₂ i - w i ≤ 0) (i : α) :
    (#((coloringOfBinary x w hx_bin hw_bin hrow hadj).fiber i) : ℤ) = ∑ u : V, x u i := by
  rw [SimpleGraph.Coloring.fiber_def, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [coloringOfBinary_eq_iff]; rcases hx_bin u i with h0 | h1 <;> [simp [h0]; simp [h1]]
private lemma sum_indicator_eq_card_filter {V : Type*} [Fintype V] (P : V → Prop)
    [DecidablePred P] :
    (∑ v : V, (if P v then (1 : ℤ) else 0)) = (#(Finset.univ.filter P) : ℤ) := by
  simp [Finset.sum_boole]
private lemma ceil_div_le_div_add_one {n p : ℕ} (hp : 1 ≤ p) : (n + p - 1) / p ≤ n / p + 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]
  have hmod := Nat.mod_lt n hp; have hdiv := Nat.div_add_mod n p
  have hmul : (n / p + 1).succ * p = p * (n / p) + 2 * p := by rw [Nat.succ_eq_add_one]; ring
  omega
private lemma sum_fin_indicator_embed {p k : ℕ} (hpk : p ≤ k) (j : Fin p) :
    (∑ i : Fin k, if hi : i.1 < p then (if j = ⟨i.1, hi⟩ then (1 : ℤ) else 0) else 0) = 1 := by
  let i₀ : Fin k := ⟨j.1, lt_of_lt_of_le j.2 hpk⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero fun i hi ↦ ?_]
  · simp [i₀]
  · have hne := Finset.ne_of_mem_erase hi; split_ifs with hlt hcol <;> try rfl
    exact absurd (Fin.ext (Fin.mk.inj hcol).symm) hne
/-! ### 1. Section 2 Background Properties -/
/-- Non-monotonicity in color count (Section 2): `K_{3,3}` is equitably `2`-colorable yet not
equitably `3`-colorable. -/
theorem section2_equitable_not_monotone :
    (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 2 ∧
      ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).EquitablyColorable 3 :=
  equitablyColorable_two_and_not_three_completeBipartiteGraph
/-- Non-monotonicity under induced subgraphs (Section 2): `K_{1,3} ⊕_g ⊥` has equitable chromatic
number `2`, strictly less than that of its induced subgraph `K_{1,3}` (`3`). -/
theorem section2_equitable_subgraph_not_monotone :
    let G₁ := completeBipartiteGraph (Fin 1) (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 2))
    (G₁.induce (Set.range Sum.inl)).equitableChromaticNumber = 3 ∧
      G₁.equitableChromaticNumber < (G₁.induce (Set.range Sum.inl)).equitableChromaticNumber :=
  equitableChromaticNumber_induce_inl_star_sum_bot
/-- Non-monotonicity across connected components (Section 2): the components of `K_3 ⊕_g K_{3,3}`
have equitable chromatic numbers `3` and `2`, while the disjoint union has `4`. -/
theorem section2_equitable_components_not_monotone :
    let G₂ := (⊤ : SimpleGraph (Fin 3)) ⊕g completeBipartiteGraph (Fin 3) (Fin 3)
    (⊤ : SimpleGraph (Fin 3)).equitableChromaticNumber = 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).equitableChromaticNumber = 2 ∧
      G₂.equitableChromaticNumber = 4 :=
  equitableChromaticNumber_top_sum_completeBipartiteGraph
/-- Hajnal–Szemerédi upper bound (Section 2): `χ_=(G) ≤ Δ(G) + 1`. -/
theorem section2_hajnal_szemeredi {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.equitableChromaticNumber ≤ G.maxDegree + 1 := G.equitableChromaticNumber_le_maxDegree_add_one
/-- Floor/ceil class-size dichotomy (Section 2): every color class of an equitable `p`-coloring
(`1 ≤ p`) has cardinality `⌊|V| / p⌋` or `⌈|V| / p⌉`. -/
theorem section2_equitable_class_card_mem_floor_ceil {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : ℕ} (hp : 1 ≤ p) {c : G.Coloring (Fin p)} (hc : c.IsEquitable) (i : Fin p) :
    (#(c.fiber i) : ℤ) = ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ∨
      (#(c.fiber i) : ℤ) = ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := by
  have hc' := Coloring.isEquitableColoring_iff_isEquitable.mpr hc
  have hlo : ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (#(c.fiber i) : ℤ) :=
    nat_div_eq_int_floor_rat hp ▸ Int.ofNat_le.mpr (hc'.div_le_card_fiber hp i)
  have hhi : (#(c.fiber i) : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ :=
    nat_ceil_div_eq_int_ceil_rat hp ▸ Int.ofNat_le.mpr (hc'.card_fiber_le_ceil_div hp i)
  have hstep : ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ ≤ ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ + 1 := by
    have h1 := nat_ceil_div_eq_int_ceil_rat (n := Fintype.card V) hp
    have h2 := nat_div_eq_int_floor_rat (n := Fintype.card V) hp
    have h3 : (((Fintype.card V + p - 1) / p : ℕ) : ℤ) ≤ (((Fintype.card V / p : ℕ) : ℤ)) + 1 := by
      exact_mod_cast ceil_div_le_div_add_one (n := Fintype.card V) hp
    linarith
  omega
/-! ### 2. Classical Assignment Model (`AsgnEquitableSol`, `(1)`–`(5)`) -/
section ClassicalAssignment
variable {V : Type*} [Fintype V]
/-- Telescoping identity `∑_{j ≥ i} (w_j - w_{j+1}) = w_i` with `w_n = 0`. -/
theorem sum_sub_nextWeight_eq {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), (w j - nextWeight w j) = w i := by
  obtain ⟨m, hm⟩ := i
  induction hrem : n - 1 - m generalizing m with
  | zero =>
    have htop : ¬ m + 1 < n := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (⟨m, hm⟩ : Fin n) ≤ j) = {⟨m, hm⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hfilt, Finset.sum_singleton]; simp [nextWeight_def, htop]
  | succ r ih =>
    have hlt : m + 1 < n := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (⟨m, hm⟩ : Fin n) ≤ j) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ (⟨m + 1, hlt⟩ : Fin n) ≤ j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hfilt, Finset.sum_insert (by simp [Fin.le_def]), ih (m + 1) hlt (by omega)]
    simp [nextWeight_def, hlt]
/-- Proper `Fin |V|`-coloring extracted from a solution to `AsgnEquitableSol`. -/
noncomputable def AsgnEquitableSol.toColoring {G : SimpleGraph V} {p : ℕ}
    (sol : AsgnEquitableSol G p) : G.Coloring (Fin (Fintype.card V)) :=
  coloringOfBinary sol.x sol.w sol.x_bin sol.w_bin sol.asgn1 fun hadj i ↦
    sub_nonpos.mpr (sol.asgn2 hadj i)
@[simp] theorem AsgnEquitableSol.toColoring_eq_iff {G : SimpleGraph V} {p : ℕ}
    (sol : AsgnEquitableSol G p) (v : V) (i : Fin (Fintype.card V)) :
    sol.toColoring v = i ↔ sol.x v i = 1 :=
  coloringOfBinary_eq_iff _ _ _ _ _ (fun hadj j ↦ sub_nonpos.mpr (sol.asgn2 hadj j)) v i
theorem AsgnEquitableSol.card_fiber_toColoring {G : SimpleGraph V} {p : ℕ}
    (sol : AsgnEquitableSol G p) (i : Fin (Fintype.card V)) :
    (#(sol.toColoring.fiber i) : ℤ) = ∑ v : V, sol.x v i :=
  card_fiber_coloringOfBinary _ _ _ _ _ (fun hadj j ↦ sub_nonpos.mpr (sol.asgn2 hadj j)) i
/-- Equivalence between feasibility of `AsgnEquitableSol G p` and `G.EquitablyColorable p`
for `1 ≤ p ≤ Fintype.card V`. -/
theorem nonempty_asgnEquitableSol_iff_equitablyColorable {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ Fintype.card V) :
    Nonempty (AsgnEquitableSol G p) ↔ G.EquitablyColorable p := by
  classical
  set n := Fintype.card V
  refine ⟨fun ⟨sol⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hfib_zero : ∀ i : Fin n, sol.w i = 0 → #(sol.toColoring.fiber i) = 0 := fun i hwi ↦ by
      have hsum0 : ∑ v : V, sol.x v i = 0 := Finset.sum_eq_zero fun v _ ↦ by
        have hle0 : sol.x v i ≤ 0 := by
          by_cases hiso : ∀ u : V, ¬ G.Adj v u
          · exact (sol.asgn5 v hiso i).trans_eq hwi
          · push Not at hiso; obtain ⟨u, huv⟩ := hiso; have hadj := sol.asgn2 huv i
            rcases sol.x_bin u i with h0 | h1 <;> omega
        rcases sol.x_bin v i with h0 | h1 <;> omega
      have hc0 := sol.card_fiber_toColoring i; omega
    have hfib_bounds : ∀ i : Fin n, sol.w i = 1 →
        n / p ≤ #(sol.toColoring.fiber i) ∧ #(sol.toColoring.fiber i) ≤ (n + p - 1) / p :=
      fun i hwi ↦ by
        have hlo := sol.asgn3 i; have hhi := sol.asgn4 i
        rw [← Finset.mul_sum, sum_sub_nextWeight_eq, hwi, mul_one,
          SimpleGraph.nat_div_eq_int_floor_rat hp, ← sol.card_fiber_toColoring] at hlo
        rw [← Finset.mul_sum, sum_sub_nextWeight_eq, hwi, mul_one,
          SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp, ← sol.card_fiber_toColoring] at hhi
        exact ⟨Int.ofNat_le.mp hlo, Int.ofNat_le.mp hhi⟩
    let act : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ sol.w i = 1)
    have hact_card : #act = p := by
      have hsumw : ∑ i : Fin n, sol.w i = (#act : ℤ) := by
        rw [← sum_indicator_eq_card_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rcases sol.w_bin i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
      rw [sol.sum_w] at hsumw; exact Int.ofNat_inj.mp hsumw.symm
    have hv_act : ∀ v : V, sol.toColoring v ∈ act := fun v ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; by_contra hne
      have hcard0 := hfib_zero (sol.toColoring v) ((sol.w_bin (sol.toColoring v)).resolve_right hne)
      exact absurd (Finset.card_pos.mpr ⟨v, (sol.toColoring.mem_fiber _ _).mpr rfl⟩) (by omega)
    let e : Fin p ≃ {i : Fin n // i ∈ act} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hact_card])).symm
    let c' : G.Coloring (Fin p) := SimpleGraph.Coloring.mk
      (fun v ↦ e.symm ⟨sol.toColoring v, hv_act v⟩)
      (fun hadj heq ↦ sol.toColoring.valid hadj (congrArg Subtype.val (e.symm.injective heq)))
    refine ⟨c', SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mp fun j₁ j₂ ↦ ?_⟩
    have hfib' : ∀ j : Fin p, c'.fiber j = sol.toColoring.fiber (e j).1 := fun j ↦ by
      ext v; rw [c'.mem_fiber, sol.toColoring.mem_fiber]
      change e.symm ⟨sol.toColoring v, hv_act v⟩ = j ↔ sol.toColoring v = (e j).1
      rw [Equiv.symm_apply_eq, Subtype.ext_iff]
    rw [hfib' j₁, hfib' j₂]
    have hb₁ := hfib_bounds (e j₁).1 (Finset.mem_filter.mp (e j₁).2).2
    have hb₂ := hfib_bounds (e j₂).1 (Finset.mem_filter.mp (e j₂).2).2
    have hstep := ceil_div_le_div_add_one (n := n) hp; omega
  · have hc' := SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr hc
    let x : V → Fin n → ℤ := fun v i ↦
      if hi : i.1 < p then (if c v = ⟨i.1, hi⟩ then 1 else 0) else 0
    let w : Fin n → ℤ := fun i ↦ if i.1 < p then 1 else 0
    have hsum_w : ∑ i : Fin n, w i = (p : ℤ) := by
      rw [sum_indicator_eq_card_filter]
      have hcard : p = #(Finset.univ.filter (fun i : Fin n ↦ i.1 < p)) := by
        simpa using Finset.card_bij (fun (j : Fin p) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 hpn⟩ : Fin n))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact_mod_cast hcard.symm
    have hsum_x_i : ∀ i : Fin n, (hi : i.1 < p) →
        ∑ v : V, x v i = (#(c.fiber ⟨i.1, hi⟩) : ℤ) := fun i hi ↦ by
      rw [SimpleGraph.Coloring.fiber_def, ← sum_indicator_eq_card_filter]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [x, hi]
    refine ⟨⟨x, w, fun v i ↦ by dsimp only [x]; split_ifs <;> simp,
      fun i ↦ by dsimp only [w]; split_ifs <;> simp, hsum_w,
      fun v ↦ sum_fin_indicator_embed hpn (c v), ?_, ?_, ?_,
      fun v _ i ↦ by dsimp only [x, w]; split_ifs <;> omega⟩⟩
    · intro u v hadj i; dsimp only [x, w]; split_ifs with hi hcu hcv hcv <;> try omega
      exact absurd (hcu.trans hcv.symm) (c.valid hadj)
    · intro i; rw [← Finset.mul_sum, sum_sub_nextWeight_eq, SimpleGraph.nat_div_eq_int_floor_rat hp]
      dsimp only [w]; split_ifs with hi
      · rw [mul_one, hsum_x_i i hi]; exact Int.ofNat_le.mpr (hc'.div_le_card_fiber hp ⟨i.1, hi⟩)
      · rw [mul_zero]; exact Finset.sum_nonneg fun v _ ↦ by simp [x, hi]
    · intro i; rw [← Finset.mul_sum, sum_sub_nextWeight_eq,
        SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp]; dsimp only [w]; split_ifs with hi
      · rw [mul_one, hsum_x_i i hi]
        exact Int.ofNat_le.mpr (hc'.card_fiber_le_ceil_div hp ⟨i.1, hi⟩)
      · rw [mul_zero, Finset.sum_eq_zero fun v _ ↦ by simp [x, hi]]
end ClassicalAssignment
/-! ### 3. Representatives Model (`RepGCPSol` `(6)`–`(7)` and Repaired `RepGCPRepairedSol`) -/
section RepresentativesModel
variable {V : Type*} [Fintype V]
private lemma rep1_filter_of_adj_zero {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → V → ℤ}
    (hadj0 : ∀ {u v : V}, G.Adj u v → x u v = 0) (hrep : ∀ v : V, 1 ≤ ∑ u : V, x u v) (v : V) :
    1 ≤ ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬ G.Adj u v), x u v := by
  rw [Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu ↦
    hadj0 (not_not.mp fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))]
  exact hrep v
/-- Filtered form of `\eqref{rep1}` over non-neighbors of `v`. -/
theorem RepGCPSol.rep1_filter {G : SimpleGraph V} [DecidableRel G.Adj] (sol : RepGCPSol G)
    (v : V) : 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬ G.Adj u v), sol.x u v :=
  rep1_filter_of_adj_zero sol.x_zero_of_adj sol.rep1 v
/-- In literal `RepGCPSol`, `\eqref{rep1}` and `\eqref{rep2}` force `x v v = 1` for every `v`. -/
theorem RepGCPSol.diag_eq_one {G : SimpleGraph V} (sol : RepGCPSol G) (v : V) :
    sol.x v v = 1 := by
  classical
  by_cases hex : ∃ u : V, u ≠ v ∧ ¬ G.Adj u v ∧ sol.x u v = 1
  · obtain ⟨u, huv, hnadj, hxu⟩ := hex
    have h2 := sol.rep2 huv huv hnadj fun h ↦ hnadj h.symm
    rcases sol.x_bin v u with h0 | h1 <;> rcases sol.x_bin v v with h0' | h1' <;>
      [omega; exact h1'; omega; exact h1']
  · push Not at hex; have h1 := sol.rep1 v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), Finset.sum_eq_zero fun u hu ↦ by
      by_cases hadj : G.Adj u v
      · exact sol.x_zero_of_adj hadj
      · exact (sol.x_bin u v).resolve_right (hex u (Finset.ne_of_mem_erase hu) hadj),
      zero_add] at h1
    rcases sol.x_bin v v with h0 | h1' <;> [omega; exact h1']
/-- Total representative count `∑ v, x v v` in literal `RepGCPSol` always equals `|V|`. -/
theorem RepGCPSol.sum_diag_eq_card {G : SimpleGraph V} (sol : RepGCPSol G) :
    ∑ v : V, sol.x v v = (Fintype.card V : ℤ) := by simp [sol.diag_eq_one]
/-- Every finite graph `G` admits the trivial identity solution to literal `RepGCPSol G`. -/
theorem nonempty_repGCPSol (G : SimpleGraph V) : Nonempty (RepGCPSol G) := by
  classical
  refine ⟨⟨fun u v ↦ if u = v then 1 else 0, fun u v ↦ by split_ifs <;> simp,
    fun {u v} hadj ↦ by simp [hadj.ne], fun v ↦ ?_,
    fun {u v w} huv hwv _ _ ↦ by simp [huv, hwv.symm]⟩⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have := Finset.sum_nonneg (s := Finset.univ.erase v) fun u _ ↦
    show (0 : ℤ) ≤ if u = v then 1 else 0 by split_ifs <;> omega
  simp only [↓reduceIte]; omega
/-- Counterexample showing literal `(6)`–`(7)` fails to compute `χ(G)`: on `C_5` (`χ(C_5) = 3`),
every feasible `RepGCPSol` has objective `∑ v, x v v = 5 > 3`. -/
theorem repGCPSol_counterexample_cycleGraph_five :
    Fintype.card (Fin 5) = 5 ∧ ¬ (cycleGraph 5).IsBipartite ∧
      (cycleGraph 5).chromaticNumber = 3 ∧ Nonempty (RepGCPSol (cycleGraph 5)) ∧
      ∀ sol : RepGCPSol (cycleGraph 5),
        ∑ v : Fin 5, sol.x v v = 5 ∧
          ((cycleGraph 5).chromaticNumber.toNat : ℤ) < ∑ v : Fin 5, sol.x v v := by
  have hchr : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  refine ⟨Fintype.card_fin 5, cycleGraph_five_not_isBipartite, hchr,
    nonempty_repGCPSol (cycleGraph 5), fun sol ↦ ?_⟩
  have hsum : ∑ v : Fin 5, sol.x v v = 5 := by simpa using sol.sum_diag_eq_card
  refine ⟨hsum, ?_⟩; rw [hchr, hsum]; decide
/-- Filtered form of `\eqref{rep1}` over non-neighbors of `v` for `RepGCPRepairedSol`. -/
theorem RepGCPRepairedSol.rep1_filter {G : SimpleGraph V} [DecidableRel G.Adj]
    (sol : RepGCPRepairedSol G) (v : V) :
    1 ≤ ∑ u ∈ Finset.univ.filter (fun u : V ↦ ¬ G.Adj u v), sol.x u v :=
  rep1_filter_of_adj_zero sol.x_zero_of_adj sol.rep1 v
private lemma RepGCPRepairedSol.exists_rep {G : SimpleGraph V} (sol : RepGCPRepairedSol G) (v : V) :
    ∃ u : V, sol.x u u = 1 ∧ sol.x u v = 1 := by
  have hex : ∃ u : V, sol.x u v = 1 := by
    by_contra! hall
    have hsum0 : ∑ u : V, sol.x u v = 0 :=
      Finset.sum_eq_zero fun u _ ↦ (sol.x_bin u v).resolve_right (hall u)
    have h1 := sol.rep1 v; omega
  obtain ⟨u, huv⟩ := hex
  have hnadj : ¬ G.Adj u v := fun hadj ↦ by have := sol.x_zero_of_adj hadj; omega
  have hdom := sol.rep_dom hnadj
  exact ⟨u, by rcases sol.x_bin u u with h0 | h1 <;> omega, huv⟩
/-- Proper coloring of `G` by active representatives `{u : V // sol.x u u = 1}`, assigning each
vertex `v` to a chosen representative `u` with `sol.x u v = 1`. -/
noncomputable def RepGCPRepairedSol.toColoring {G : SimpleGraph V} (sol : RepGCPRepairedSol G) :
    G.Coloring {u : V // sol.x u u = 1} :=
  SimpleGraph.Coloring.mk
    (fun v ↦ ⟨(sol.exists_rep v).choose, (sol.exists_rep v).choose_spec.1⟩)
    (fun {v w} hadj heq ↦ by
      set u := (sol.exists_rep v).choose
      have huv : sol.x u v = 1 := (sol.exists_rep v).choose_spec.2
      have huw : sol.x u w = 1 := by
        have hval : (sol.exists_rep w).choose = u := (congrArg Subtype.val heq).symm
        exact hval ▸ (sol.exists_rep w).choose_spec.2
      have hnadj_uv : ¬ G.Adj u v := fun h ↦ by have := sol.x_zero_of_adj h; omega
      have hnadj_uw : ¬ G.Adj u w := fun h ↦ by have := sol.x_zero_of_adj h; omega
      have hle := sol.rep2_adj hadj hnadj_uv hnadj_uw
      have huu : sol.x u u = 1 := (sol.exists_rep v).choose_spec.1
      omega)
/-- Soundness of the repaired Jabrayilov–Mutzel (2018) representatives model:
`G.chromaticNumber ≤ (∑ v : V, sol.x v v).toNat`. -/
theorem RepGCPRepairedSol.chromaticNumber_le_sum_diag {G : SimpleGraph V}
    (sol : RepGCPRepairedSol G) : G.chromaticNumber ≤ (∑ v : V, sol.x v v).toNat := by
  classical
  have hcard : (∑ v : V, sol.x v v) = (Fintype.card {u : V // sol.x u u = 1} : ℤ) := by
    rw [Fintype.card_subtype, ← sum_indicator_eq_card_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rcases sol.x_bin u u with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
  rw [hcard, Int.toNat_natCast]
  exact sol.toColoring.colorable.chromaticNumber_le
/-- Completeness of `RepGCPRepairedSol`: any proper `k`-coloring yields a feasible solution with
`∑ v, x v v ≤ k`. -/
theorem Colorable.exists_repGCPRepairedSol_sum_diag_le {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : ∃ sol : RepGCPRepairedSol G, ∑ v : V, sol.x v v ≤ (k : ℤ) := by
  classical
  obtain ⟨c⟩ := hc
  let repOfColor : Fin k → Option V := fun i ↦ if h : ∃ w : V, c w = i then some h.choose else none
  have hrep_some : ∀ v : V, ∃ u : V, repOfColor (c v) = some u ∧ c u = c v := fun v ↦ by
    have hex : ∃ w : V, c w = c v := ⟨v, rfl⟩
    exact ⟨hex.choose, by dsimp only [repOfColor]; split_ifs; rfl, hex.choose_spec⟩
  have hrep_eq : ∀ {u v : V}, repOfColor (c v) = some u → c u = c v := fun {u v} h ↦ by
    obtain ⟨u₀, hu₀, hcu₀⟩ := hrep_some v
    rw [hu₀, Option.some.injEq] at h; exact h ▸ hcu₀
  let x : V → V → ℤ := fun u v ↦ if repOfColor (c v) = some u then 1 else 0
  have hx_bin : ∀ u v, x u v = 0 ∨ x u v = 1 := fun u v ↦ by dsimp only [x]; split_ifs <;> simp
  have hx_diag_of_one : ∀ {u v : V}, x u v = 1 → x u u = 1 := fun {u v} h ↦ by
    have hsome : repOfColor (c v) = some u := by by_contra hne; simp [x, hne] at h
    have hc_eq : c u = c v := hrep_eq hsome
    dsimp only [x]; rw [hc_eq, hsome]; simp
  refine ⟨⟨x, hx_bin, fun {u v} hadj ↦ ?_, fun v ↦ ?_, fun {u v} _ ↦ ?_,
    fun {u v w} hadj _ _ ↦ ?_⟩, ?_⟩
  · dsimp only [x]; split_ifs with hsome
    · exact absurd (hrep_eq hsome) (c.valid hadj)
    · rfl
  · obtain ⟨u₀, hu₀, _⟩ := hrep_some v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u₀)]
    have hrest : 0 ≤ ∑ u ∈ Finset.univ.erase u₀, x u v :=
      Finset.sum_nonneg fun u _ ↦ by rcases hx_bin u v with h0 | h1 <;> omega
    have hu₀_one : x u₀ v = 1 := by simp [x, hu₀]
    linarith
  · by_cases hsome : repOfColor (c v) = some u
    · have h1 : x u v = 1 := by simp [x, hsome]
      have h2 := hx_diag_of_one h1; omega
    · have h1 : x u v = 0 := by simp [x, hsome]
      rcases hx_bin u u with h0 | h1' <;> omega
  · by_cases huv : x u v = 1
    · have huu := hx_diag_of_one huv
      have huw0 : x u w = 0 := by
        by_contra hne
        have huw1 : x u w = 1 := (hx_bin u w).resolve_left hne
        have hsome_v : repOfColor (c v) = some u := by by_contra h; simp [x, h] at huv
        have hsome_w : repOfColor (c w) = some u := by by_contra h; simp [x, h] at huw1
        exact c.valid hadj ((hrep_eq hsome_v).symm.trans (hrep_eq hsome_w))
      omega
    · have huv0 : x u v = 0 := (hx_bin u v).resolve_right huv
      by_cases huw : x u w = 1
      · have huu := hx_diag_of_one huw; omega
      · have huw0 : x u w = 0 := (hx_bin u w).resolve_right huw
        rcases hx_bin u u with h0 | h1 <;> omega
  · have hsum_card : (∑ v : V, x v v) = (Fintype.card {v : V // x v v = 1} : ℤ) := by
      rw [Fintype.card_subtype, ← sum_indicator_eq_card_filter]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rcases hx_bin v v with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
    rw [hsum_card, ← Fintype.card_fin k]
    exact Int.ofNat_le.mpr (Fintype.card_le_of_injective
      (fun v : {v : V // x v v = 1} ↦ c v.1) fun v₁ v₂ hceq ↦ by
        have hs₁ : repOfColor (c v₁.1) = some v₁.1 := by
          have h1 := v₁.2; dsimp only [x] at h1; by_contra h; simp [h] at h1
        have hs₂ : repOfColor (c v₂.1) = some v₂.1 := by
          have h2 := v₂.2; dsimp only [x] at h2; by_contra h; simp [h] at h2
        dsimp only at hceq; rw [hceq, hs₂, Option.some.injEq] at hs₁
        exact Subtype.ext hs₁.symm)
/-- Exact attainment of `G.chromaticNumber` by the repaired representatives model. -/
theorem exists_repGCPRepairedSol_sum_diag_eq_chromaticNumber {G : SimpleGraph V} :
    ∃ sol : RepGCPRepairedSol G, ∑ v : V, sol.x v v = (G.chromaticNumber.toNat : ℤ) := by
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  obtain ⟨sol, hle⟩ :=
    Colorable.exists_repGCPRepairedSol_sum_diag_le (G.colorable_of_chromaticNumber_ne_top hne_top)
  refine ⟨sol, le_antisymm hle ?_⟩
  have hge_nat : G.chromaticNumber.toNat ≤ (∑ v : V, sol.x v v).toNat :=
    ENat.toNat_le_toNat sol.chromaticNumber_le_sum_diag (ENat.natCast_ne_top _)
  have hnonneg : 0 ≤ ∑ v : V, sol.x v v :=
    Finset.sum_nonneg fun v _ ↦ by rcases sol.x_bin v v with h0 | h1 <;> omega
  have hcast : (G.chromaticNumber.toNat : ℤ) ≤ ((∑ v : V, sol.x v v).toNat : ℤ) :=
    Int.ofNat_le.mpr hge_nat
  rwa [Int.toNat_of_nonneg hnonneg] at hcast
end RepresentativesModel
/-! ### 4. Set-Covering Model (`SetCoverEquitableSol`, `(8)`–`(10)`) -/
section SetCoverModel
variable {V : Type*} [Fintype V]
/-- Partition-cover soundness: if a `SetCoverEquitableSol G p` (`1 ≤ p`) selects `p` sets covering
every vertex exactly once, then `G` is equitably `p`-colorable. -/
theorem SetCoverEquitableSol.equitablyColorable_of_partition {G : SimpleGraph V} [DecidableEq V]
    {p : ℕ} (hp : 1 ≤ p) (sol : SetCoverEquitableSol G p)
    (hpart : ∀ v : V, (∑ S : Finset V, (if v ∈ S then sol.x S else 0)) = 1)
    (hcount : (∑ S : Finset V, sol.x S) = (p : ℤ)) : G.EquitablyColorable p := by
  classical
  let fam : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V ↦ IsEquitableIndepSet G p S ∧ sol.x S = 1)
  have hfam_card : #fam = p := by
    have hsum : (∑ S : Finset V, sol.x S) = (#fam : ℤ) := by
      rw [← sum_indicator_eq_card_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hmem : IsEquitableIndepSet G p S
      · rcases sol.x_bin S with h0 | h1 <;> simp [-isEquitableIndepSet_iff, *]
      · simp [-isEquitableIndepSet_iff, hmem, sol.x_zero_of_not_mem S hmem]
    omega
  have hv_uniq : ∀ v : V, ∃! S ∈ fam, v ∈ S := fun v ↦ by
    obtain ⟨S₀, hS₀_ite, hS₀_uniq⟩ := exists_unique_of_sum_eq_one
      (fun S ↦ by split_ifs <;> rcases sol.x_bin S with h0 | h1 <;> simp [*]) (hpart v)
    have hvS₀ : v ∈ S₀ := by by_contra hnot; simp [hnot] at hS₀_ite
    have hS₀_one : sol.x S₀ = 1 := by simpa [hvS₀] using hS₀_ite
    have hS₀_eq : IsEquitableIndepSet G p S₀ := by
      by_contra hnot; have := sol.x_zero_of_not_mem S₀ hnot; omega
    refine ⟨S₀, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_eq, hS₀_one⟩, hvS₀⟩, ?_⟩
    rintro S₁ ⟨hS₁_fam, hvS₁⟩
    exact hS₀_uniq S₁ (by simp [hvS₁, (Finset.mem_filter.mp hS₁_fam).2.2])
  let e : Fin p ≃ {S : Finset V // S ∈ fam} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfam_card])).symm
  let c : G.Coloring (Fin p) := SimpleGraph.Coloring.mk
    (fun v ↦ e.symm ⟨(hv_uniq v).choose, (hv_uniq v).choose_spec.1.1⟩)
    (fun {u w} hadj heq ↦ by
      have hS_eq : (hv_uniq u).choose = (hv_uniq w).choose :=
        congrArg Subtype.val (e.symm.injective heq)
      have hind := ((Finset.mem_filter.mp (hv_uniq u).choose_spec.1.1).2.1).1
      exact hind (hv_uniq u).choose_spec.1.2 (hS_eq ▸ (hv_uniq w).choose_spec.1.2) hadj.ne hadj)
  have hfib : ∀ i : Fin p, c.fiber i = (e i).1 := fun i ↦ by
    ext v; rw [c.mem_fiber]
    change e.symm ⟨(hv_uniq v).choose, (hv_uniq v).choose_spec.1.1⟩ = i ↔ v ∈ (e i).1
    rw [Equiv.symm_apply_eq, Subtype.ext_iff]
    exact ⟨fun h ↦ h ▸ (hv_uniq v).choose_spec.1.2,
      fun hv ↦ ((hv_uniq v).choose_spec.2 (e i).1 ⟨(e i).2, hv⟩).symm⟩
  refine ⟨c, SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mp fun i j ↦ ?_⟩
  rw [hfib i, hfib j]
  have hi_hi := (Finset.mem_filter.mp (e i).2).2.1.2.2
  have hj_lo := (Finset.mem_filter.mp (e j).2).2.1.2.1
  rw [SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp] at hi_hi
  rw [SimpleGraph.nat_div_eq_int_floor_rat hp] at hj_lo
  have h1 := Int.ofNat_le.mp hi_hi; have h2 := Int.ofNat_le.mp hj_lo
  have hstep := ceil_div_le_div_add_one (n := Fintype.card V) hp; omega
private noncomputable def setCoverOfEquitableColoring {G : SimpleGraph V} [DecidableEq V] {p : ℕ}
    (hp : 1 ≤ p) {c : G.Coloring (Fin p)} (hc : c.IsEquitable) : SetCoverEquitableSol G p := by
  classical
  have hc' := SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr hc
  let x : Finset V → ℤ := fun S ↦ if ∃ i : Fin p, c.fiber i = S then 1 else 0
  refine ⟨x, fun S ↦ by dsimp only [x]; split_ifs <;> simp, fun S hnot ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [x]; split_ifs with hex
    · obtain ⟨i, rfl⟩ := hex
      exact absurd ⟨c.isIndepSet_fiber i,
        SimpleGraph.nat_div_eq_int_floor_rat hp ▸ Int.ofNat_le.mpr (hc'.div_le_card_fiber hp i),
        SimpleGraph.nat_ceil_div_eq_int_ceil_rat hp ▸
          Int.ofNat_le.mpr (hc'.card_fiber_le_ceil_div hp i)⟩ hnot
    · rfl
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (c.fiber (c v)))]
    have := Finset.sum_nonneg (s := Finset.univ.erase (c.fiber (c v))) fun S _ ↦
      show (0 : ℤ) ≤ if v ∈ S then x S else 0 by dsimp only [x]; split_ifs <;> omega
    have hself : x (c.fiber (c v)) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨c v, rfl⟩ h
    simp only [(c.mem_fiber _ _).mpr rfl, ↓reduceIte, hself]; omega
/-- Partition-cover completeness of `SetCoverEquitableSol` for `1 ≤ p ≤ Fintype.card V`. -/
theorem EquitablyColorable.exists_setCoverEquitablePartition {G : SimpleGraph V} [DecidableEq V]
    {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ Fintype.card V) (hEq : G.EquitablyColorable p) :
    ∃ sol : SetCoverEquitableSol G p,
      (∀ v : V, (∑ S : Finset V, (if v ∈ S then sol.x S else 0)) = 1) ∧
      (∑ S : Finset V, sol.x S) = (p : ℤ) := by
  classical
  obtain ⟨c, hc⟩ := hEq
  have hc' := SimpleGraph.Coloring.isEquitableColoring_iff_isEquitable.mpr hc
  have hfib_inj : ∀ i j : Fin p, c.fiber i = c.fiber j → i = j := fun i j h ↦ by
    by_contra hne; have hdisj := c.disjoint_fiber hne
    rw [h, Finset.disjoint_self_iff_empty] at hdisj
    have hlo : 1 ≤ #(c.fiber j) :=
      le_trans ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (hc'.div_le_card_fiber hp j)
    rw [hdisj, Finset.card_empty] at hlo; omega
  refine ⟨setCoverOfEquitableColoring hp hc, fun v ↦ ?_, ?_⟩
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (c.fiber (c v))),
      Finset.sum_eq_zero fun S hS ↦ ?_, zero_add]
    · change (if v ∈ c.fiber (c v) then if ∃ i : Fin p, c.fiber i = c.fiber (c v) then 1 else 0
        else 0) = 1
      simp [(c.mem_fiber _ _).mpr rfl]
    · have hne := Finset.ne_of_mem_erase hS
      change (if v ∈ S then if ∃ i : Fin p, c.fiber i = S then 1 else 0 else 0) = 0
      split_ifs with hvS hex
      · obtain ⟨i, rfl⟩ := hex
        exact absurd (congrArg c.fiber ((c.mem_fiber i v).mp hvS).symm) hne
      · rfl
      · rfl
  · change (∑ S : Finset V, if ∃ i : Fin p, c.fiber i = S then (1 : ℤ) else 0) = (p : ℤ)
    rw [sum_indicator_eq_card_filter]
    have hsupp : Finset.univ.filter (fun S : Finset V ↦ ∃ i : Fin p, c.fiber i = S) =
        (Finset.univ : Finset (Fin p)).image (fun i ↦ c.fiber i) := by ext S; simp [eq_comm]
    rw [hsupp, Finset.card_image_of_injective _ hfib_inj, Finset.card_univ, Fintype.card_fin]
/-- Completeness of `SetCoverEquitableSol G p` for any `1 ≤ p` and `G.EquitablyColorable p`. -/
theorem EquitablyColorable.nonempty_setCoverEquitableSol {G : SimpleGraph V} [DecidableEq V]
    {p : ℕ} (hp : 1 ≤ p) (hEq : G.EquitablyColorable p) : Nonempty (SetCoverEquitableSol G p) :=
  let ⟨_, hc⟩ := hEq; ⟨setCoverOfEquitableColoring hp hc⟩
end SetCoverModel
/-- Overlapping-cover separation on `K_{3,3,3}`: the set-covering relaxation `(8)`–`(10)` admits a
`4`-set cover using equitable independent sets of sizes `3, 2, 3, 3 ∈ [⌊9/4⌋, ⌈9/4⌉]`, even though
`K_{3,3,3}` is not equitably `4`-colorable. -/
theorem setCoverEquitableSol_cover_four_not_equitablyColorable_four :
    let G := completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)
    (∃ sol : SetCoverEquitableSol G 4, ∑ S : Finset (Σ _ : Fin 3, Fin 3), sol.x S = 4) ∧
      ¬ G.EquitablyColorable 4 := by
  intro G; refine ⟨?_, not_equitablyColorable_completeMultipartiteGraph_fin_three_four⟩
  let V₃ := Σ _ : Fin 3, Fin 3
  let S₀ : Finset V₃ := {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩}; let S₀' : Finset V₃ := {⟨0, 0⟩, ⟨0, 1⟩}
  let S₁ : Finset V₃ := {⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}; let S₂ : Finset V₃ := {⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩}
  let fam : Finset (Finset V₃) := {S₀, S₀', S₁, S₂}
  have hfloor : ⌊(Fintype.card V₃ : ℚ) / (4 : ℚ)⌋ = 2 := by
    have h := nat_div_eq_int_floor_rat (n := Fintype.card V₃) (p := 4) (by decide)
    norm_num at h; rw [h]; decide
  have hceil : ⌈(Fintype.card V₃ : ℚ) / (4 : ℚ)⌉ = 3 := by
    have h := nat_ceil_div_eq_int_ceil_rat (n := Fintype.card V₃) (p := 4) (by decide)
    norm_num at h; rw [h]; decide
  have hfam_eq : ∀ S ∈ fam, IsEquitableIndepSet G 4 S := fun S hS ↦ by
    change G.IsIndepSet (S : Set V₃) ∧
      ⌊(Fintype.card V₃ : ℚ) / (4 : ℚ)⌋ ≤ (#S : ℤ) ∧ (#S : ℤ) ≤ ⌈(Fintype.card V₃ : ℚ) / (4 : ℚ)⌉
    rw [hfloor, hceil]; simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact ⟨fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp [S₀, G] at hu hv hadj,
        by decide, by decide⟩
    · exact ⟨fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp [S₀', G] at hu hv hadj,
        by decide, by decide⟩
    · exact ⟨fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp [S₁, G] at hu hv hadj,
        by decide, by decide⟩
    · exact ⟨fun u hu v hv _ hadj ↦ by fin_cases u <;> fin_cases v <;> simp [S₂, G] at hu hv hadj,
        by decide, by decide⟩
  let x : Finset V₃ → ℤ := fun S ↦ if S ∈ fam then 1 else 0
  refine ⟨⟨x, fun S ↦ by dsimp only [x]; split_ifs <;> simp,
    fun S hnot ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd (hfam_eq S hmem) hnot, fun v ↦ ?_⟩, ?_⟩
  · have hcov : ∃ S ∈ fam, v ∈ S := by
      rcases v with ⟨a, b⟩; fin_cases a
      · exact ⟨S₀, by simp [fam], by fin_cases b <;> simp [S₀]⟩
      · exact ⟨S₁, by simp [fam], by fin_cases b <;> simp [S₁]⟩
      · exact ⟨S₂, by simp [fam], by fin_cases b <;> simp [S₂]⟩
    obtain ⟨S_v, hSv_fam, hvSv⟩ := hcov
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S_v)]
    have hrest : 0 ≤ ∑ S ∈ Finset.univ.erase S_v, (if v ∈ S then x S else 0) :=
      Finset.sum_nonneg fun S _ ↦ by dsimp only [x]; split_ifs <;> omega
    have hself : (if v ∈ S_v then x S_v else 0) = 1 := by simp [x, hvSv, hSv_fam]
    linarith
  · dsimp only [x]
    rw [sum_indicator_eq_card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; decide
end Papers.arxiv_2106_03409
