module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.ExtremalFamilies

/-!
# Sharp Bounds for Small Domination Number ($1 \le \gamma \le n / 3$) (`arXiv:2103.15288v1`)

Formalization (under standard Lean axioms) of Section 3 Definition 3.1(i), Section 3 Theorem 3.2(i),
and Section 4 Theorem 4.1(i) (``(i)) of Chang Liu and Jianping Li, *Sharp bounds on
the zeroth-order general Randić index of trees in terms of domination number*
(`Zeroth-order.tex`, `arXiv:2103.15288v1`), together with concrete
non-isomorphic witnesses in $\mathcal{F}_1(n, \gamma)$ matching Figure 1 (``).

## Main declarations

- `Papers.arxiv_2103_15288.domPartitionBound_one_sub_eq_boundF1`:
  exact algebraic evaluation $h(1 - \gamma) = \mathrm{boundF1}(n, \gamma, \alpha)$ when
  $1 \le \gamma$ and $3\gamma \le n$.
- `Papers.arxiv_2103_15288.domPartitionBound_strictAnti_of_three_mul_le`:
  strict decrease of $d \mapsto h(d)$ across $1 - \gamma \le d \le \gamma - 1$ for
  $0 < \alpha < 1$ when $3\gamma \le n$ (and strict increase
  `domPartitionBound_strictMono_of_three_mul_le` for $\alpha < 0 \lor 1 < \alpha$).
- `Papers.arxiv_2103_15288.inTreeFamilyF1_star_degrees_and_complEdges`:
  structural characterization of $\mathcal{F}_1(n, \gamma)$ proving $l_2 = 0$, $l_1 = n - \gamma$,
  $l_3 = \gamma - 1$, and star center degrees in
  $\{\lfloor (n - \gamma) / \gamma \rfloor, \lfloor (n - 1) / \gamma \rfloor\}$.
- `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF1_of_inTreeFamilyF1`:
  attainment of `boundF1 n γ α` on every tree in `InTreeFamilyF1 G n γ`.
- `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_le_boundF1` and
  `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF1_iff`:
  **Theorem 3.2(i)** ($0 < \alpha < 1$, $1 \le \gamma \le n / 3$, equality iff
  `InTreeFamilyF1 G n γ`).
- `Papers.arxiv_2103_15288.boundF1_le_genZerothOrderRandicIndex` and
  `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF1_iff_of_compl`:
  **Theorem 4.1(i)** (``(i), $\alpha < 0 \lor 1 < \alpha$, $1 \le \gamma \le n / 3$,
  equality iff `InTreeFamilyF1 G n γ`).
- `Papers.arxiv_2103_15288.inTreeFamilyF1_pathGraph_nine`,
  `Papers.arxiv_2103_15288.treeF1TenA`, `Papers.arxiv_2103_15288.treeF1TenB`, and
  `Papers.arxiv_2103_15288.exists_two_noniso_inTreeFamilyF1_ten_three`:
  concrete witnesses in $\mathcal{F}_1(9, 3)$ and two non-isomorphic $10$-vertex trees in
  $\mathcal{F}_1(10, 3)$ (matching Figure 1, ``).

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Definition 3.1(i) (lines 243–245): `inTreeFamilyF1_star_degrees_and_complEdges`.
  - Section 3, Figure 1 (``, lines 251–256):
    `treeF1TenA`, `treeF1TenB`, `exists_two_noniso_inTreeFamilyF1_ten_three`.
  - Section 3, Theorem 3.2(i) (lines 262–270, proof lines 281–354):
    `domPartitionBound_one_sub_eq_boundF1`, `domPartitionBound_strictAnti_of_three_mul_le`,
    `genZerothOrderRandicIndex_le_boundF1`, `genZerothOrderRandicIndex_eq_boundF1_iff`.
  - Section 4, Theorem 4.1(i) (``, lines 535–543):
    `domPartitionBound_strictMono_of_three_mul_le`, `boundF1_le_genZerothOrderRandicIndex`,
    `genZerothOrderRandicIndex_eq_boundF1_iff_of_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Exact Evaluation and Strict Monotonicity of $h(d)$ for $1 \le \gamma \le n / 3$
(Proof of Theorem 3.2(i), Cases 1 & 2, lines 281–353) -/

/-- When $1 \le \gamma$ and $3\gamma \le n$, evaluating `domPartitionBound n γ α` at
$d = 1 - \gamma$ yields `boundF1 n γ α`. -/
theorem domPartitionBound_one_sub_eq_boundF1 {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) (α : ℝ) :
    domPartitionBound n γ α (1 - (γ : ℤ)) = boundF1 n γ α := by
  rw [domPartitionBound_def, boundF1_def]
  have hn1 : Int.toNat ((n : ℤ) - 1 + (1 - (γ : ℤ))) = n - γ := by omega
  have hn2 : Int.toNat ((n : ℤ) - 1 - (1 - (γ : ℤ))) = n + γ - 2 := by omega
  rw [hn1, hn2]
  set q := (n - 1) / γ
  have hdiv_n1 : γ * q + (n - 1) % γ = n - 1 := Nat.div_add_mod (n - 1) γ
  have hmod_lt : (n - 1) % γ < γ := Nat.mod_lt (n - 1) hγ
  have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le hγ).mpr (by omega)
  have hng_pos : 1 ≤ n - γ := by omega
  have hdiv2 : (n + γ - 2) / (n - γ) = 1 := by
    refine Nat.le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hng_pos).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hng_pos).mpr (by omega)
  have hmod2 : (n + γ - 2) % (n - γ) = 2 * (γ - 1) := by
    have h := Nat.div_add_mod (n + γ - 2) (n - γ)
    rw [hdiv2] at h
    omega
  have hB2 : Real.balancedRpowSum (n - γ) (n + γ - 2) α =
      2 * ((2 : ℝ) ^ α - 1) * ((γ : ℝ) - 1) + ((n : ℝ) - (γ : ℝ)) := by
    rw [Real.balancedRpowSum_def, hdiv2, hmod2]
    have hsub_le : 2 * (γ - 1) ≤ n - γ := by omega
    rw [Nat.cast_sub hsub_le, Nat.cast_sub (by omega : γ ≤ n), Nat.cast_mul,
      Nat.cast_sub hγ]
    norm_num
    ring
  have hB1 : Real.balancedRpowSum γ (n - γ) α =
      (((q : ℝ) ^ α - ((q - 1 : ℕ) : ℝ) ^ α) * ((n : ℝ) - (γ : ℝ) * (q : ℝ))) +
        (γ : ℝ) * ((q - 1 : ℕ) : ℝ) ^ α := by
    rw [Real.balancedRpowSum_def]
    have hq1_add : q - 1 + 1 = q := by omega
    by_cases hrem : (n - 1) % γ + 1 = γ
    · have hng_eq : n - γ = γ * q := by omega
      have hdiv1 : (n - γ) / γ = q := by
        rw [hng_eq, Nat.mul_comm, Nat.mul_div_cancel _ hγ]
      have hmod1 : (n - γ) % γ = 0 := by
        rw [hng_eq, Nat.mul_comm, Nat.mul_mod_left]
      have hn_eq : (n : ℝ) - (γ : ℝ) * (q : ℝ) = (γ : ℝ) := by
        have : n = γ * q + γ := by omega
        have hr : (n : ℝ) = (γ : ℝ) * (q : ℝ) + (γ : ℝ) := by exact_mod_cast this
        linarith
      rw [hdiv1, hmod1, hn_eq]
      simp only [Nat.cast_zero, zero_mul, zero_add, tsub_zero]
      ring
    · have hrem_lt : (n - 1) % γ + 1 < γ := by omega
      have hng_decomp : n - γ = γ * (q - 1) + ((n - 1) % γ + 1) := by
        have : γ * q = γ * (q - 1) + γ := by
          calc γ * q = γ * (q - 1 + 1) := by rw [hq1_add]
            _ = γ * (q - 1) + γ := by ring
        omega
      have hdiv1 : (n - γ) / γ = q - 1 := by
        refine Nat.le_antisymm ?_ ?_
        · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hγ).mpr ?_)
          rw [Nat.succ_eq_add_one, show (q - 1 + 1) * γ = γ * (q - 1) + γ by ring]
          omega
        · refine (Nat.le_div_iff_mul_le hγ).mpr ?_
          rw [Nat.mul_comm]
          omega
      have hmod1 : (n - γ) % γ = n - γ * q := by
        have h := Nat.div_add_mod (n - γ) γ
        rw [hdiv1] at h
        have : γ * q = γ * (q - 1) + γ := by
          calc γ * q = γ * (q - 1 + 1) := by rw [hq1_add]
            _ = γ * (q - 1) + γ := by ring
        omega
      have hle_nq : γ * q ≤ n := by omega
      have hle_mod : n - γ * q ≤ γ := by omega
      rw [hdiv1, hmod1, hq1_add, Nat.cast_sub hle_mod, Nat.cast_sub hle_nq, Nat.cast_mul]
      ring
  rw [hB1, hB2]
  ring

private lemma domPartitionBound_step_quot {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n)
    {d : ℤ} (hd1 : 1 - (γ : ℤ) ≤ d) (hd2 : d + 1 ≤ (γ : ℤ) - 1) :
    (Int.toNat ((n : ℤ) - 1 - d) - 1) / (n - γ) < Int.toNat ((n : ℤ) - 1 + d) / γ := by
  have h1 : (Int.toNat ((n : ℤ) - 1 - d) - 1) / (n - γ) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have h2 : 2 ≤ Int.toNat ((n : ℤ) - 1 + d) / γ :=
    (Nat.le_div_iff_mul_le hγ).mpr (by omega)
  omega

private lemma domPartitionBound_step_lt {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n)
    {d : ℤ} (hd1 : 1 - (γ : ℤ) ≤ d) (hd2 : d + 1 ≤ (γ : ℤ) - 1)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    domPartitionBound n γ α (d + 1) < domPartitionBound n γ α d := by
  rw [domPartitionBound_def, domPartitionBound_def,
    show Int.toNat ((n : ℤ) - 1 + (d + 1)) = Int.toNat ((n : ℤ) - 1 + d) + 1 by omega,
    show Int.toNat ((n : ℤ) - 1 - (d + 1)) = Int.toNat ((n : ℤ) - 1 - d) - 1 by omega]
  exact Real.balancedRpowSum_add_balancedRpowSum_step_lt hγ (by omega) (by omega)
    (domPartitionBound_step_quot hγ h3 hd1 hd2) h0 h1

private lemma domPartitionBound_step_gt {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n)
    {d : ℤ} (hd1 : 1 - (γ : ℤ) ≤ d) (hd2 : d + 1 ≤ (γ : ℤ) - 1)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    domPartitionBound n γ α d < domPartitionBound n γ α (d + 1) := by
  rw [domPartitionBound_def, domPartitionBound_def,
    show Int.toNat ((n : ℤ) - 1 + (d + 1)) = Int.toNat ((n : ℤ) - 1 + d) + 1 by omega,
    show Int.toNat ((n : ℤ) - 1 - (d + 1)) = Int.toNat ((n : ℤ) - 1 - d) - 1 by omega]
  exact Real.balancedRpowSum_add_balancedRpowSum_step_gt hγ (by omega) (by omega)
    (domPartitionBound_step_quot hγ h3 hd1 hd2) hα

/-- Strict decrease of `domPartitionBound n γ α` on $1 - \gamma \le d_1 < d_2 \le \gamma - 1$ when
$1 \le \gamma$, $3\gamma \le n$, and $0 < \alpha < 1$. -/
theorem domPartitionBound_strictAnti_of_three_mul_le {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n)
    {d₁ d₂ : ℤ} (hd₁ : 1 - (γ : ℤ) ≤ d₁) (hlt : d₁ < d₂) (hd₂ : d₂ ≤ (γ : ℤ) - 1)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    domPartitionBound n γ α d₂ < domPartitionBound n γ α d₁ := by
  obtain ⟨k, hk_pos, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ d₂ = d₁ + (k : ℤ) :=
    ⟨Int.toNat (d₂ - d₁), by omega, by omega⟩
  induction k, hk_pos using Nat.le_induction with
  | base =>
    simpa using domPartitionBound_step_lt hγ h3 hd₁ (by omega) h0 h1
  | succ m hm ih =>
    have hstep := domPartitionBound_step_lt hγ h3 (d := d₁ + (m : ℤ)) (by omega) (by omega) h0 h1
    have hih := ih (by omega) (by omega)
    have heq : d₁ + ((m + 1 : ℕ) : ℤ) = d₁ + (m : ℤ) + 1 := by push_cast; ring
    rw [heq]
    exact hstep.trans hih

/-- Strict increase of `domPartitionBound n γ α` on $1 - \gamma \le d_1 < d_2 \le \gamma - 1$ when
$1 \le \gamma$, $3\gamma \le n$, and $\alpha < 0$ or $1 < \alpha$. -/
theorem domPartitionBound_strictMono_of_three_mul_le {n γ : ℕ} (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n)
    {d₁ d₂ : ℤ} (hd₁ : 1 - (γ : ℤ) ≤ d₁) (hlt : d₁ < d₂) (hd₂ : d₂ ≤ (γ : ℤ) - 1)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    domPartitionBound n γ α d₁ < domPartitionBound n γ α d₂ := by
  obtain ⟨k, hk_pos, rfl⟩ : ∃ k : ℕ, 1 ≤ k ∧ d₂ = d₁ + (k : ℤ) :=
    ⟨Int.toNat (d₂ - d₁), by omega, by omega⟩
  induction k, hk_pos using Nat.le_induction with
  | base =>
    simpa using domPartitionBound_step_gt hγ h3 hd₁ (by omega) hα
  | succ m hm ih =>
    have hstep := domPartitionBound_step_gt hγ h3 (d := d₁ + (m : ℤ)) (by omega) (by omega) hα
    have hih := ih (by omega) (by omega)
    have heq : d₁ + ((m + 1 : ℕ) : ℤ) = d₁ + (m : ℤ) + 1 := by push_cast; ring
    rw [heq]
    exact hih.trans hstep

/-! ### 2. Structural Characterization of `InTreeFamilyF1` (Definition 3.1(i)) and Attainment of
`boundF1` -/

/-- For any tree $G$ in $\mathcal{F}_1(n, \gamma)$ with star-center independent set $C$ of
cardinality $\gamma$, there are zero internal edges inside $C$, $n - \gamma$ cross edges between
$C$ and $\overline{C}$, $\gamma - 1$ complement edges inside $\overline{C}$ joining pendent
vertices across neighbouring stars, and every center $c \in C$ has degree
$\lfloor (n - \gamma) / \gamma \rfloor$ or $\lfloor (n - 1) / \gamma \rfloor$ (the ceiling of
$(n - \gamma) / \gamma$). -/
theorem inTreeFamilyF1_star_degrees_and_complEdges
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (hF1 : InTreeFamilyF1 G n γ) {C : Finset V}
    (hCcard : C.card = γ) (hindep : G.IsIndepSet (C : Set V))
    (hbalC : ∀ u ∈ C, ∀ v ∈ C, G.degree u ≤ G.degree v + 1)
    (hw : ∀ w : V, w ∉ C → (∃! c : V, c ∈ C ∧ G.Adj w c) ∧ G.degree w ≤ 2) :
    (domInternalEdges G C).card = 0 ∧
      (domCrossEdges G C).card = n - γ ∧
      (domComplEdges G C).card = γ - 1 ∧
      (∀ c ∈ C, G.degree c = (n - γ) / γ ∨ G.degree c = (n - 1) / γ) := by
  rw [inTreeFamilyF1_iff] at hF1
  rcases hF1 with ⟨hT, hn, _, hγ, h3, _⟩
  have hl2 : (domInternalEdges G C).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ u v =>
      rw [mem_domInternalEdges] at he
      exact hindep (Finset.mem_coe.mpr he.2.1) (Finset.mem_coe.mpr he.2.2) he.1.ne he.1
  have hl1 : (domCrossEdges G C).card = n - γ := by
    have hbij : (domCrossEdges G C).card = (Finset.univ \ C).card := by
      symm
      refine Finset.card_bij
        (fun w hw_mem ↦ s(w, Classical.choose (hw w (Finset.mem_sdiff.mp hw_mem).2).1.exists))
        ?_ ?_ ?_
      · intro w hw_mem
        have hwC := (Finset.mem_sdiff.mp hw_mem).2
        have hspec := Classical.choose_spec (hw w hwC).1.exists
        exact (mem_domCrossEdges G).mpr ⟨hspec.2, Or.inr ⟨hwC, hspec.1⟩⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁C := (Finset.mem_sdiff.mp hw₁).2
        have hw₂C := (Finset.mem_sdiff.mp hw₂).2
        have hs₂ := Classical.choose_spec (hw w₂ hw₂C).1.exists
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd (h1 ▸ hs₂.1) hw₁C
      · intro e he
        induction e using Sym2.ind with | _ u v =>
          rw [mem_domCrossEdges] at he
          rcases he with ⟨huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, ?_⟩
            have huniq := (hw v hv).1.unique
              (Classical.choose_spec (hw v hv).1.exists) ⟨hu, huv.symm⟩
            rw [huniq, Sym2.eq_swap]
          · refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, ?_⟩
            have huniq := (hw u hu).1.unique
              (Classical.choose_spec (hw u hu).1.exists) ⟨hv, huv⟩
            rw [huniq]
    rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hn, hCcard]
  have hsum_edges := domEdgeCounts_sum G C
  have hedge := hT.card_edgeFinset
  have hl3 : (domComplEdges G C).card = γ - 1 := by omega
  have hsumD : ∑ v ∈ C, G.degree v = n - γ := by
    rw [sum_degree_dom_eq, hl1, hl2]; omega
  refine ⟨hl2, hl1, hl3, fun c hc ↦ ?_⟩
  have hcard_erase : (C.erase c).card = γ - 1 := by
    rw [Finset.card_erase_of_mem hc, hCcard]
  have hsum_split : G.degree c + ∑ u ∈ C.erase c, G.degree u = n - γ := by
    rw [← hsumD, ← Finset.add_sum_erase C (fun u ↦ G.degree u) hc]
  have hup_sum : ∑ u ∈ C.erase c, G.degree u ≤ (γ - 1) * (G.degree c + 1) := by
    calc ∑ u ∈ C.erase c, G.degree u
        ≤ ∑ _u ∈ C.erase c, (G.degree c + 1) :=
          Finset.sum_le_sum fun u hu ↦ hbalC u (Finset.mem_of_mem_erase hu) c hc
      _ = (γ - 1) * (G.degree c + 1) := by simp [hcard_erase]
  have hlo : (n - γ) / γ ≤ G.degree c := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hγ).mpr ?_)
    rw [Nat.succ_eq_add_one]
    have hmul : (G.degree c + 1) * γ = G.degree c + (γ - 1) * (G.degree c + 1) + 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : γ ≠ 0)
      simp only [Nat.add_sub_cancel]
      ring
    rw [hmul]
    omega
  have hlo_sum : (γ - 1) * (G.degree c - 1) ≤ ∑ u ∈ C.erase c, G.degree u := by
    calc (γ - 1) * (G.degree c - 1)
        = ∑ _u ∈ C.erase c, (G.degree c - 1) := by simp [hcard_erase]
      _ ≤ ∑ u ∈ C.erase c, G.degree u :=
          Finset.sum_le_sum fun u hu ↦
            Nat.sub_le_of_le_add (hbalC c hc u (Finset.mem_of_mem_erase hu))
  have hhi : G.degree c ≤ (n - 1) / γ := by
    rcases Nat.eq_zero_or_pos (G.degree c) with hd0 | hd_pos
    · rw [hd0]; exact Nat.zero_le _
    · refine (Nat.le_div_iff_mul_le hγ).mpr ?_
      have hmul : G.degree c * γ = G.degree c + (γ - 1) * (G.degree c - 1) + (γ - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : γ ≠ 0)
        obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : G.degree c ≠ 0)
        rw [hd_eq]
        simp only [Nat.add_sub_cancel]
        ring
      rw [hmul]
      omega
  have hgap : (n - 1) / γ ≤ (n - γ) / γ + 1 := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hγ).mpr ?_)
    rw [Nat.succ_eq_add_one,
      show ((n - γ) / γ + 1 + 1) * γ = γ * ((n - γ) / γ) + 2 * γ by ring]
    have hdiv_mod := Nat.div_add_mod (n - γ) γ
    have hmod_lt := Nat.mod_lt (n - γ) hγ
    omega
  omega

/-- Every tree in `InTreeFamilyF1 G n γ` attains `boundF1 n γ α` for all $\alpha \in \mathbb{R}$. -/
theorem genZerothOrderRandicIndex_eq_boundF1_of_inTreeFamilyF1
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hF1 : InTreeFamilyF1 G n γ) (α : ℝ) :
    G.genZerothOrderRandicIndex α = boundF1 n γ α := by
  classical
  have hF1' := hF1
  rw [inTreeFamilyF1_iff] at hF1'
  rcases hF1' with ⟨hT, rfl, _, hγ, h3, C, hCcard, hindep, hbalC, hw⟩
  obtain ⟨hl2, hl1, hl3, _⟩ :=
    inTreeFamilyF1_star_degrees_and_complEdges hF1 hCcard hindep hbalC hw
  set n := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  have hdeg_ge1 : ∀ v : V, 1 ≤ G.degree v := hT.one_le_degree hn2
  have hbal_compl : ∀ u ∈ Finset.univ \ C, ∀ v ∈ Finset.univ \ C,
      G.degree u ≤ G.degree v + 1 := by
    intro u hu v _
    have hu_le2 := (hw u (Finset.mem_sdiff.mp hu).2).2
    have hv_ge1 := hdeg_ge1 v
    omega
  have hsumD : ∑ v ∈ C, G.degree v = n - γ := by
    rw [sum_degree_dom_eq, hl1, hl2]; omega
  have hsumC : ∑ v ∈ Finset.univ \ C, G.degree v = n + γ - 2 := by
    rw [sum_degree_compl_eq, hl1, hl3]; omega
  have hcard_compl : (Finset.univ \ C).card = n - γ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard]
  rw [genZerothOrderRandicIndex_split_dom G C α,
    Real.balancedRpowSum_eq_of_isBalanced C hsumD hbalC α,
    Real.balancedRpowSum_eq_of_isBalanced (Finset.univ \ C) hsumC hbal_compl α,
    hCcard, hcard_compl, ← domPartitionBound_one_sub_eq_boundF1 hγ h3 α, domPartitionBound_def]
  have hn1 : Int.toNat ((n : ℤ) - 1 + (1 - (γ : ℤ))) = n - γ := by omega
  have hn2' : Int.toNat ((n : ℤ) - 1 - (1 - (γ : ℤ))) = n + γ - 2 := by omega
  rw [hn1, hn2']

private lemma existsUnique_mem_and_adj_of_card_eq_one {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {w : V}
    (h : (C.filter fun c ↦ G.Adj w c).card = 1) :
    ∃! c : V, c ∈ C ∧ G.Adj w c := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have hmem : c ∈ C.filter fun c ↦ G.Adj w c := hc ▸ Finset.mem_singleton_self c
  rw [Finset.mem_filter] at hmem
  exact ⟨c, hmem, fun c' hc' ↦ Finset.mem_singleton.mp (hc ▸ Finset.mem_filter.mpr hc')⟩

private lemma inTreeFamilyF1_of_partition_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = γ)
    (hd : ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ) = 1 - (γ : ℤ))
    (hbalD : ∀ u ∈ D, ∀ v ∈ D, G.degree u ≤ G.degree v + 1)
    (hbalC : ∀ u ∈ Finset.univ \ D, ∀ v ∈ Finset.univ \ D, G.degree u ≤ G.degree v + 1) :
    InTreeFamilyF1 G n γ := by
  have hadd := add_domInternal_domCompl_le hT hD
  have hl2 : (domInternalEdges G D).card = 0 := by omega
  have hl3 : (domComplEdges G D).card = γ - 1 := by omega
  have hsum_edges := domEdgeCounts_sum G D
  have hedge := hT.card_edgeFinset
  have hl1 : (domCrossEdges G D).card = n - γ := by omega
  rw [inTreeFamilyF1_iff]
  refine ⟨hT, hn, hdom, hγ, h3, D, hDcard, ?_, hbalD, ?_⟩
  · intro u hu v hv _ hadj
    have hmem : s(u, v) ∈ domInternalEdges G D :=
      (mem_domInternalEdges G).mpr ⟨hadj, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩
    have hpos : 0 < (domInternalEdges G D).card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
    omega
  · have hcard_compl : (Finset.univ \ D).card = n - γ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, hn, hDcard]
    have hcross_sum : ∑ w ∈ Finset.univ \ D, (G.neighborFinset w ∩ D).card = n - γ := by
      have hsub :
          ((Finset.univ \ D).biUnion fun w ↦
            (G.neighborFinset w ∩ D).image fun c ↦ s(w, c)).card ≤
            (domCrossEdges G D).card := by
        refine Finset.card_le_card fun e he ↦ ?_
        rw [Finset.mem_biUnion] at he
        rcases he with ⟨w, hw, hew⟩
        rw [Finset.mem_image] at hew
        rcases hew with ⟨c, hc, rfl⟩
        rw [Finset.mem_inter, mem_neighborFinset] at hc
        exact (mem_domCrossEdges G).mpr ⟨hc.1, Or.inr ⟨(Finset.mem_sdiff.mp hw).2, hc.2⟩⟩
      have hdisj : ((Finset.univ \ D : Finset V) : Set V).PairwiseDisjoint
          (fun w ↦ (G.neighborFinset w ∩ D).image fun c ↦ s(w, c)) := by
        intro w₁ hw₁ w₂ hw₂ hne
        refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        rw [Finset.mem_image] at he₁ he₂
        rcases he₁ with ⟨c₁, hc₁, rfl⟩
        rcases he₂ with ⟨_, _, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne h1.symm
        · exact absurd (h1 ▸ (Finset.mem_inter.mp hc₁).2) (Finset.mem_sdiff.mp hw₂).2
      rw [Finset.card_biUnion hdisj] at hsub
      have himg : ∀ w ∈ Finset.univ \ D,
          ((G.neighborFinset w ∩ D).image fun c ↦ s(w, c)).card =
            (G.neighborFinset w ∩ D).card := by
        intro w _
        refine Finset.card_image_of_injective _ fun c₁ c₂ heq ↦ ?_
        rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨h1', h2'⟩
        · exact h2'
        · subst h1'; exact h2'
      rw [Finset.sum_congr rfl himg, hl1] at hsub
      have hge : n - γ ≤ ∑ w ∈ Finset.univ \ D, (G.neighborFinset w ∩ D).card := by
        calc n - γ = ∑ _w ∈ Finset.univ \ D, 1 := by simp [hcard_compl]
          _ ≤ ∑ w ∈ Finset.univ \ D, (G.neighborFinset w ∩ D).card := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              obtain ⟨c, hcD, hwc⟩ := hD w (Finset.mem_coe.not.mp (Finset.mem_sdiff.mp hw).2)
              exact Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset w c).mpr hwc, Finset.mem_coe.mp hcD⟩⟩
      omega
    have hex_deg1 : ∃ v₀ ∈ Finset.univ \ D, G.degree v₀ = 1 := by
      by_contra hno
      push Not at hno
      have hdeg_ge1 : ∀ v : V, 1 ≤ G.degree v := hT.one_le_degree (by omega)
      have hge2 : ∀ v ∈ Finset.univ \ D, 2 ≤ G.degree v := fun v hv ↦ by
        have := hdeg_ge1 v; have := hno v hv; omega
      have hsumC : ∑ v ∈ Finset.univ \ D, G.degree v = n + γ - 2 := by
        rw [sum_degree_compl_eq, hl1, hl3]; omega
      have hlow : 2 * (n - γ) ≤ ∑ v ∈ Finset.univ \ D, G.degree v := by
        calc 2 * (n - γ) = ∑ _v ∈ Finset.univ \ D, 2 := by simp [hcard_compl, mul_comm]
          _ ≤ ∑ v ∈ Finset.univ \ D, G.degree v := Finset.sum_le_sum hge2
      omega
    obtain ⟨v₀, hv₀, hdeg_v₀⟩ := hex_deg1
    intro w hwD
    have hw_mem : w ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwD⟩
    have hdeg_w_le2 : G.degree w ≤ 2 := by
      have := hbalC w hw_mem v₀ hv₀
      omega
    have hcard_eq1 : (G.neighborFinset w ∩ D).card = 1 := by
      have hge1 : ∀ x ∈ Finset.univ \ D, 1 ≤ (G.neighborFinset x ∩ D).card := fun x hx ↦ by
        obtain ⟨c, hcD, hxc⟩ := hD x (Finset.mem_coe.not.mp (Finset.mem_sdiff.mp hx).2)
        exact Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset x c).mpr hxc, Finset.mem_coe.mp hcD⟩⟩
      by_contra hne1
      have hgt1 : 2 ≤ (G.neighborFinset w ∩ D).card := by
        have := hge1 w hw_mem; omega
      have hsum_gt : n - γ < ∑ x ∈ Finset.univ \ D, (G.neighborFinset x ∩ D).card := by
        rw [← Finset.add_sum_erase _ _ hw_mem]
        have herase_ge : (n - γ - 1) ≤
            ∑ x ∈ (Finset.univ \ D).erase w, (G.neighborFinset x ∩ D).card := by
          calc n - γ - 1 = ((Finset.univ \ D).erase w).card := by
                rw [Finset.card_erase_of_mem hw_mem, hcard_compl]
            _ = ∑ _x ∈ (Finset.univ \ D).erase w, 1 := by simp
            _ ≤ ∑ x ∈ (Finset.univ \ D).erase w, (G.neighborFinset x ∩ D).card :=
                Finset.sum_le_sum fun x hx ↦ hge1 x (Finset.mem_of_mem_erase hx)
        omega
      omega
    have hfilt : (D.filter fun c ↦ G.Adj w c) = G.neighborFinset w ∩ D := by
      ext c
      simp [mem_neighborFinset, and_comm]
    exact ⟨existsUnique_mem_and_adj_of_card_eq_one (hfilt ▸ hcard_eq1), hdeg_w_le2⟩

/-! ### 3. Main Theorems: Section 3 Theorem 3.2(i) and Section 4 Theorem 4.1(i)
(``) -/

private lemma exists_minDomSet_diff_bounds
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {γ : ℕ} (hdom : G.dominationNumber = γ) (hγ : 1 ≤ γ) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = γ ∧
      1 - (γ : ℤ) ≤ ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ) ∧
      ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ) ≤ (γ : ℤ) - 1 := by
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have habs := abs_sub_domInternal_domCompl_le hT hD
  rw [hDcard, hdom, abs_le] at habs
  exact ⟨D, hD, hDcard.trans hdom, by omega, by omega⟩

/-- For any $n$-vertex tree $G$ with domination number $\gamma$ satisfying $1 \le \gamma \le n / 3$
(i.e. $3\gamma \le n$) and any $0 < \alpha < 1$,
$^0R_\alpha(G) \le \mathrm{boundF1}(n, \gamma, \alpha)$. -/
theorem genZerothOrderRandicIndex_le_boundF1
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α ≤ boundF1 n γ α := by
  classical
  obtain ⟨D, hD, hDcard, hd_lo, hd_hi⟩ := exists_minDomSet_diff_bounds hT hdom hγ
  have hpart := genZerothOrderRandicIndex_le_domPartitionBound hT (by omega) hD h0 h1
  rw [hn, hDcard] at hpart
  rw [← domPartitionBound_one_sub_eq_boundF1 hγ h3 α]
  rcases eq_or_lt_of_le hd_lo with hd_eq | hd_gt
  · exact hd_eq ▸ hpart
  · exact hpart.trans (domPartitionBound_strictAnti_of_three_mul_le hγ h3 le_rfl hd_gt hd_hi
      h0 h1).le

/-- For any $n$-vertex tree $G$ with domination number $\gamma$ satisfying $1 \le \gamma \le n / 3$
and any $0 < \alpha < 1$, $^0R_\alpha(G) = \mathrm{boundF1}(n, \gamma, \alpha)$ holds if and only
if `InTreeFamilyF1 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF1_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α = boundF1 n γ α ↔ InTreeFamilyF1 G n γ := by
  classical
  refine ⟨fun heq ↦ ?_, fun hF1 ↦ genZerothOrderRandicIndex_eq_boundF1_of_inTreeFamilyF1 hF1 α⟩
  obtain ⟨D, hD, hDcard, hd_lo, hd_hi⟩ := exists_minDomSet_diff_bounds hT hdom hγ
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hpart := genZerothOrderRandicIndex_le_domPartitionBound hT hn2 hD h0 h1
  set d := ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)
  have hF1_eq := domPartitionBound_one_sub_eq_boundF1 hγ h3 α
  have hd_eq : d = 1 - (γ : ℤ) := by
    by_contra hne
    have hlt := domPartitionBound_strictAnti_of_three_mul_le hγ h3 le_rfl
      (lt_of_le_of_ne hd_lo (Ne.symm hne)) hd_hi h0 h1
    rw [hn, hDcard] at hpart
    linarith
  have hpart_eq :
      G.genZerothOrderRandicIndex α = domPartitionBound (Fintype.card V) D.card α d := by
    rw [hn, hDcard, hd_eq, hF1_eq, heq]
  obtain ⟨hbalD, hbalC⟩ :=
    (genZerothOrderRandicIndex_eq_domPartitionBound_iff hT hn2 hD h0 h1).mp hpart_eq
  exact inTreeFamilyF1_of_partition_eq hT hn hdom hγ h3 hD hDcard hd_eq hbalD hbalC

/-- For any $n$-vertex tree $G$ with domination number $\gamma$ satisfying $1 \le \gamma \le n / 3$
and any $\alpha < 0$ or $1 < \alpha$, $\mathrm{boundF1}(n, \gamma, \alpha) \le {^0R_\alpha}(G)$. -/
theorem boundF1_le_genZerothOrderRandicIndex
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    boundF1 n γ α ≤ G.genZerothOrderRandicIndex α := by
  classical
  obtain ⟨D, hD, hDcard, hd_lo, hd_hi⟩ := exists_minDomSet_diff_bounds hT hdom hγ
  have hpart := domPartitionBound_le_genZerothOrderRandicIndex hT (by omega) hD hα
  rw [hn, hDcard] at hpart
  rw [← domPartitionBound_one_sub_eq_boundF1 hγ h3 α]
  rcases eq_or_lt_of_le hd_lo with hd_eq | hd_gt
  · rw [hd_eq]; exact hpart
  · exact (domPartitionBound_strictMono_of_three_mul_le hγ h3 le_rfl hd_gt hd_hi hα).le.trans
      hpart

/-- For any $n$-vertex tree $G$ with domination number $\gamma$ satisfying $1 \le \gamma \le n / 3$
and any $\alpha < 0$ or $1 < \alpha$, $^0R_\alpha(G) = \mathrm{boundF1}(n, \gamma, \alpha)$ holds
if and only if `InTreeFamilyF1 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF1_iff_of_compl
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α = boundF1 n γ α ↔ InTreeFamilyF1 G n γ := by
  classical
  refine ⟨fun heq ↦ ?_, fun hF1 ↦ genZerothOrderRandicIndex_eq_boundF1_of_inTreeFamilyF1 hF1 α⟩
  obtain ⟨D, hD, hDcard, hd_lo, hd_hi⟩ := exists_minDomSet_diff_bounds hT hdom hγ
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hpart := domPartitionBound_le_genZerothOrderRandicIndex hT hn2 hD hα
  set d := ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)
  have hF1_eq := domPartitionBound_one_sub_eq_boundF1 hγ h3 α
  have hd_eq : d = 1 - (γ : ℤ) := by
    by_contra hne
    have hlt := domPartitionBound_strictMono_of_three_mul_le hγ h3 le_rfl
      (lt_of_le_of_ne hd_lo (Ne.symm hne)) hd_hi hα
    rw [hn, hDcard] at hpart
    linarith
  have hpart_eq :
      domPartitionBound (Fintype.card V) D.card α d = G.genZerothOrderRandicIndex α := by
    rw [hn, hDcard, hd_eq, hF1_eq, heq]
  obtain ⟨hbalD, hbalC⟩ :=
    (domPartitionBound_eq_genZerothOrderRandicIndex_iff hT hn2 hD hα).mp hpart_eq
  exact inTreeFamilyF1_of_partition_eq hT hn hdom hγ h3 hD hDcard hd_eq hbalD hbalC

/-! ### 4. Concrete Non-Isomorphic Witnesses in $\mathcal{F}_1(10, 3)$
(Section 3, Figure 1, ``) -/

private lemma inTreeFamilyF1_of_center {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hT : G.IsTree) (hn : Fintype.card V = n) (hdom : G.dominationNumber = γ)
    (hγ : 1 ≤ γ) (h3 : 3 * γ ≤ n) (C : Finset V) (hC : C.card = γ)
    (hindep : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hbal : ∀ u ∈ C, ∀ v ∈ C, G.degree u ≤ G.degree v + 1)
    (huniq : ∀ w ∉ C, (C.filter fun c ↦ G.Adj w c).card = 1)
    (hdeg : ∀ w ∉ C, G.degree w ≤ 2) :
    InTreeFamilyF1 G n γ :=
  (inTreeFamilyF1_iff G n γ).mpr ⟨hT, hn, hdom, hγ, h3, C, hC,
    fun _ hu _ hv _ hadj ↦ hindep _ (Finset.mem_coe.mp hu) _ (Finset.mem_coe.mp hv) hadj,
    hbal, fun w hw ↦ ⟨existsUnique_mem_and_adj_of_card_eq_one (huniq w hw), hdeg w hw⟩⟩

/-- The $9$-vertex path `pathGraph 9` belongs to $\mathcal{F}_1(9, 3)$ (three $P_3$ stars joined
along distinct pendent vertices $0 - 1 - 2 - 3 - 4 - 5 - 6 - 7 - 8$ with center set
$\{1, 4, 7\}$). -/
theorem inTreeFamilyF1_pathGraph_nine : InTreeFamilyF1 (pathGraph 9) 9 3 :=
  inTreeFamilyF1_of_center (isTree_pathGraph.mpr (by decide)) (Fintype.card_fin 9)
    (by simpa using dominationNumber_pathGraph 9) (by decide) (by decide) {1, 4, 7}
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- First $10$-vertex tree in $\mathcal{F}_1(10, 3)$: the degree-$3$ star $\{0, 1, 2, 3\}$ with
center $1$ is placed in the middle, with leaf $2$ joined to leaf $4$ of $\{4, 5, 6\}$ (center $5$)
and leaf $3$ joined to leaf $7$ of $\{7, 8, 9\}$ (center $8$). -/
@[expose] def treeF1TenA : SimpleGraph (Fin 10) where
  Adj u v :=
    ([(0, 1), (1, 2), (1, 3), (2, 4), (4, 5), (5, 6), (3, 7), (7, 8), (8, 9)] :
      List (Fin 10 × Fin 10)).any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) =
      true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

/-- Decidable adjacency relation on `treeF1TenA`. -/
instance instDecidableRelTreeF1TenA : DecidableRel treeF1TenA.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (([(0, 1), (1, 2), (1, 3), (2, 4), (4, 5), (5, 6), (3, 7), (7, 8), (8, 9)] :
      List (Fin 10 × Fin 10)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true))

/-- Second $10$-vertex tree in $\mathcal{F}_1(10, 3)$: the degree-$3$ star $\{0, 1, 2, 3\}$ with
center $1$ is placed at an end, with leaf $3$ joined to leaf $4$ of $\{4, 5, 6\}$ (center $5$) and
leaf $6$ joined to leaf $7$ of $\{7, 8, 9\}$ (center $8$). -/
@[expose] def treeF1TenB : SimpleGraph (Fin 10) where
  Adj u v :=
    ([(0, 1), (1, 2), (1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] :
      List (Fin 10 × Fin 10)).any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) =
      true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

/-- Decidable adjacency relation on `treeF1TenB`. -/
instance instDecidableRelTreeF1TenB : DecidableRel treeF1TenB.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (([(0, 1), (1, 2), (1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] :
      List (Fin 10 × Fin 10)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true))

private lemma connected_of_exists_lt_adj {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (h : ∀ x : Fin n, x ≠ 0 → ∃ y : Fin n, y < x ∧ G.Adj y x) : G.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ k : ℕ, ∀ x : Fin n, x.val = k → G.Reachable 0 x from
    (h0 u.val u rfl).symm.trans (h0 v.val v rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hxk
    by_cases hx0 : x = 0
    · subst hx0; exact Reachable.refl 0
    · obtain ⟨y, hylt, hadj⟩ := h x hx0
      exact (ih y.val (hxk ▸ hylt) y rfl).trans hadj.reachable

private lemma isTree_of_connected_card_edges_fin10 (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] (hconn : G.Connected) (hedges : G.edgeFinset.card = 9) : G.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← G.edgeFinset_card, hedges]
  exact ⟨hconn, rfl⟩

private lemma isDominatingSet_of_forall_card_filter_pos {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (h : ∀ w : V, w ∉ C → 0 < (C.filter fun c ↦ G.Adj w c).card) :
    G.IsDominatingSet (C : Set V) := by
  intro w hw
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (h w (Finset.mem_coe.not.mp hw))
  exact ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

private lemma dominationNumber_eq_three_of_packing (G : SimpleGraph (Fin 10))
    (hdom_set : G.IsDominatingSet (({1, 5, 8} : Finset (Fin 10)) : Set (Fin 10)))
    {a b c : Fin 10} {Sa Sb Sc : Finset (Fin 10)}
    (hdisj_ab : Disjoint Sa Sb) (hdisj_ac : Disjoint Sa Sc) (hdisj_bc : Disjoint Sb Sc)
    (ha : ∀ u, u = a ∨ G.Adj a u → u ∈ Sa)
    (hb : ∀ u, u = b ∨ G.Adj b u → u ∈ Sb)
    (hc : ∀ u, u = c ∨ G.Adj c u → u ∈ Sc) :
    G.dominationNumber = 3 := by
  refine le_antisymm
    ((G.dominationNumber_le_of_isDominatingSet hdom_set).trans_eq (by decide)) ?_
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hDcard]
  have hex : ∀ x : Fin 10, ∃ u ∈ D, u = x ∨ G.Adj x u := fun x ↦ by
    by_cases hx : x ∈ D
    · exact ⟨x, hx, Or.inl rfl⟩
    · obtain ⟨u, hu, hadj⟩ := hD x (Finset.mem_coe.not.mp hx)
      exact ⟨u, Finset.mem_coe.mp hu, Or.inr hadj⟩
  obtain ⟨u₁, hu₁D, hu₁⟩ := hex a
  obtain ⟨u₂, hu₂D, hu₂⟩ := hex b
  obtain ⟨u₃, hu₃D, hu₃⟩ := hex c
  have hne12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj_ab (ha u₁ hu₁) (h ▸ hb u₂ hu₂)
  have hne13 : u₁ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hdisj_ac (ha u₁ hu₁) (h ▸ hc u₃ hu₃)
  have hne23 : u₂ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hdisj_bc (hb u₂ hu₂) (h ▸ hc u₃ hu₃)
  have hsub : ({u₁, u₂, u₃} : Finset (Fin 10)) ⊆ D := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu₁D
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hu₂D
      · exact Finset.mem_singleton.mp hz ▸ hu₃D
  have hcard3 : ({u₁, u₂, u₃} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  exact hcard3 ▸ Finset.card_le_card hsub

/-- The $10$-vertex graphs `treeF1TenA` and `treeF1TenB` are two non-isomorphic trees belonging to
$\mathcal{F}_1(10, 3)$. -/
theorem exists_two_noniso_inTreeFamilyF1_ten_three :
    InTreeFamilyF1 treeF1TenA 10 3 ∧
      InTreeFamilyF1 treeF1TenB 10 3 ∧
      IsEmpty (treeF1TenA ≃g treeF1TenB) := by
  have hTA : treeF1TenA.IsTree :=
    isTree_of_connected_card_edges_fin10 treeF1TenA
      (connected_of_exists_lt_adj treeF1TenA (by decide)) (by decide)
  have hTB : treeF1TenB.IsTree :=
    isTree_of_connected_card_edges_fin10 treeF1TenB
      (connected_of_exists_lt_adj treeF1TenB (by decide)) (by decide)
  have hγA : treeF1TenA.dominationNumber = 3 :=
    dominationNumber_eq_three_of_packing treeF1TenA
      (isDominatingSet_of_forall_card_filter_pos (by decide))
      (a := 0) (b := 6) (c := 9) (Sa := {0, 1}) (Sb := {5, 6}) (Sc := {8, 9})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hγB : treeF1TenB.dominationNumber = 3 :=
    dominationNumber_eq_three_of_packing treeF1TenB
      (isDominatingSet_of_forall_card_filter_pos (by decide))
      (a := 0) (b := 5) (c := 9) (Sa := {0, 1}) (Sb := {4, 5, 6}) (Sc := {8, 9})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨inTreeFamilyF1_of_center hTA (Fintype.card_fin 10) hγA (by decide) (by decide)
      {1, 5, 8} (by decide) (by decide) (by decide) (by decide) (by decide),
    inTreeFamilyF1_of_center hTB (Fintype.card_fin 10) hγB (by decide) (by decide)
      {1, 5, 8} (by decide) (by decide) (by decide) (by decide) (by decide),
    ⟨fun iso ↦ ?_⟩⟩
  have hd1 : treeF1TenB.degree (iso 1) = 3 := by rw [iso.degree_eq 1]; decide
  have hiso1 : iso 1 = 1 :=
    (by decide : ∀ x : Fin 10, treeF1TenB.degree x = 3 → x = 1) (iso 1) hd1
  have hdeg2A : treeF1TenB.degree (iso 2) = 2 := by rw [iso.degree_eq 2]; decide
  have hdeg3A : treeF1TenB.degree (iso 3) = 2 := by rw [iso.degree_eq 3]; decide
  have h12B : treeF1TenB.Adj 1 (iso 2) := by
    simpa [hiso1] using (iso.map_adj_iff).mpr (by decide : treeF1TenA.Adj 1 2)
  have h13B : treeF1TenB.Adj 1 (iso 3) := by
    simpa [hiso1] using (iso.map_adj_iff).mpr (by decide : treeF1TenA.Adj 1 3)
  have honly3 : ∀ y : Fin 10, treeF1TenB.Adj 1 y → treeF1TenB.degree y = 2 → y = 3 := by decide
  have h23 : (2 : Fin 10) = 3 :=
    iso.injective ((honly3 (iso 2) h12B hdeg2A).trans (honly3 (iso 3) h13B hdeg3A).symm)
  revert h23; decide

end Papers.arxiv_2103_15288
