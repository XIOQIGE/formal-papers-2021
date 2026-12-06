module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MinMaxOutdegreeBackward

/-!
# Forward Correctness of the `Clique → MinMaxOutdegree` Reduction

This module proves `clique_to_mmoMain_mem`: any `m`-clique in `H₀` induces a valid weighted
orientation of `cliqueToMMOMain H₀ m` with maximum weighted outdegree at most `r`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

section ForwardCorrectness

/-- Witness orientation boolean predicate on `(a, b)` for the forward reduction proof. -/
@[expose] def mmoOrientForward (m n E₂ N_base : ℕ) (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ)
    (a b : ℕ) : Bool :=
  if a < m then
    if b < N_base then decide (b - mmoCoreEnd m - a * n = kFn a)
    else true
  else if a < m + m * m then
    let p := (a - m) / m
    let q := (a - m) % m
    if b < mmoCoreEnd m + m * n then
      decide (b - mmoCoreEnd m - p * n ≠ kFn p)
    else if b < N_base then
      let i := min p q
      let j := max p q
      decide (b - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ ≠ idxFn i j)
    else true
  else if a < m + 2 * m * m then
    let p := (a - (m + m * m)) / m
    let q := (a - (m + m * m)) % m
    if b < mmoCoreEnd m + m * n then
      decide (b - mmoCoreEnd m - p * n ≠ kFn p)
    else if b < N_base then
      let i := min p q
      let j := max p q
      decide (b - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ ≠ idxFn i j)
    else true
  else if a < mmoCoreEnd m then
    let i := (a - (m + 2 * m * m)) / m
    let j := (a - (m + 2 * m * m)) % m
    if b < N_base then
      decide (b - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ = idxFn i j)
    else true
  else if a < N_base then true
  else if b = a + 1 ∧ (a - N_base) % 4 = 0 then true
  else if b = a + 1 ∧ (a - N_base) % 4 = 1 then true
  else if b = a + 2 ∧ (a - N_base) % 4 = 1 then false
  else true

lemma if_t {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

lemma if_f {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split_ifs; rfl

lemma mmoOrientForward_VS {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {i v : ℕ} (hi : i < m) (hv : v < n) :
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn (mmoVS i) (mmoVG m n i v) =
      decide (v = kFn i) := by
  have hlt := (mmoVG_range (n := n) hi hv).2
  have hnb : mmoVG m n i v < mmoNBase m n E₂ := lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  have heq : mmoVG m n i v - mmoCoreEnd m - i * n = v := by simp only [mmoVG_def]; omega
  simp only [mmoOrientForward, mmoVS_def]
  simp only [hi, hnb, ↓reduceIte, heq]

lemma mmoOrientForward_VB_VG {m n E₂ N_base : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {p q v : ℕ} (hm : 0 < m) (hp : p < m) (hq : q < m) (hv : v < n) :
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVB m p q) (mmoVG m n p v) =
      decide (v ≠ kFn p) := by
  have h1 := mmoVB_range hp hq
  have h2 := mmoVG_range hp hv
  have hn1 : ¬ mmoVB m p q < m := by omega
  have hdiv : (mmoVB m p q - m) / m = p := by
    simp only [mmoVB_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, Nat.add_zero]
  have heq : mmoVG m n p v - mmoCoreEnd m - p * n = v := by simp only [mmoVG_def]; omega
  simp only [mmoOrientForward, hn1, h1.2, ↓reduceIte, hdiv, h2.2, heq]

lemma mmoOrientForward_VBbar_VG {m n E₂ N_base : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {p q v : ℕ} (hm : 0 < m) (hp : p < m) (hq : q < m) (hv : v < n) :
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVBbar m p q) (mmoVG m n p v) =
      decide (v ≠ kFn p) := by
  have h1 := mmoVBbar_range hp hq
  have h2 := mmoVG_range hp hv
  have hn1 : ¬ mmoVBbar m p q < m := by omega
  have hn2 : ¬ mmoVBbar m p q < m + m * m := by omega
  have h2mm : 2 * m * m = m * m + m * m := by ring
  have hlt3 : mmoVBbar m p q < m + 2 * m * m := by omega
  have hdiv : (mmoVBbar m p q - (m + m * m)) / m = p := by
    simp only [mmoVBbar_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, Nat.add_zero]
  have heq : mmoVG m n p v - mmoCoreEnd m - p * n = v := by simp only [mmoVG_def]; omega
  simp only [mmoOrientForward, hn1, hn2, hlt3, ↓reduceIte, hdiv, h2.2, heq]

lemma mmoOrientForward_VB_VH {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {p q idx : ℕ} (hm : 0 < m) (hp : p < m) (hq : q < m) (hidx : idx < E₂) :
    let i := min p q
    let j := max p q
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn (mmoVB m p q) (mmoVH m n E₂ i j idx) =
      decide (idx ≠ idxFn i j) := by
  intro i j
  have h1 := mmoVB_range hp hq
  have hi : i < m := by rcases le_total p q with h | h <;> simp [i, h, hp, hq]
  have hj : j < m := by rcases le_total p q with h | h <;> simp [j, h, hp, hq]
  have h2 := mmoVH_range (n := n) hi hj hidx
  have hn1 : ¬ mmoVB m p q < m := by omega
  have hn3 : ¬ mmoVH m n E₂ i j idx < mmoCoreEnd m + m * n := by omega
  have hdiv : (mmoVB m p q - m) / m = p := by
    simp only [mmoVB_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod : (mmoVB m p q - m) % m = q := by
    simp only [mmoVB_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have heq : mmoVH m n E₂ i j idx - (mmoCoreEnd m + m * n) - (min p q * m + max p q) * E₂ =
      idx := by
    change mmoVH m n E₂ i j idx - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ = idx
    simp only [mmoVH_def]; omega
  have h2lt : mmoVH m n E₂ i j idx < mmoNBase m n E₂ := h2.2
  simp only [mmoOrientForward, hn1, h1.2, ↓reduceIte, hdiv, hmod, hn3, h2lt]
  rw [heq]

lemma mmoOrientForward_VBbar_VH {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {p q idx : ℕ} (hm : 0 < m) (hp : p < m) (hq : q < m) (hidx : idx < E₂) :
    let i := min p q
    let j := max p q
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn (mmoVBbar m p q) (mmoVH m n E₂ i j idx) =
      decide (idx ≠ idxFn i j) := by
  intro i j
  have h1 := mmoVBbar_range hp hq
  have hi : i < m := by rcases le_total p q with h | h <;> simp [i, h, hp, hq]
  have hj : j < m := by rcases le_total p q with h | h <;> simp [j, h, hp, hq]
  have h2 := mmoVH_range (n := n) hi hj hidx
  have hn1 : ¬ mmoVBbar m p q < m := by omega
  have hn2 : ¬ mmoVBbar m p q < m + m * m := by omega
  have h2mm : 2 * m * m = m * m + m * m := by ring
  have hlt3 : mmoVBbar m p q < m + 2 * m * m := by omega
  have hn4 : ¬ mmoVH m n E₂ i j idx < mmoCoreEnd m + m * n := by omega
  have hdiv : (mmoVBbar m p q - (m + m * m)) / m = p := by
    simp only [mmoVBbar_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod : (mmoVBbar m p q - (m + m * m)) % m = q := by
    simp only [mmoVBbar_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have heq : mmoVH m n E₂ i j idx - (mmoCoreEnd m + m * n) - (min p q * m + max p q) * E₂ =
      idx := by
    change mmoVH m n E₂ i j idx - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ = idx
    simp only [mmoVH_def]; omega
  have h2lt : mmoVH m n E₂ i j idx < mmoNBase m n E₂ := h2.2
  simp only [mmoOrientForward, hn1, hn2, hlt3, ↓reduceIte, hdiv, hmod, hn4, h2lt]
  rw [heq]

lemma mmoOrientForward_VT_VH {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {i j idx : ℕ} (hm : 0 < m) (hi : i < m) (hj : j < m) (hidx : idx < E₂) :
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn (mmoVT m i j) (mmoVH m n E₂ i j idx) =
      decide (idx = idxFn i j) := by
  have h1 := mmoVT_range hi hj
  have h2 := mmoVH_range (n := n) hi hj hidx
  have h2mm : 2 * m * m = m * m + m * m := by ring
  have hn1 : ¬ mmoVT m i j < m := by omega
  have hn2 : ¬ mmoVT m i j < m + m * m := by omega
  have hn3 : ¬ mmoVT m i j < m + 2 * m * m := by omega
  have hdiv : (mmoVT m i j - (m + 2 * m * m)) / m = i := by
    simp only [mmoVT_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm i m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (mmoVT m i j - (m + 2 * m * m)) % m = j := by
    simp only [mmoVT_def]; rw [Nat.add_sub_cancel_left]
    rw [Nat.mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have heq : mmoVH m n E₂ i j idx - (mmoCoreEnd m + m * n) - (i * m + j) * E₂ = idx := by
    simp only [mmoVH_def]; omega
  have h2lt : mmoVH m n E₂ i j idx < mmoNBase m n E₂ := h2.2
  simp only [mmoOrientForward, hn1, hn2, hn3, h1.2, ↓reduceIte, hdiv, hmod, h2lt, heq]

lemma mmoOrientForward_base_tail {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {z b : ℕ} (hz : z < mmoNBase m n E₂) (hb : mmoNBase m n E₂ ≤ b) :
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn z b = true := by
  have hnb : mmoCoreEnd m + m * n ≤ mmoNBase m n E₂ := Nat.le_add_right _ _
  have hnot : ¬ b < mmoNBase m n E₂ := not_lt.mpr hb
  have hnot2 : ¬ b < mmoCoreEnd m + m * n := by omega
  unfold mmoOrientForward
  simp only [hnot, hnot2, ↓reduceIte]
  split_ifs <;> rfl

private lemma mmoOrientForward_tail_ge {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ}
    {u v : ℕ} (hu : mmoNBase m n E₂ ≤ u) :
    mmoOrientForward m n E₂ (mmoNBase m n E₂) kFn idxFn u v =
      (if v = u + 1 ∧ (u - mmoNBase m n E₂) % 4 = 0 then true
      else if v = u + 1 ∧ (u - mmoNBase m n E₂) % 4 = 1 then true
      else if v = u + 2 ∧ (u - mmoNBase m n E₂) % 4 = 1 then false
      else true) := by
  let N_base := mmoNBase m n E₂
  have hcore_le : mmoCoreEnd m ≤ N_base := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have h0mm : 0 ≤ m * m := Nat.zero_le _
  have hcore0 : m ≤ mmoCoreEnd m := by change m ≤ m + 3 * m * m; exact Nat.le_add_right _ _
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by
      change m + 3 * m * m = m + 3 * (m * m); ring
    linarith
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by
      change m + 3 * m * m = m + 2 * m * m + m * m; ring
    linarith
  have hn1 : ¬ u < m := by omega
  have hn2 : ¬ u < m + m * m := by omega
  have hn3 : ¬ u < m + 2 * m * m := by omega
  have hn4 : ¬ u < mmoCoreEnd m := by omega
  have hn5 : ¬ u < N_base := by omega
  unfold mmoOrientForward
  simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceIte, N_base]

lemma mmoOrientForward_tail_01 {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ} (z : ℕ) :
    let N_base := mmoNBase m n E₂
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVY N_base z) (mmoVU1 N_base z) = true := by
  intro N_base
  have hge : N_base ≤ mmoVY N_base z := by simp only [mmoVY_def]; omega
  have hsuc : mmoVU1 N_base z = mmoVY N_base z + 1 := by simp only [mmoVY_def, mmoVU1_def]
  have hmod : (mmoVY N_base z - N_base) % 4 = 0 := by simp [mmoVY_def]
  dsimp only [N_base] at hge hsuc hmod ⊢
  rw [mmoOrientForward_tail_ge hge]
  simp only [hsuc, hmod, and_self, ↓reduceIte]

lemma mmoOrientForward_tail_12 {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ} (z : ℕ) :
    let N_base := mmoNBase m n E₂
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVU1 N_base z) (mmoVU2 N_base z) = true := by
  intro N_base
  have hge : N_base ≤ mmoVU1 N_base z := by simp only [mmoVU1_def]; omega
  have hsuc : mmoVU2 N_base z = mmoVU1 N_base z + 1 := by simp only [mmoVU1_def, mmoVU2_def]
  have hmod : (mmoVU1 N_base z - N_base) % 4 = 1 := by simp only [mmoVU1_def]; omega
  dsimp only [N_base] at hge hsuc hmod ⊢
  rw [mmoOrientForward_tail_ge hge]
  simp only [hsuc, hmod, and_self, ↓reduceIte]
  simp

lemma mmoOrientForward_tail_13 {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ} (z : ℕ) :
    let N_base := mmoNBase m n E₂
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVU1 N_base z) (mmoVU3 N_base z) = false := by
  intro N_base
  have hge : N_base ≤ mmoVU1 N_base z := by simp only [mmoVU1_def]; omega
  have h2 : mmoVU3 N_base z = mmoVU1 N_base z + 2 := by simp only [mmoVU1_def, mmoVU3_def]
  have hmod : (mmoVU1 N_base z - N_base) % 4 = 1 := by simp only [mmoVU1_def]; omega
  dsimp only [N_base] at hge h2 hmod ⊢
  have hne1 : ¬ (mmoVU3 (mmoNBase m n E₂) z = mmoVU1 (mmoNBase m n E₂) z + 1 ∧
      (mmoVU1 (mmoNBase m n E₂) z - mmoNBase m n E₂) % 4 = 0) := by omega
  have hne2 : ¬ (mmoVU3 (mmoNBase m n E₂) z = mmoVU1 (mmoNBase m n E₂) z + 1 ∧
      (mmoVU1 (mmoNBase m n E₂) z - mmoNBase m n E₂) % 4 = 1) := by omega
  have he3 : mmoVU3 (mmoNBase m n E₂) z = mmoVU1 (mmoNBase m n E₂) z + 2 ∧
      (mmoVU1 (mmoNBase m n E₂) z - mmoNBase m n E₂) % 4 = 1 := ⟨h2, hmod⟩
  rw [mmoOrientForward_tail_ge hge, if_f hne1, if_f hne2, if_t he3]

lemma mmoOrientForward_tail_23 {m n E₂ : ℕ} {kFn : ℕ → ℕ} {idxFn : ℕ → ℕ → ℕ} (z : ℕ) :
    let N_base := mmoNBase m n E₂
    mmoOrientForward m n E₂ N_base kFn idxFn (mmoVU2 N_base z) (mmoVU3 N_base z) = true := by
  intro N_base
  have hge : N_base ≤ mmoVU2 N_base z := by simp only [mmoVU2_def]; omega
  have hsuc : mmoVU3 N_base z = mmoVU2 N_base z + 1 := by simp only [mmoVU2_def, mmoVU3_def]
  have hmod : (mmoVU2 N_base z - N_base) % 4 = 2 := by simp only [mmoVU2_def]; omega
  dsimp only [N_base] at hge hsuc hmod ⊢
  rw [mmoOrientForward_tail_ge hge]
  simp [hsuc, hmod]

lemma tail_edge_only {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (_hzc : (z, cz) ∈ mmoBaseWithCap H₀ m)
    {u v : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_ge : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length ≤ u.val)
    (hu_lt : u.val <
      mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length + 4 * z + 4)
    (hu_ge_z : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length + 4 * z ≤ u.val)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj u v) :
    v.val = z ∨
    v.val = mmoVY (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) z ∨
    v.val = mmoVU1 (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) z ∨
    v.val = mmoVU2 (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) z ∨
    v.val = mmoVU3 (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) z := by
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  rcases (main_adj_iff_mem hm hE u v).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with heb | he5
    · exfalso; obtain ⟨c, hc⟩ := (eBase_endpoints_base heb).1
      have := (mem_mmoBaseWithCap_lt H₀ m hc).1; omega
    · rw [mmoETailList_def] at he5
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he5
      obtain ⟨zc', hzc', hp⟩ := he5
      have hz_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h1' := h1; simp only [mmoVY_def] at h1'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inl (h2.trans (congrArg (mmoVU1 N_base) hz_eq))))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h1' := h1; simp only [mmoVU1_def] at h1'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (h2.trans (congrArg (mmoVU2 N_base) hz_eq)))))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h1' := h1; simp only [mmoVU1_def] at h1'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (h2.trans (congrArg (mmoVU3 N_base) hz_eq)))))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h1' := h1; simp only [mmoVU2_def] at h1'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (h2.trans (congrArg (mmoVU3 N_base) hz_eq)))))
  · rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with heb | he5
    · exfalso; have hnb := (eBase_left_lt_right_ge heb).2.2; change u.val < N_base at hnb; omega
    · rw [mmoETailList_def] at he5
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he5
      obtain ⟨zc', hzc', hp⟩ := he5
      have hz_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h2' := h2; simp only [mmoVY_def] at h2'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inl (h1.trans hz_eq)
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h2' := h2; simp only [mmoVU1_def] at h2'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inl (h1.trans (congrArg (mmoVY N_base) hz_eq)))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h2' := h2; simp only [mmoVU2_def] at h2'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inl (h1.trans (congrArg (mmoVU1 N_base) hz_eq))))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h2' := h2; simp only [mmoVU3_def] at h2'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inl (h1.trans (congrArg (mmoVU1 N_base) hz_eq))))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; have h2' := h2; simp only [mmoVU3_def] at h2'
        have hz_eq : zc'.1 = z := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (h1.trans (congrArg (mmoVU2 N_base) hz_eq)))))

lemma base_to_tail_only {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_ge : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length ≤ u.val)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨z, mem_verts_of_base hzc⟩ u) :
    u.val = mmoVY (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) z := by
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  have hz_lt := (mem_mmoBaseWithCap_lt H₀ m hzc).1
  rcases (main_adj_iff_mem hm hE _ u).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with heb | he5
    · exfalso; have := (eBase_left_lt_right_ge heb).2.2; change u.val < N_base at this; omega
    · rw [mmoETailList_def] at he5
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he5
      obtain ⟨zc', hzc', hp⟩ := he5
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2
        exact h2.trans (congrArg (mmoVY N_base) h1.symm)
      · exfalso; have h1 := congrArg (·.1.1) hp
        dsimp only at h1; simp only [mmoVY_def] at h1; omega
      · exfalso; have h1 := congrArg (·.1.1) hp
        dsimp only at h1; simp only [mmoVU1_def] at h1; omega
      · exfalso; have h1 := congrArg (·.1.1) hp
        dsimp only at h1; simp only [mmoVU1_def] at h1; omega
      · exfalso; have h1 := congrArg (·.1.1) hp
        dsimp only at h1; simp only [mmoVU2_def] at h1; omega
  · exfalso
    rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with heb | he5
    · obtain ⟨c, hc⟩ := (eBase_endpoints_base heb).1
      have := (mem_mmoBaseWithCap_lt H₀ m hc).1; omega
    · rw [mmoETailList_def] at he5
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he5
      obtain ⟨zc', _, hp⟩ := he5
      rcases hp with hp | hp | hp | hp | hp <;>
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2
        simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at h2; omega

lemma mem_eBase_edgeWeight_fwd {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (heb : ((a, b), w) ∈ mmoEBaseList H₀ m)
    (ha : a ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hb : b ∈ (cliqueToMMOMain H₀ m).graph.vertices) :
    (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      (cliqueToMMOMain H₀ m).edgeWeight a b = w ∧
      (cliqueToMMOMain H₀ m).edgeWeight b a = w ∧
      b < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  have hw := eBase_mem_iff_weighted.mp heb
  have hadj := main_adj_of_mem hm hE hw.1 ha hb
  have hw1 := main_edgeWeight_of_mem hm hE hw.1
  have hw2 := ((cliqueToMMOMain H₀ m).edgeWeight_comm b a).trans hw1
  exact ⟨hadj, hw1, hw2, hw.2⟩

/-- Edge orientation predicate induced by `mmoOrientForward` on vertices of `cliqueToMMOMain`. -/
@[expose] def mmoFwdDir (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) :
    {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool :=
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  let N_base := mmoNBase m n E₂
  fun u v => if u.val < v.val then mmoOrientForward m n E₂ N_base kFn idxFn u.val v.val
    else !mmoOrientForward m n E₂ N_base kFn idxFn v.val u.val

/-- Unfolding equation for `mmoFwdDir`. -/
theorem mmoFwdDir_def (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ)
    (u v : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}) :
    mmoFwdDir H₀ m kFn idxFn u v =
      if u.val < v.val then
        mmoOrientForward m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
          (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
          kFn idxFn u.val v.val
      else
        !mmoOrientForward m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
          (mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
          kFn idxFn v.val u.val := rfl

/-- Weighted outdegree of base vertex `v` to base neighbors under `mmoFwdDir`. -/
@[expose] noncomputable def mmoFwdBaseOutdeg (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) (v : ℕ)
    (hv : v ∈ (cliqueToMMOMain H₀ m).graph.vertices) : ℕ :=
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  ∑ w ∈ Finset.univ.filter (fun w : {u // u ∈ x.graph.vertices} =>
      w.val < N_base ∧ x.toSimpleGraph.Adj ⟨v, hv⟩ w ∧
        mmoFwdDir H₀ m kFn idxFn ⟨v, hv⟩ w = true),
    x.edgeWeight v w.val

/-- Unfolding equation for `mmoFwdBaseOutdeg`. -/
theorem mmoFwdBaseOutdeg_def (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) (v : ℕ)
    (hv : v ∈ (cliqueToMMOMain H₀ m).graph.vertices) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn v hv =
      let x := cliqueToMMOMain H₀ m
      let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
      let _ := Classical.decRel x.toSimpleGraph.Adj
      ∑ w ∈ Finset.univ.filter (fun w : {u // u ∈ x.graph.vertices} =>
          w.val < N_base ∧ x.toSimpleGraph.Adj ⟨v, hv⟩ w ∧
            mmoFwdDir H₀ m kFn idxFn ⟨v, hv⟩ w = true),
        x.edgeWeight v w.val := rfl

lemma forward_outdeg_VS {H₀ : Cslib.Complexity.Graph} {m i : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hi : i < m)
    (kFn : ℕ → ℕ) (hk : kFn i < 2 * H₀.distinctVertices.length) (idxFn : ℕ → ℕ → ℕ) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn (mmoVS i) (mem_verts_of_base (mem_mmoBaseWithCap_VS hi)) =
      (mmoParams H₀ m).1 := by
  unfold mmoFwdBaseOutdeg
  classical
  dsimp only
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let n := 2 * H₀.distinctVertices.length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  let u : {v // v ∈ x.graph.vertices} := ⟨mmoVS i, mem_verts_of_base (mem_mmoBaseWithCap_VS hi)⟩
  let g0 : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVG m n i (kFn i), mem_verts_of_base (mem_mmoBaseWithCap_VG hi hk)⟩
  have hF_eq : Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
      v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true) =
      {g0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt_w, hadj, hd⟩
      obtain ⟨v, hv, hw_eq⟩ := base_edge_VS_only hm hE hi hlt_w hadj
      have hlt_vg : u.val < w.val := by
        dsimp only [u]; rw [hw_eq]; have := mmoVS_lt hi; have := (mmoVG_range hi hv).1
        have : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
        omega
      rw [mmoFwdDir_def, if_t hlt_vg] at hd
      dsimp only [u] at hd
      rw [hw_eq, mmoOrientForward_VS hi hv, decide_eq_true_eq] at hd
      exact Subtype.ext (by dsimp only [g0]; rw [hw_eq, hd])
    · rintro rfl
      have he1 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e1 hi hk) u.2 g0.2
      have hlt_vg : u.val < g0.val := by
        dsimp only [u, g0]; have := mmoVS_lt hi; have hvg := (mmoVG_range hi hk).1
        have : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
        dsimp only [n] at hvg ⊢; omega
      have hd : mmoFwdDir H₀ m kFn idxFn u g0 = true := by
        rw [mmoFwdDir_def, if_t hlt_vg]
        dsimp only [u, g0]; rw [mmoOrientForward_VS hi hk]; simp
      exact ⟨he1.2.2.2, he1.1, hd⟩
  have he1 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e1 hi hk) u.2 g0.2
  change ∑ v ∈ Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
      v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true),
    x.edgeWeight (mmoVS i) v.val = (mmoParams H₀ m).1
  convert (congrArg (Finset.sum · fun v => x.edgeWeight (mmoVS i) v.val) hF_eq).trans
    (Finset.sum_singleton _ _)
  exact he1.2.1.symm

lemma forward_outdeg_VT {H₀ : Cslib.Complexity.Graph} {m i j : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hi : i < m) (hj : j < m) (hij : i < j)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) (hidx : idxFn i j < (mmoOrdEdges H₀).length) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn (mmoVT m i j)
        (mem_verts_of_base (mem_mmoBaseWithCap_VT hi hj hij)) =
      (mmoParams H₀ m).2.1 := by
  rw [mmoFwdBaseOutdeg_def]
  classical
  dsimp only
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m n E₂
  let _ := Classical.decRel x.toSimpleGraph.Adj
  let u : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVT m i j, mem_verts_of_base (mem_mmoBaseWithCap_VT hi hj hij)⟩
  let h0 : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVH m n E₂ i j (idxFn i j), mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij hidx)⟩
  have hF_eq : Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
      v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true) =
      {h0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt_w, hadj, hd⟩
      obtain ⟨idx, hidx', hw_eq⟩ := base_edge_VT_only hm hE hi hj hij hlt_w hadj
      have hlt_vh : u.val < w.val := by
        have hvh := (mmoVH_range (n := 2 * H₀.distinctVertices.length) hi hj hidx').1
        have := (mmoVT_range hi hj).2
        dsimp only [u]; rw [hw_eq]; omega
      rw [mmoFwdDir_def, if_t hlt_vh] at hd
      dsimp only [u] at hd
      rw [hw_eq, mmoOrientForward_VT_VH (by omega) hi hj hidx', decide_eq_true_eq] at hd
      exact Subtype.ext (by dsimp only [h0]; rw [hw_eq, hd])
    · rintro rfl
      have he3 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e3 hi hj hij hidx) u.2 h0.2
      have hlt_vh : u.val < h0.val := by
        dsimp only [u, h0]; have := (mmoVT_range hi hj).2
        have hvh := (mmoVH_range (n := 2 * H₀.distinctVertices.length) hi hj hidx).1
        dsimp only [n, E₂]; omega
      have hd : mmoFwdDir H₀ m kFn idxFn u h0 = true := by
        rw [mmoFwdDir_def, if_t hlt_vh]
        dsimp only [u, h0]; rw [mmoOrientForward_VT_VH (by omega) hi hj hidx]; simp
      exact ⟨he3.2.2.2, he3.1, hd⟩
  have he3 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e3 hi hj hij hidx) u.2 h0.2
  change ∑ v ∈ Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
      v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true),
    x.edgeWeight (mmoVT m i j) v.val = (mmoParams H₀ m).2.1
  convert (congrArg (Finset.sum · fun v => x.edgeWeight (mmoVT m i j) v.val) hF_eq).trans
    (Finset.sum_singleton _ _)
  exact he3.2.1.symm

lemma forward_outdeg_VB {H₀ : Cslib.Complexity.Graph} {m p q : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hp : p < m) (hq : q < m) (hpq : p ≠ q)
    (kFn : ℕ → ℕ) (hk : ∀ i < m, kFn i < 2 * H₀.distinctVertices.length)
    (idxFn : ℕ → ℕ → ℕ)
    (hidx_lt : ∀ i j, i < j → j < m → idxFn i j < (mmoOrdEdges H₀).length)
    (hidx_match : ∀ i j, i < j → j < m →
      (mmoOrdEdges H₀).getD (idxFn i j) (0, 0) = (kFn i, kFn j)) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn (mmoVB m p q)
        (mem_verts_of_base (mem_mmoBaseWithCap_VB hp hq hpq)) =
      (mmoParams H₀ m).2.2.1 := by
  unfold mmoFwdBaseOutdeg
  classical
  dsimp only
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  have hm_pos : 0 < m := by omega
  have hbn := mmoParams_bounds H₀ hm hE
  have hSB_ge : n + 1 ≤ mmoSB H₀ := hbn.2.2.2.1
  let i := min p q
  let j := max p q
  have hi : i < m := by rcases le_total p q with h | h <;> simp [i, h, hp, hq]
  have hj : j < m := by rcases le_total p q with h | h <;> simp [j, h, hp, hq]
  have hij : i < j := by
    rcases lt_or_gt_of_ne hpq with h | h
    · rw [show i = p from min_eq_left h.le, show j = q from max_eq_right h.le]; exact h
    · rw [show i = q from min_eq_right h.le, show j = p from max_eq_left h.le]; exact h
  let u : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVB m p q, mem_verts_of_base (mem_mmoBaseWithCap_VB hp hq hpq)⟩
  let F := Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
    v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true)
  let FG := F.filter (fun v => v.val < mmoCoreEnd m + m * n)
  let FH := F.filter (fun v => mmoCoreEnd m + m * n ≤ v.val)
  have hpart : F = FG ∪ FH := by
    ext w; simp only [FG, FH, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw; rcases lt_or_ge w.val (mmoCoreEnd m + m * n) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint FG FH := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hkp := hk p hp
  let kpFin : Fin n := ⟨kFn p, hkp⟩
  have hFG : ∑ w ∈ FG, x.edgeWeight (mmoVB m p q) w.val =
      n * (n + 1) / 2 - (kFn p + 1) := by
    have hbij : ∑ w ∈ FG, x.edgeWeight (mmoVB m p q) w.val =
        ∑ v ∈ Finset.univ.erase kpFin, (v.val + 1) := by
      refine (Finset.sum_bij (fun v _ =>
          ⟨mmoVG m n p v.val, mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt)⟩)
          ?_ ?_ ?_ ?_).symm
      · intro v hv
        have hvne : v.val ≠ kFn p := fun h =>
          (Finset.mem_erase.mp hv).1 (Fin.ext h)
        have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2B hp hq hpq v.isLt)
          u.2 (mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt))
        have hlt_vg : u.val < mmoVG m n p v.val := by
          have := (mmoVB_range hp hq).2; have := (mmoVG_range hp v.isLt).1
          have : m + m * m ≤ mmoCoreEnd m := by
            have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
            linarith [Nat.zero_le (m * m)]
          dsimp only [u]; omega
        have hd : mmoFwdDir H₀ m kFn idxFn u ⟨mmoVG m n p v.val,
            mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt)⟩ = true := by
          rw [mmoFwdDir_def, if_t hlt_vg, mmoOrientForward_VB_VG hm_pos hp hq v.isLt]
          exact decide_eq_true hvne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2.2.2.2, he2.1, hd⟩,
            (mmoVG_range hp v.isLt).2⟩
      · intro a _ b _ heq
        have h1 := congrArg Subtype.val heq; simp only [mmoVG_def] at h1
        exact Fin.ext (by omega)
      · intro w hw
        have hwf := Finset.mem_filter.mp hw
        have hwf1 := Finset.mem_filter.mp hwf.1
        rcases base_edge_VB_only hm hE hp hq hpq hwf1.2.1 hwf1.2.2.1 with
          ⟨v, hv, hw_eq⟩ | ⟨idx, hidx, hw_eq⟩
        · have hlt_vg : u.val < w.val := by
            rw [hw_eq]; have := (mmoVB_range hp hq).2; have := (mmoVG_range hp hv).1
            have : m + m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [u]; omega
          have hd := hwf1.2.2.2
          rw [mmoFwdDir_def, if_t hlt_vg, hw_eq, mmoOrientForward_VB_VG hm_pos hp hq hv,
            decide_eq_true_eq] at hd
          have hvne : (⟨v, hv⟩ : Fin n) ≠ kpFin := fun h => hd (congrArg Fin.val h)
          exact ⟨⟨v, hv⟩, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩, Subtype.ext hw_eq.symm⟩
        · exfalso
          have hvh := (mmoVH_range (n := 2 * H₀.distinctVertices.length) hi hj hidx).1
          have h1 := hwf.2; change w.val < mmoCoreEnd m + m * n at h1
          rw [hw_eq] at h1
          dsimp only [i, j, n, E₂] at h1 hvh
          omega
      · intro v _
        have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2B hp hq hpq v.isLt)
          u.2 (mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt))
        exact he2.2.1.symm
    rw [hbij]
    have hadd := Finset.add_sum_erase Finset.univ (fun v : Fin n => v.val + 1)
      (Finset.mem_univ kpFin)
    rw [sum_fin_succ] at hadd
    have hkp_val : kpFin.val = kFn p := rfl
    rw [hkp_val] at hadd
    omega
  let idxStar : Fin E₂ := ⟨idxFn i j, hidx_lt i j hij hj⟩
  have hFH : ∑ w ∈ FH, x.edgeWeight (mmoVB m p q) w.val = mmoSB H₀ - (n - kFn p) := by
    have hbij : ∑ w ∈ FH, x.edgeWeight (mmoVB m p q) w.val =
        ∑ idx ∈ Finset.univ.erase idxStar,
          (if p < q then n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1
           else n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) := by
      refine (Finset.sum_bij (fun idx _ =>
          ⟨mmoVH m n E₂ i j idx.val, mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩)
          ?_ ?_ ?_ ?_).symm
      · intro idx hidx
        have hidx_ne : idx.val ≠ idxFn i j := fun h =>
          (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        have he4 := mem_eBase_e4 hi hj hij idx.isLt
        have hadj : x.toSimpleGraph.Adj u
            ⟨mmoVH m n E₂ i j idx.val,
              mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩ := by
          rcases lt_or_gt_of_ne hpq with hpq' | hqp'
          · have hip : i = p := min_eq_left hpq'.le
            have hjq : j = q := max_eq_right hpq'.le
            have hm_u : mmoVB m i j ∈ x.graph.vertices :=
              mem_verts_of_base (mem_mmoBaseWithCap_VB hi hj hij.ne)
            have he' := (mem_eBase_edgeWeight_fwd hm hE he4.1 hm_u
              (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).1
            convert he' using 1; exact Subtype.ext (by simp [u, hip, hjq])
          · have hiq : i = q := min_eq_right hqp'.le
            have hjp : j = p := max_eq_left hqp'.le
            have hm_u : mmoVB m j i ∈ x.graph.vertices :=
              mem_verts_of_base (mem_mmoBaseWithCap_VB hj hi hij.ne.symm)
            have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.1 hm_u
              (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).1
            convert he' using 1; exact Subtype.ext (by simp [u, hiq, hjp])
        have hlt_vh : u.val < mmoVH m n E₂ i j idx.val := by
          have := (mmoVB_range hp hq).2; have hvh := (mmoVH_range (n := n) hi hj idx.isLt).1
          have : m + m * m ≤ mmoCoreEnd m := by
            have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
            linarith [Nat.zero_le (m * m)]
          dsimp only [n, E₂] at hvh; dsimp only [u, n, E₂]; omega
        have hd : mmoFwdDir H₀ m kFn idxFn u ⟨mmoVH m n E₂ i j idx.val,
            mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩ = true := by
          rw [mmoFwdDir_def, if_t hlt_vh, mmoOrientForward_VB_VH hm_pos hp hq idx.isLt]
          exact decide_eq_true hidx_ne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (mmoVH_range (n := n) hi hj idx.isLt).2, hadj, hd⟩,
            (mmoVH_range (n := n) hi hj idx.isLt).1⟩
      · intro a _ b _ heq
        have h1 := congrArg Subtype.val heq; simp only [mmoVH_def] at h1
        exact Fin.ext (by omega)
      · intro w hw
        have hwf := Finset.mem_filter.mp hw
        have hwf1 := Finset.mem_filter.mp hwf.1
        rcases base_edge_VB_only hm hE hp hq hpq hwf1.2.1 hwf1.2.2.1 with
          ⟨v, hv, hw_eq⟩ | ⟨idx, hidx, hw_eq⟩
        · exfalso
          have h1 := hwf.2; change mmoCoreEnd m + m * n ≤ w.val at h1
          rw [hw_eq] at h1
          have h2 := (mmoVG_range hp hv).2
          dsimp only [n] at h1 h2
          omega
        · have hlt_vh : u.val < w.val := by
            rw [hw_eq]; have := (mmoVB_range hp hq).2
            have hvh := (mmoVH_range (n := n) hi hj hidx).1
            have : m + m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [n, E₂] at hvh; dsimp only [u, n, E₂]; omega
          have hd := hwf1.2.2.2
          rw [mmoFwdDir_def, if_t hlt_vh, hw_eq, mmoOrientForward_VB_VH hm_pos hp hq hidx,
            decide_eq_true_eq] at hd
          have hne : (⟨idx, hidx⟩ : Fin E₂) ≠ idxStar := fun h => hd (congrArg Fin.val h)
          exact ⟨⟨idx, hidx⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Subtype.ext hw_eq.symm⟩
      · intro idx _
        have he4 := mem_eBase_e4 hi hj hij idx.isLt
        rcases lt_or_gt_of_ne hpq with hpq' | hqp'
        · simp only [hpq', ↓reduceIte]
          have hip : i = p := min_eq_left hpq'.le
          have hjq : j = q := max_eq_right hpq'.le
          have hm_u : mmoVB m i j ∈ x.graph.vertices :=
            mem_verts_of_base (mem_mmoBaseWithCap_VB hi hj hij.ne)
          have he' := (mem_eBase_edgeWeight_fwd hm hE he4.1 hm_u
            (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).2.1
          rw [← hip, ← hjq]; exact he'.symm
        · have hnot : ¬ p < q := not_lt.mpr hqp'.le
          simp only [hnot, ↓reduceIte]
          have hiq : i = q := min_eq_right hqp'.le
          have hjp : j = p := max_eq_left hqp'.le
          have hm_u : mmoVB m j i ∈ x.graph.vertices :=
            mem_verts_of_base (mem_mmoBaseWithCap_VB hj hi hij.ne.symm)
          have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.1 hm_u
            (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).2.1
          rw [← hiq, ← hjp]; exact he'.symm
    rw [hbij]
    rcases lt_or_gt_of_ne hpq with hpq' | hqp'
    · have hip : i = p := min_eq_left hpq'.le
      have hjq : j = q := max_eq_right hpq'.le
      have hterm : ∀ idx : Fin E₂,
          (if p < q then n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1
           else n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) =
          n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 := fun idx => if_t hpq'
      simp_rw [hterm]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun idx : Fin E₂ => n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1)
        (Finset.mem_univ idxStar)
      rw [sum_ordEdges_fst] at hadd
      have hmatch := hidx_match i j hij hj
      have hm_val : (mmoOrdEdges H₀).getD idxStar.val (0, 0) = (kFn p, kFn q) := by
        simpa [idxStar, hip, hjq] using hmatch
      rw [hm_val] at hadd
      dsimp only at hadd
      omega
    · have hnot : ¬ p < q := not_lt.mpr hqp'.le
      have hiq : i = q := min_eq_right hqp'.le
      have hjp : j = p := max_eq_left hqp'.le
      have hterm : ∀ idx : Fin E₂,
          (if p < q then n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1
           else n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) =
          n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 := fun idx => if_f hnot
      simp_rw [hterm]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun idx : Fin E₂ => n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2)
        (Finset.mem_univ idxStar)
      rw [sum_ordEdges_snd] at hadd
      have hmatch := hidx_match i j hij hj
      have hm_val : (mmoOrdEdges H₀).getD idxStar.val (0, 0) = (kFn q, kFn p) := by
        simpa [idxStar, hiq, hjp] using hmatch
      rw [hm_val] at hadd
      dsimp only at hadd
      omega
  have hsum_F : ∑ w ∈ F, x.edgeWeight (mmoVB m p q) w.val =
      (∑ w ∈ FG, x.edgeWeight (mmoVB m p q) w.val) +
      (∑ w ∈ FH, x.edgeWeight (mmoVB m p q) w.val) := by
    rw [hpart, Finset.sum_union hdisj]
  change ∑ w ∈ F, x.edgeWeight (mmoVB m p q) w.val = (mmoParams H₀ m).2.2.1
  rw [hsum_F, hFG, hFH]
  have hKB_def : (mmoParams H₀ m).2.2.1 = n * (n + 1) / 2 + mmoSB H₀ - n - 1 := rfl
  have hvp_le : kFn p + 1 ≤ n * (n + 1) / 2 := by
    have hn4 : 4 ≤ n := hbn.2.2.1
    have : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  rw [hKB_def]
  omega

lemma forward_outdeg_VBbar {H₀ : Cslib.Complexity.Graph} {m p q : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hp : p < m) (hq : q < m) (hpq : p ≠ q)
    (kFn : ℕ → ℕ) (hk : ∀ i < m, kFn i < 2 * H₀.distinctVertices.length)
    (idxFn : ℕ → ℕ → ℕ)
    (hidx_lt : ∀ i j, i < j → j < m → idxFn i j < (mmoOrdEdges H₀).length)
    (hidx_match : ∀ i j, i < j → j < m →
      (mmoOrdEdges H₀).getD (idxFn i j) (0, 0) = (kFn i, kFn j)) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn (mmoVBbar m p q)
        (mem_verts_of_base (mem_mmoBaseWithCap_VBbar hp hq hpq)) =
      (mmoParams H₀ m).2.2.1 := by
  unfold mmoFwdBaseOutdeg
  classical
  dsimp only
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  have hm_pos : 0 < m := by omega
  have hbn := mmoParams_bounds H₀ hm hE
  have hSB_ge : n + 1 ≤ mmoSB H₀ := hbn.2.2.2.1
  let i := min p q
  let j := max p q
  have hi : i < m := by rcases le_total p q with h | h <;> simp [i, h, hp, hq]
  have hj : j < m := by rcases le_total p q with h | h <;> simp [j, h, hp, hq]
  have hij : i < j := by
    rcases lt_or_gt_of_ne hpq with h | h
    · rw [show i = p from min_eq_left h.le, show j = q from max_eq_right h.le]; exact h
    · rw [show i = q from min_eq_right h.le, show j = p from max_eq_left h.le]; exact h
  let u : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVBbar m p q, mem_verts_of_base (mem_mmoBaseWithCap_VBbar hp hq hpq)⟩
  let F := Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
    v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ mmoFwdDir H₀ m kFn idxFn u v = true)
  let FG := F.filter (fun v => v.val < mmoCoreEnd m + m * n)
  let FH := F.filter (fun v => mmoCoreEnd m + m * n ≤ v.val)
  have hpart : F = FG ∪ FH := by
    ext w; simp only [FG, FH, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hw; rcases lt_or_ge w.val (mmoCoreEnd m + m * n) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint FG FH := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hkp := hk p hp
  let kpFin : Fin n := ⟨kFn p, hkp⟩
  have hFG : ∑ w ∈ FG, x.edgeWeight (mmoVBbar m p q) w.val =
      n * (n + 1) / 2 - (n - kFn p) := by
    have hbij : ∑ w ∈ FG, x.edgeWeight (mmoVBbar m p q) w.val =
        ∑ v ∈ Finset.univ.erase kpFin, (n - v.val) := by
      refine (Finset.sum_bij (fun v _ =>
          ⟨mmoVG m n p v.val, mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt)⟩)
          ?_ ?_ ?_ ?_).symm
      · intro v hv
        have hvne : v.val ≠ kFn p := fun h =>
          (Finset.mem_erase.mp hv).1 (Fin.ext h)
        have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2Bbar hp hq hpq v.isLt)
          u.2 (mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt))
        have hlt_vg : u.val < mmoVG m n p v.val := by
          have := (mmoVBbar_range hp hq).2; have := (mmoVG_range hp v.isLt).1
          have : m + 2 * m * m ≤ mmoCoreEnd m := by
            have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
            linarith [Nat.zero_le (m * m)]
          dsimp only [u]; omega
        have hd : mmoFwdDir H₀ m kFn idxFn u ⟨mmoVG m n p v.val,
            mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt)⟩ = true := by
          rw [mmoFwdDir_def, if_t hlt_vg, mmoOrientForward_VBbar_VG hm_pos hp hq v.isLt]
          exact decide_eq_true hvne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2.2.2.2, he2.1, hd⟩,
            (mmoVG_range hp v.isLt).2⟩
      · intro a _ b _ heq
        have h1 := congrArg Subtype.val heq; simp only [mmoVG_def] at h1
        exact Fin.ext (by omega)
      · intro w hw
        have hwf := Finset.mem_filter.mp hw
        have hwf1 := Finset.mem_filter.mp hwf.1
        rcases base_edge_VBbar_only hm hE hp hq hpq hwf1.2.1 hwf1.2.2.1 with
          ⟨v, hv, hw_eq⟩ | ⟨idx, hidx, hw_eq⟩
        · have hlt_vg : u.val < w.val := by
            rw [hw_eq]; have := (mmoVBbar_range hp hq).2; have := (mmoVG_range hp hv).1
            have : m + 2 * m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [u]; omega
          have hd := hwf1.2.2.2
          rw [mmoFwdDir_def, if_t hlt_vg, hw_eq, mmoOrientForward_VBbar_VG hm_pos hp hq hv,
            decide_eq_true_eq] at hd
          have hvne : (⟨v, hv⟩ : Fin n) ≠ kpFin := fun h => hd (congrArg Fin.val h)
          exact ⟨⟨v, hv⟩, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩, Subtype.ext hw_eq.symm⟩
        · exfalso
          have hvh := (mmoVH_range (n := 2 * H₀.distinctVertices.length) hi hj hidx).1
          have h1 := hwf.2; change w.val < mmoCoreEnd m + m * n at h1
          rw [hw_eq] at h1
          dsimp only [i, j, n, E₂] at h1 hvh
          omega
      · intro v _
        have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2Bbar hp hq hpq v.isLt)
          u.2 (mem_verts_of_base (mem_mmoBaseWithCap_VG hp v.isLt))
        exact he2.2.1.symm
    rw [hbij]
    have hadd := Finset.add_sum_erase Finset.univ (fun v : Fin n => n - v.val)
      (Finset.mem_univ kpFin)
    rw [sum_fin_mirror] at hadd
    have hkp_val : kpFin.val = kFn p := rfl
    rw [hkp_val] at hadd
    omega
  let idxStar : Fin E₂ := ⟨idxFn i j, hidx_lt i j hij hj⟩
  have hFH : ∑ w ∈ FH, x.edgeWeight (mmoVBbar m p q) w.val = mmoSB H₀ - (kFn p + 1) := by
    have hbij : ∑ w ∈ FH, x.edgeWeight (mmoVBbar m p q) w.val =
        ∑ idx ∈ Finset.univ.erase idxStar,
          (if p < q then ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1
           else ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1) := by
      refine (Finset.sum_bij (fun idx _ =>
          ⟨mmoVH m n E₂ i j idx.val, mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩)
          ?_ ?_ ?_ ?_).symm
      · intro idx hidx
        have hidx_ne : idx.val ≠ idxFn i j := fun h =>
          (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        have he4 := mem_eBase_e4 hi hj hij idx.isLt
        have hadj : x.toSimpleGraph.Adj u
            ⟨mmoVH m n E₂ i j idx.val,
              mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩ := by
          rcases lt_or_gt_of_ne hpq with hpq' | hqp'
          · have hip : i = p := min_eq_left hpq'.le
            have hjq : j = q := max_eq_right hpq'.le
            have hm_u : mmoVBbar m i j ∈ x.graph.vertices :=
              mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi hj hij.ne)
            have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.1 hm_u
              (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).1
            convert he' using 1; exact Subtype.ext (by simp [u, hip, hjq])
          · have hiq : i = q := min_eq_right hqp'.le
            have hjp : j = p := max_eq_left hqp'.le
            have hm_u : mmoVBbar m j i ∈ x.graph.vertices :=
              mem_verts_of_base (mem_mmoBaseWithCap_VBbar hj hi hij.ne.symm)
            have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.2 hm_u
              (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).1
            convert he' using 1; exact Subtype.ext (by simp [u, hiq, hjp])
        have hlt_vh : u.val < mmoVH m n E₂ i j idx.val := by
          have := (mmoVBbar_range hp hq).2; have hvh := (mmoVH_range (n := n) hi hj idx.isLt).1
          have : m + 2 * m * m ≤ mmoCoreEnd m := by
            have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
            linarith [Nat.zero_le (m * m)]
          dsimp only [n, E₂] at hvh; dsimp only [u, n, E₂]; omega
        have hd : mmoFwdDir H₀ m kFn idxFn u ⟨mmoVH m n E₂ i j idx.val,
            mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt)⟩ = true := by
          rw [mmoFwdDir_def, if_t hlt_vh, mmoOrientForward_VBbar_VH hm_pos hp hq idx.isLt]
          exact decide_eq_true hidx_ne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (mmoVH_range (n := n) hi hj idx.isLt).2, hadj, hd⟩,
            (mmoVH_range (n := n) hi hj idx.isLt).1⟩
      · intro a _ b _ heq
        have h1 := congrArg Subtype.val heq; simp only [mmoVH_def] at h1
        exact Fin.ext (by omega)
      · intro w hw
        have hwf := Finset.mem_filter.mp hw
        have hwf1 := Finset.mem_filter.mp hwf.1
        rcases base_edge_VBbar_only hm hE hp hq hpq hwf1.2.1 hwf1.2.2.1 with
          ⟨v, hv, hw_eq⟩ | ⟨idx, hidx, hw_eq⟩
        · exfalso
          have h1 := hwf.2; change mmoCoreEnd m + m * n ≤ w.val at h1
          rw [hw_eq] at h1
          have h2 := (mmoVG_range hp hv).2
          dsimp only [n] at h1 h2
          omega
        · have hlt_vh : u.val < w.val := by
            rw [hw_eq]; have := (mmoVBbar_range hp hq).2
            have hvh := (mmoVH_range (n := n) hi hj hidx).1
            have : m + 2 * m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [n, E₂] at hvh; dsimp only [u, n, E₂]; omega
          have hd := hwf1.2.2.2
          rw [mmoFwdDir_def, if_t hlt_vh, hw_eq, mmoOrientForward_VBbar_VH hm_pos hp hq hidx,
            decide_eq_true_eq] at hd
          have hne : (⟨idx, hidx⟩ : Fin E₂) ≠ idxStar := fun h => hd (congrArg Fin.val h)
          exact ⟨⟨idx, hidx⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Subtype.ext hw_eq.symm⟩
      · intro idx _
        have he4 := mem_eBase_e4 hi hj hij idx.isLt
        rcases lt_or_gt_of_ne hpq with hpq' | hqp'
        · simp only [hpq', ↓reduceIte]
          have hip : i = p := min_eq_left hpq'.le
          have hjq : j = q := max_eq_right hpq'.le
          have hm_u : mmoVBbar m i j ∈ x.graph.vertices :=
            mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi hj hij.ne)
          have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.1 hm_u
            (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).2.1
          rw [← hip, ← hjq]; exact he'.symm
        · have hnot : ¬ p < q := not_lt.mpr hqp'.le
          simp only [hnot, ↓reduceIte]
          have hiq : i = q := min_eq_right hqp'.le
          have hjp : j = p := max_eq_left hqp'.le
          have hm_u : mmoVBbar m j i ∈ x.graph.vertices :=
            mem_verts_of_base (mem_mmoBaseWithCap_VBbar hj hi hij.ne.symm)
          have he' := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.2 hm_u
            (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij idx.isLt))).2.1
          rw [← hiq, ← hjp]; exact he'.symm
    rw [hbij]
    rcases lt_or_gt_of_ne hpq with hpq' | hqp'
    · have hip : i = p := min_eq_left hpq'.le
      have hjq : j = q := max_eq_right hpq'.le
      have hterm : ∀ idx : Fin E₂,
          (if p < q then ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1
           else ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1) =
          ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1 := fun idx => if_t hpq'
      simp_rw [hterm]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun idx : Fin E₂ => ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1)
        (Finset.mem_univ idxStar)
      rw [sum_ordEdges_fst_succ] at hadd
      have hmatch := hidx_match i j hij hj
      have hm_val : (mmoOrdEdges H₀).getD idxStar.val (0, 0) = (kFn p, kFn q) := by
        simpa [idxStar, hip, hjq] using hmatch
      rw [hm_val] at hadd
      dsimp only at hadd
      omega
    · have hnot : ¬ p < q := not_lt.mpr hqp'.le
      have hiq : i = q := min_eq_right hqp'.le
      have hjp : j = p := max_eq_left hqp'.le
      have hterm : ∀ idx : Fin E₂,
          (if p < q then ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1
           else ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1) =
          ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1 := fun idx => if_f hnot
      simp_rw [hterm]
      have hadd := Finset.add_sum_erase Finset.univ
        (fun idx : Fin E₂ => ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1)
        (Finset.mem_univ idxStar)
      rw [sum_ordEdges_snd_succ] at hadd
      have hmatch := hidx_match i j hij hj
      have hm_val : (mmoOrdEdges H₀).getD idxStar.val (0, 0) = (kFn q, kFn p) := by
        simpa [idxStar, hiq, hjp] using hmatch
      rw [hm_val] at hadd
      dsimp only at hadd
      omega
  have hsum_F : ∑ w ∈ F, x.edgeWeight (mmoVBbar m p q) w.val =
      (∑ w ∈ FG, x.edgeWeight (mmoVBbar m p q) w.val) +
      (∑ w ∈ FH, x.edgeWeight (mmoVBbar m p q) w.val) := by
    rw [hpart, Finset.sum_union hdisj]
  change ∑ w ∈ F, x.edgeWeight (mmoVBbar m p q) w.val = (mmoParams H₀ m).2.2.1
  rw [hsum_F, hFG, hFH]
  have hKB_def : (mmoParams H₀ m).2.2.1 = n * (n + 1) / 2 + mmoSB H₀ - n - 1 := rfl
  have hvp_le : n - kFn p ≤ n * (n + 1) / 2 := by
    have hn4 : 4 ≤ n := hbn.2.2.1
    have : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  rw [hKB_def]
  omega


end ForwardCorrectness

end Papers.arxiv_2111_06267
