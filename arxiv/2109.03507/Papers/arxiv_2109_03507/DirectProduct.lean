module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Xiao-Dong Zhang, "Lower
   bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs",
   arXiv:2109.03507, https://arxiv.org/abs/2109.03507. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03507.Defs

import Papers.arxiv_2109_03507.Preliminaries

/-!
# Connectivity, Eigenpairs, and $\mathcal{A}_{\alpha}$-Spectra of Hypergraph Direct Products

Formalization under standard Lean axioms of the connectivity and spectral theorems for direct
products of uniform hypergraphs (Section 3 and Kang–Liu–Shan's $\alpha = 0$ product identity) and
the vertex-disjoint double-copy construction $G^* = G \cup G'$ on $V \oplus V$ invoked in Section 4
of Peng-Li Zhang and Xiao-Dong Zhang, *Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius
of uniform hypergraphs* (`arXiv:2109.03507v1`).

## Main declarations

- **Direct product edge nonemptiness and connectivity**:
  `directProd_edges_nonempty`, `isConnected_directProd`, and the `k = 2` sharpness counterexample
  `not_isConnected_directProd_complete_two`.
- **Laplacian eigenpairs of direct products**:
  `isEigenvector_lapTensor_directProd_of_isEigenvector`, `isEigenvector_lapTensor_directProd`.
- **$\mathcal{A}_{\alpha}$-eigenpairs and $\mathcal{A}_{\alpha}$-spectral radius of direct
  products**:
  `isEigenvector_alphaTensor_directProd_of_isEigenvector`, `alphaSpectralRadius_directProd`,
  `alphaSpectralRadius_directProd_of_isConnected`, `alphaSpectralRadius_directProd_complete_fin`,
  `alphaSpectralRadius_zero_directProd`, `alphaSpectralRadius_zero_directProd_complete_fin`.
- **Vertex-disjoint double copy $G^* = G \cup G'$ on $V \oplus V$**:
  `doubleCopy`, `doubleCopy_def`, `mem_doubleCopy_edges_iff`, `card_doubleCopy_edges`,
  `degree_doubleCopy_inl`, `degree_doubleCopy_inr`, `not_adj_doubleCopy_inl_inr`,
  `isStrongIndepSet_doubleCopy_pair`, `eval_alphaTensor_doubleCopy`,
  `alphaSpectralRadius_doubleCopy`.

## Source correspondence

- `main.tex` (`arXiv:2109.03507v1`), Section 3:
  - Lemma 3.1 (`\label{A connected}`, lines 409–510): `directProd_edges_nonempty`,
    `isConnected_directProd` (with explicit edge-nonemptiness hypotheses excluding the edgeless
    $1$-vertex hypergraph, and `k = 2` sharpness witness
    `not_isConnected_directProd_complete_two`).
  - Theorem 3.2 (first `\label{direct product spectral radius}`, lines 516–592):
    `isEigenvector_lapTensor_directProd_of_isEigenvector`, `isEigenvector_lapTensor_directProd`.
  - Theorem 3.3 (second `\label{direct product spectral radius}`, lines 601–644):
    `isEigenvector_alphaTensor_directProd_of_isEigenvector`, `alphaSpectralRadius_directProd`,
    `alphaSpectralRadius_directProd_of_isConnected`,
    `alphaSpectralRadius_directProd_complete_fin`.
- `main.tex` (`arXiv:2109.03507v1`), Section 4:
  - Remark 4.7 (`\label{Liu's result}`, lines 832–839, Kang–Liu–Shan Claim 4):
    `alphaSpectralRadius_zero_directProd`, `alphaSpectralRadius_zero_directProd_complete_fin`.
  - Proof of Theorem 4.25 (`\label{second maximum minimum theorem}`, Case 2, lines 1216–1232):
    `doubleCopy`, `card_doubleCopy_edges`, `degree_doubleCopy_inl`, `degree_doubleCopy_inr`,
    `not_adj_doubleCopy_inl_inr`, `isStrongIndepSet_doubleCopy_pair`,
    `eval_alphaTensor_doubleCopy`, `alphaSpectralRadius_doubleCopy`.

## Formalization Notes

None in the results formalized in this module (routine nonemptiness hypotheses `G.edges.Nonempty`,
`H.edges.Nonempty`, and `[Nonempty W]` are stated explicitly).
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2109_03507

/-! ### 1. Direct Product Edge Nonemptiness and Connectivity -/

section DirectProductConnectivity

variable {k : ℕ} {V W : Type*}

/-- If two `k`-uniform hypergraphs `G` and `H` on finite vertex types both have nonempty edge sets,
then their direct product `directProd G H` has a nonempty edge set. -/
theorem directProd_edges_nonempty [Fintype V] [Fintype W]
    {G : TauCeti.UniformHypergraph k V} {H : TauCeti.UniformHypergraph k W}
    (hGe : G.edges.Nonempty) (hHe : H.edges.Nonempty) :
    (directProd G H).edges.Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [card_directProd_edges]
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Finset.card_pos.mpr hGe))
    (Finset.card_pos.mpr hHe)

/-- File-local `n`-step adjacency relation in `H.primalGraph`. -/
private def primalWalk {X : Type*} (H : Hypergraph X) : ℕ → X → X → Prop
  | 0, u, v => u = v
  | n + 1, u, w => ∃ v : X, H.primalGraph.Adj u v ∧ primalWalk H n v w

private lemma primalWalk_append {X : Type*} {H : Hypergraph X} {m n : ℕ} {u v w : X}
    (h₁ : primalWalk H m u v) (h₂ : primalWalk H n v w) :
    primalWalk H (m + n) u w := by
  induction m generalizing u with
  | zero =>
    rcases h₁ with rfl
    simpa using h₂
  | succ m ih =>
    rcases h₁ with ⟨y, hadj, hrest⟩
    rw [Nat.succ_add]
    exact ⟨y, hadj, ih hrest⟩

private lemma exists_primalWalk_of_reflTransGen {X : Type*} {H : Hypergraph X} {u v : X}
    (h : Relation.ReflTransGen H.Adj u v) : ∃ n : ℕ, primalWalk H n u v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, hw⟩ := ih
    by_cases heq : y = z
    · exact ⟨n, heq ▸ hw⟩
    · exact ⟨n + 1, primalWalk_append hw ⟨z, Hypergraph.primalGraph_adj.mpr ⟨heq, hyz⟩, rfl⟩⟩

private lemma reflTransGen_of_primalWalk {X : Type*} {H : Hypergraph X} {n : ℕ} {u v : X}
    (hw : primalWalk H n u v) : Relation.ReflTransGen H.Adj u v := by
  induction n generalizing u with
  | zero =>
    rcases hw with rfl
    exact .refl
  | succ n ih =>
    rcases hw with ⟨y, hadj, hrest⟩
    exact (Relation.ReflTransGen.single (Hypergraph.primalGraph_adj.mp hadj).2).trans (ih hrest)

private lemma primalWalk_two_of_adj {X : Type*} (hk : 3 ≤ k)
    {U : TauCeti.UniformHypergraph k X} {x y : X}
    (hadj : U.toHypergraph.primalGraph.Adj x y) :
    primalWalk U.toHypergraph 2 x y := by
  classical
  rcases Hypergraph.primalGraph_adj.mp hadj with ⟨hxy, e', he', hx', hy'⟩
  rcases U.toHypergraph_edgeSet ▸ he' with ⟨e, he, rfl⟩
  have hx : x ∈ e := hx'
  have hy : y ∈ e := hy'
  have hcard : ((e.erase x).erase y).card = k - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
      Finset.card_erase_of_mem hx, U.edge_card e he]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((e.erase x).erase y).card by omega)
  rcases Finset.mem_erase.mp hz with ⟨hzy, hzx_mem⟩
  rcases Finset.mem_erase.mp hzx_mem with ⟨hzx, hze⟩
  have heE : (e : Set X) ∈ E(U.toHypergraph) := U.coe_mem_toHypergraph_edgeSet.mpr he
  have hxz : U.toHypergraph.primalGraph.Adj x z :=
    Hypergraph.primalGraph_adj.mpr ⟨hzx.symm, (e : Set X), heE, hx, hze⟩
  have hzy' : U.toHypergraph.primalGraph.Adj z y :=
    Hypergraph.primalGraph_adj.mpr ⟨hzy, (e : Set X), heE, hze, hy⟩
  exact ⟨z, hxz, y, hzy', rfl⟩

private lemma primalWalk_add_of_pos {X : Type*} (hk : 3 ≤ k)
    {U : TauCeti.UniformHypergraph k X} {n : ℕ} (hn : 1 ≤ n) {u v : X}
    (hw : primalWalk U.toHypergraph n u v) (d : ℕ) :
    primalWalk U.toHypergraph (n + d) u v := by
  induction d with
  | zero => simpa using hw
  | succ d ih =>
    have hd1 : 1 ≤ n + d := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd1
    have ih' : primalWalk U.toHypergraph (m + 1) u v := hm ▸ ih
    rcases ih' with ⟨w, hadj, hrest⟩
    simpa [show n + (d + 1) = 2 + m by omega] using
      primalWalk_append (primalWalk_two_of_adj hk hadj) hrest

private lemma primalWalk_two_self {X : Type*} [Finite X] (hk : 2 ≤ k)
    {U : TauCeti.UniformHypergraph k X} (hUe : U.edges.Nonempty)
    (hUC : U.toHypergraph.IsConnected) (u : X) :
    primalWalk U.toHypergraph 2 u u := by
  cases nonempty_fintype X
  classical
  have hdeg : 0 < U.toHypergraph.degree u :=
    degree_pos_of_isConnected_of_edges_nonempty hk hUC hUe u
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter] at hdeg
  obtain ⟨e, he_mem⟩ := Finset.card_pos.mp hdeg
  rcases Finset.mem_filter.mp he_mem with ⟨he, hue⟩
  have hcard : (e.erase u).card = k - 1 := by
    rw [Finset.card_erase_of_mem hue, U.edge_card e he]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (e.erase u).card by omega)
  rcases Finset.mem_erase.mp hw with ⟨hwu, hwe⟩
  have heE : (e : Set X) ∈ E(U.toHypergraph) := U.coe_mem_toHypergraph_edgeSet.mpr he
  have huw : U.toHypergraph.primalGraph.Adj u w :=
    Hypergraph.primalGraph_adj.mpr ⟨hwu.symm, (e : Set X), heE, hue, hwe⟩
  exact ⟨w, huw, u, huw.symm, rfl⟩

private lemma exists_pos_primalWalk {X : Type*} [Finite X] (hk : 3 ≤ k)
    {U : TauCeti.UniformHypergraph k X} (hUe : U.edges.Nonempty)
    (hUC : U.toHypergraph.IsConnected) (u v : X) :
    ∃ n : ℕ, 1 ≤ n ∧ primalWalk U.toHypergraph n u v := by
  have hreach : U.toHypergraph.VertReachable u v :=
    ((Hypergraph.isConnected_def _).mp hUC).2 (by simp) (by simp)
  obtain ⟨n, hw⟩ := exists_primalWalk_of_reflTransGen hreach.2.2
  cases n with
  | zero =>
    rcases hw with rfl
    exact ⟨2, by decide, primalWalk_two_self (by omega) hUe hUC u⟩
  | succ m => exact ⟨m + 1, Nat.succ_pos m, hw⟩

private lemma primalWalk_directProd [Fintype V] [Fintype W] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {H : TauCeti.UniformHypergraph k W}
    {n : ℕ} {u₁ v₁ : V} {u₂ v₂ : W}
    (hw₁ : primalWalk G.toHypergraph n u₁ v₁)
    (hw₂ : primalWalk H.toHypergraph n u₂ v₂) :
    primalWalk (directProd G H).toHypergraph n (u₁, u₂) (v₁, v₂) := by
  induction n generalizing u₁ u₂ with
  | zero =>
    rcases hw₁ with rfl
    rcases hw₂ with rfl
    rfl
  | succ n ih =>
    rcases hw₁ with ⟨w₁, hadj₁, hr₁⟩
    rcases hw₂ with ⟨w₂, hadj₂, hr₂⟩
    exact ⟨(w₁, w₂), (primalGraph_directProd_adj_iff hk G H _ _).mpr ⟨hadj₁, hadj₂⟩, ih hr₁ hr₂⟩

/-- **Connectivity of the direct product of uniform hypergraphs**: for `3 ≤ k`, if `G` and `H` are
connected `k`-uniform hypergraphs on finite vertex types and both have nonempty edge sets, then
their direct product `directProd G H` is connected. -/
theorem isConnected_directProd [Fintype V] [Fintype W] (hk : 3 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {H : TauCeti.UniformHypergraph k W}
    (hGe : G.edges.Nonempty) (hHe : H.edges.Nonempty)
    (hGC : G.toHypergraph.IsConnected) (hHC : H.toHypergraph.IsConnected) :
    (directProd G H).toHypergraph.IsConnected := by
  rw [Hypergraph.isConnected_def]
  obtain ⟨v₀, _⟩ := ((Hypergraph.isConnected_def _).mp hGC).1
  obtain ⟨w₀, _⟩ := ((Hypergraph.isConnected_def _).mp hHC).1
  refine ⟨⟨(v₀, w₀), by simp⟩, fun p hp q hq ↦ ?_⟩
  obtain ⟨m, hm, hwG⟩ := exists_pos_primalWalk hk hGe hGC p.1 q.1
  obtain ⟨n, hn, hwH⟩ := exists_pos_primalWalk hk hHe hHC p.2 q.2
  set N : ℕ := max m n
  have hwG' : primalWalk G.toHypergraph N p.1 q.1 := by
    simpa [show m + (N - m) = N by omega] using primalWalk_add_of_pos hk hm hwG (N - m)
  have hwH' : primalWalk H.toHypergraph N p.2 q.2 := by
    simpa [show n + (N - n) = N by omega] using primalWalk_add_of_pos hk hn hwH (N - n)
  exact ⟨hp, hq, reflTransGen_of_primalWalk (primalWalk_directProd (by omega) hwG' hwH')⟩

end DirectProductConnectivity

/-! ### 2. Laplacian Eigenpairs of Direct Products -/

section DirectProductLaplacian

variable {k : ℕ} {V W : Type*}

private lemma contract_degTensor_one_of_isRegularOfDegree [Fintype W] (hk : 1 ≤ k)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W} (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    Hypermatrix.contract (H.toHypergraph.degTensor k) (1 : W → ℝ) = fun _ ↦ (d : ℝ) := by
  have hdeg :=
    (H.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ H.toHypergraph_vertexSet d).mp hHReg
  funext w
  rw [H.toHypergraph.contract_degTensor_apply hk, hdeg w]
  simp

private lemma contract_adjTensor_one_of_isRegularOfDegree [Fintype W] (hk : 1 ≤ k)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W} (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    Hypermatrix.contract (H.toHypergraph.adjTensor k) (1 : W → ℝ) = fun _ ↦ (d : ℝ) := by
  have hdeg :=
    (H.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ H.toHypergraph_vertexSet d).mp hHReg
  funext w
  rw [H.toHypergraph.contract_adjTensor_one hk H.isUniform_toHypergraph, hdeg w]

private lemma contract_lapTensor_one_of_isRegularOfDegree [Fintype W] (hk : 1 ≤ k)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W} (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    Hypermatrix.contract (H.toHypergraph.lapTensor k) (1 : W → ℝ) = 0 := by
  rw [Hypergraph.lapTensor_def, Hypermatrix.contract_sub,
    contract_degTensor_one_of_isRegularOfDegree hk hHReg,
    contract_adjTensor_one_of_isRegularOfDegree hk hHReg, sub_self]

/-- **Laplacian eigenpair transfer to direct products**: for `1 ≤ k`, if `u` is an eigenvector of
`G.toHypergraph.lapTensor k` with eigenvalue `μ` and `H` is a `d`-regular `k`-uniform hypergraph on
a nonempty finite vertex type `W`, then `kroneckerVec u 1` is an eigenvector of
`(directProd G H).toHypergraph.lapTensor k` with eigenvalue `(k - 1)! * d * μ`. -/
theorem isEigenvector_lapTensor_directProd_of_isEigenvector [Fintype V] [Fintype W] [Nonempty W]
    (hk : 1 ≤ k) {μ : ℝ} {u : V → ℝ} {G : TauCeti.UniformHypergraph k V}
    (hu : (G.toHypergraph.lapTensor k).IsEigenvector μ u)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W}
    (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    ((directProd G H).toHypergraph.lapTensor k).IsEigenvector
      (((k - 1).factorial : ℝ) * (d : ℝ) * μ) (Hypermatrix.kroneckerVec u (1 : W → ℝ)) := by
  have h1_ne : (1 : W → ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨w₀⟩ := ‹Nonempty W›; simpa using congrFun h0 w₀
  refine ⟨Hypermatrix.kroneckerVec_ne_zero hu.1 h1_ne, ?_⟩
  rw [lapTensor_directProd_decomp hk, Hypermatrix.contract_smul_left, Hypermatrix.contract_add,
    Hypermatrix.contract_add, Hypermatrix.contract_sub, Hypermatrix.contract_smul_left,
    contract_kronecker_vec, contract_kronecker_vec, contract_kronecker_vec, contract_kronecker_vec,
    contract_lapTensor_one_of_isRegularOfDegree hk hHReg,
    contract_degTensor_one_of_isRegularOfDegree hk hHReg,
    contract_adjTensor_one_of_isRegularOfDegree hk hHReg]
  funext p
  have hlap_p : Hypermatrix.contract (G.toHypergraph.degTensor k) u p.1 -
      Hypermatrix.contract (G.toHypergraph.adjTensor k) u p.1 =
      μ * u p.1 ^ (k - 1) := by
    have hp := congrFun hu.2 p.1
    rw [Hypergraph.lapTensor_def, Hypermatrix.contract_sub, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Hypermatrix.powVec_apply] at hp
    exact hp
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
    Hypermatrix.kroneckerVec_apply, Hypermatrix.powVec_apply, Pi.one_apply, mul_one,
    mul_zero]
  calc ((k - 1).factorial : ℝ) *
        (0 - 2 * (Hypermatrix.contract (G.toHypergraph.adjTensor k) u p.1 * (d : ℝ)) +
          Hypermatrix.contract (G.toHypergraph.adjTensor k) u p.1 * (d : ℝ) +
          Hypermatrix.contract (G.toHypergraph.degTensor k) u p.1 * (d : ℝ))
      = ((k - 1).factorial : ℝ) * (d : ℝ) *
          (Hypermatrix.contract (G.toHypergraph.degTensor k) u p.1 -
            Hypermatrix.contract (G.toHypergraph.adjTensor k) u p.1) := by ring
    _ = ((k - 1).factorial : ℝ) * (d : ℝ) * (μ * u p.1 ^ (k - 1)) := by rw [hlap_p]
    _ = ((k - 1).factorial : ℝ) * (d : ℝ) * μ * u p.1 ^ (k - 1) := by ring

/-- **Laplacian spectral-radius eigenpair of a direct product with a regular hypergraph**: for
`1 ≤ k`, if `u` is an eigenvector of `G.toHypergraph.lapTensor k` corresponding to
`G.toHypergraph.lapSpectralRadius k` and `H` is a `d`-regular `k`-uniform hypergraph on a nonempty
finite vertex type `W`, then `(k - 1)! * d * ρ(ℒ(G))` is an eigenvalue of
`(directProd G H).toHypergraph.lapTensor k` with eigenvector `kroneckerVec u 1`. -/
theorem isEigenvector_lapTensor_directProd [Fintype V] [Fintype W] [Nonempty W]
    (hk : 1 ≤ k) {u : V → ℝ} {G : TauCeti.UniformHypergraph k V}
    (hu : (G.toHypergraph.lapTensor k).IsEigenvector (G.toHypergraph.lapSpectralRadius k) u)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W}
    (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    ((directProd G H).toHypergraph.lapTensor k).IsEigenvalue
        (((k - 1).factorial : ℝ) * (d : ℝ) * G.toHypergraph.lapSpectralRadius k) ∧
      ((directProd G H).toHypergraph.lapTensor k).IsEigenvector
        (((k - 1).factorial : ℝ) * (d : ℝ) * G.toHypergraph.lapSpectralRadius k)
        (Hypermatrix.kroneckerVec u (1 : W → ℝ)) := by
  have heig := isEigenvector_lapTensor_directProd_of_isEigenvector hk hu hHReg
  exact ⟨heig.isEigenvalue, heig⟩

end DirectProductLaplacian

/-! ### 3. $\mathcal{A}_{\alpha}$-Spectral Radius of Direct Products -/

section DirectProductAlphaSpectrum

variable {k : ℕ} {V W : Type*}

/-- **$\mathcal{A}_{\alpha}$-tensor eigenpair transfer to direct products**: for `1 ≤ k`, if `u` is
an eigenvector of `alphaTensor α G` with eigenvalue `μ` and `H` is a `d`-regular `k`-uniform
hypergraph on a nonempty finite vertex type `W`, then `kroneckerVec u 1` is an eigenvector of
`alphaTensor α (directProd G H)` with eigenvalue `(k - 1)! * d * μ`. -/
theorem isEigenvector_alphaTensor_directProd_of_isEigenvector [Fintype V] [Fintype W] [Nonempty W]
    (hk : 1 ≤ k) {α μ : ℝ} {u : V → ℝ} {G : TauCeti.UniformHypergraph k V}
    (hu : (alphaTensor α G).IsEigenvector μ u)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W}
    (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    (alphaTensor α (directProd G H)).IsEigenvector
      (((k - 1).factorial : ℝ) * (d : ℝ) * μ) (Hypermatrix.kroneckerVec u (1 : W → ℝ)) := by
  have h1_ne : (1 : W → ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨w₀⟩ := ‹Nonempty W›; simpa using congrFun h0 w₀
  refine ⟨Hypermatrix.kroneckerVec_ne_zero hu.1 h1_ne, ?_⟩
  rw [alphaTensor_directProd_decomp hk, Hypermatrix.contract_smul_left, Hypermatrix.contract_sub,
    Hypermatrix.contract_add, Hypermatrix.contract_smul_left, Hypermatrix.contract_smul_left,
    contract_kronecker_vec, contract_kronecker_vec, contract_kronecker_vec,
    contract_degTensor_one_of_isRegularOfDegree hk hHReg,
    contract_adjTensor_one_of_isRegularOfDegree hk hHReg, hu.2]
  funext p
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    Hypermatrix.kroneckerVec_apply, Hypermatrix.powVec_apply, Pi.one_apply, mul_one]
  ring

private lemma mem_posOrthant_of_isEigenvector_alphaSpectralRadius [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected)
    {u : V → ℝ} (hu_nonneg : u ∈ Hypermatrix.nonnegOrthant V)
    (hu_eig : (alphaTensor α G).IsEigenvector (alphaSpectralRadius α G) u) :
    u ∈ Hypermatrix.posOrthant V := by
  have ⟨i₀, hi₀⟩ : ∃ i : V, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_eig.1 (funext hall)
  set S : ℝ := ∑ i : V, u i ^ k
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (pow_pos (lt_of_le_of_ne (hu_nonneg i₀) hi₀.symm) k)
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg (hu_nonneg j) k) (Finset.mem_univ i₀))
  set c : ℝ := S ^ (-(1 : ℝ) / (k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hS_pos _
  have hcu_sph : c • u ∈ Hypermatrix.unitSphereNonneg k V := by
    refine ⟨fun i ↦ mul_nonneg hc_pos.le (hu_nonneg i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
      inv_mul_cancel₀ hS_pos.ne']
  have hSym := isSymmetric_alphaTensor α G
  have hNonneg := isNonneg_alphaTensor hα₀ hα₁.le G
  have hIrr := isWeaklyIrreducible_alphaTensor hk hα₀ hα₁ hGC
  have hcu_eig : (alphaTensor α G).IsEigenvector (alphaTensor α G).spectralRadius (c • u) := by
    rw [← alphaSpectralRadius_def]
    exact hu_eig.smul (by omega) hc_pos.ne'
  have hcu_eq : c • u = Hypermatrix.principalEigenvector hk (alphaTensor α G) :=
    Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
      hk hSym hNonneg hIrr hcu_sph hcu_eig
  have hp_pos := Hypermatrix.principalEigenvector_mem_posOrthant hk hNonneg hIrr
  intro i
  have hci : 0 < c * u i := by
    have hp_i : 0 < Hypermatrix.principalEigenvector hk (alphaTensor α G) i := hp_pos i
    rw [← hcu_eq, Pi.smul_apply, smul_eq_mul] at hp_i
    exact hp_i
  simpa [inv_mul_cancel_left₀ hc_pos.ne'] using mul_pos (inv_pos.mpr hc_pos) hci

/-- **$\mathcal{A}_{\alpha}$-spectral radius of a direct product with a regular hypergraph**: for
`2 ≤ k` and `0 ≤ α < 1`, if `G` is a connected `k`-uniform hypergraph with nonnegative Perron
eigenvector `u` for `alphaSpectralRadius α G` and `H` is a `d`-regular `k`-uniform hypergraph on a
nonempty finite vertex type `W`, then `ρ_α(G × H) = (k - 1)! * d * ρ_α(G)` with eigenvector
`kroneckerVec u 1`. -/
theorem alphaSpectralRadius_directProd [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected)
    {u : V → ℝ} (hu_nonneg : u ∈ Hypermatrix.nonnegOrthant V)
    (hu_eig : (alphaTensor α G).IsEigenvector (alphaSpectralRadius α G) u)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W}
    (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    alphaSpectralRadius α (directProd G H) =
        ((k - 1).factorial : ℝ) * (d : ℝ) * alphaSpectralRadius α G ∧
      (alphaTensor α (directProd G H)).IsEigenvector
        (((k - 1).factorial : ℝ) * (d : ℝ) * alphaSpectralRadius α G)
        (Hypermatrix.kroneckerVec u (1 : W → ℝ)) := by
  have hu_pos := mem_posOrthant_of_isEigenvector_alphaSpectralRadius hk hα₀ hα₁ hGC hu_nonneg hu_eig
  have hkron_pos : Hypermatrix.kroneckerVec u (1 : W → ℝ) ∈ Hypermatrix.posOrthant (V × W) :=
    Hypermatrix.kroneckerVec_mem_posOrthant hu_pos (fun _ ↦ one_pos)
  have heig := isEigenvector_alphaTensor_directProd_of_isEigenvector (by omega) hu_eig hHReg
  have hrad : alphaSpectralRadius α (directProd G H) =
      ((k - 1).factorial : ℝ) * (d : ℝ) * alphaSpectralRadius α G := by
    rw [alphaSpectralRadius_def]
    exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk
      (isSymmetric_alphaTensor α (directProd G H))
      (isNonneg_alphaTensor hα₀ hα₁.le (directProd G H)) hkron_pos heig).symm
  exact ⟨hrad, heig⟩

/-- **Combined connectivity and $\mathcal{A}_{\alpha}$-spectral radius of a direct product**: for
`3 ≤ k` and `0 ≤ α < 1`, if `G` and `H` are connected `k`-uniform hypergraphs with nonempty edge
sets, `u` is a nonnegative Perron eigenvector of `G` for `alphaSpectralRadius α G`, and `H` is
`d`-regular, then `directProd G H` is connected and has $\mathcal{A}_{\alpha}$-spectral radius
`(k - 1)! * d * ρ_α(G)` with eigenvector `kroneckerVec u 1`. -/
theorem alphaSpectralRadius_directProd_of_isConnected [Fintype V] [Fintype W] (hk : 3 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {G : TauCeti.UniformHypergraph k V} (hGe : G.edges.Nonempty)
    (hGC : G.toHypergraph.IsConnected)
    {u : V → ℝ} (hu_nonneg : u ∈ Hypermatrix.nonnegOrthant V)
    (hu_eig : (alphaTensor α G).IsEigenvector (alphaSpectralRadius α G) u)
    {d : ℕ} {H : TauCeti.UniformHypergraph k W} (hHe : H.edges.Nonempty)
    (hHC : H.toHypergraph.IsConnected) (hHReg : H.toHypergraph.IsRegularOfDegree d) :
    (directProd G H).toHypergraph.IsConnected ∧
      alphaSpectralRadius α (directProd G H) =
        ((k - 1).factorial : ℝ) * (d : ℝ) * alphaSpectralRadius α G ∧
      (alphaTensor α (directProd G H)).IsEigenvector
        (((k - 1).factorial : ℝ) * (d : ℝ) * alphaSpectralRadius α G)
        (Hypermatrix.kroneckerVec u (1 : W → ℝ)) := by
  have : Nonempty V := by
    obtain ⟨v₀, _⟩ := ((Hypergraph.isConnected_def _).mp hGC).1; exact ⟨v₀⟩
  have : Nonempty W := by
    obtain ⟨w₀, _⟩ := ((Hypergraph.isConnected_def _).mp hHC).1; exact ⟨w₀⟩
  exact ⟨isConnected_directProd hk hGe hHe hGC hHC,
    alphaSpectralRadius_directProd (by omega) hα₀ hα₁ hGC hu_nonneg hu_eig hHReg⟩

/-- **$\mathcal{A}_{\alpha}$-spectral radius of $G \times K_k^k$**: for `2 ≤ k` and `0 ≤ α < 1`, if
`G` is a connected `k`-uniform hypergraph on a nonempty finite vertex type `V`, then
`ρ_α(G × K_k^k) = (k - 1)! * ρ_α(G)`. -/
theorem alphaSpectralRadius_directProd_complete_fin [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) :
    alphaSpectralRadius α (directProd G (TauCeti.UniformHypergraph.complete k (Fin k))) =
      ((k - 1).factorial : ℝ) * alphaSpectralRadius α G := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  set u := Hypermatrix.principalEigenvector hk (alphaTensor α G)
  have hu_nonneg : u ∈ Hypermatrix.nonnegOrthant V :=
    (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (alphaTensor α G)).1
  have hu_eig : (alphaTensor α G).IsEigenvector (alphaSpectralRadius α G) u := by
    rw [alphaSpectralRadius_def]
    exact Hypermatrix.isEigenvector_principalEigenvector hk (isSymmetric_alphaTensor α G)
      (isNonneg_alphaTensor hα₀ hα₁.le G)
  have hrad := (alphaSpectralRadius_directProd hk hα₀ hα₁ hGC hu_nonneg hu_eig
    (isRegularOfDegree_complete_fin (by omega))).1
  simpa using hrad

private lemma spectralRadius_smul_of_nonneg [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {c : ℝ} (hc : 0 ≤ c) {A : Hypermatrix k V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    (c • A).spectralRadius = c * A.spectralRadius := by
  apply le_antisymm
  · rw [Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk (hSym.smul c) (hNonneg.smul hc),
      Hypermatrix.eval_smul_left]
    exact mul_le_mul_of_nonneg_left (Hypermatrix.eval_le_spectralRadius hk hSym hNonneg
      (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (c • A))) hc
  · rw [Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk hSym hNonneg,
      ← Hypermatrix.eval_smul_left]
    exact Hypermatrix.eval_le_spectralRadius hk (hSym.smul c) (hNonneg.smul hc)
      (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk A)

/-- **Adjacency ($\alpha = 0$) spectral radius of a direct product** (without connectivity): for
`2 ≤ k` and arbitrary `k`-uniform hypergraphs `G` and `H` on nonempty finite vertex types,
`ρ_0(G × H) = (k - 1)! * ρ_0(G) * ρ_0(H)`. -/
theorem alphaSpectralRadius_zero_directProd [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    alphaSpectralRadius 0 (directProd G H) =
      ((k - 1).factorial : ℝ) * alphaSpectralRadius 0 G * alphaSpectralRadius 0 H := by
  rw [alphaSpectralRadius_def, alphaTensor_zero, adjTensor_directProd,
    spectralRadius_smul_of_nonneg hk (Nat.cast_nonneg _)
      ((G.toHypergraph.isSymmetric_adjTensor k).kronecker (H.toHypergraph.isSymmetric_adjTensor k))
      ((G.toHypergraph.isNonneg_adjTensor k).kronecker (H.toHypergraph.isNonneg_adjTensor k)),
    Hypermatrix.spectralRadius_kronecker hk
      (G.toHypergraph.isSymmetric_adjTensor k) (G.toHypergraph.isNonneg_adjTensor k)
      (H.toHypergraph.isSymmetric_adjTensor k) (H.toHypergraph.isNonneg_adjTensor k),
    alphaSpectralRadius_def, alphaTensor_zero, alphaSpectralRadius_def, alphaTensor_zero,
    mul_assoc]

/-- **Adjacency ($\alpha = 0$) spectral radius of $G \times K_k^k$** (Shao; Kang–Liu–Shan) without
connectivity: for `2 ≤ k` and any `k`-uniform hypergraph `G` on a nonempty finite vertex type `V`,
`ρ_0(G × K_k^k) = (k - 1)! * ρ_0(G)`. -/
theorem alphaSpectralRadius_zero_directProd_complete_fin [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    alphaSpectralRadius 0 (directProd G (TauCeti.UniformHypergraph.complete k (Fin k))) =
      ((k - 1).factorial : ℝ) * alphaSpectralRadius 0 G := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rw [alphaSpectralRadius_zero_directProd hk G (TauCeti.UniformHypergraph.complete k (Fin k)),
    alphaSpectralRadius_eq_of_isRegularOfDegree hk le_rfl zero_le_one
      (isRegularOfDegree_complete_fin (by omega))]
  simp

end DirectProductAlphaSpectrum

/-! ### 4. Vertex-Disjoint Double Copy $G^* = G \cup G'$ on $V \oplus V$ -/

section DoubleCopy

variable {k : ℕ} {V : Type*}

/-- The vertex-disjoint double copy `G^* = G ∪ G'` of a `k`-uniform hypergraph `G` on `V ⊕ V`,
formed by placing one copy of `G` on `Sum.inl '' V` and an isomorphic disjoint copy on
`Sum.inr '' V`. -/
noncomputable def doubleCopy (G : TauCeti.UniformHypergraph k V) :
    TauCeti.UniformHypergraph k (V ⊕ V) where
  edges := by
    classical exact
      G.edges.map ⟨Finset.map Function.Embedding.inl,
        Finset.map_injective Function.Embedding.inl⟩ ∪
      G.edges.map ⟨Finset.map Function.Embedding.inr,
        Finset.map_injective Function.Embedding.inr⟩
  edge_card f hf := by
    classical
    rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · rcases Finset.mem_map.mp hf₁ with ⟨e, he, rfl⟩
      simp [G.edge_card e he]
    · rcases Finset.mem_map.mp hf₂ with ⟨e, he, rfl⟩
      simp [G.edge_card e he]

lemma doubleCopy_def (G : TauCeti.UniformHypergraph k V) :
    doubleCopy G =
      ⟨by classical exact
          G.edges.map ⟨Finset.map Function.Embedding.inl,
            Finset.map_injective Function.Embedding.inl⟩ ∪
          G.edges.map ⟨Finset.map Function.Embedding.inr,
            Finset.map_injective Function.Embedding.inr⟩,
       fun f hf ↦ by
         classical
         rcases Finset.mem_union.mp hf with hf₁ | hf₂
         · rcases Finset.mem_map.mp hf₁ with ⟨e, he, rfl⟩
           simp [G.edge_card e he]
         · rcases Finset.mem_map.mp hf₂ with ⟨e, he, rfl⟩
           simp [G.edge_card e he]⟩ := rfl

/-- Membership characterization for hyperedges of `doubleCopy G`. -/
@[simp, grind =]
theorem mem_doubleCopy_edges_iff {G : TauCeti.UniformHypergraph k V} {f : Finset (V ⊕ V)} :
    f ∈ (doubleCopy G).edges ↔
      (∃ e ∈ G.edges, e.map Function.Embedding.inl = f) ∨
        (∃ e ∈ G.edges, e.map Function.Embedding.inr = f) := by
  classical simp [doubleCopy_def]

private lemma disjoint_doubleCopy_halves (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    Disjoint
      (G.edges.map ⟨Finset.map Function.Embedding.inl,
        Finset.map_injective Function.Embedding.inl⟩)
      (G.edges.map ⟨Finset.map Function.Embedding.inr,
        Finset.map_injective Function.Embedding.inr⟩) := by
  refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
  rcases Finset.mem_map.mp hf₁ with ⟨e₁, he₁, rfl⟩
  rcases Finset.mem_map.mp hf₂ with ⟨e₂, _, hEq⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e₁ he₁]; omega)
  have hEq' : e₂.map Function.Embedding.inr = e₁.map Function.Embedding.inl := hEq
  have hmem : Sum.inl v ∈ e₂.map Function.Embedding.inr :=
    hEq'.symm ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
  rcases Finset.mem_map.mp hmem with ⟨_, _, hw⟩
  exact Sum.inl_ne_inr hw.symm

/-- For `1 ≤ k`, `doubleCopy G` has exactly `2 * #G.edges` hyperedges. -/
theorem card_doubleCopy_edges (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    #(doubleCopy G).edges = 2 * #G.edges := by
  classical
  have hunion : (doubleCopy G).edges =
      G.edges.map ⟨Finset.map Function.Embedding.inl,
        Finset.map_injective Function.Embedding.inl⟩ ∪
      G.edges.map ⟨Finset.map Function.Embedding.inr,
        Finset.map_injective Function.Embedding.inr⟩ := by
    ext f; simp [mem_doubleCopy_edges_iff]
  rw [hunion, Finset.card_union_of_disjoint (disjoint_doubleCopy_halves hk G),
    Finset.card_map, Finset.card_map, two_mul]

/-- Every left-copy vertex `Sum.inl v` in `doubleCopy G` has the same degree as `v` in `G`. -/
@[simp]
theorem degree_doubleCopy_inl [Finite V] (G : TauCeti.UniformHypergraph k V) (v : V) :
    (doubleCopy G).toHypergraph.degree (Sum.inl v) = G.toHypergraph.degree v := by
  cases nonempty_fintype V
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun (e : Finset V) _ ↦ e.map Function.Embedding.inl)
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heG, hve⟩
      exact Finset.mem_filter.mpr
        ⟨mem_doubleCopy_edges_iff.mpr (Or.inl ⟨e, heG, rfl⟩),
         Finset.mem_map.mpr ⟨v, hve, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inl h)
    (fun f hf ↦ by
      rcases Finset.mem_filter.mp hf with ⟨hfd, hvf⟩
      rcases mem_doubleCopy_edges_iff.mp hfd with ⟨e, heG, rfl⟩ | ⟨e, _, rfl⟩
      · rcases Finset.mem_map.mp hvf with ⟨u, hue, huv⟩
        cases huv
        exact ⟨e, Finset.mem_filter.mpr ⟨heG, hue⟩, rfl⟩
      · rcases Finset.mem_map.mp hvf with ⟨_, _, hcontra⟩
        exact (Sum.inl_ne_inr hcontra.symm).elim)

/-- Every right-copy vertex `Sum.inr v` in `doubleCopy G` has the same degree as `v` in `G`. -/
@[simp]
theorem degree_doubleCopy_inr [Finite V] (G : TauCeti.UniformHypergraph k V) (v : V) :
    (doubleCopy G).toHypergraph.degree (Sum.inr v) = G.toHypergraph.degree v := by
  cases nonempty_fintype V
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun (e : Finset V) _ ↦ e.map Function.Embedding.inr)
    (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heG, hve⟩
      exact Finset.mem_filter.mpr
        ⟨mem_doubleCopy_edges_iff.mpr (Or.inr ⟨e, heG, rfl⟩),
         Finset.mem_map.mpr ⟨v, hve, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective Function.Embedding.inr h)
    (fun f hf ↦ by
      rcases Finset.mem_filter.mp hf with ⟨hfd, hvf⟩
      rcases mem_doubleCopy_edges_iff.mp hfd with ⟨e, _, rfl⟩ | ⟨e, heG, rfl⟩
      · rcases Finset.mem_map.mp hvf with ⟨_, _, hcontra⟩
        exact (Sum.inl_ne_inr hcontra).elim
      · rcases Finset.mem_map.mp hvf with ⟨u, hue, huv⟩
        cases huv
        exact ⟨e, Finset.mem_filter.mpr ⟨heG, hue⟩, rfl⟩)

/-- No left-copy vertex `Sum.inl u` is adjacent in `doubleCopy G` to a right-copy vertex
`Sum.inr v`. -/
theorem not_adj_doubleCopy_inl_inr (G : TauCeti.UniformHypergraph k V) (u v : V) :
    ¬ (doubleCopy G).toHypergraph.Adj (Sum.inl u) (Sum.inr v) := by
  rintro ⟨f', hf', huf', hvf'⟩
  rcases (doubleCopy G).toHypergraph_edgeSet ▸ hf' with ⟨f, hf, rfl⟩
  rcases mem_doubleCopy_edges_iff.mp hf with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
  · rcases Finset.mem_map.mp hvf' with ⟨_, _, hcontra⟩
    exact Sum.inl_ne_inr hcontra
  · rcases Finset.mem_map.mp huf' with ⟨_, _, hcontra⟩
    exact Sum.inl_ne_inr hcontra.symm

/-- Every cross-component pair `{Sum.inl u, Sum.inr v}` is a strong independent set in
`doubleCopy G`. -/
theorem isStrongIndepSet_doubleCopy_pair [DecidableEq V] (G : TauCeti.UniformHypergraph k V)
    (u v : V) :
    IsStrongIndepSet (doubleCopy G) {Sum.inl u, Sum.inr v} :=
  (isStrongIndepSet_pair_iff_not_adj Sum.inl_ne_inr).mpr (not_adj_doubleCopy_inl_inr G u v)

/-- For `1 ≤ k`, the homogeneous polynomial form of `alphaTensor α (doubleCopy G)` splits additively
across the two copies `z ∘ Sum.inl` and `z ∘ Sum.inr`. -/
theorem eval_alphaTensor_doubleCopy [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (z : V ⊕ V → ℝ) :
    Hypermatrix.eval (alphaTensor α (doubleCopy G)) z =
      Hypermatrix.eval (alphaTensor α G) (z ∘ Sum.inl) +
        Hypermatrix.eval (alphaTensor α G) (z ∘ Sum.inr) := by
  classical
  rw [eval_alphaTensor hk, eval_alphaTensor hk, eval_alphaTensor hk, Fintype.sum_sum_type]
  simp_rw [degree_doubleCopy_inl, degree_doubleCopy_inr, Function.comp_apply]
  let embL : Finset V ↪ Finset (V ⊕ V) :=
    ⟨Finset.map Function.Embedding.inl, Finset.map_injective Function.Embedding.inl⟩
  let embR : Finset V ↪ Finset (V ⊕ V) :=
    ⟨Finset.map Function.Embedding.inr, Finset.map_injective Function.Embedding.inr⟩
  have hunion : (doubleCopy G).edges = G.edges.map embL ∪ G.edges.map embR := by
    ext f; simp [mem_doubleCopy_edges_iff, embL, embR]
  have hedges : (∑ f ∈ (doubleCopy G).edges, ∏ w ∈ f, z w) =
      (∑ e ∈ G.edges, ∏ v ∈ e, z (Sum.inl v)) +
        ∑ e ∈ G.edges, ∏ v ∈ e, z (Sum.inr v) := by
    rw [hunion, Finset.sum_union (disjoint_doubleCopy_halves hk G),
      Finset.sum_map, Finset.sum_map]
    simp [Finset.prod_map]
  rw [hedges]
  ring

/-- **Invariance of the $\mathcal{A}_{\alpha}$-spectral radius under disjoint double copy**: for
`2 ≤ k` and `0 ≤ α ≤ 1`, `ρ_α(doubleCopy G) = ρ_α(G)` for every `k`-uniform hypergraph `G` on a
nonempty finite vertex type `V`. -/
theorem alphaSpectralRadius_doubleCopy [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) :
    alphaSpectralRadius α (doubleCopy G) = alphaSpectralRadius α G := by
  have hSymG := isSymmetric_alphaTensor α G
  have hNonnegG := isNonneg_alphaTensor hα₀ hα₁ G
  have hSymD := isSymmetric_alphaTensor α (doubleCopy G)
  have hNonnegD := isNonneg_alphaTensor hα₀ hα₁ (doubleCopy G)
  apply le_antisymm
  · set z := Hypermatrix.principalEigenvector hk (alphaTensor α (doubleCopy G))
    have hz := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk
      (alphaTensor α (doubleCopy G))
    rw [alphaSpectralRadius_def,
      Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk hSymD hNonnegD,
      eval_alphaTensor_doubleCopy (by omega)]
    have h₁ := Hypermatrix.eval_le_spectralRadius_mul_sum_pow hk hSymG hNonnegG
      (y := z ∘ Sum.inl) (fun i ↦ hz.1 (Sum.inl i))
    have h₂ := Hypermatrix.eval_le_spectralRadius_mul_sum_pow hk hSymG hNonnegG
      (y := z ∘ Sum.inr) (fun i ↦ hz.1 (Sum.inr i))
    have hsum : (∑ i : V, z (Sum.inl i) ^ k) + ∑ i : V, z (Sum.inr i) ^ k = 1 := by
      simpa [Fintype.sum_sum_type] using (hz.2 : ∑ w : V ⊕ V, z w ^ k = 1)
    rw [alphaSpectralRadius_def]
    calc Hypermatrix.eval (alphaTensor α G) (z ∘ Sum.inl) +
          Hypermatrix.eval (alphaTensor α G) (z ∘ Sum.inr)
        ≤ (alphaTensor α G).spectralRadius * (∑ i : V, z (Sum.inl i) ^ k) +
            (alphaTensor α G).spectralRadius * ∑ i : V, z (Sum.inr i) ^ k := add_le_add h₁ h₂
      _ = (alphaTensor α G).spectralRadius *
            ((∑ i : V, z (Sum.inl i) ^ k) + ∑ i : V, z (Sum.inr i) ^ k) := (mul_add _ _ _).symm
      _ = (alphaTensor α G).spectralRadius := by rw [hsum, mul_one]
  · set u := Hypermatrix.principalEigenvector hk (alphaTensor α G)
    have hu := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (alphaTensor α G)
    let z : V ⊕ V → ℝ := Sum.elim u 0
    have hz : z ∈ Hypermatrix.unitSphereNonneg k (V ⊕ V) := by
      refine ⟨fun w ↦ by cases w with | inl i => exact hu.1 i | inr _ => exact le_rfl, ?_⟩
      have hu2 : ∑ i : V, u i ^ k = 1 := hu.2
      rw [Fintype.sum_sum_type]
      simp [z, zero_pow (by omega : k ≠ 0), hu2]
    have heval : Hypermatrix.eval (alphaTensor α (doubleCopy G)) z = alphaSpectralRadius α G := by
      rw [eval_alphaTensor_doubleCopy (by omega)]
      have hinl : z ∘ Sum.inl = u := rfl
      have hinr : z ∘ Sum.inr = 0 := rfl
      rw [hinl, hinr, Hypermatrix.eval_zero_right (by omega), add_zero, alphaSpectralRadius_def,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk hSymG hNonnegG]
    rw [← heval]
    exact eval_le_alphaSpectralRadius hk hα₀ hα₁ (doubleCopy G) hz

end DoubleCopy

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section NonVacuityWitnesses

/-- **Sharpness of `3 ≤ k` in `isConnected_directProd`**: for `k = 2`, the complete graph
`K_2^2 = complete 2 (Fin 2)` has a nonempty edge set and is connected, whereas the direct product
`K_2^2 × K_2^2` splits into two disjoint matching edges and is disconnected. -/
theorem not_isConnected_directProd_complete_two :
    (TauCeti.UniformHypergraph.complete 2 (Fin 2)).edges.Nonempty ∧
      (TauCeti.UniformHypergraph.complete 2 (Fin 2)).toHypergraph.IsConnected ∧
      ¬ (directProd (TauCeti.UniformHypergraph.complete 2 (Fin 2))
          (TauCeti.UniformHypergraph.complete 2 (Fin 2))).toHypergraph.IsConnected := by
  let K2 := TauCeti.UniformHypergraph.complete 2 (Fin 2)
  refine ⟨Finset.card_pos.mp (by simp), isConnected_complete_fin (by decide), ?_⟩
  intro hConn
  have hreach := ((Hypergraph.isConnected_def _).mp hConn).2
    (u := ((0 : Fin 2), (0 : Fin 2))) (v := ((0 : Fin 2), (1 : Fin 2))) (by simp) (by simp)
  have hparity : ∀ {p q : Fin 2 × Fin 2},
      Relation.ReflTransGen (directProd K2 K2).toHypergraph.Adj p q →
      p.1 = p.2 → q.1 = q.2 := by
    intro p q hrel hp
    induction hrel with
    | refl => exact hp
    | @tail x y _ hadj ih =>
      by_cases hxy : x = y
      · exact hxy ▸ ih
      · have hpAdj : (directProd K2 K2).toHypergraph.primalGraph.Adj x y :=
          Hypergraph.primalGraph_adj.mpr ⟨hxy, hadj⟩
        rcases (primalGraph_directProd_adj_iff (by decide : 2 ≤ 2) K2 K2 x y).mp hpAdj with
          ⟨hadj₁, hadj₂⟩
        have hne₁ : x.1 ≠ y.1 := (Hypergraph.primalGraph_adj.mp hadj₁).1
        have hne₂ : x.2 ≠ y.2 := (Hypergraph.primalGraph_adj.mp hadj₂).1
        exact Fin.ext (by omega)
  exact (by decide : (0 : Fin 2) ≠ 1) (hparity hreach.2.2 rfl)

/-- Joint intended-domain non-vacuity witness on the connected non-regular `3`-uniform hypergraph
`tightTwoEdgeWitness` on `Fin 4` and `K_3^3 = complete 3 (Fin 3)`. -/
theorem directProd_tightTwoEdgeWitness_complete_three :
    #(directProd tightTwoEdgeWitness
        (TauCeti.UniformHypergraph.complete 3 (Fin 3))).edges = 12 ∧
      (directProd tightTwoEdgeWitness
        (TauCeti.UniformHypergraph.complete 3 (Fin 3))).toHypergraph.IsConnected ∧
      alphaSpectralRadius (1 / 2)
        (directProd tightTwoEdgeWitness (TauCeti.UniformHypergraph.complete 3 (Fin 3))) =
        2 * alphaSpectralRadius (1 / 2) tightTwoEdgeWitness := by
  have hGe : tightTwoEdgeWitness.edges.Nonempty := ⟨{0, 1, 2}, by decide⟩
  have hHe : (TauCeti.UniformHypergraph.complete 3 (Fin 3)).edges.Nonempty :=
    Finset.card_pos.mp (by simp)
  have hGC : tightTwoEdgeWitness.toHypergraph.IsConnected := tightTwoEdgeWitness_properties.1
  have hHC : (TauCeti.UniformHypergraph.complete 3 (Fin 3)).toHypergraph.IsConnected :=
    isConnected_complete_fin (by decide)
  refine ⟨?_, isConnected_directProd (by decide) hGe hHe hGC hHC, ?_⟩
  · have hc : #tightTwoEdgeWitness.edges = 2 := by decide
    rw [card_directProd_edges, hc, card_edges_complete_fin]
    decide
  · simpa [Nat.factorial] using
      alphaSpectralRadius_directProd_complete_fin (by decide : 2 ≤ 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hGC

end NonVacuityWitnesses

end Papers.arxiv_2109_03507
