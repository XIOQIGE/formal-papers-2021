module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_09842.Bold
public import Papers.arxiv_2109_09842.Connective

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Bold Path Homology Comparisons, Contractibility, and Allowed Regular Modules

This module formalizes the singleton-endpoint comparison of Example 3.8 (``) and the
homological and allowed-regular-module parts of Example 3.9 (``, ``)
of `arXiv:2109.09842v1` under standard Lean axioms:

1. Natural coincidence $H_*^{\mathbf{c}}(G; R) \cong H_*^{\mathbf{b}}(G; R)$ on singleton-endpoint
   directed hypergraphs and non-isolated loopless digraphs;
2. One-step cylinder contractibility of $\mathfrak{B}(\mathrm{example34G})$ onto vertex `2`, giving
   $H_0^{\mathbf{b}}(\mathrm{example34G}; R) \simeq_R R$ and vanishing of
   $H_{n+1}^{\mathbf{b}}(\mathrm{example34G}; R)$ in all positive degrees;
3. The $8$-edge digraph `example39Digraph` of Figure 1 and exact descriptions and dimensions of
   $\mathcal{R}_n^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ for $0 \le n \le 4$
   (`4, 8, 12, 16, 20`, including the two $4$-edge cycle paths $e_{24124}$ and $e_{41241}$).

Companion bases of $\Omega_2$ and $\Omega_{m+3}$, the $9 \times 8$ boundary matrix of
$\partial : \Omega_2 \to \Omega_1$, and all image/kernel ranks of $\partial : \Omega_{n+1} \to
\Omega_n$ ($0 \le n \le 3$) are established in `Papers.arxiv_2109_09842.BoldExampleOmega`.

## Main declarations

- `Papers.arxiv_2109_09842.connectivePathComplex_one_eq_boldPathComplex_of_subsingleton`,
  `Papers.arxiv_2109_09842.firstConnectivePathHomologyIsoBold_of_subsingleton`,
  `Papers.arxiv_2109_09842.firstConnectivePathHomologyIsoBold_naturality`,
  `Papers.arxiv_2109_09842.firstConnectivePathHomologyDigraphEquiv`
- `Papers.arxiv_2109_09842.example39ContractHom`,
  `Papers.arxiv_2109_09842.boldPathComplex_example34G_homotopyEquiv_unit`,
  `Papers.arxiv_2109_09842.boldPathHomology_example34G_zero_equiv`,
  `Papers.arxiv_2109_09842.subsingleton_boldPathHomology_example34G_of_ge_one`,
  `Papers.arxiv_2109_09842.example39_boldPathHomology_real`
- `Papers.arxiv_2109_09842.example39Digraph`,
  `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_succ_iff`,
  `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_one_iff`,
  `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_24124`,
  `Papers.arxiv_2109_09842.mem_boldPathComplex_example34G_41241`,
  `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_zero`,
  `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_one`,
  `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_two`,
  `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_three`,
  `Papers.arxiv_2109_09842.finrank_allowedReg_bold_example34G_four`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Section 3.2, lines 488–592):
  - ``: `connectivePathComplex_one_eq_boldPathComplex_of_subsingleton`,
    `firstConnectivePathHomologyIsoBold_of_subsingleton`,
    `firstConnectivePathHomologyIsoBold_naturality`, `firstConnectivePathHomologyDigraphEquiv`.
  - ``, ``: `example39Digraph`, `mem_boldPathComplex_example34G_24124`,
    `mem_boldPathComplex_example34G_41241`, `finrank_allowedReg_bold_example34G_zero` through
    `finrank_allowedReg_bold_example34G_four`, `omegaSubmodule_bold_example34G_zero_and_one`,
    `example39_boldPathHomology_real`.

## Formalization Notes

- In Example 3.9 (``, lines 539–556), the displayed generator list for
  $\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(G))$ lists `18` paths, omitting the two $4$-edge cycle
  paths $e_{24124}$ (`![1, 3, 0, 1, 3]`, `mem_boldPathComplex_example34G_24124`) and $e_{41241}$
  (`![3, 0, 1, 3, 0]`, `mem_boldPathComplex_example34G_41241`), so
  $\dim_{\mathbb{R}} \mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(G); \mathbb{R}) = 20$
  (`finrank_allowedReg_bold_example34G_four`). Neither path lies in $\Omega_4$, so $\Omega_4$,
  boundary ranks, and homology groups hold as stated.
-/

public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

/-! ## 1. Singleton-Endpoint Comparison Between Connective and Bold Path Homology (``)
-/

section SingletonComparison

/-- When every endpoint set $C \in \mathbf{P}_{01}(G)$ is a subsingleton, the first connective path
complex $\mathfrak{C}^1(G)$ coincides on the nose with the bold path complex $\mathfrak{B}(G)$. -/
theorem connectivePathComplex_one_eq_boldPathComplex_of_subsingleton {V : Type*}
    (G : DirHypergraph V) (hsingle : ∀ C ∈ G.endpointSets, C.Subsingleton) :
    connectivePathComplex 1 G = boldPathComplex G := by
  ext n q
  rw [mem_connectivePathComplex_one_iff, boldPathComplex_paths_of_subsingleton G hsingle n,
    Set.mem_ofPred_eq]
  refine forall_congr' fun k ↦ or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, he, h1, h2⟩
    have he1 : e.1 = {q k.castSucc} :=
      (hsingle e.1 (G.fst_mem_endpointSets he)).eq_singleton_of_mem h1
    have he2 : e.2 = {q k.succ} :=
      (hsingle e.2 (G.snd_mem_endpointSets he)).eq_singleton_of_mem h2
    rwa [← he1, ← he2]
  · intro he
    exact ⟨({q k.castSucc}, {q k.succ}), he, rfl, rfl⟩

/-- Identity-on-vertices path-complex isomorphism $\mathfrak{C}^1(G) \cong \mathfrak{B}(G)$ when all
endpoint sets of `G` are subsingletons. -/
def firstConnectiveIsoBoldPathComplex_of_subsingleton {V : Type*} (G : DirHypergraph V)
    (hsingle : ∀ C ∈ G.endpointSets, C.Subsingleton) :
    (connectivePathComplex 1 G).Iso (boldPathComplex G) where
  hom := PathComplex.Hom.ofLe
    (connectivePathComplex_one_eq_boldPathComplex_of_subsingleton G hsingle).le
  inv := PathComplex.Hom.ofLe
    (connectivePathComplex_one_eq_boldPathComplex_of_subsingleton G hsingle).ge
  inv_comp_hom := PathComplex.Hom.ext rfl
  hom_comp_inv := PathComplex.Hom.ext rfl

/-- Natural `R`-linear isomorphism $H_n^{\mathbf{c}}(G; R) \simeq_R H_n^{\mathbf{b}}(G; R)$ for any
directed hypergraph `G` whose endpoint sets are subsingletons. -/
noncomputable def firstConnectivePathHomologyIsoBold_of_subsingleton (R : Type*) [CommRing R]
    {V : Type*} (G : DirHypergraph V) (hsingle : ∀ C ∈ G.endpointSets, C.Subsingleton) (n : ℕ) :
    firstConnectivePathHomology R G n ≃ₗ[R] boldPathHomology R G n :=
  pathHomologyIso R (firstConnectiveIsoBoldPathComplex_of_subsingleton G hsingle) n

/-- Naturality of `firstConnectivePathHomologyIsoBold_of_subsingleton` with respect to morphisms of
singleton-endpoint directed hypergraphs. -/
theorem firstConnectivePathHomologyIsoBold_naturality (R : Type*) [CommRing R] {V W : Type*}
    {G : DirHypergraph V} {H : DirHypergraph W}
    (hG : ∀ C ∈ G.endpointSets, C.Subsingleton) (hH : ∀ C ∈ H.endpointSets, C.Subsingleton)
    (f : G.Hom H) (n : ℕ) :
    (firstConnectivePathHomologyIsoBold_of_subsingleton R H hH n).toLinearMap.comp
        (pathHomologyMap R (connectivePathComplexMap f) n) =
      (boldPathHomologyMap R f n).comp
        (firstConnectivePathHomologyIsoBold_of_subsingleton R G hG n).toLinearMap := by
  change (pathHomologyMap R (firstConnectiveIsoBoldPathComplex_of_subsingleton H hH).hom n).comp
      (pathHomologyMap R (connectivePathComplexMap f) n) =
    (pathHomologyMap R (boldPathComplexMap f) n).comp
      (pathHomologyMap R (firstConnectiveIsoBoldPathComplex_of_subsingleton G hG).hom n)
  rw [← pathHomologyMap_comp, ← pathHomologyMap_comp]
  exact congrArg (fun φ ↦ pathHomologyMap R φ n) (PathComplex.Hom.ext rfl)

/-- Canonical `R`-linear isomorphism $H_n^{\mathbf{c}}(D; R) \simeq_R H_n^{\mathbf{b}}(D; R)$ for
any loopless digraph `D` without isolated vertices viewed as a directed hypergraph. -/
noncomputable def firstConnectivePathHomologyDigraphEquiv (R : Type*) [CommRing R] {W : Type*}
    (D : Digraph W) (hloop : D.IsLoopless) (hcov : ∀ w : W, ∃ u : W, D.Adj w u ∨ D.Adj u w)
    (n : ℕ) :
    firstConnectivePathHomology R (digraphToDirHypergraph D hloop hcov) n ≃ₗ[R]
      boldPathHomology R (digraphToDirHypergraph D hloop hcov) n :=
  firstConnectivePathHomologyIsoBold_of_subsingleton R (digraphToDirHypergraph D hloop hcov)
    (by rw [digraphToDirHypergraph_endpointSets]; rintro _ ⟨_, rfl⟩; exact subsingleton_singleton) n

end SingletonComparison

/-! ## 2. Cylinder Contractibility of $\mathfrak{B}(\mathrm{example34G})$ and Bold Homology -/

section Contractibility

private lemma example34G_arrows_cases {e : Set (Fin 4) × Set (Fin 4)}
    (he : e ∈ example34G.arrows) :
    e = ({0}, {1}) ∨ e = ({1}, {2, 3}) ∨ e = ({3}, {0}) ∨
    e = ({0}, {1, 2}) ∨ e = ({1}, {2}) ∨ e = ({1}, {3}) := he

/-- Explicit list of endpoint sets $\mathbf{P}_{01}(\mathrm{example34G})$. -/
theorem example34G_endpointSets_eq :
    example34G.endpointSets = {{0}, {1}, {2}, {3}, {1, 2}, {2, 3}} := by
  ext C
  simp only [DirHypergraph.mem_endpointSets_iff, example34G_arrows_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
      rcases h with h | h | h | h | h | h <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨{1}, Or.inl rfl⟩
    · exact Or.inl ⟨{2, 3}, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨{1}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact Or.inl ⟨{0}, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inr ⟨{0}, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inr ⟨{1}, Or.inr (Or.inl rfl)⟩

/-- Any initial prefix of an allowed `m`-path in a path complex `P` is an allowed `k`-path. -/
theorem PathComplex.prefix_mem_paths {V : Type*} (P : PathComplex V) {m k : ℕ} (hk : k ≤ m) :
    ∀ {p : Fin (m + 1) → V}, p ∈ P.paths m →
      (fun i : Fin (k + 1) ↦ p ⟨i.1, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)⟩) ∈
        P.paths k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    intro p hp
    exact hp
  | succ d ih =>
    intro p hp
    have hstep := ih (Nat.le_add_right k d) (P.dropLast_mem hp)
    have hEq : (fun i : Fin (k + 1) ↦
          dropLast p ⟨i.1, lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_add_right k d))⟩) =
        fun i : Fin (k + 1) ↦
          p ⟨i.1, lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_add_right k (d + 1)))⟩ :=
      funext fun i ↦ by rw [dropLast_apply]; rfl
    rwa [hEq] at hstep

private lemma bold_append_const_two {k m : ℕ} (hk : k ≤ m + 1) {p : Fin (k + 1) → Fin 4}
    (hp : IsBoldPath example34G p) :
    IsBoldPath example34G
      (fun j : Fin (m + 2) ↦ if h : j.1 ≤ k then p ⟨j.1, Nat.lt_succ_of_le h⟩ else 2) := by
  by_cases hfull : k = m + 1
  · subst hfull
    have hEq : (fun j : Fin (m + 2) ↦
        if h : j.1 ≤ m + 1 then p ⟨j.1, Nat.lt_succ_of_le h⟩ else 2) = p :=
      funext fun j ↦ by rw [dite_eq_left (Nat.le_of_lt_succ j.isLt)]
    rwa [hEq]
  · rw [isBoldPath_iff_stepIndices] at hp ⊢
    have hk_lt : k < m + 1 := Nat.lt_of_le_of_ne hk hfull
    rcases hp with ⟨C, hC, hpC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩
    · rw [example34G_endpointSets_eq] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
      · refine Or.inr ⟨0, fun _ ↦ ({0}, {1, 2}), fun _ ↦ ⟨k, hk_lt⟩,
          fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
          fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          fun j hj ↦ by rw [dite_eq_left hj]; exact hpC _,
          fun s ↦ Fin.elim0 s,
          fun j hj ↦ by rw [dite_eq_right (by dsimp [Fin.last] at hj; omega)]; simp⟩
      · refine Or.inr ⟨0, fun _ ↦ ({1}, {2, 3}), fun _ ↦ ⟨k, hk_lt⟩,
          fun a b h ↦ by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
          fun _ ↦ Or.inr (Or.inl rfl),
          fun j hj ↦ by rw [dite_eq_left hj]; exact hpC _,
          fun s ↦ Fin.elim0 s,
          fun j hj ↦ by rw [dite_eq_right (by dsimp [Fin.last] at hj; omega)]; simp⟩
      · refine Or.inl ⟨{1, 2}, by rw [example34G_endpointSets_eq]; simp, fun j ↦ ?_⟩
        split_ifs with hj
        · exact Or.inr (hpC _)
        · exact Or.inr rfl
      · refine Or.inl ⟨{2, 3}, by rw [example34G_endpointSets_eq]; simp, fun j ↦ ?_⟩
        split_ifs with hj
        · exact Or.inr (hpC _)
        · exact Or.inl rfl
      · refine Or.inl ⟨{1, 2}, by rw [example34G_endpointSets_eq]; simp, fun j ↦ ?_⟩
        split_ifs with hj
        · exact hpC _
        · exact Or.inr rfl
      · refine Or.inl ⟨{2, 3}, by rw [example34G_endpointSets_eq]; simp, fun j ↦ ?_⟩
        split_ifs with hj
        · exact hpC _
        · exact Or.inl rfl
    · have htr_lt_k : (t (Fin.last r)).1 < k := (t (Fin.last r)).isLt
      rcases example34G_arrows_cases (harr (Fin.last r)) with hlast_eq | hlast_eq | hlast_eq |
          hlast_eq | hlast_eq | hlast_eq
      · let edges' : Fin (r + 1) → Set (Fin 4) × Set (Fin 4) := fun s ↦
          if s = Fin.last r then ({0}, {1, 2}) else edges s
        let t' : Fin (r + 1) → Fin (m + 1) := fun s ↦ ⟨(t s).1, lt_trans (t s).isLt hk_lt⟩
        refine Or.inr ⟨r, edges', t', fun a b hab ↦ htmono hab, fun s ↦ ?_,
          fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp [edges']; split_ifs
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact harr s
        · have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by dsimp [t'] at hj; omega)]
          dsimp [edges']; split_ifs with h0l
          · have : (edges 0).1 = {0} := by rw [h0l, hlast_eq]
            rw [← this]; exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
          · exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
        · have hts : (t s.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
          rw [dite_eq_left (by dsimp [t'] at hj2; omega)]
          have hm := hmid s ⟨j.1, by dsimp [t'] at hj2; omega⟩ hj1 hj2
          have hne_cs : s.castSucc ≠ Fin.last r := Fin.ne_of_lt (Fin.castSucc_lt_last s)
          dsimp [edges']; rw [ite_eq_right hne_cs]
          split_ifs with hsl
          · have : (edges s.succ).1 = {0} := by rw [hsl, hlast_eq]
            exact ⟨hm.1, this ▸ hm.2⟩
          · exact hm
        · dsimp [edges']; rw [ite_eq_left rfl]
          split_ifs with hjk
          · have hl := hlast ⟨j.1, Nat.lt_succ_of_le hjk⟩ hj
            rw [hlast_eq] at hl; exact Or.inl hl
          · exact Or.inr rfl
      · let t' : Fin (r + 1) → Fin (m + 1) := fun s ↦ ⟨(t s).1, lt_trans (t s).isLt hk_lt⟩
        refine Or.inr ⟨r, edges, t', fun a b hab ↦ htmono hab, harr,
          fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
        · have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by dsimp [t'] at hj; omega)]
          exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
        · have hts : (t s.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
          rw [dite_eq_left (by dsimp [t'] at hj2; omega)]
          exact hmid s ⟨j.1, by dsimp [t'] at hj2; omega⟩ hj1 hj2
        · split_ifs with hjk
          · exact hlast ⟨j.1, Nat.lt_succ_of_le hjk⟩ hj
          · rw [hlast_eq]; simp
      · let edges' : Fin (r + 2) → Set (Fin 4) × Set (Fin 4) := fun s ↦
          if h : s.1 < r + 1 then edges ⟨s.1, h⟩ else ({0}, {1, 2})
        let t' : Fin (r + 2) → Fin (m + 1) := fun s ↦
          if h : s.1 < r + 1 then ⟨(t ⟨s.1, h⟩).1, lt_trans (t ⟨s.1, h⟩).isLt hk_lt⟩ else ⟨k, hk_lt⟩
        have ht'_cs (s : Fin (r + 1)) : (t' s.castSucc).1 = (t s).1 := by
          dsimp [t']; rw [dite_eq_left s.isLt]
        have hedges'_cs (s : Fin (r + 1)) : edges' s.castSucc = edges s := by
          dsimp [edges']; rw [ite_eq_left s.isLt]
        refine Or.inr ⟨r + 1, edges', t', ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          dsimp [t']
          split_ifs with ha hb hb
          · exact htmono (Fin.lt_def.mpr hab)
          · exact Fin.lt_def.mpr
              (lt_of_le_of_lt (htmono.monotone (Fin.le_last ⟨a.1, ha⟩)) htr_lt_k)
          · exact absurd (lt_trans (Fin.lt_def.mp hab) hb) ha
          · omega
        · intro s; dsimp [edges']; split_ifs with hs
          · exact harr ⟨s.1, hs⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · intro j hj
          have hj' : j.1 ≤ (t 0).1 := by simpa [t'] using hj
          have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by omega)]
          simpa [edges'] using h0 ⟨j.1, by omega⟩ hj'
        · intro s j hj1 hj2
          rw [ht'_cs s] at hj1
          rw [hedges'_cs s]
          by_cases hs : s.1 < r
          · let s₀ : Fin r := ⟨s.1, hs⟩
            have hs1 : s.1 + 1 < r + 1 := Nat.succ_lt_succ hs
            have hj2' : j.1 ≤ (t s₀.succ).1 := by
              dsimp [t'] at hj2; rw [dite_eq_left hs1] at hj2; exact hj2
            have hts : (t s₀.succ).1 ≤ (t (Fin.last r)).1 :=
              htmono.monotone (Fin.le_last _)
            rw [dite_eq_left (by omega)]
            have hm := hmid s₀ ⟨j.1, by omega⟩ hj1 hj2'
            have he_succ : edges' s.succ = edges s₀.succ := by
              dsimp [edges']; rw [dite_eq_left hs1]; rfl
            rw [he_succ]
            exact hm
          · have hsr : s = Fin.last r := Fin.ext (by dsimp [Fin.last]; have := s.isLt; omega)
            subst hsr
            have hs1 : ¬ r + 1 < r + 1 := lt_irrefl _
            have hj2' : j.1 ≤ k := by
              dsimp [t', Fin.last] at hj2; rw [dite_eq_right hs1] at hj2; exact hj2
            rw [dite_eq_left hj2']
            have hl := hlast ⟨j.1, Nat.lt_succ_of_le hj2'⟩ hj1
            have he_succ : edges' (Fin.last r).succ = ({0}, {1, 2}) := by
              dsimp [edges', Fin.last]; rw [dite_eq_right hs1]
            rw [he_succ]
            refine ⟨hl, ?_⟩
            rw [hlast_eq] at hl
            exact hl
        · intro j hj
          have hlast_not : ¬ r + 1 < r + 1 := lt_irrefl _
          have hj' : k + 1 ≤ j.1 := by
            dsimp [t', Fin.last] at hj; rw [dite_eq_right hlast_not] at hj; exact hj
          rw [dite_eq_right (by omega)]
          dsimp [edges', Fin.last]; rw [dite_eq_right hlast_not]; simp
      · let t' : Fin (r + 1) → Fin (m + 1) := fun s ↦ ⟨(t s).1, lt_trans (t s).isLt hk_lt⟩
        refine Or.inr ⟨r, edges, t', fun a b hab ↦ htmono hab, harr,
          fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
        · have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by dsimp [t'] at hj; omega)]
          exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
        · have hts : (t s.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
          rw [dite_eq_left (by dsimp [t'] at hj2; omega)]
          exact hmid s ⟨j.1, by dsimp [t'] at hj2; omega⟩ hj1 hj2
        · split_ifs with hjk
          · exact hlast ⟨j.1, Nat.lt_succ_of_le hjk⟩ hj
          · rw [hlast_eq]; simp
      · let t' : Fin (r + 1) → Fin (m + 1) := fun s ↦ ⟨(t s).1, lt_trans (t s).isLt hk_lt⟩
        refine Or.inr ⟨r, edges, t', fun a b hab ↦ htmono hab, harr,
          fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
        · have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by dsimp [t'] at hj; omega)]
          exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
        · have hts : (t s.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
          rw [dite_eq_left (by dsimp [t'] at hj2; omega)]
          exact hmid s ⟨j.1, by dsimp [t'] at hj2; omega⟩ hj1 hj2
        · split_ifs with hjk
          · exact hlast ⟨j.1, Nat.lt_succ_of_le hjk⟩ hj
          · rw [hlast_eq]; rfl
      · let edges' : Fin (r + 1) → Set (Fin 4) × Set (Fin 4) := fun s ↦
          if s = Fin.last r then ({1}, {2, 3}) else edges s
        let t' : Fin (r + 1) → Fin (m + 1) := fun s ↦ ⟨(t s).1, lt_trans (t s).isLt hk_lt⟩
        refine Or.inr ⟨r, edges', t', fun a b hab ↦ htmono hab, fun s ↦ ?_,
          fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
        · dsimp [edges']; split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact harr s
        · have hts : (t 0).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.zero_le _)
          rw [dite_eq_left (by dsimp [t'] at hj; omega)]
          dsimp [edges']; split_ifs with h0l
          · have : (edges 0).1 = {1} := by rw [h0l, hlast_eq]
            rw [← this]; exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
          · exact h0 ⟨j.1, by dsimp [t'] at hj; omega⟩ hj
        · have hts : (t s.succ).1 ≤ (t (Fin.last r)).1 := htmono.monotone (Fin.le_last _)
          rw [dite_eq_left (by dsimp [t'] at hj2; omega)]
          have hm := hmid s ⟨j.1, by dsimp [t'] at hj2; omega⟩ hj1 hj2
          have hne_cs : s.castSucc ≠ Fin.last r := Fin.ne_of_lt (Fin.castSucc_lt_last s)
          dsimp [edges']; rw [ite_eq_right hne_cs]
          split_ifs with hsl
          · have : (edges s.succ).1 = {1} := by rw [hsl, hlast_eq]
            exact ⟨hm.1, this ▸ hm.2⟩
          · exact hm
        · dsimp [edges']; rw [ite_eq_left rfl]
          split_ifs with hjk
          · have hl := hlast ⟨j.1, Nat.lt_succ_of_le hjk⟩ hj
            rw [hlast_eq] at hl; exact Or.inr hl
          · exact Or.inl rfl

/-- One-step cylinder contraction $[\mathfrak{B}(\mathrm{example34G})]^{\uparrow} \to
\mathfrak{B}(\mathrm{example34G})$ contracting `example34G` onto vertex `2 : Fin 4`. -/
def example39ContractHom :
    (boldPathComplex example34G).cylinder.Hom (boldPathComplex example34G) where
  mapVerts vt := if vt.2 = 0 then vt.1 else 2
  map_paths {n} {q} hq := by
    cases n with
    | zero => rw [boldPathComplex_paths_zero]; exact mem_univ _
    | succ m =>
      rw [PathComplex.mem_cylinder_paths_succ] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, _, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact hp
      · rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
        exact Or.inl ⟨{1, 2}, by rw [example34G_endpointSets_eq]; simp, fun _ ↦ Or.inr rfl⟩
      · have hpre : IsBoldPath example34G (fun i : Fin (k.1 + 1) ↦ p ⟨i.1, by omega⟩) :=
          (boldPathComplex example34G).prefix_mem_paths (Nat.le_of_lt_succ k.isLt) hp
        have hEq : ((fun vt : Fin 4 × Fin 2 ↦ if vt.2 = 0 then vt.1 else 2) ∘ prismPath k p) =
            fun j : Fin (m + 2) ↦ if h : j.1 ≤ k.1 then p ⟨j.1, by omega⟩ else 2 :=
          funext fun j ↦ by
            simp only [Function.comp_apply]
            by_cases hjk : j.1 ≤ k.1
            · rw [prismPath_apply_le k p hjk, dite_eq_left hjk]; rfl
            · rw [prismPath_apply_gt k p (Nat.lt_of_not_le hjk), dite_eq_right hjk]; simp
        rw [mem_boldPathComplex_paths_iff, hEq]
        exact bold_append_const_two (Nat.le_of_lt k.isLt) hpre

/-- The bold path complex $\mathfrak{B}(\mathrm{example34G})$ is cylinder-homotopy equivalent to
the one-vertex path complex `fullPathComplex Unit`. -/
theorem boldPathComplex_example34G_homotopyEquiv_unit :
    (boldPathComplex example34G).HomotopyEquiv (fullPathComplex Unit) := by
  let f : (boldPathComplex example34G).Hom (fullPathComplex Unit) :=
    ⟨fun _ ↦ (), fun _ ↦ mem_univ _⟩
  let g : (fullPathComplex Unit).Hom (boldPathComplex example34G) :=
    ⟨fun _ ↦ 2, fun {n} {_} _ ↦ by
      rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
      exact Or.inl ⟨{1, 2}, by rw [example34G_endpointSets_eq]; simp, fun _ ↦ Or.inr rfl⟩⟩
  refine ⟨f, g, ?_, (PathComplex.CylinderHomotopic.homotopic ?_).symm⟩
  · have hfg : f.comp g = PathComplex.Hom.id (fullPathComplex Unit) := by ext u
    exact hfg ▸ PathComplex.Homotopic.refl _
  · exact ⟨example39ContractHom, PathComplex.Hom.ext rfl, PathComplex.Hom.ext rfl⟩

/-- Explicit `R`-linear isomorphism $H_0^{\mathbf{b}}(\mathrm{example34G}; R) \simeq_R R$ over any
commutative ring `R`. -/
noncomputable def boldPathHomology_example34G_zero_equiv (R : Type*) [CommRing R] :
    boldPathHomology R example34G 0 ≃ₗ[R] R :=
  (pathHomologyIso_of_homotopyEquiv R boldPathComplex_example34G_homotopyEquiv_unit 0).trans
    (pathHomology_fullPathComplex_unit_zero R)

/-- For every commutative ring `R` and `n : ℕ`,
$H_{n + 1}^{\mathbf{b}}(\mathrm{example34G}; R)$ vanishes. -/
theorem subsingleton_boldPathHomology_example34G_succ (R : Type*) [CommRing R] (n : ℕ) :
    Subsingleton (boldPathHomology R example34G (n + 1)) := by
  have e :=
    pathHomologyIso_of_homotopyEquiv R boldPathComplex_example34G_homotopyEquiv_unit (n + 1)
  have := subsingleton_pathHomology_fullPathComplex_succ R Unit n
  exact e.toEquiv.subsingleton

/-- For every commutative ring `R` and `i ≥ 1`, $H_i^{\mathbf{b}}(\mathrm{example34G}; R)$
vanishes. -/
theorem subsingleton_boldPathHomology_example34G_of_ge_one (R : Type*) [CommRing R]
    {i : ℕ} (hi : 1 ≤ i) : Subsingleton (boldPathHomology R example34G i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact subsingleton_boldPathHomology_example34G_succ R n

/-- All-degree real bold path homology of `example34G`:
$H_0^{\mathbf{b}}(G; \mathbb{R}) \cong \mathbb{R}$ and $H_i^{\mathbf{b}}(G; \mathbb{R}) = 0$ for
all $i \ge 1$ (in particular $i = 1, 2, 3$). -/
theorem example39_boldPathHomology_real :
    Nonempty (boldPathHomology ℝ example34G 0 ≃ₗ[ℝ] ℝ) ∧
    ∀ i : ℕ, 1 ≤ i → Subsingleton (boldPathHomology ℝ example34G i) :=
  ⟨⟨boldPathHomology_example34G_zero_equiv ℝ⟩,
    fun _ hi ↦ subsingleton_boldPathHomology_example34G_of_ge_one ℝ hi⟩

end Contractibility

/-! ## 3. Figure 1 Digraph and Allowed Regular Modules $\mathcal{R}_n^{\mathrm{reg}}$
($0 \le n \le 4$) -/

section AllowedRegularModules

/-- The $8$-edge loopless digraph $H$ on `Fin 4` whose directed edges generate
$\mathcal{R}_1^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}))$:
`0 → 1`, `0 → 2`, `1 → 2`, `1 → 3`, `2 → 1`, `2 → 3`, `3 → 2`, and `3 → 0`. -/
@[expose] def example39Digraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0)

/-- Adjacency characterization for `example39Digraph`. -/
@[simp] theorem example39Digraph_adj_iff (u v : Fin 4) :
    example39Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) :=
  .rfl

/-- Computable decidability of adjacency in `example39Digraph`. -/
instance instDecidableRelExample39DigraphAdj :
    DecidableRel example39Digraph.Adj := fun u v ↦ by
  dsimp [example39Digraph]
  infer_instance

/-- `example39Digraph` is loopless. -/
theorem isLoopless_example39Digraph : example39Digraph.IsLoopless := by
  intro u; fin_cases u <;> simp [example39Digraph]

private lemma orig_subsingleton_example34G {e : Set (Fin 4) × Set (Fin 4)}
    (he : e ∈ example34G.arrows) : e.1.Subsingleton := by
  rcases example34G_arrows_cases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact subsingleton_singleton

private lemma stepIndices_eq_id_of_regular {m r : ℕ} {p : RegPath (Fin 4) (m + 1)}
    {edges : Fin (r + 1) → Set (Fin 4) × Set (Fin 4)} {t : Fin (r + 1) → Fin (m + 1)}
    (htmono : StrictMono t) (harr : ∀ s, edges s ∈ example34G.arrows)
    (h0 : ∀ j : Fin (m + 2), j.1 ≤ (t 0).1 → p.1 j ∈ (edges 0).1)
    (hmid : ∀ (s : Fin r) (j : Fin (m + 2)),
      (t s.castSucc).1 + 1 ≤ j.1 → j.1 ≤ (t s.succ).1 →
      p.1 j ∈ (edges s.castSucc).2 ∧ p.1 j ∈ (edges s.succ).1) :
    ∀ s : Fin (r + 1), (t s).1 = s.1 := by
  have ht0 : (t 0).1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ (t 0).1 := Nat.pos_of_ne_zero hne
    have hp0 := h0 0 (Nat.zero_le _)
    have hp1 := h0 1 hpos
    exact p.2 0 ((orig_subsingleton_example34G (harr 0)) hp0 hp1)
  intro ⟨s, hs⟩
  induction s with
  | zero => exact ht0
  | succ s' ih =>
    let idx : Fin r := ⟨s', Nat.lt_of_succ_lt_succ hs⟩
    have ihs : (t idx.castSucc).1 = s' := ih (Nat.lt_of_succ_lt hs)
    have hidx_succ : idx.succ = ⟨s' + 1, hs⟩ := rfl
    have hlt_fin : t idx.castSucc < t idx.succ :=
      htmono (Fin.lt_def.mpr (Nat.lt_succ_self s'))
    have hlt : s' < (t idx.succ).1 := ihs ▸ Fin.lt_def.mp hlt_fin
    by_contra hne
    have hne' : (t idx.succ).1 ≠ s' + 1 := hne
    have hge : s' + 2 ≤ (t idx.succ).1 := by omega
    have hlt_m : s' + 2 < m + 2 :=
      lt_of_le_of_lt hge (Nat.lt_succ_of_lt (t idx.succ).isLt)
    let j₁ : Fin (m + 2) := ⟨s' + 1, by omega⟩
    let j₂ : Fin (m + 2) := ⟨s' + 2, hlt_m⟩
    have hm1 := (hmid idx j₁ (by rw [ihs]) (by dsimp [j₁]; omega)).2
    have hm2 := (hmid idx j₂ (by rw [ihs]; dsimp [j₂]; omega) hge).2
    have hreg := p.2 ⟨s' + 1, by omega⟩
    exact hreg ((orig_subsingleton_example34G (harr idx.succ)) hm1 hm2)

/-- Decidable characterization of bold regular `(m + 1)`-paths in `example34G`: either all vertices
lie in `{1, 2}` or `{2, 3}`, or a cycle prefix along `0 → 1 → 3 → 0` transitions at step `r` into
`{1, 2}`, `{2, 3}`, or `{0}`. -/
@[expose] def isExample39RegBoldPred {m : ℕ} (p : Fin (m + 2) → Fin 4) : Prop :=
  (∀ i : Fin (m + 2), p i = 1 ∨ p i = 2) ∨
  (∀ i : Fin (m + 2), p i = 2 ∨ p i = 3) ∨
  ∃ r : Fin (m + 1),
    (∀ k : Fin (m + 1), k.1 < r.1 →
      (p k.castSucc = 0 ∧ p k.succ = 1) ∨
      (p k.castSucc = 1 ∧ p k.succ = 3) ∨
      (p k.castSucc = 3 ∧ p k.succ = 0)) ∧
    ((p r.castSucc = 0 ∧ ∀ j : Fin (m + 2), r.1 + 1 ≤ j.1 → p j = 1 ∨ p j = 2) ∨
     (p r.castSucc = 1 ∧ ∀ j : Fin (m + 2), r.1 + 1 ≤ j.1 → p j = 2 ∨ p j = 3) ∨
     (p r.castSucc = 3 ∧ ∀ j : Fin (m + 2), r.1 + 1 ≤ j.1 → p j = 0))

/-- Computable decidability of `isExample39RegBoldPred`. -/
instance instDecidableIsExample39RegBoldPred {m : ℕ} (p : Fin (m + 2) → Fin 4) :
    Decidable (isExample39RegBoldPred p) := by
  dsimp [isExample39RegBoldPred]
  infer_instance

/-- For every regular `(m + 1)`-path `p`, membership in `(boldPathComplex example34G).paths (m + 1)`
coincides with `isExample39RegBoldPred p.1`. -/
theorem mem_boldPathComplex_example34G_succ_iff {m : ℕ} (p : RegPath (Fin 4) (m + 1)) :
    p.1 ∈ (boldPathComplex example34G).paths (m + 1) ↔ isExample39RegBoldPred p.1 := by
  rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
  constructor
  · rintro (⟨C, hC, hpC⟩ | ⟨r, edges, t, htmono, harr, h0, hmid, hlast⟩)
    · rw [example34G_endpointSets_eq] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ((hpC 0).trans (hpC 1).symm) (p.2 0)
      · exact absurd ((hpC 0).trans (hpC 1).symm) (p.2 0)
      · exact absurd ((hpC 0).trans (hpC 1).symm) (p.2 0)
      · exact absurd ((hpC 0).trans (hpC 1).symm) (p.2 0)
      · exact Or.inl hpC
      · exact Or.inr (Or.inl hpC)
    · have htid := stepIndices_eq_id_of_regular htmono harr h0 hmid
      have hr_lt : r < m + 1 := by
        simpa [Fin.val_last, htid (Fin.last r)] using (t (Fin.last r)).isLt
      refine Or.inr (Or.inr ⟨⟨r, hr_lt⟩, ?_, ?_⟩)
      · intro k hk
        change k.1 < r at hk
        let s : Fin r := ⟨k.1, hk⟩
        have h1 : p.1 k.castSucc ∈ (edges s.castSucc).1 := by
          cases hsk : k.1 with
          | zero =>
            have h0eq : k.castSucc = 0 := Fin.ext (by simp [hsk])
            have hs0 : s.castSucc = 0 := Fin.ext (by simp [s, hsk])
            rw [h0eq, hs0]; exact h0 0 (Nat.zero_le _)
          | succ k' =>
            let s_prev : Fin r := ⟨k', by omega⟩
            have hs_eq : s.castSucc = s_prev.succ := Fin.ext (by simp [s, s_prev, hsk])
            rw [hs_eq]
            exact (hmid s_prev k.castSucc
              (by rw [htid]; dsimp [s_prev]; omega)
              (by rw [htid]; dsimp [s_prev]; omega)).2
        have h2 := hmid s k.succ
          (by rw [htid]; dsimp [s]; omega) (by rw [htid]; dsimp [s]; omega)
        rcases example34G_arrows_cases (harr s.castSucc) with he | he | he | he | he | he <;>
          rcases example34G_arrows_cases (harr s.succ) with he' | he' | he' | he' | he' | he' <;>
          (rw [he] at h1 h2; rw [he'] at h2; rcases h2 with ⟨h2a, h2b⟩; simp_all)
      · let sl : Fin (r + 1) := Fin.last r
        have hpr : p.1 (⟨r, hr_lt⟩ : Fin (m + 1)).castSucc ∈ (edges sl).1 := by
          cases r with
          | zero => exact h0 0 (Nat.zero_le _)
          | succ r' =>
            let sp : Fin (r' + 1) := Fin.last r'
            have hsl : sl = sp.succ := Fin.ext (by simp [sl, sp])
            rw [hsl]
            exact (hmid sp ⟨r' + 1, by omega⟩
              (by rw [htid]; dsimp [sp]; omega) (by rw [htid]; dsimp [sp]; omega)).2
        have hsuf : ∀ j : Fin (m + 2), r + 1 ≤ j.1 → p.1 j ∈ (edges sl).2 := fun j hj ↦
          hlast j (by rw [htid]; simpa [Fin.last] using hj)
        rcases example34G_arrows_cases (harr sl) with he | he | he | he | he | he
        · rw [he] at hpr hsuf; exact Or.inl ⟨hpr, fun j hj ↦ Or.inl (hsuf j hj)⟩
        · rw [he] at hpr hsuf; exact Or.inr (Or.inl ⟨hpr, hsuf⟩)
        · rw [he] at hpr hsuf; exact Or.inr (Or.inr ⟨hpr, hsuf⟩)
        · rw [he] at hpr hsuf; exact Or.inl ⟨hpr, hsuf⟩
        · rw [he] at hpr hsuf; exact Or.inr (Or.inl ⟨hpr, fun j hj ↦ Or.inl (hsuf j hj)⟩)
        · rw [he] at hpr hsuf; exact Or.inr (Or.inl ⟨hpr, fun j hj ↦ Or.inr (hsuf j hj)⟩)
  · rintro (h12 | h23 | ⟨r, hpre, htail⟩)
    · exact Or.inl ⟨{1, 2}, by rw [example34G_endpointSets_eq]; simp, h12⟩
    · exact Or.inl ⟨{2, 3}, by rw [example34G_endpointSets_eq]; simp, h23⟩
    · let edgeOf (u : Fin 4) : Set (Fin 4) × Set (Fin 4) :=
        if u = 0 then ({0}, {1, 2}) else if u = 1 then ({1}, {2, 3}) else ({3}, {0})
      let edges : Fin (r.1 + 1) → Set (Fin 4) × Set (Fin 4) := fun s ↦
        edgeOf (p.1 ⟨s.1, by have := r.isLt; omega⟩)
      let t : Fin (r.1 + 1) → Fin (m + 1) := fun s ↦ ⟨s.1, by have := r.isLt; omega⟩
      refine Or.inr ⟨r.1, edges, t, fun a b hab ↦ hab, fun s ↦ ?_,
        fun j hj ↦ ?_, fun s j hj1 hj2 ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp [edges, edgeOf]; split_ifs
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0
        change p.1 0 ∈ (edgeOf (p.1 0)).1
        by_cases hr0 : r.1 = 0
        · have hr_eq : r.castSucc = 0 := Fin.ext (by simp [hr0])
          rcases htail with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h3, _⟩ <;>
            (rw [hr_eq] at *; simp [edgeOf, *])
        · have hs0 := hpre 0 (Nat.pos_of_ne_zero hr0)
          change (p.1 0 = 0 ∧ _) ∨ (p.1 0 = 1 ∧ _) ∨ (p.1 0 = 3 ∧ _) at hs0
          rcases hs0 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h3, _⟩ <;> simp [edgeOf, *]
      · have hj_eq : j.1 = s.1 + 1 := by dsimp [t] at hj1 hj2; omega
        let k : Fin (m + 1) := ⟨s.1, by have := r.isLt; omega⟩
        have hkj : j = k.succ := Fin.ext hj_eq
        have hstep := hpre k s.isLt
        change p.1 j ∈ (edgeOf (p.1 k.castSucc)).2 ∧ p.1 j ∈ (edgeOf (p.1 k.succ)).1
        rw [hkj]
        rcases hstep with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [edgeOf, ha, hb]
      · change p.1 j ∈ (edgeOf (p.1 r.castSucc)).2
        have hj' : r.1 + 1 ≤ j.1 := by simpa [t] using hj
        rcases htail with ⟨hr0, hsuf⟩ | ⟨hr1, hsuf⟩ | ⟨hr3, hsuf⟩
        · simp only [edgeOf, hr0, ↓reduceIte]; exact hsuf j hj'
        · simp only [edgeOf, hr1, Fin.one_eq_zero_iff, ↓reduceIte]
          exact hsuf j hj'
        · have h30 : (3 : Fin 4) ≠ 0 := by decide
          have h31 : (3 : Fin 4) ≠ 1 := by decide
          simp only [edgeOf, hr3, h30, h31, ↓reduceIte]; exact hsuf j hj'

/-- An elementary `1`-path `q` belongs to $\mathfrak{B}(\mathrm{example34G})$ if and only if
`q 0 = q 1` or `example39Digraph.Adj (q 0) (q 1)`. -/
theorem mem_boldPathComplex_example34G_one_iff (q : Fin 2 → Fin 4) :
    q ∈ (boldPathComplex example34G).paths 1 ↔ q 0 = q 1 ∨ example39Digraph.Adj (q 0) (q 1) := by
  by_cases hq : q 0 = q 1
  · refine iff_of_true ?_ (Or.inl hq)
    rw [mem_boldPathComplex_paths_iff, isBoldPath_iff_stepIndices]
    obtain ⟨C, hC, h0⟩ := example34G.exists_mem_endpointSets (q 0)
    exact Or.inl ⟨C, hC, fun i ↦ by fin_cases i <;> [exact h0; exact hq ▸ h0]⟩
  · have hreg : IsRegularPath q := fun k ↦ by fin_cases k; exact hq
    let pr : RegPath (Fin 4) 1 := ⟨q, hreg⟩
    change pr.1 ∈ (boldPathComplex example34G).paths 1 ↔ _
    rw [mem_boldPathComplex_example34G_succ_iff pr, or_iff_right hq]
    have hq_eq : pr.1 = ![q 0, q 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hq_eq]
    generalize q 0 = u, q 1 = v at hq ⊢
    fin_cases u <;> fin_cases v <;> (try exact absurd rfl hq) <;> decide

/-- At degrees `0` and `1`, $\Omega_n(\mathfrak{B}(\mathrm{example34G}); R) =
\mathcal{R}_n^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); R)$. -/
theorem omegaSubmodule_bold_example34G_zero_and_one (R : Type*) [CommRing R] :
    omegaSubmodule R (boldPathComplex example34G) 0 =
      allowedRegSubmodule R (boldPathComplex example34G) 0 ∧
    omegaSubmodule R (boldPathComplex example34G) 1 =
      allowedRegSubmodule R (boldPathComplex example34G) 1 := by
  refine ⟨rfl, ?_⟩
  have h0 : allowedRegSubmodule R (boldPathComplex example34G) 0 = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_allowedRegSubmodule_iff, boldPathComplex_paths_zero]
    intro _ _; exact mem_univ _
  rw [omegaSubmodule_succ, h0, Submodule.comap_top, inf_top_eq]

/-- Explicit membership of the omitted $4$-edge cycle path $e_{24124}$ (`![1, 3, 0, 1, 3]`) in
$\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}))$. -/
theorem mem_boldPathComplex_example34G_24124 :
    IsRegularPath (![1, 3, 0, 1, 3] : Fin 5 → Fin 4) ∧
    (![1, 3, 0, 1, 3] : Fin 5 → Fin 4) ∈ (boldPathComplex example34G).paths 4 := by
  have hreg : IsRegularPath (![1, 3, 0, 1, 3] : Fin 5 → Fin 4) := by
    intro k; fin_cases k <;> decide
  refine ⟨hreg, (mem_boldPathComplex_example34G_succ_iff ⟨![1, 3, 0, 1, 3], hreg⟩).mpr ?_⟩
  change isExample39RegBoldPred ![1, 3, 0, 1, 3]
  decide

/-- Explicit membership of the omitted $4$-edge cycle path $e_{41241}$ (`![3, 0, 1, 3, 0]`) in
$\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}))$. -/
theorem mem_boldPathComplex_example34G_41241 :
    IsRegularPath (![3, 0, 1, 3, 0] : Fin 5 → Fin 4) ∧
    (![3, 0, 1, 3, 0] : Fin 5 → Fin 4) ∈ (boldPathComplex example34G).paths 4 := by
  have hreg : IsRegularPath (![3, 0, 1, 3, 0] : Fin 5 → Fin 4) := by
    intro k; fin_cases k <;> decide
  refine ⟨hreg, (mem_boldPathComplex_example34G_succ_iff ⟨![3, 0, 1, 3, 0], hreg⟩).mpr ?_⟩
  change isExample39RegBoldPred ![3, 0, 1, 3, 0]
  decide

/-- Dimension of $\mathcal{R}_0^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ is
`4`. -/
theorem finrank_allowedReg_bold_example34G_zero :
    Module.finrank ℝ (allowedRegSubmodule ℝ (boldPathComplex example34G) 0) = 4 := by
  rw [finrank_allowedRegSubmodule, boldPathComplex_paths_zero]
  have heq : { p : RegPath (Fin 4) 0 | p.1 ∈ (Set.univ : Set (Fin 1 → Fin 4)) } = Set.univ :=
    eq_univ_of_forall fun _ ↦ mem_univ _
  have e : RegPath (Fin 4) 0 ≃ Fin 4 :=
    ⟨fun p ↦ p.1 0, fun v ↦ ⟨fun _ ↦ v, isRegularPath_zero _⟩,
      fun p ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
  rw [heq, Set.ncard_univ, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_allowedReg_bold_example34G_succ (m : ℕ) :
    Set.ncard { p : RegPath (Fin 4) (m + 1) |
        p.1 ∈ (boldPathComplex example34G).paths (m + 1) } =
      ∑ v : Fin 4,
        ((Finset.univ : Finset (RegPath (Fin 4) m)).filter
          fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)).card := by
  classical
  let S : Finset (RegPath (Fin 4) (m + 1)) :=
    Finset.univ.filter fun p ↦ isExample39RegBoldPred p.1
  have hS : { p : RegPath (Fin 4) (m + 1) |
      p.1 ∈ (boldPathComplex example34G).paths (m + 1) } = (S : Set _) := by
    ext p
    rw [mem_ofPred_eq, Finset.mem_coe, mem_boldPathComplex_example34G_succ_iff]
    simp [S]
  rw [hS, Set.ncard_coe_finset]
  have hpart : S.card = ∑ v : Fin 4, (S.filter fun p ↦ p.1 0 = v).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro u _ v _ huv; simp only [Finset.disjoint_left, Finset.mem_filter]
      rintro p ⟨_, rfl⟩ ⟨_, heq⟩; exact huv heq
  rw [hpart]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.card_bij
    (fun p _ ↦ ⟨dropFirst p.1, fun k ↦ p.2 k.succ⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
    refine ⟨hp.2 ▸ p.2 0, ?_⟩
    have hcons : Fin.cons v (dropFirst p.1) = p.1 := funext fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hp.2.symm
      | succ j => rfl
    rw [hcons]; exact hp.1
  · simp only [Finset.mem_filter] at hp₁ hp₂
    refine Subtype.ext (funext fun i ↦ ?_)
    cases i using Fin.cases with
    | zero => exact hp₁.2.trans hp₂.2.symm
    | succ j => exact congrFun (congrArg Subtype.val h) j
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hq ⊢
    have hreg : IsRegularPath (Fin.cons v q.1) := fun k ↦ by
      cases k using Fin.cases with
      | zero => exact hq.1
      | succ j => exact q.2 j
    refine ⟨⟨Fin.cons v q.1, hreg⟩, ⟨hq.2, rfl⟩, Subtype.ext rfl⟩

/-- Dimension of $\mathcal{R}_1^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ is
`8`. -/
theorem finrank_allowedReg_bold_example34G_one :
    Module.finrank ℝ (allowedRegSubmodule ℝ (boldPathComplex example34G) 1) = 8 := by
  rw [finrank_allowedRegSubmodule, card_allowedReg_bold_example34G_succ 0, Fin.sum_univ_four]
  have hcard (v : Fin 4) :
      ((Finset.univ : Finset (RegPath (Fin 4) 0)).filter
        fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)).card =
      ((Finset.univ : Finset (Fin 4)).filter
        fun w ↦ v ≠ w ∧ isExample39RegBoldPred (Fin.cons v fun _ : Fin 1 ↦ w)).card :=
    Finset.card_bij (fun q _ ↦ q.1 0)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hfun : (fun _ : Fin 1 ↦ q.1 0) = q.1 := funext fun i ↦ by fin_cases i; rfl
        rwa [hfun])
      (fun q₁ _ q₂ _ h ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact h))
      (fun w hw ↦ ⟨⟨fun _ ↦ w, isRegularPath_zero _⟩,
        by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hw, rfl⟩)
  rw [hcard 0, hcard 1, hcard 2, hcard 3]; decide

/-- Dimension of $\mathcal{R}_2^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ is
`12`. -/
theorem finrank_allowedReg_bold_example34G_two :
    Module.finrank ℝ (allowedRegSubmodule ℝ (boldPathComplex example34G) 2) = 12 := by
  rw [finrank_allowedRegSubmodule, card_allowedReg_bold_example34G_succ 1, Fin.sum_univ_four]
  have hcard (v : Fin 4) :
      ((Finset.univ : Finset (RegPath (Fin 4) 1)).filter
        fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)).card =
      ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
        fun ab ↦ ab.1 ≠ ab.2 ∧ v ≠ ab.1 ∧
          isExample39RegBoldPred (Fin.cons v ![ab.1, ab.2])).card :=
    Finset.card_bij (fun q _ ↦ (q.1 0, q.1 1))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hfun : ![q.1 0, q.1 1] = q.1 := funext fun i ↦ by fin_cases i <;> rfl
        exact ⟨q.2 0, hq.1, hfun.symm ▸ hq.2⟩)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i <;> [exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2]))
      (fun ab hab ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact ⟨⟨![ab.1, ab.2], fun k ↦ by fin_cases k; exact hab.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.1, hab.2.2⟩, rfl⟩)
  rw [hcard 0, hcard 1, hcard 2, hcard 3]; decide

/-- Dimension of $\mathcal{R}_3^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ is
`16`. -/
theorem finrank_allowedReg_bold_example34G_three :
    Module.finrank ℝ (allowedRegSubmodule ℝ (boldPathComplex example34G) 3) = 16 := by
  rw [finrank_allowedRegSubmodule, card_allowedReg_bold_example34G_succ 2, Fin.sum_univ_four]
  have hcard (v : Fin 4) :
      ((Finset.univ : Finset (RegPath (Fin 4) 2)).filter
        fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)).card =
      ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
        fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ v ≠ t.1 ∧
          isExample39RegBoldPred (Fin.cons v ![t.1, t.2.1, t.2.2])).card :=
    Finset.card_bij (fun q _ ↦ (q.1 0, q.1 1, q.1 2))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hfun : ![q.1 0, q.1 1, q.1 2] = q.1 := funext fun i ↦ by fin_cases i <;> rfl
        exact ⟨q.2 0, q.2 1, hq.1, hfun.symm ▸ hq.2⟩)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i <;> [exact (Prod.mk.inj h).1; exact (Prod.mk.inj (Prod.mk.inj h).2).1;
          exact (Prod.mk.inj (Prod.mk.inj h).2).2]))
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨⟨![t.1, t.2.1, t.2.2], fun k ↦ by fin_cases k <;> [exact ht.1; exact ht.2.1]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.1, ht.2.2.2⟩, rfl⟩)
  rw [hcard 0, hcard 1, hcard 2, hcard 3]; decide

/-- Dimension of $\mathcal{R}_4^{\mathrm{reg}}(\mathfrak{B}(\mathrm{example34G}); \mathbb{R})$ is
`20` (`18` listed generators together with $e_{24124}$ and $e_{41241}$). -/
theorem finrank_allowedReg_bold_example34G_four :
    Module.finrank ℝ (allowedRegSubmodule ℝ (boldPathComplex example34G) 4) = 20 := by
  rw [finrank_allowedRegSubmodule, card_allowedReg_bold_example34G_succ 3, Fin.sum_univ_four]
  have hcard (v : Fin 4) :
      ((Finset.univ : Finset (RegPath (Fin 4) 3)).filter
        fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)).card =
      ∑ w : Fin 4,
        ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter
          fun t ↦ v ≠ w ∧ w ≠ t.1 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧
            isExample39RegBoldPred (Fin.cons v (Fin.cons w ![t.1, t.2.1, t.2.2]))).card := by
    classical
    let F := (Finset.univ : Finset (RegPath (Fin 4) 3)).filter
      fun q ↦ v ≠ q.1 0 ∧ isExample39RegBoldPred (Fin.cons v q.1)
    have hsplit : F.card = ∑ w : Fin 4, (F.filter fun q ↦ q.1 0 = w).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q; simp
      · intro w₁ _ w₂ _ hne; simp only [Finset.disjoint_left, Finset.mem_filter]
        rintro q ⟨_, rfl⟩ ⟨_, heq⟩; exact hne heq
    rw [hsplit]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.card_bij
      (fun q _ ↦ (q.1 1, q.1 2, q.1 3))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hq ⊢
        have hfun : Fin.cons w ![q.1 1, q.1 2, q.1 3] = q.1 := funext fun i ↦ by
          fin_cases i <;> [exact hq.2.symm; rfl; rfl; rfl]
        exact ⟨hq.2 ▸ hq.1.1, hq.2 ▸ q.2 0, q.2 1, q.2 2, hfun.symm ▸ hq.1.2⟩)
      (fun q₁ hq₁ q₂ hq₂ h ↦ Subtype.ext (funext fun i ↦ by
        simp only [Finset.mem_filter, F] at hq₁ hq₂
        fin_cases i <;> [exact hq₁.2.trans hq₂.2.symm; exact (Prod.mk.inj h).1;
          exact (Prod.mk.inj (Prod.mk.inj h).2).1; exact (Prod.mk.inj (Prod.mk.inj h).2).2]))
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        let qp : Fin 4 → Fin 4 := Fin.cons w ![t.1, t.2.1, t.2.2]
        have hreg : IsRegularPath qp := fun k ↦ by
          fin_cases k <;> [exact ht.2.1; exact ht.2.2.1; exact ht.2.2.2.1]
        exact ⟨⟨qp, hreg⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2.2.2.2⟩, rfl⟩, rfl⟩)
  rw [hcard 0, hcard 1, hcard 2, hcard 3,
    Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  decide

end AllowedRegularModules

end Papers.arxiv_2109_09842
