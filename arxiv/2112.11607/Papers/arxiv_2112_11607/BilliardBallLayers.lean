module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.BilliardBallGadgets

/-!
# Section 5.1 (Layers): Multi-Lane BBM Circuits and Forward Composition

This module lifts the four verified BBM tiles (`SubDelay`, `SubSwap`, `StdSwitch`, `StdInvSwitch`)
to arbitrary diagonal positions `(U_tile * s, D_lane * k)`, defines parallel `M`-lane circuit
layers (`BBMLayer`), and proves sequential composition (`circuit_forward_spec`).
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### Even-Shift Translation & Mirror Composition Helpers -/

/-- Translate a mirror by `(2 * a, 2 * b)`. -/
@[expose] def shiftMirror (a b : ℤ) (m : Mirror) : Mirror :=
  ⟨m.x + 2 * a, m.y + 2 * b, m.w, m.h⟩

/-- Translate a list of mirrors by `(2 * a, 2 * b)`. -/
@[expose] def shiftMirrors (a b : ℤ) (ms : List Mirror) : List Mirror :=
  ms.map (shiftMirror a b)

/-- Diagonal tile shift `(2 * tileA s k, 2 * tileB s k)` giving `Δu = 1024 * s, Δv = 256 * k`. -/
@[expose] def tileA (s k : ℤ) : ℤ := 256 * s - 64 * k

/-- Second coordinate of diagonal tile shift giving `Δu = 1024 * s, Δv = 256 * k`. -/
@[expose] def tileB (s k : ℤ) : ℤ := 256 * s + 64 * k

theorem mirrorsConfig_mem_iff (ms : List Mirror) (p : ℤ × ℤ) :
    mirrorsConfig ms p = true ↔ ∃ m ∈ ms, m.toConfig p = true := by
  induction ms with
  | nil => simp [mirrorsConfig_nil]
  | cons m rest ih =>
    simp only [mirrorsConfig_cons, bbmUnion_def, Bool.or_eq_true, ih,
      List.mem_cons]
    constructor
    · rintro (h | ⟨m', hm', hp'⟩)
      · exact ⟨m, Or.inl rfl, h⟩
      · exact ⟨m', Or.inr hm', hp'⟩
    · rintro ⟨m', rfl | hm', hp'⟩
      · exact Or.inl hp'
      · exact Or.inr ⟨m', hm', hp'⟩

theorem boxSep_iff (b₁ b₂ : ℤ × ℤ × ℤ × ℤ) :
    boxSep b₁ b₂ = true ↔
      b₁.2.1 + 2 ≤ b₂.1 ∨ b₂.2.1 + 2 ≤ b₁.1 ∨
      b₁.2.2.2 + 2 ≤ b₂.2.2.1 ∨ b₂.2.2.2 + 2 ≤ b₁.2.2.1 := by
  simp only [boxSep_def, Bool.or_eq_true, decide_eq_true_eq]
  tauto

theorem mirror_valid_iff (m : Mirror) :
    m.valid = true ↔
      (m.x + m.y) % 2 = 1 ∧ 0 < m.w ∧ 0 < m.h ∧ m.w % 2 = 0 ∧ m.h % 2 = 0 := by
  simp only [Mirror.valid_def, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  tauto

theorem bbmShift_bbmUnion (dx dy : ℤ) (c₁ c₂ : BBMConfig) :
    bbmShift dx dy (bbmUnion c₁ c₂) = bbmUnion (bbmShift dx dy c₁) (bbmShift dx dy c₂) := rfl

theorem bbmShift_bbmEmpty (dx dy : ℤ) : bbmShift dx dy bbmEmpty = bbmEmpty := rfl

theorem bbmShift_mirror_cfg (a b : ℤ) (m : Mirror) :
    bbmShift (2 * a) (2 * b) m.toConfig = (shiftMirror a b m).toConfig := by
  funext ⟨px, py⟩
  unfold shiftMirror; simp only [bbmShift_def, Mirror.toConfig_def]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem bbmShift_mirrorsConfig (a b : ℤ) (ms : List Mirror) :
    bbmShift (2 * a) (2 * b) (mirrorsConfig ms) = mirrorsConfig (shiftMirrors a b ms) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [shiftMirrors, List.map_cons, mirrorsConfig_cons,
      bbmShift_bbmUnion,
      bbmShift_mirror_cfg, ih]

theorem bbmShift_sig_cfg (dx dy : ℤ) (s : Sig) :
    bbmShift dx dy s.toConfig = (Sig.mk s.dir (s.x + dx) (s.y + dy)).toConfig := by
  funext ⟨px, py⟩
  cases s with
  | mk d sx sy =>
    apply Bool.eq_iff_iff.mpr
    cases d <;> simp [bbmShift_def, Sig.toConfig_def, Dir.vel_def] <;> omega

theorem bbmShift_optSig (dx dy : ℤ) (b : Bool) (s : Sig) :
    bbmShift dx dy (optSig b s) = optSig b (Sig.mk s.dir (s.x + dx) (s.y + dy)) := by
  cases b
  · rfl
  · exact bbmShift_sig_cfg dx dy s

theorem sigSE_uv_tileShift (s k u v : ℤ) (huv : (u + v) % 2 = 0) :
    Sig.mk (sigSE_uv u v).dir ((sigSE_uv u v).x + 2 * tileA s k)
        ((sigSE_uv u v).y + 2 * tileB s k) =
      sigSE_uv (u + U_tile * s) (v + D_lane * k) := by
  simp only [sigSE_uv_def, tileA, tileB, U_tile_def, D_lane_def, Sig.mk.injEq, true_and]
  constructor <;> omega

theorem inUVBox_bbmShift {u0 u1 v0 v1 dx dy : ℤ} {c : BBMConfig}
    (h : InUVBox u0 u1 v0 v1 c) :
    InUVBox (u0 + (dx + dy)) (u1 + (dx + dy)) (v0 + (dy - dx)) (v1 + (dy - dx))
      (bbmShift dx dy c) := by
  intro ⟨px, py⟩ hp
  have h0 := h (px - dx, py - dy) hp
  dsimp only at h0 ⊢
  omega

theorem inUVBox_mono {u0 u1 v0 v1 u0' u1' v0' v1' : ℤ} {c : BBMConfig}
    (h : InUVBox u0 u1 v0 v1 c)
    (hu0 : u0' ≤ u0) (hu1 : u1 ≤ u1') (hv0 : v0' ≤ v0) (hv1 : v1 ≤ v1') :
    InUVBox u0' u1' v0' v1' c := by
  intro p hp
  have hp' := h p hp
  omega

theorem inUVBox_union {u0 u1 v0 v1 : ℤ} {c₁ c₂ : BBMConfig}
    (h1 : InUVBox u0 u1 v0 v1 c₁) (h2 : InUVBox u0 u1 v0 v1 c₂) :
    InUVBox u0 u1 v0 v1 (bbmUnion c₁ c₂) := by
  intro p hp
  simp only [bbmUnion_def, Bool.or_eq_true] at hp
  rcases hp with h | h
  · exact h1 p h
  · exact h2 p h

theorem inUVBox_empty (u0 u1 v0 v1 : ℤ) : InUVBox u0 u1 v0 v1 bbmEmpty := by
  intro p hp; simp [bbmEmpty_apply] at hp

theorem mirrorsConfig_append (ms₁ ms₂ : List Mirror) :
    mirrorsConfig (ms₁ ++ ms₂) = bbmUnion (mirrorsConfig ms₁) (mirrorsConfig ms₂) := by
  induction ms₁ with
  | nil => funext p; simp [mirrorsConfig_nil, bbmUnion_def]
  | cons m rest ih =>
    simp only [List.cons_append, mirrorsConfig_cons, ih]
    funext p; simp [bbmUnion_def, Bool.or_assoc]

theorem bbmRun_empty (t : ℕ) : bbmRun t bbmEmpty = bbmEmpty := by
  have h : ∀ k ph, bbmRunFrom k ph bbmEmpty = bbmEmpty := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro ph
      rw [bbmRunFrom_succ]
      have hs : bbmStep ph bbmEmpty = bbmEmpty := by
        funext ⟨x, y⟩
        simp [bbmStep_def, bbmEmpty_apply, pickCorner_def]
      rw [hs, ih]
  exact h t false

theorem checkMirrors_shift (a b : ℤ) (ms : List Mirror) (h : checkMirrors ms = true) :
    checkMirrors (shiftMirrors a b ms) = true := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    simp only [checkMirrors_cons, Bool.and_eq_true, List.all_eq_true] at h
    simp only [shiftMirrors, List.map_cons, checkMirrors_cons, Bool.and_eq_true,
      List.all_eq_true,
      List.mem_map]
    refine ⟨⟨?_, ?_⟩, ih h.2⟩
    · have hv := (mirror_valid_iff m).mp h.1.1
      apply (mirror_valid_iff _).mpr
      simp only [shiftMirror]
      omega
    · rintro m' ⟨m0, hm0, rfl⟩
      have hs := (boxSep_iff _ _).mp (h.1.2 m0 hm0)
      apply (boxSep_iff _ _).mpr
      simp only [Mirror.bbox_def, shiftMirror] at hs ⊢
      omega

/-- Combine two static mirror sets that are `BlockSep` from each other. -/
theorem bbmRun_mirrors_append_fixed (t : ℕ) {ms₁ ms₂ : List Mirror}
    (h1 : ∀ k, bbmRun k (mirrorsConfig ms₁) = mirrorsConfig ms₁)
    (h2 : ∀ k, bbmRun k (mirrorsConfig ms₂) = mirrorsConfig ms₂)
    (hsep : BlockSep (mirrorsConfig ms₁) (mirrorsConfig ms₂)) :
    bbmRun t (mirrorsConfig (ms₁ ++ ms₂)) = mirrorsConfig (ms₁ ++ ms₂) := by
  rw [mirrorsConfig_append, bbmRun_union_of_sep t _ _ (fun j _ => by rw [h1 j, h2 j]; exact hsep),
    h1 t, h2 t]

/-! ### Shifted Tile Specifications -/

private theorem shifted_subDelay_spec (s k : ℤ) (b : Bool) :
    let ms := shiftMirrors (tileA s k) (tileB s k) subDelayMirrors
    (∀ t, bbmRun t (mirrorsConfig ms) = mirrorsConfig ms) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (D_lane * k - 120) (D_lane * k + 120)
      (mirrorsConfig ms) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig ms) (optSig b (sigSE_uv (U_tile * s) (D_lane * k)))) =
      bbmUnion (mirrorsConfig ms) (optSig b (sigSE_uv (U_tile * (s + 1)) (D_lane * k))) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026) (D_lane * k - 120) (D_lane * k + 120)
      (bbmRun j (bbmUnion (mirrorsConfig ms) (optSig b (sigSE_uv (U_tile * s) (D_lane * k))))) := by
  dsimp only
  set a := tileA s k; set c := tileB s k
  have hbase := subDelay_spec b
  have hcm : checkMirrors (shiftMirrors a c subDelayMirrors) = true :=
    checkMirrors_shift a c subDelayMirrors subDelayMirrors_valid
  have hmuv0 := inUVBox_mirrors_of_all subDelayMirrors 10 1014 (-120) 120 subDelayMirrors_uv
  have hmuv := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c) hmuv0
  rw [bbmShift_mirrorsConfig] at hmuv
  have hdu : 2 * a + 2 * c = U_tile * s := by simp [a, c, tileA, tileB, U_tile_def]; omega
  have hdv : 2 * c - 2 * a = D_lane * k := by simp [a, c, tileA, tileB, D_lane_def]; omega
  have hs0 : Sig.mk (sigSE_uv 0 0).dir ((sigSE_uv 0 0).x + 2 * a) ((sigSE_uv 0 0).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * k) := by
    simpa using sigSE_uv_tileShift s k 0 0 (by decide)
  have hs1 : Sig.mk (sigSE_uv U_tile 0).dir ((sigSE_uv U_tile 0).x + 2 * a)
        ((sigSE_uv U_tile 0).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * k) := by
    have := sigSE_uv_tileShift s k U_tile 0 (by decide)
    have hmul : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    simpa [hmul] using this
  refine ⟨fun t => bbmRun_mirrors_fixed t _ hcm,
    inUVBox_mono hmuv (by omega) (by omega) (by omega) (by omega), ?_, fun j hj => ?_⟩
  · have h := congrArg (bbmShift (2 * a) (2 * c)) hbase.1
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_mirrorsConfig,
      bbmShift_optSig, bbmShift_optSig, hs0, hs1] at h
    exact h
  · have h := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c) (hbase.2 j hj)
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_mirrorsConfig, bbmShift_optSig, hs0] at h
    exact inUVBox_mono h (by omega) (by omega) (by omega) (by omega)

private theorem sigSE_uv_tileShift_grid (s k du dv : ℤ) :
    Sig.mk (sigSE_uv (U_tile * du) (D_lane * dv)).dir
        ((sigSE_uv (U_tile * du) (D_lane * dv)).x + 2 * tileA s k)
        ((sigSE_uv (U_tile * du) (D_lane * dv)).y + 2 * tileB s k) =
      sigSE_uv (U_tile * (s + du)) (D_lane * (k + dv)) := by
  have hpar : (U_tile * du + D_lane * dv) % 2 = 0 := by simp [U_tile_def, D_lane_def]; omega
  have h := sigSE_uv_tileShift s k (U_tile * du) (D_lane * dv) hpar
  have h1 : U_tile * du + U_tile * s = U_tile * (s + du) := by
    rw [Int.mul_add, Int.add_comm]
  have h2 : D_lane * dv + D_lane * k = D_lane * (k + dv) := by
    rw [Int.mul_add, Int.add_comm]
  simpa [h1, h2] using h

private theorem shifted_subSwap_spec (s k : ℤ) (b₀ b₁ : Bool) :
    let ms := shiftMirrors (tileA s k) (tileB s k) subSwapMirrors
    (∀ t, bbmRun t (mirrorsConfig ms) = mirrorsConfig ms) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (D_lane * k - 120) (D_lane * (k + 1) + 120)
      (mirrorsConfig ms) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig b₀ (sigSE_uv (U_tile * s) (D_lane * k)))
          (optSig b₁ (sigSE_uv (U_tile * s) (D_lane * (k + 1)))))) =
      bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig b₁ (sigSE_uv (U_tile * (s + 1)) (D_lane * k)))
          (optSig b₀ (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1))))) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * k - 120) (D_lane * (k + 1) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig b₀ (sigSE_uv (U_tile * s) (D_lane * k)))
          (optSig b₁ (sigSE_uv (U_tile * s) (D_lane * (k + 1))))))) := by
  dsimp only
  set a := tileA s k; set c := tileB s k
  have hbase := subSwap_spec b₀ b₁
  have hcm := checkMirrors_shift a c subSwapMirrors subSwapMirrors_valid
  have hmuv := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c)
    (inUVBox_mirrors_of_all subSwapMirrors 10 1014 (-120) 376 subSwapMirrors_uv)
  rw [bbmShift_mirrorsConfig] at hmuv
  have hdu : 2 * a + 2 * c = U_tile * s := by simp [a, c, tileA, tileB, U_tile_def]; omega
  have hdv : 2 * c - 2 * a = D_lane * k := by simp [a, c, tileA, tileB, D_lane_def]; omega
  have hs00 : Sig.mk (sigSE_uv 0 0).dir ((sigSE_uv 0 0).x + 2 * a) ((sigSE_uv 0 0).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * k) := by simpa using sigSE_uv_tileShift_grid s k 0 0
  have hs01 : Sig.mk (sigSE_uv 0 256).dir ((sigSE_uv 0 256).x + 2 * a)
      ((sigSE_uv 0 256).y + 2 * c) = sigSE_uv (U_tile * s) (D_lane * (k + 1)) := by
    simpa [show D_lane * 1 = 256 from rfl] using sigSE_uv_tileShift_grid s k 0 1
  have hs10 : Sig.mk (sigSE_uv U_tile 0).dir ((sigSE_uv U_tile 0).x + 2 * a)
      ((sigSE_uv U_tile 0).y + 2 * c) = sigSE_uv (U_tile * (s + 1)) (D_lane * k) := by
    simpa using sigSE_uv_tileShift_grid s k 1 0
  have hs11 : Sig.mk (sigSE_uv U_tile 256).dir ((sigSE_uv U_tile 256).x + 2 * a)
      ((sigSE_uv U_tile 256).y + 2 * c) = sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1)) := by
    simpa [show D_lane * 1 = 256 from rfl] using sigSE_uv_tileShift_grid s k 1 1
  refine ⟨fun t => bbmRun_mirrors_fixed t _ hcm,
    inUVBox_mono hmuv (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega),
    ?_, fun j hj => ?_⟩
  · have h := congrArg (bbmShift (2 * a) (2 * c)) hbase.1
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_bbmUnion,
      bbmShift_bbmUnion, bbmShift_mirrorsConfig, bbmShift_optSig, bbmShift_optSig,
      bbmShift_optSig, bbmShift_optSig, hs00, hs01, hs10, hs11] at h
    exact h
  · have h := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c) (hbase.2 j hj)
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_mirrorsConfig,
      bbmShift_optSig, bbmShift_optSig, hs00, hs01] at h
    exact inUVBox_mono h (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega)

private theorem shifted_stdSwitch_spec (s k : ℤ) (x c_bit : Bool) :
    let ms := shiftMirrors (tileA s k) (tileB s k) stdSwitchMirrors
    (∀ t, bbmRun t (mirrorsConfig ms) = mirrorsConfig ms) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (D_lane * k - 120) (D_lane * (k + 2) + 120)
      (mirrorsConfig ms) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig x (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
          (optSig c_bit (sigSE_uv (U_tile * s) (D_lane * (k + 2)))))) =
      bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig (!c_bit && x) (sigSE_uv (U_tile * (s + 1)) (D_lane * k)))
          (bbmUnion (optSig (c_bit && x) (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1))))
            (optSig c_bit (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2)))))) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * k - 120) (D_lane * (k + 2) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig x (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
          (optSig c_bit (sigSE_uv (U_tile * s) (D_lane * (k + 2))))))) := by
  dsimp only
  set a := tileA s k; set c := tileB s k
  have hbase := stdSwitch_spec x c_bit
  have hcm := checkMirrors_shift a c stdSwitchMirrors stdSwitchMirrors_valid
  have hmuv := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c)
    (inUVBox_mirrors_of_all stdSwitchMirrors 10 1014 (-120) 632 stdSwitchMirrors_uv)
  rw [bbmShift_mirrorsConfig] at hmuv
  have hdu : 2 * a + 2 * c = U_tile * s := by simp [a, c, tileA, tileB, U_tile_def]; omega
  have hdv : 2 * c - 2 * a = D_lane * k := by simp [a, c, tileA, tileB, D_lane_def]; omega
  have hs01 : Sig.mk (sigSE_uv 0 256).dir ((sigSE_uv 0 256).x + 2 * a)
        ((sigSE_uv 0 256).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * (k + 1)) := by
    have := sigSE_uv_tileShift s k 0 256 (by decide)
    have h2 : 256 + D_lane * k = D_lane * (k + 1) := by simp [D_lane_def]; omega
    simpa [h2] using this
  have hs02 : Sig.mk (sigSE_uv 0 512).dir ((sigSE_uv 0 512).x + 2 * a)
        ((sigSE_uv 0 512).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * (k + 2)) := by
    have := sigSE_uv_tileShift s k 0 512 (by decide)
    have h2 : 512 + D_lane * k = D_lane * (k + 2) := by simp [D_lane_def]; omega
    simpa [h2] using this
  have hs10 : Sig.mk (sigSE_uv U_tile 0).dir ((sigSE_uv U_tile 0).x + 2 * a)
        ((sigSE_uv U_tile 0).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * k) := by
    have := sigSE_uv_tileShift s k U_tile 0 (by decide)
    have h1 : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    simpa [h1] using this
  have hs11 : Sig.mk (sigSE_uv U_tile 256).dir ((sigSE_uv U_tile 256).x + 2 * a)
        ((sigSE_uv U_tile 256).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1)) := by
    have := sigSE_uv_tileShift s k U_tile 256 (by decide)
    have h1 : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    have h2 : 256 + D_lane * k = D_lane * (k + 1) := by simp [D_lane_def]; omega
    simpa [h1, h2] using this
  have hs12 : Sig.mk (sigSE_uv U_tile 512).dir ((sigSE_uv U_tile 512).x + 2 * a)
        ((sigSE_uv U_tile 512).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2)) := by
    have := sigSE_uv_tileShift s k U_tile 512 (by decide)
    have h1 : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    have h2 : 512 + D_lane * k = D_lane * (k + 2) := by simp [D_lane_def]; omega
    simpa [h1, h2] using this
  refine ⟨fun t => bbmRun_mirrors_fixed t _ hcm,
    inUVBox_mono hmuv (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega),
    ?_, fun j hj => ?_⟩
  · have h := congrArg (bbmShift (2 * a) (2 * c)) hbase.1
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_bbmUnion,
      bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_mirrorsConfig, bbmShift_optSig,
      bbmShift_optSig, bbmShift_optSig, bbmShift_optSig, bbmShift_optSig,
      hs01, hs02, hs10, hs11, hs12] at h
    exact h
  · have h := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c) (hbase.2 j hj)
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_mirrorsConfig,
      bbmShift_optSig, bbmShift_optSig, hs01, hs02] at h
    exact inUVBox_mono h (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega)

private theorem shifted_stdInvSwitch_spec (s k : ℤ) (x c_bit : Bool) :
    let ms := shiftMirrors (tileA s k) (tileB s k) stdInvSwitchMirrors
    (∀ t, bbmRun t (mirrorsConfig ms) = mirrorsConfig ms) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (D_lane * k - 120) (D_lane * (k + 2) + 120)
      (mirrorsConfig ms) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig (!c_bit && x) (sigSE_uv (U_tile * s) (D_lane * k)))
          (bbmUnion (optSig (c_bit && x) (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
            (optSig c_bit (sigSE_uv (U_tile * s) (D_lane * (k + 2))))))) =
      bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig x (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1))))
          (optSig c_bit (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2))))) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * k - 120) (D_lane * (k + 2) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig ms)
        (bbmUnion (optSig (!c_bit && x) (sigSE_uv (U_tile * s) (D_lane * k)))
          (bbmUnion (optSig (c_bit && x) (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
            (optSig c_bit (sigSE_uv (U_tile * s) (D_lane * (k + 2)))))))) := by
  dsimp only
  set a := tileA s k; set c := tileB s k
  have hbase := stdInvSwitch_spec x c_bit
  have hcm := checkMirrors_shift a c stdInvSwitchMirrors stdInvSwitchMirrors_valid
  have hmuv := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c)
    (inUVBox_mirrors_of_all stdInvSwitchMirrors 10 1014 (-120) 632 stdInvSwitchMirrors_uv)
  rw [bbmShift_mirrorsConfig] at hmuv
  have hdu : 2 * a + 2 * c = U_tile * s := by simp [a, c, tileA, tileB, U_tile_def]; omega
  have hdv : 2 * c - 2 * a = D_lane * k := by simp [a, c, tileA, tileB, D_lane_def]; omega
  have hs00 : Sig.mk (sigSE_uv 0 0).dir ((sigSE_uv 0 0).x + 2 * a) ((sigSE_uv 0 0).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * k) := by simpa using sigSE_uv_tileShift s k 0 0 (by decide)
  have hs01 : Sig.mk (sigSE_uv 0 256).dir ((sigSE_uv 0 256).x + 2 * a)
        ((sigSE_uv 0 256).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * (k + 1)) := by
    have := sigSE_uv_tileShift s k 0 256 (by decide)
    have h2 : 256 + D_lane * k = D_lane * (k + 1) := by simp [D_lane_def]; omega
    simpa [h2] using this
  have hs02 : Sig.mk (sigSE_uv 0 512).dir ((sigSE_uv 0 512).x + 2 * a)
        ((sigSE_uv 0 512).y + 2 * c) =
      sigSE_uv (U_tile * s) (D_lane * (k + 2)) := by
    have := sigSE_uv_tileShift s k 0 512 (by decide)
    have h2 : 512 + D_lane * k = D_lane * (k + 2) := by simp [D_lane_def]; omega
    simpa [h2] using this
  have hs11 : Sig.mk (sigSE_uv U_tile 256).dir ((sigSE_uv U_tile 256).x + 2 * a)
        ((sigSE_uv U_tile 256).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1)) := by
    have := sigSE_uv_tileShift s k U_tile 256 (by decide)
    have h1 : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    have h2 : 256 + D_lane * k = D_lane * (k + 1) := by simp [D_lane_def]; omega
    simpa [h1, h2] using this
  have hs12 : Sig.mk (sigSE_uv U_tile 512).dir ((sigSE_uv U_tile 512).x + 2 * a)
        ((sigSE_uv U_tile 512).y + 2 * c) =
      sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2)) := by
    have := sigSE_uv_tileShift s k U_tile 512 (by decide)
    have h1 : U_tile + U_tile * s = U_tile * (s + 1) := by simp [U_tile_def]; omega
    have h2 : 512 + D_lane * k = D_lane * (k + 2) := by simp [D_lane_def]; omega
    simpa [h1, h2] using this
  refine ⟨fun t => bbmRun_mirrors_fixed t _ hcm,
    inUVBox_mono hmuv (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega),
    ?_, fun j hj => ?_⟩
  · have h := congrArg (bbmShift (2 * a) (2 * c)) hbase.1
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_bbmUnion,
      bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_mirrorsConfig, bbmShift_optSig,
      bbmShift_optSig, bbmShift_optSig, bbmShift_optSig, bbmShift_optSig,
      hs00, hs01, hs02, hs11, hs12] at h
    exact h
  · have h := inUVBox_bbmShift (dx := 2 * a) (dy := 2 * c) (hbase.2 j hj)
    rw [← bbmRun_shift_even, bbmShift_bbmUnion, bbmShift_bbmUnion, bbmShift_bbmUnion,
      bbmShift_mirrorsConfig, bbmShift_optSig, bbmShift_optSig, bbmShift_optSig,
      hs00, hs01, hs02] at h
    exact inUVBox_mono h (by omega) (by omega) (by omega) (by simp [D_lane_def] at hdv ⊢; omega)

/-! ### Parallel Multi-Lane BBM Layers (`BBMLayer`) -/

/-- A single column layer of synchronized BBM tiles acting on `M` parallel lanes. -/
inductive BBMLayer where
  | delayAll
  | swapAt (k : ℕ)
  | switchAt (k : ℕ)
  | invSwitchAt (k : ℕ)
  deriving DecidableEq, Repr

/-- Delay mirrors placed on lanes `[a, a + n)` in column `s`. -/
@[expose] def delayStripMirrors (s : ℤ) : ℕ → ℕ → List Mirror
  | _, 0 => []
  | a, n + 1 =>
    shiftMirrors (tileA s a) (tileB s a) subDelayMirrors ++ delayStripMirrors s (a + 1) n

/-- Signal configuration on lanes `[a, a + n)` at diagonal coordinate `u` for bit list `st`. -/
@[expose] def rangeSignals (u : ℤ) (st : List Bool) : ℕ → ℕ → BBMConfig
  | _, 0 => bbmEmpty
  | a, n + 1 =>
    bbmUnion (optSig (st.getD a false) (sigSE_uv u (D_lane * a))) (rangeSignals u st (a + 1) n)

/-- Signal configuration on all `M` lanes `[0, M)` at diagonal coordinate `u`. -/
@[expose] def laneSignals (M : ℕ) (u : ℤ) (st : List Bool) : BBMConfig :=
  rangeSignals u st 0 M

theorem rangeSignals_add (u : ℤ) (st : List Bool) (a n₁ n₂ : ℕ) :
    rangeSignals u st a (n₁ + n₂) =
      bbmUnion (rangeSignals u st a n₁) (rangeSignals u st (a + n₁) n₂) := by
  induction n₁ generalizing a with
  | zero => simp [rangeSignals]
  | succ n₁ ih =>
    have hrew : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
    rw [hrew, rangeSignals, rangeSignals, ih (a + 1)]
    have ha : a + 1 + n₁ = a + (n₁ + 1) := by omega
    rw [ha]
    funext p; simp [bbmUnion_def, Bool.or_assoc]

theorem rangeSignals_congr (u : ℤ) (st₁ st₂ : List Bool) (a n : ℕ)
    (h : ∀ i, a ≤ i → i < a + n → st₁.getD i false = st₂.getD i false) :
    rangeSignals u st₁ a n = rangeSignals u st₂ a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSignals]
    rw [h a (le_refl _) (by omega), ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem delayStrip_spec (s : ℤ) (st : List Bool) (a n : ℕ) :
    (∀ t, bbmRun t (mirrorsConfig (delayStripMirrors s a n)) =
      mirrorsConfig (delayStripMirrors s a n)) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014)
      (D_lane * a - 120) (D_lane * (a + n - 1 : ℤ) + 120)
      (mirrorsConfig (delayStripMirrors s a n)) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig (delayStripMirrors s a n))
        (rangeSignals (U_tile * s) st a n)) =
      bbmUnion (mirrorsConfig (delayStripMirrors s a n))
        (rangeSignals (U_tile * (s + 1)) st a n) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * a - 120) (D_lane * (a + n - 1 : ℤ) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig (delayStripMirrors s a n))
        (rangeSignals (U_tile * s) st a n))) := by
  induction n generalizing a with
  | zero =>
    simp only [delayStripMirrors, rangeSignals, bbmUnion_empty_right]
    have hm : mirrorsConfig [] = bbmEmpty := rfl
    rw [hm]
    refine ⟨fun t => bbmRun_empty t, inUVBox_empty _ _ _ _, bbmRun_empty T_tile,
      fun j _ => by rw [bbmRun_empty j]; exact inUVBox_empty _ _ _ _⟩
  | succ n ih =>
    have hhd := shifted_subDelay_spec s a (st.getD a false)
    have htl := ih (a + 1)
    set m1 := shiftMirrors (tileA s a) (tileB s a) subDelayMirrors
    set m2 := delayStripMirrors s (a + 1) n
    set c1 := bbmUnion (mirrorsConfig m1)
      (optSig (st.getD a false) (sigSE_uv (U_tile * s) (D_lane * a)))
    set c2 := bbmUnion (mirrorsConfig m2) (rangeSignals (U_tile * s) st (a + 1) n)
    have hrearr : bbmUnion (mirrorsConfig (m1 ++ m2))
        (bbmUnion (optSig (st.getD a false) (sigSE_uv (U_tile * s) (D_lane * a)))
          (rangeSignals (U_tile * s) st (a + 1) n)) = bbmUnion c1 c2 := by
      rw [mirrorsConfig_append]; funext p
      simp [c1, c2, bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    have hrearr' : bbmUnion (mirrorsConfig (m1 ++ m2))
        (bbmUnion (optSig (st.getD a false) (sigSE_uv (U_tile * (s + 1)) (D_lane * a)))
          (rangeSignals (U_tile * (s + 1)) st (a + 1) n)) =
        bbmUnion (bbmUnion (mirrorsConfig m1)
          (optSig (st.getD a false) (sigSE_uv (U_tile * (s + 1)) (D_lane * a))))
          (bbmUnion (mirrorsConfig m2) (rangeSignals (U_tile * (s + 1)) st (a + 1) n)) := by
      rw [mirrorsConfig_append]; funext p
      simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    have hgap : D_lane * (a : ℤ) + 120 + 4 ≤ D_lane * ((a + 1 : ℕ) : ℤ) - 120 := by
      simp [D_lane_def]; omega
    have hmsep : BlockSep (mirrorsConfig m1) (mirrorsConfig m2) :=
      blockSep_of_uv_gap hhd.2.1 htl.2.1 (Or.inr (Or.inr (Or.inl hgap)))
    have hsep : ∀ j < T_tile, BlockSep (bbmRun j c1) (bbmRun j c2) :=
      fun j hj => blockSep_of_uv_gap (hhd.2.2.2 j hj) (htl.2.2.2 j hj)
        (Or.inr (Or.inr (Or.inl hgap)))
    have hlo : (D_lane * (a : ℤ) - 120) ≤ D_lane * ((a + 1 : ℕ) : ℤ) - 120 := by
      simp only [D_lane_def]; omega
    have hhi1 : D_lane * (a : ℤ) + 120 ≤ D_lane * ((a : ℤ) + ((n + 1 : ℕ) : ℤ) - 1) + 120 := by
      simp only [D_lane_def]; omega
    have hhi2 : D_lane * (((a + 1 : ℕ) : ℤ) + (n : ℤ) - 1) + 120 ≤
        D_lane * ((a : ℤ) + ((n + 1 : ℕ) : ℤ) - 1) + 120 := by
      simp only [D_lane_def]; omega
    simp only [delayStripMirrors, rangeSignals]
    refine ⟨fun t => bbmRun_mirrors_append_fixed t hhd.1 htl.1 hmsep, ?_, ?_, fun j hj => ?_⟩
    · rw [mirrorsConfig_append]
      exact inUVBox_union
        (inUVBox_mono hhd.2.1 (le_refl _) (le_refl _) (le_refl _) hhi1)
        (inUVBox_mono htl.2.1 (le_refl _) (le_refl _) hlo hhi2)
    · rw [hrearr, hrearr', bbmRun_union_of_sep T_tile c1 c2 hsep, hhd.2.2.1, htl.2.2.1]
    · rw [hrearr, bbmRun_union_of_sep j c1 c2 (fun l hl => hsep l (lt_trans hl hj))]
      exact inUVBox_union
        (inUVBox_mono (hhd.2.2.2 j hj) (le_refl _) (le_refl _) (le_refl _) hhi1)
        (inUVBox_mono (htl.2.2.2 j hj) (le_refl _) (le_refl _) hlo hhi2)

/-- Mirrors of a single `BBMLayer` on `M` lanes at column `s`. -/
@[expose] def layerMirrors (M : ℕ) (s : ℤ) : BBMLayer → List Mirror
  | .delayAll => delayStripMirrors s 0 M
  | .swapAt k =>
    if k + 1 < M then
      delayStripMirrors s 0 k ++
      shiftMirrors (tileA s k) (tileB s k) subSwapMirrors ++
      delayStripMirrors s (k + 2) (M - (k + 2))
    else delayStripMirrors s 0 M
  | .switchAt k =>
    if k + 2 < M then
      delayStripMirrors s 0 k ++
      shiftMirrors (tileA s k) (tileB s k) stdSwitchMirrors ++
      delayStripMirrors s (k + 3) (M - (k + 3))
    else delayStripMirrors s 0 M
  | .invSwitchAt k =>
    if k + 2 < M then
      delayStripMirrors s 0 k ++
      shiftMirrors (tileA s k) (tileB s k) stdInvSwitchMirrors ++
      delayStripMirrors s (k + 3) (M - (k + 3))
    else delayStripMirrors s 0 M

/-- Update a bit list by swapping positions `i` and `j`. -/
@[expose] def bbmSwapList (st : List Bool) (i j : ℕ) : List Bool :=
  (st.set i (st.getD j false)).set j (st.getD i false)

/-- Boolean semantics of a single `BBMLayer` on a bit list of length `M`. -/
@[expose] def layerEval (M : ℕ) (layer : BBMLayer) (st : List Bool) : List Bool :=
  match layer with
  | .delayAll => st
  | .swapAt k => if k + 1 < M then bbmSwapList st k (k + 1) else st
  | .switchAt k =>
    if k + 2 < M then
      let x := st.getD (k + 1) false
      let c := st.getD (k + 2) false
      (st.set k (!c && x)).set (k + 1) (c && x)
    else st
  | .invSwitchAt k =>
    if k + 2 < M then
      let a := st.getD k false
      let b := st.getD (k + 1) false
      (st.set k false).set (k + 1) (a || b)
    else st

@[simp] theorem length_layerEval (M : ℕ) (layer : BBMLayer) (st : List Bool) :
    (layerEval M layer st).length = st.length := by
  cases layer <;> simp [layerEval, bbmSwapList] <;> split_ifs <;> simp

/-- Precondition for a `BBMLayer` to act validly (zero ancilla / valid switch outputs) on `st`. -/
@[expose] def layerValid (M : ℕ) (layer : BBMLayer) (st : List Bool) : Prop :=
  st.length = M ∧
  match layer with
  | .delayAll => True
  | .swapAt k => k + 1 < M
  | .switchAt k => k + 2 < M ∧ st.getD k false = false
  | .invSwitchAt k =>
    k + 2 < M ∧ ∃ x,
      st.getD k false = (!(st.getD (k + 2) false) && x) ∧
      st.getD (k + 1) false = (st.getD (k + 2) false && x)

private theorem getD_set_eq_of_lt (st : List Bool) (i : ℕ) (v : Bool) (h : i < st.length) :
    (st.set i v).getD i false = v := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_set_ne (st : List Bool) (i j : ℕ) (v : Bool) (hne : i ≠ j) :
    (st.set i v).getD j false = st.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- Helper to combine three vertically separated horizontal strips in column `s`. -/
private theorem combine_three_strips {s : ℤ} {M k span : ℕ}
    {mA mB mC : List Mirror} {iA iB iC oA oB oC : BBMConfig}
    (hk : k + span ≤ M) (hspan : 1 ≤ span)
    (hA : (∀ t, bbmRun t (mirrorsConfig mA) = mirrorsConfig mA) ∧
      InUVBox (U_tile * s + 10) (U_tile * s + 1014) (-120) (D_lane * (k - 1 : ℤ) + 120)
        (mirrorsConfig mA) ∧
      bbmRun T_tile (bbmUnion (mirrorsConfig mA) iA) = bbmUnion (mirrorsConfig mA) oA ∧
      ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026) (-120) (D_lane * (k - 1 : ℤ) + 120)
        (bbmRun j (bbmUnion (mirrorsConfig mA) iA)))
    (hB : (∀ t, bbmRun t (mirrorsConfig mB) = mirrorsConfig mB) ∧
      InUVBox (U_tile * s + 10) (U_tile * s + 1014)
        (D_lane * k - 120) (D_lane * (k + span - 1 : ℤ) + 120) (mirrorsConfig mB) ∧
      bbmRun T_tile (bbmUnion (mirrorsConfig mB) iB) = bbmUnion (mirrorsConfig mB) oB ∧
      ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * k - 120) (D_lane * (k + span - 1 : ℤ) + 120)
        (bbmRun j (bbmUnion (mirrorsConfig mB) iB)))
    (hC : (∀ t, bbmRun t (mirrorsConfig mC) = mirrorsConfig mC) ∧
      InUVBox (U_tile * s + 10) (U_tile * s + 1014)
        (D_lane * (k + span : ℕ) - 120) (D_lane * (M - 1 : ℤ) + 120) (mirrorsConfig mC) ∧
      bbmRun T_tile (bbmUnion (mirrorsConfig mC) iC) = bbmUnion (mirrorsConfig mC) oC ∧
      ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026)
        (D_lane * (k + span : ℕ) - 120) (D_lane * (M - 1 : ℤ) + 120)
        (bbmRun j (bbmUnion (mirrorsConfig mC) iC))) :
    (∀ t, bbmRun t (mirrorsConfig (mA ++ mB ++ mC)) = mirrorsConfig (mA ++ mB ++ mC)) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (-120) (D_lane * (M - 1 : ℤ) + 120)
      (mirrorsConfig (mA ++ mB ++ mC)) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig (mA ++ mB ++ mC)) (bbmUnion iA (bbmUnion iB iC))) =
      bbmUnion (mirrorsConfig (mA ++ mB ++ mC)) (bbmUnion oA (bbmUnion oB oC)) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026) (-120) (D_lane * (M - 1 : ℤ) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig (mA ++ mB ++ mC)) (bbmUnion iA (bbmUnion iB iC)))) := by
  have hgapAB : D_lane * ((k : ℤ) - 1) + 120 + 4 ≤ D_lane * (k : ℤ) - 120 := by
    simp only [D_lane_def]; omega
  have hgapBC : D_lane * ((k : ℤ) + (span : ℤ) - 1) + 120 + 4 ≤
      D_lane * ((k + span : ℕ) : ℤ) - 120 := by
    simp only [D_lane_def]; omega
  have hloB : (-120 : ℤ) ≤ D_lane * (k : ℤ) - 120 := by simp only [D_lane_def]; omega
  have hloC : (-120 : ℤ) ≤ D_lane * ((k + span : ℕ) : ℤ) - 120 := by simp only [D_lane_def]; omega
  have hhiA : D_lane * ((k : ℤ) - 1) + 120 ≤ D_lane * ((k : ℤ) + (span : ℤ) - 1) + 120 := by
    simp only [D_lane_def]; omega
  have hhiAB : D_lane * ((k : ℤ) + (span : ℤ) - 1) + 120 ≤ D_lane * ((M : ℤ) - 1) + 120 := by
    simp only [D_lane_def]; omega
  have hmAB_sep : BlockSep (mirrorsConfig mA) (mirrorsConfig mB) :=
    blockSep_of_uv_gap hA.2.1 hB.2.1 (Or.inr (Or.inr (Or.inl hgapAB)))
  have hmAB_fix : ∀ t, bbmRun t (mirrorsConfig (mA ++ mB)) = mirrorsConfig (mA ++ mB) :=
    fun t => bbmRun_mirrors_append_fixed t hA.1 hB.1 hmAB_sep
  have hmAB_uv : InUVBox (U_tile * s + 10) (U_tile * s + 1014) (-120)
      (D_lane * ((k : ℤ) + (span : ℤ) - 1) + 120) (mirrorsConfig (mA ++ mB)) := by
    rw [mirrorsConfig_append]
    exact inUVBox_union (inUVBox_mono hA.2.1 (le_refl _) (le_refl _) (le_refl _) hhiA)
      (inUVBox_mono hB.2.1 (le_refl _) (le_refl _) hloB (le_refl _))
  have hmABC_sep : BlockSep (mirrorsConfig (mA ++ mB)) (mirrorsConfig mC) :=
    blockSep_of_uv_gap hmAB_uv hC.2.1 (Or.inr (Or.inr (Or.inl hgapBC)))
  have hAB_sep : ∀ j < T_tile,
      BlockSep (bbmRun j (bbmUnion (mirrorsConfig mA) iA))
        (bbmRun j (bbmUnion (mirrorsConfig mB) iB)) :=
    fun j hj => blockSep_of_uv_gap (hA.2.2.2 j hj) (hB.2.2.2 j hj)
      (Or.inr (Or.inr (Or.inl hgapAB)))
  have hAB_rearr : bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion iA iB) =
      bbmUnion (bbmUnion (mirrorsConfig mA) iA) (bbmUnion (mirrorsConfig mB) iB) := by
    rw [mirrorsConfig_append]; funext p
    simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have hAB_rearr' : bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion oA oB) =
      bbmUnion (bbmUnion (mirrorsConfig mA) oA) (bbmUnion (mirrorsConfig mB) oB) := by
    rw [mirrorsConfig_append]; funext p
    simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have hAB_run : bbmRun T_tile (bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion iA iB)) =
      bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion oA oB) := by
    rw [hAB_rearr, hAB_rearr', bbmRun_union_of_sep T_tile _ _ hAB_sep, hA.2.2.1, hB.2.2.1]
  have hAB_uv : ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026) (-120)
      (D_lane * ((k : ℤ) + (span : ℤ) - 1) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion iA iB))) := by
    intro j hj
    rw [hAB_rearr, bbmRun_union_of_sep j _ _ (fun l hl => hAB_sep l (lt_trans hl hj))]
    exact inUVBox_union
      (inUVBox_mono (hA.2.2.2 j hj) (le_refl _) (le_refl _) (le_refl _) hhiA)
      (inUVBox_mono (hB.2.2.2 j hj) (le_refl _) (le_refl _) hloB (le_refl _))
  have hABC_sep : ∀ j < T_tile,
      BlockSep (bbmRun j (bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion iA iB)))
        (bbmRun j (bbmUnion (mirrorsConfig mC) iC)) :=
    fun j hj => blockSep_of_uv_gap (hAB_uv j hj) (hC.2.2.2 j hj)
      (Or.inr (Or.inr (Or.inl hgapBC)))
  have hABC_rearr : bbmUnion (mirrorsConfig (mA ++ mB ++ mC)) (bbmUnion iA (bbmUnion iB iC)) =
      bbmUnion (bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion iA iB))
        (bbmUnion (mirrorsConfig mC) iC) := by
    rw [mirrorsConfig_append]; funext p
    simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have hABC_rearr' : bbmUnion (mirrorsConfig (mA ++ mB ++ mC)) (bbmUnion oA (bbmUnion oB oC)) =
      bbmUnion (bbmUnion (mirrorsConfig (mA ++ mB)) (bbmUnion oA oB))
        (bbmUnion (mirrorsConfig mC) oC) := by
    rw [mirrorsConfig_append]; funext p
    simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  refine ⟨fun t => bbmRun_mirrors_append_fixed t hmAB_fix hC.1 hmABC_sep, ?_, ?_, fun j hj => ?_⟩
  · rw [mirrorsConfig_append]
    exact inUVBox_union
      (inUVBox_mono hmAB_uv (le_refl _) (le_refl _) (le_refl _) hhiAB)
      (inUVBox_mono hC.2.1 (le_refl _) (le_refl _) hloC (le_refl _))
  · rw [hABC_rearr, hABC_rearr', bbmRun_union_of_sep T_tile _ _ hABC_sep, hAB_run, hC.2.2.1]
  · rw [hABC_rearr, bbmRun_union_of_sep j _ _ (fun l hl => hABC_sep l (lt_trans hl hj))]
    exact inUVBox_union
      (inUVBox_mono (hAB_uv j hj) (le_refl _) (le_refl _) (le_refl _) hhiAB)
      (inUVBox_mono (hC.2.2.2 j hj) (le_refl _) (le_refl _) hloC (le_refl _))

/-- Exact soundness and UV-confinement of a single `BBMLayer` on `M` lanes at column `s`. -/
theorem layer_spec (M : ℕ) (s : ℤ) (layer : BBMLayer) (st : List Bool)
    (hval : layerValid M layer st) :
    (∀ t, bbmRun t (mirrorsConfig (layerMirrors M s layer)) =
      mirrorsConfig (layerMirrors M s layer)) ∧
    InUVBox (U_tile * s + 10) (U_tile * s + 1014) (-120) (D_lane * (M - 1 : ℤ) + 120)
      (mirrorsConfig (layerMirrors M s layer)) ∧
    bbmRun T_tile (bbmUnion (mirrorsConfig (layerMirrors M s layer))
        (laneSignals M (U_tile * s) st)) =
      bbmUnion (mirrorsConfig (layerMirrors M s layer))
        (laneSignals M (U_tile * (s + 1)) (layerEval M layer st)) ∧
    ∀ j < T_tile, InUVBox (U_tile * s) (U_tile * s + 1026) (-120) (D_lane * (M - 1 : ℤ) + 120)
      (bbmRun j (bbmUnion (mirrorsConfig (layerMirrors M s layer))
        (laneSignals M (U_tile * s) st))) := by
  rcases hval with ⟨hlen, hv⟩
  cases layer with
  | delayAll =>
    have h := delayStrip_spec s st 0 M
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_sub, Int.zero_add] at h
    exact h
  | swapAt k =>
    dsimp only at hv
    simp only [layerMirrors, layerEval, hv, ↓reduceIte]
    have hsplit_in : laneSignals M (U_tile * s) st =
        bbmUnion (rangeSignals (U_tile * s) st 0 k)
          (bbmUnion (bbmUnion (optSig (st.getD k false) (sigSE_uv (U_tile * s) (D_lane * k)))
              (optSig (st.getD (k + 1) false) (sigSE_uv (U_tile * s) (D_lane * (k + 1)))))
            (rangeSignals (U_tile * s) st (k + 2) (M - (k + 2)))) := by
      unfold laneSignals
      have hM : M = k + (2 + (M - (k + 2))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      simp only [rangeSignals, bbmUnion_empty_right, Nat.zero_add, Int.natCast_add, Int.ofNat_one]
    have hsplit_out : laneSignals M (U_tile * (s + 1)) (bbmSwapList st k (k + 1)) =
        bbmUnion (rangeSignals (U_tile * (s + 1)) st 0 k)
          (bbmUnion (bbmUnion (optSig (st.getD (k + 1) false)
                (sigSE_uv (U_tile * (s + 1)) (D_lane * k)))
              (optSig (st.getD k false) (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1)))))
            (rangeSignals (U_tile * (s + 1)) st (k + 2) (M - (k + 2)))) := by
      unfold laneSignals
      have hM : M = k + (2 + (M - (k + 2))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      have hA_eq := rangeSignals_congr (U_tile * (s + 1)) (bbmSwapList st k (k + 1)) st 0 k
        (fun i _ h2 => by
          rw [bbmSwapList, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hC_eq := rangeSignals_congr (U_tile * (s + 1)) (bbmSwapList st k (k + 1)) st
        (k + 2) (M - (k + 2))
        (fun i h1 _ => by
          rw [bbmSwapList, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hk0 : (bbmSwapList st k (k + 1)).getD k false = st.getD (k + 1) false := by
        rw [bbmSwapList, getD_set_ne _ _ _ _ (by omega), getD_set_eq_of_lt _ _ _ (by omega)]
      have hk1 : (bbmSwapList st k (k + 1)).getD (k + 1) false = st.getD k false := by
        rw [bbmSwapList, getD_set_eq_of_lt _ _ _ (by simp; omega)]
      rw [Nat.zero_add, hA_eq, hC_eq]
      simp only [rangeSignals, bbmUnion_empty_right, Int.natCast_add, Int.ofNat_one]
      rw [hk0, hk1]
    rw [hsplit_in, hsplit_out]
    have hA := delayStrip_spec s st 0 k
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_sub, Int.zero_add] at hA
    have hB := shifted_subSwap_spec s k (st.getD k false) (st.getD (k + 1) false)
    have hC := delayStrip_spec s st (k + 2) (M - (k + 2))
    have hC_hi : ((k + 2 : ℕ) : ℤ) + ((M - (k + 2) : ℕ) : ℤ) - 1 = (M : ℤ) - 1 := by omega
    rw [hC_hi] at hC
    exact combine_three_strips (span := 2) (by omega) (by decide) hA
      ⟨hB.1,
        inUVBox_mono hB.2.1 (le_refl _) (le_refl _) (le_refl _) (by simp [D_lane_def]; omega),
        hB.2.2.1,
        fun j hj => inUVBox_mono (hB.2.2.2 j hj) (le_refl _) (le_refl _) (le_refl _)
          (by simp [D_lane_def]; omega)⟩ hC
  | switchAt k =>
    rcases hv with ⟨hk2, hzk⟩
    simp only [layerMirrors, layerEval, hk2, ↓reduceIte]
    set x := st.getD (k + 1) false; set c := st.getD (k + 2) false
    have hsplit_in : laneSignals M (U_tile * s) st =
        bbmUnion (rangeSignals (U_tile * s) st 0 k)
          (bbmUnion (bbmUnion (optSig x (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
              (optSig c (sigSE_uv (U_tile * s) (D_lane * (k + 2)))))
            (rangeSignals (U_tile * s) st (k + 3) (M - (k + 3)))) := by
      unfold laneSignals
      have hM : M = k + (3 + (M - (k + 3))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      have hk11 : k + 1 + 1 = k + 2 := by omega
      have hkz2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by omega
      simp only [rangeSignals, bbmUnion_empty_right, Nat.zero_add, hk11, hkz2,
        Int.natCast_add, Int.ofNat_one]
      rw [hzk, optSig_false, bbmUnion_empty_left]
    have hsplit_out : laneSignals M (U_tile * (s + 1))
          ((st.set k (!c && x)).set (k + 1) (c && x)) =
        bbmUnion (rangeSignals (U_tile * (s + 1)) st 0 k)
          (bbmUnion (bbmUnion (optSig (!c && x) (sigSE_uv (U_tile * (s + 1)) (D_lane * k)))
              (bbmUnion (optSig (c && x) (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1))))
                (optSig c (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2))))))
            (rangeSignals (U_tile * (s + 1)) st (k + 3) (M - (k + 3)))) := by
      unfold laneSignals
      have hM : M = k + (3 + (M - (k + 3))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      have hA_eq := rangeSignals_congr (U_tile * (s + 1))
        ((st.set k (!c && x)).set (k + 1) (c && x)) st 0 k
        (fun i _ h2 => by rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hC_eq := rangeSignals_congr (U_tile * (s + 1))
        ((st.set k (!c && x)).set (k + 1) (c && x)) st (k + 3) (M - (k + 3))
        (fun i h1 _ => by rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hk0 : ((st.set k (!c && x)).set (k + 1) (c && x)).getD k false = (!c && x) := by
        rw [getD_set_ne _ _ _ _ (by omega), getD_set_eq_of_lt _ _ _ (by omega)]
      have hk1 : ((st.set k (!c && x)).set (k + 1) (c && x)).getD (k + 1) false = (c && x) := by
        rw [getD_set_eq_of_lt _ _ _ (by simp; omega)]
      have hk2' : ((st.set k (!c && x)).set (k + 1) (c && x)).getD (k + 2) false = c := by
        rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      rw [Nat.zero_add, hA_eq, hC_eq]
      have hk11 : k + 1 + 1 = k + 2 := by omega
      have hkz2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by omega
      simp only [rangeSignals, bbmUnion_empty_right, hk11, hkz2, Int.natCast_add, Int.ofNat_one]
      rw [hk0, hk1, hk2']
    rw [hsplit_in, hsplit_out]
    have hA := delayStrip_spec s st 0 k
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_sub, Int.zero_add] at hA
    have hB := shifted_stdSwitch_spec s k x c
    have hC := delayStrip_spec s st (k + 3) (M - (k + 3))
    have hC_hi : ((k + 3 : ℕ) : ℤ) + ((M - (k + 3) : ℕ) : ℤ) - 1 = (M : ℤ) - 1 := by omega
    rw [hC_hi] at hC
    exact combine_three_strips (span := 3) (by omega) (by decide) hA
      ⟨hB.1,
        inUVBox_mono hB.2.1 (le_refl _) (le_refl _) (le_refl _) (by simp [D_lane_def]; omega),
        hB.2.2.1,
        fun j hj => inUVBox_mono (hB.2.2.2 j hj) (le_refl _) (le_refl _) (le_refl _)
          (by simp [D_lane_def]; omega)⟩ hC
  | invSwitchAt k =>
    rcases hv with ⟨hk2, x, hxk0, hxk1⟩
    simp only [layerMirrors, layerEval, hk2, ↓reduceIte]
    set c := st.getD (k + 2) false
    have hor : ((!c && x) || (c && x)) = x := by cases c <;> cases x <;> rfl
    have hsplit_in : laneSignals M (U_tile * s) st =
        bbmUnion (rangeSignals (U_tile * s) st 0 k)
          (bbmUnion (bbmUnion (optSig (!c && x) (sigSE_uv (U_tile * s) (D_lane * k)))
              (bbmUnion (optSig (c && x) (sigSE_uv (U_tile * s) (D_lane * (k + 1))))
                (optSig c (sigSE_uv (U_tile * s) (D_lane * (k + 2))))))
            (rangeSignals (U_tile * s) st (k + 3) (M - (k + 3)))) := by
      unfold laneSignals
      have hM : M = k + (3 + (M - (k + 3))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      have hk11 : k + 1 + 1 = k + 2 := by omega
      have hkz2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by omega
      simp only [rangeSignals, bbmUnion_empty_right, Nat.zero_add, hk11, hkz2,
        Int.natCast_add, Int.ofNat_one]
      rw [hxk0, hxk1]
    have hsplit_out : laneSignals M (U_tile * (s + 1))
          ((st.set k false).set (k + 1) (st.getD k false || st.getD (k + 1) false)) =
        bbmUnion (rangeSignals (U_tile * (s + 1)) st 0 k)
          (bbmUnion (bbmUnion (optSig x (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 1))))
              (optSig c (sigSE_uv (U_tile * (s + 1)) (D_lane * (k + 2)))))
            (rangeSignals (U_tile * (s + 1)) st (k + 3) (M - (k + 3)))) := by
      unfold laneSignals
      have hM : M = k + (3 + (M - (k + 3))) := by omega
      conv_lhs => rw [hM]
      rw [rangeSignals_add, rangeSignals_add]
      have hA_eq := rangeSignals_congr (U_tile * (s + 1))
        ((st.set k false).set (k + 1) (st.getD k false || st.getD (k + 1) false)) st 0 k
        (fun i _ h2 => by rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hC_eq := rangeSignals_congr (U_tile * (s + 1))
        ((st.set k false).set (k + 1) (st.getD k false || st.getD (k + 1) false)) st
        (k + 3) (M - (k + 3))
        (fun i h1 _ => by rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)])
      have hk0 : ((st.set k false).set (k + 1)
            (st.getD k false || st.getD (k + 1) false)).getD k false = false := by
        rw [getD_set_ne _ _ _ _ (by omega), getD_set_eq_of_lt _ _ _ (by omega)]
      have hk1 : ((st.set k false).set (k + 1)
            (st.getD k false || st.getD (k + 1) false)).getD (k + 1) false = x := by
        rw [getD_set_eq_of_lt _ _ _ (by simp; omega), hxk0, hxk1, hor]
      have hk2' : ((st.set k false).set (k + 1)
            (st.getD k false || st.getD (k + 1) false)).getD (k + 2) false = c := by
        rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      rw [Nat.zero_add, hA_eq, hC_eq]
      have hk11 : k + 1 + 1 = k + 2 := by omega
      have hkz2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by omega
      simp only [rangeSignals, bbmUnion_empty_right, hk11, hkz2, Int.natCast_add, Int.ofNat_one]
      rw [hk0, hk1, hk2', optSig_false, bbmUnion_empty_left]
    rw [hsplit_in, hsplit_out]
    have hA := delayStrip_spec s st 0 k
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_sub, Int.zero_add] at hA
    have hB := shifted_stdInvSwitch_spec s k x c
    have hC := delayStrip_spec s st (k + 3) (M - (k + 3))
    have hC_hi : ((k + 3 : ℕ) : ℤ) + ((M - (k + 3) : ℕ) : ℤ) - 1 = (M : ℤ) - 1 := by omega
    rw [hC_hi] at hC
    exact combine_three_strips (span := 3) (by omega) (by decide) hA
      ⟨hB.1,
        inUVBox_mono hB.2.1 (le_refl _) (le_refl _) (le_refl _) (by simp [D_lane_def]; omega),
        hB.2.2.1,
        fun j hj => inUVBox_mono (hB.2.2.2 j hj) (le_refl _) (le_refl _) (le_refl _)
          (by simp [D_lane_def]; omega)⟩ hC

/-! ### Sequential Multi-Layer Composition (`circuit_forward_spec`) -/

/-- Mirrors of a sequence of layers `ls` on `M` lanes starting at column `s`. -/
@[expose] def circuitMirrors (M : ℕ) (s : ℤ) : List BBMLayer → List Mirror
  | [] => []
  | l :: rest => layerMirrors M s l ++ circuitMirrors M (s + 1) rest

/-- Boolean evaluation of a sequence of `BBMLayer`s. -/
@[expose] def evalLayers (M : ℕ) : List BBMLayer → List Bool → List Bool
  | [], st => st
  | l :: rest, st => evalLayers M rest (layerEval M l st)

@[simp] theorem length_evalLayers (M : ℕ) (ls : List BBMLayer) (st : List Bool) :
    (evalLayers M ls st).length = st.length := by
  induction ls generalizing st with
  | nil => rfl
  | cons l rest ih => simp [evalLayers, ih]

/-- Validity of a sequence of `BBMLayer`s on initial lane state `st`. -/
@[expose] def layersValid (M : ℕ) : List BBMLayer → List Bool → Prop
  | [], st => st.length = M
  | l :: rest, st => layerValid M l st ∧ layersValid M rest (layerEval M l st)

/-- Forward circuit composition theorem: running `ls.length * T_tile` steps evaluates `evalLayers`
and keeps all live cells inside `[U_tile*s, U_tile*(s+ls.length)+2] × [-120, 256*(M-1)+120]`. -/
theorem circuit_forward_spec (M : ℕ) (s : ℤ) (ls : List BBMLayer) (st : List Bool)
    (hv : layersValid M ls st) :
    (∀ t, bbmRun t (mirrorsConfig (circuitMirrors M s ls)) =
      mirrorsConfig (circuitMirrors M s ls)) ∧
    InUVBox (U_tile * s + 10) (U_tile * (s + ls.length) - 10) (-120) (D_lane * (M - 1 : ℤ) + 120)
      (mirrorsConfig (circuitMirrors M s ls)) ∧
    bbmRun (ls.length * T_tile) (bbmUnion (mirrorsConfig (circuitMirrors M s ls))
        (laneSignals M (U_tile * s) st)) =
      bbmUnion (mirrorsConfig (circuitMirrors M s ls))
        (laneSignals M (U_tile * (s + ls.length)) (evalLayers M ls st)) ∧
    ∀ j < ls.length * T_tile,
      InUVBox (U_tile * s) (U_tile * (s + ls.length) + 2) (-120) (D_lane * (M - 1 : ℤ) + 120)
        (bbmRun j (bbmUnion (mirrorsConfig (circuitMirrors M s ls))
          (laneSignals M (U_tile * s) st))) := by
  induction ls generalizing s st with
  | nil =>
    simp only [circuitMirrors, evalLayers, List.length_nil, Nat.zero_mul, Int.ofNat_zero,
      Int.add_zero]
    have hm : mirrorsConfig [] = bbmEmpty := rfl
    rw [hm, bbmUnion_empty_left]
    exact ⟨fun t => bbmRun_empty t, inUVBox_empty _ _ _ _, rfl, fun j hj => by omega⟩
  | cons l rest ih =>
    rcases hv with ⟨hl, hrest⟩
    have h1 := layer_spec M s l st hl
    have h2 := ih (s + 1) (layerEval M l st) hrest
    set m1 := layerMirrors M s l
    set m2 := circuitMirrors M (s + 1) rest
    have hgapM : U_tile * s + 1014 + 4 ≤ U_tile * (s + 1) + 10 := by simp [U_tile_def]; omega
    have hgap1 : U_tile * s + 1026 + 4 ≤ U_tile * (s + 1) + 10 := by simp [U_tile_def]; omega
    have hgap2 : U_tile * s + 1014 + 4 ≤ U_tile * (s + 1) := by simp [U_tile_def]; omega
    have hm_sep : BlockSep (mirrorsConfig m1) (mirrorsConfig m2) :=
      blockSep_of_uv_gap h1.2.1 h2.2.1 (Or.inl hgapM)
    have hlen_eq : (s + 1 + (rest.length : ℤ)) = s + ((l :: rest).length : ℤ) := by
      simp; omega
    have hhiM1 : U_tile * s + 1014 ≤ U_tile * (s + ((l :: rest).length : ℤ)) - 10 := by
      simp [U_tile_def]; omega
    have hloM2 : U_tile * s + 10 ≤ U_tile * (s + 1) + 10 := by simp only [U_tile_def]; omega
    have hhi1 : U_tile * s + 1026 ≤ U_tile * (s + ((l :: rest).length : ℤ)) + 2 := by
      simp [U_tile_def]; omega
    have hlo2 : U_tile * s ≤ U_tile * (s + 1) := by simp only [U_tile_def]; omega
    -- Stage 1: T_tile steps through layer `l` while `m2` sits stationary to the right
    have hsep1 : ∀ j < T_tile,
        BlockSep (bbmRun j (bbmUnion (mirrorsConfig m1) (laneSignals M (U_tile * s) st)))
          (bbmRun j (mirrorsConfig m2)) := fun j hj => by
      rw [h2.1 j]
      exact blockSep_of_uv_gap (h1.2.2.2 j hj) h2.2.1 (Or.inl hgap1)
    have hrearr1 : bbmUnion (mirrorsConfig (m1 ++ m2)) (laneSignals M (U_tile * s) st) =
        bbmUnion (bbmUnion (mirrorsConfig m1) (laneSignals M (U_tile * s) st))
          (mirrorsConfig m2) := by
      rw [mirrorsConfig_append]; funext p
      simp [bbmUnion_def, Bool.or_comm, Bool.or_left_comm]
    have hrearr1' : bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * (s + 1)) (layerEval M l st)) =
        bbmUnion (bbmUnion (mirrorsConfig m1)
            (laneSignals M (U_tile * (s + 1)) (layerEval M l st)))
          (mirrorsConfig m2) := by
      rw [mirrorsConfig_append]; funext p
      simp [bbmUnion_def, Bool.or_comm, Bool.or_left_comm]
    have hstage1 : bbmRun T_tile (bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * s) st)) =
        bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * (s + 1)) (layerEval M l st)) := by
      rw [hrearr1, hrearr1', bbmRun_union_of_sep T_tile _ _ hsep1, h1.2.2.1, h2.1 T_tile]
    have huv1 : ∀ j < T_tile,
        InUVBox (U_tile * s) (U_tile * (s + ((l :: rest).length : ℤ)) + 2)
          (-120) (D_lane * (M - 1 : ℤ) + 120)
          (bbmRun j (bbmUnion (mirrorsConfig (m1 ++ m2)) (laneSignals M (U_tile * s) st))) := by
      intro j hj
      rw [hrearr1, bbmRun_union_of_sep j _ _ (fun r hr => hsep1 r (lt_trans hr hj)), h2.1 j]
      exact inUVBox_union
        (inUVBox_mono (h1.2.2.2 j hj) (le_refl _) hhi1 (le_refl _) (le_refl _))
        (inUVBox_mono h2.2.1 (by simp [U_tile_def]; omega) (by rw [hlen_eq]; omega)
          (le_refl _) (le_refl _))
    -- Stage 2: rest.length * T_tile steps through `rest` while `m1` sits stationary to the left
    have hsep2 : ∀ j < rest.length * T_tile,
        BlockSep (bbmRun j (mirrorsConfig m1))
          (bbmRun j (bbmUnion (mirrorsConfig m2)
            (laneSignals M (U_tile * (s + 1)) (layerEval M l st)))) := fun j hj => by
      rw [h1.1 j]
      exact blockSep_of_uv_gap h1.2.1 (h2.2.2.2 j hj) (Or.inl hgap2)
    have hrearr2 : bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * (s + 1)) (layerEval M l st)) =
        bbmUnion (mirrorsConfig m1)
          (bbmUnion (mirrorsConfig m2)
            (laneSignals M (U_tile * (s + 1)) (layerEval M l st))) := by
      rw [mirrorsConfig_append]; funext p; simp [bbmUnion_def, Bool.or_assoc]
    have hrearr2' : bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * (s + ((l :: rest).length : ℤ)))
            (evalLayers M rest (layerEval M l st))) =
        bbmUnion (mirrorsConfig m1)
          (bbmUnion (mirrorsConfig m2)
            (laneSignals M (U_tile * (s + 1 + rest.length))
              (evalLayers M rest (layerEval M l st)))) := by
      rw [hlen_eq, mirrorsConfig_append]; funext p; simp [bbmUnion_def, Bool.or_assoc]
    have hstage2 : bbmRun (rest.length * T_tile)
          (bbmUnion (mirrorsConfig (m1 ++ m2))
            (laneSignals M (U_tile * (s + 1)) (layerEval M l st))) =
        bbmUnion (mirrorsConfig (m1 ++ m2))
          (laneSignals M (U_tile * (s + ((l :: rest).length : ℤ)))
            (evalLayers M rest (layerEval M l st))) := by
      rw [hrearr2, hrearr2', bbmRun_union_of_sep (rest.length * T_tile) _ _ hsep2,
        h1.1 (rest.length * T_tile), h2.2.2.1]
    have huv2 : ∀ j < rest.length * T_tile,
        InUVBox (U_tile * s) (U_tile * (s + ((l :: rest).length : ℤ)) + 2)
          (-120) (D_lane * (M - 1 : ℤ) + 120)
          (bbmRun j (bbmUnion (mirrorsConfig (m1 ++ m2))
            (laneSignals M (U_tile * (s + 1)) (layerEval M l st)))) := by
      intro j hj
      rw [hrearr2, bbmRun_union_of_sep j _ _ (fun r hr => hsep2 r (lt_trans hr hj)), h1.1 j]
      exact inUVBox_union
        (inUVBox_mono h1.2.1 (by omega) (by simp [U_tile_def]; omega) (le_refl _) (le_refl _))
        (inUVBox_mono (h2.2.2.2 j hj) hlo2 (by rw [hlen_eq]) (le_refl _) (le_refl _))
    simp only [circuitMirrors, evalLayers]
    have htime : (l :: rest).length * T_tile = T_tile + rest.length * T_tile := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ⟨fun t => bbmRun_mirrors_append_fixed t h1.1 h2.1 hm_sep, ?_, ?_, fun j hj => ?_⟩
    · rw [mirrorsConfig_append]
      exact inUVBox_union
        (inUVBox_mono h1.2.1 (le_refl _) hhiM1 (le_refl _) (le_refl _))
        (inUVBox_mono h2.2.1 hloM2 (by rw [hlen_eq]) (le_refl _) (le_refl _))
    · rw [htime, bbmRun_add_even T_tile _ (by decide), hstage1, hstage2]
    · by_cases hlt : j < T_tile
      · exact huv1 j hlt
      · have hrew : j = T_tile + (j - T_tile) := by omega
        rw [hrew, bbmRun_add_even T_tile _ (by decide), hstage1]
        exact huv2 (j - T_tile) (by omega)

theorem delayStripMirrors_zero (s : ℤ) (a : ℕ) : delayStripMirrors s a 0 = [] := rfl

theorem delayStripMirrors_succ (s : ℤ) (a n : ℕ) :
    delayStripMirrors s a (n + 1) =
      shiftMirrors (tileA s a) (tileB s a) subDelayMirrors ++ delayStripMirrors s (a + 1) n := rfl

theorem rangeSignals_zero (u : ℤ) (st : List Bool) (a : ℕ) :
    rangeSignals u st a 0 = bbmEmpty := rfl

theorem rangeSignals_succ (u : ℤ) (st : List Bool) (a n : ℕ) :
    rangeSignals u st a (n + 1) =
      bbmUnion (optSig (st.getD a false) (sigSE_uv u (D_lane * a)))
        (rangeSignals u st (a + 1) n) := rfl

theorem laneSignals_def (M : ℕ) (u : ℤ) (st : List Bool) :
    laneSignals M u st = rangeSignals u st 0 M := rfl

theorem bbmSwapList_def (st : List Bool) (i j : ℕ) :
    bbmSwapList st i j = (st.set i (st.getD j false)).set j (st.getD i false) := rfl

theorem layerEval_def (M : ℕ) (layer : BBMLayer) (st : List Bool) :
    layerEval M layer st = match layer with
      | .delayAll => st
      | .swapAt k => if k + 1 < M then bbmSwapList st k (k + 1) else st
      | .switchAt k =>
        if k + 2 < M then
          let x := st.getD (k + 1) false
          let c := st.getD (k + 2) false
          (st.set k (!c && x)).set (k + 1) (c && x)
        else st
      | .invSwitchAt k =>
        if k + 2 < M then
          let a := st.getD k false
          let b := st.getD (k + 1) false
          (st.set k false).set (k + 1) (a || b)
        else st := rfl

theorem layerValid_def (M : ℕ) (layer : BBMLayer) (st : List Bool) :
    layerValid M layer st ↔
      st.length = M ∧
      match layer with
      | .delayAll => True
      | .swapAt k => k + 1 < M
      | .switchAt k => k + 2 < M ∧ st.getD k false = false
      | .invSwitchAt k =>
        k + 2 < M ∧ ∃ x,
          st.getD k false = (!(st.getD (k + 2) false) && x) ∧
          st.getD (k + 1) false = (st.getD (k + 2) false && x) := Iff.rfl

theorem circuitMirrors_nil (M : ℕ) (s : ℤ) : circuitMirrors M s [] = [] := rfl

theorem circuitMirrors_cons (M : ℕ) (s : ℤ) (l : BBMLayer) (rest : List BBMLayer) :
    circuitMirrors M s (l :: rest) = layerMirrors M s l ++ circuitMirrors M (s + 1) rest := rfl

theorem evalLayers_nil (M : ℕ) (st : List Bool) : evalLayers M [] st = st := rfl

theorem evalLayers_cons (M : ℕ) (l : BBMLayer) (rest : List BBMLayer) (st : List Bool) :
    evalLayers M (l :: rest) st = evalLayers M rest (layerEval M l st) := rfl

theorem layersValid_nil (M : ℕ) (st : List Bool) : layersValid M [] st ↔ st.length = M := Iff.rfl

theorem layersValid_cons (M : ℕ) (l : BBMLayer) (rest : List BBMLayer) (st : List Bool) :
    layersValid M (l :: rest) st ↔
      layerValid M l st ∧ layersValid M rest (layerEval M l st) := Iff.rfl

end Papers.arxiv_2112_11607
