/-
  BADE, L1b-i – the limit vorticity sits on the level set `ψ = ψE`
  =================================================================

  Setting of `RegularizedLoading.lean`.  For a regularised flow the vorticity is
  spread over the wake; for `g_ε` it is exponentially small except near the edge
  streamline.  Suppose along a sequence `εₙ → 0`
  * `ψₙ → ψ` locally uniformly on the closed half plane, `ψEₙ → ψE`;
  * the vorticity measures `μₙ` converge vaguely to `μ` (tested against continuous
    functions with compact support);
  * the mass of `μₙ` outside the layer `{x ≥ 0, |ψₙ - ψEₙ| ≤ δₙ}` tends to `0` on
    every compact set, for some `δₙ → 0` (`LayerConcentration`).
  Then `μ` is concentrated on `{x ≥ 0, r ≥ 0, ψ = ψE}` (`measure_off_sheet_eq_zero`).
  This is measure theory only; no equation is used.

  Correction to the first sketch: exact support of the vorticity in the layer
  `{ψE - δ ≤ ψ ≤ ψE}` does not hold for `g_ε` (the density `r² H'(ψ)` is positive
  in the whole wake), so the hypothesis is that the mass outside the layer
  vanishes in the limit.  Exact support is the special case
  `layerConcentration_of_support`.

  L1b-i (`OpenSheetCompactness`) is then reduced to three named statements:
  * `OpenVorticityCompactness gfam`   (K, open) a sequence `εₙ → 0` along which the
      stream functions converge locally uniformly, the vorticity measures
      `vortMeasure` converge vaguely to a locally finite `ν`, the limit solves
      `L ψ = r ν` weakly in the open half plane (`WeakStokes`), and the limit has
      unit speed upstream;
  * `OpenLayerConcentration gfam`     (C, open) along every sequence `εₙ → 0` the
      vorticity concentrates at the edge streamline;
  * `StokesWeylLemma`                 (W, standard but not formalised) a
      continuous weak solution of `L ψ = 0` on an open subset of the open half
      plane is `C²` there and solves `L ψ = 0` classically (hypoellipticity of `L`
      off the axis; `Weyl.lean` proves the case of the Laplacian).

  Proved (no `sorry`, no `axiom`):
  * `measure_off_sheet_eq_zero`         the support statement above;
  * `layerConcentration_of_support`    exact support implies concentration;
  * `weakStokes_zero_off_sheet`        `ν` null off the level set gives the weak
      equation `L ψ = 0` on `{r > 0} \ {x ≥ 0, ψ = ψE}`;
  * `isOpen_offSheet`                  that set is open;
  * `openSheetCompactness_of_vorticity`   K ∧ C ∧ W ⊢ L1b-i;
  * `BADE_of_regularized_vorticity`    the reduction theorem with L1b-i replaced
      by K, C, W.

  Not proved: K, C and W.  K contains the passage of the weak equation to the
  limit and the uniform upstream behaviour; C needs control of the inverse trace
  `R` near `ψE` uniformly in `ε`.
-/
import Mathlib
import BADE.RegularizedLoading

open Filter Topology Set MeasureTheory Metric

namespace BADE

noncomputable section

/-! ### Layers, level set, vague convergence -/

/-- The layer around the edge streamline: downstream of the disc plane, in the
closed half plane, `|ψ - ψE| ≤ δ`. -/
def layerSet (ψ : ℝ × ℝ → ℝ) (ψE δ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ |ψ q - ψE| ≤ δ}

/-- The level set `{x ≥ 0, r ≥ 0, ψ = ψE}` where the sheet should sit. -/
def sheetSet (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ψ q = ψE}

/-- Vague convergence of measures on the plane. -/
def VagueTendsto (μn : ℕ → Measure (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ q, f q ∂(μn n)) atTop (𝓝 (∫ q, f q ∂μ))

/-- The mass of `μₙ` outside the layers tends to `0` on every compact set. -/
def LayerConcentration (μn : ℕ → Measure (ℝ × ℝ)) (ψn : ℕ → ℝ × ℝ → ℝ) (ψEn δn : ℕ → ℝ) :
    Prop :=
  ∀ K, IsCompact K → Tendsto (fun n => μn n (K \ layerSet (ψn n) (ψEn n) (δn n))) atTop (𝓝 0)

/-- Exact support in the layers implies concentration. -/
theorem layerConcentration_of_support {μn : ℕ → Measure (ℝ × ℝ)} {ψn : ℕ → ℝ × ℝ → ℝ}
    {ψEn δn : ℕ → ℝ} (h : ∀ n, μn n (layerSet (ψn n) (ψEn n) (δn n))ᶜ = 0) :
    LayerConcentration μn ψn ψEn δn := by
  intro K _
  have : ∀ n, μn n (K \ layerSet (ψn n) (ψEn n) (δn n)) = 0 := fun n =>
    measure_mono_null (fun q hq => hq.2) (h n)
  simp only [this]
  exact tendsto_const_nhds

/-! ### The support statement -/

theorem abs_fst_sub_le_dist (z q : ℝ × ℝ) : |z.1 - q.1| ≤ dist z q := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

theorem abs_snd_sub_le_dist (z q : ℝ × ℝ) : |z.2 - q.2| ≤ dist z q := by
  rw [Prod.dist_eq, ← Real.dist_eq (z.2)]; exact le_max_right _ _

/-- Away from the level set, a closed ball meets no layer for large `n`. -/
theorem eventually_ball_disjoint_layer {ψn : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    {ψEn δn : ℕ → ℝ} {ψE : ℝ} (hψ : TendstoLocallyUniformlyOn ψn ψ atTop closedHalfPlane)
    (hcont : ContinuousOn ψ closedHalfPlane) (hE : Tendsto ψEn atTop (𝓝 ψE))
    (hδ : Tendsto δn atTop (𝓝 0)) {q : ℝ × ℝ} (hq : q ∉ sheetSet ψ ψE) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall q ρ, z ∉ layerSet (ψn n) (ψEn n) (δn n) := by
  by_cases h1 : q.1 < 0
  · refine ⟨-q.1 / 2, by linarith, Eventually.of_forall fun n z hz hzL => ?_⟩
    have h := (abs_le.1 ((abs_fst_sub_le_dist z q).trans (mem_closedBall.1 hz))).2
    linarith [hzL.1]
  by_cases h2 : q.2 < 0
  · refine ⟨-q.2 / 2, by linarith, Eventually.of_forall fun n z hz hzL => ?_⟩
    have h := (abs_le.1 ((abs_snd_sub_le_dist z q).trans (mem_closedBall.1 hz))).2
    linarith [hzL.2.1]
  simp only [not_lt] at h1 h2
  have hne : ψ q ≠ ψE := fun h => hq ⟨h1, h2, h⟩
  set η := |ψ q - ψE| / 4 with hη
  have hηpos : 0 < η := by
    have := abs_pos.2 (sub_ne_zero.2 hne); positivity
  have hqH : q ∈ closedHalfPlane := h2
  obtain ⟨ρ₁, hρ₁, hc⟩ := Metric.continuousWithinAt_iff.1 (hcont q hqH) η hηpos
  obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hψ η hηpos q hqH
  obtain ⟨ρ₂, hρ₂, hsub⟩ := Metric.mem_nhdsWithin_iff.1 ht
  have hE' : ∀ᶠ n in atTop, dist (ψEn n) ψE < η := Metric.tendsto_nhds.1 hE η hηpos
  have hδ' : ∀ᶠ n in atTop, δn n < η := hδ.eventually (gt_mem_nhds hηpos)
  have hmin : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  refine ⟨min ρ₁ ρ₂ / 2, by positivity, ?_⟩
  filter_upwards [hev, hE', hδ'] with n hn hEn hδn z hz hzL
  have hzq : dist z q < min ρ₁ ρ₂ := lt_of_le_of_lt (mem_closedBall.1 hz) (half_lt_self hmin)
  have hzH : z ∈ closedHalfPlane := hzL.2.1
  have h1' := hc hzH (lt_of_lt_of_le hzq (min_le_left _ _))
  have h2' := hn z (hsub ⟨mem_ball.2 (lt_of_lt_of_le hzq (min_le_right _ _)), hzH⟩)
  rw [Real.dist_eq] at h1' h2' hEn
  obtain ⟨a1, a2⟩ := abs_lt.1 h1'
  obtain ⟨b1, b2⟩ := abs_lt.1 h2'
  obtain ⟨c1, c2⟩ := abs_le.1 hzL.2.2
  obtain ⟨d1, d2⟩ := abs_lt.1 hEn
  have : |ψ q - ψE| < 4 * η := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- A bump function: `1` on `closedBall q (ρ/2)`, `0` off `closedBall q ρ`. -/
def bump (q : ℝ × ℝ) (ρ : ℝ) (z : ℝ × ℝ) : ℝ := min 1 (max 0 (2 - 2 * dist z q / ρ))

theorem bump_continuous (q : ℝ × ℝ) (ρ : ℝ) : Continuous (bump q ρ) :=
  continuous_const.min (continuous_const.max (continuous_const.sub
    ((continuous_const.mul (continuous_id.dist continuous_const)).div_const ρ)))

theorem bump_nonneg {q z : ℝ × ℝ} {ρ : ℝ} : 0 ≤ bump q ρ z :=
  le_min zero_le_one (le_max_left _ _)

theorem bump_le_one {q z : ℝ × ℝ} {ρ : ℝ} : bump q ρ z ≤ 1 := min_le_left _ _

theorem bump_eq_zero {q z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∉ closedBall q ρ) :
    bump q ρ z = 0 := by
  have h1 : ρ < dist z q := not_le.1 hz
  have h2 : 2 - 2 * dist z q / ρ ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hρ]; linarith
  simp [bump, max_eq_left h2]

theorem bump_eq_one {q z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∈ closedBall q (ρ / 2)) :
    bump q ρ z = 1 := by
  have h1 : dist z q ≤ ρ / 2 := hz
  have h2 : 2 * dist z q / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
  exact min_eq_left (le_trans (by linarith) (le_max_right _ _))

theorem bump_hasCompactSupport {q : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (bump q ρ) :=
  HasCompactSupport.intro (isCompact_closedBall q ρ) fun _ hz => bump_eq_zero hρ hz

theorem bump_le_indicator {q z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    bump q ρ z ≤ (closedBall q ρ).indicator 1 z := by
  by_cases hz : z ∈ closedBall q ρ
  · simp only [indicator_of_mem hz, Pi.one_apply]; exact bump_le_one
  · rw [bump_eq_zero hρ hz]; exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem indicator_le_bump {q z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    (closedBall q (ρ / 2)).indicator 1 z ≤ bump q ρ z := by
  by_cases hz : z ∈ closedBall q (ρ / 2)
  · simp only [indicator_of_mem hz, Pi.one_apply, bump_eq_one hρ hz, le_refl]
  · simp only [indicator_of_notMem hz]; exact bump_nonneg

theorem integrable_indicator_closedBall {ν : Measure (ℝ × ℝ)} {q : ℝ × ℝ} {ρ : ℝ}
    (hfin : ν (closedBall q ρ) ≠ ⊤) :
    Integrable ((closedBall q ρ).indicator (1 : ℝ × ℝ → ℝ)) ν :=
  (integrableOn_const (C := (1 : ℝ)) hfin).integrable_indicator measurableSet_closedBall

theorem integrable_bump {ν : Measure (ℝ × ℝ)} {q : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : ν (closedBall q ρ) ≠ ⊤) : Integrable (bump q ρ) ν :=
  (integrable_indicator_closedBall hfin).mono' (bump_continuous q ρ).aestronglyMeasurable
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg bump_nonneg]; exact bump_le_indicator hρ)

theorem integral_bump_le {ν : Measure (ℝ × ℝ)} {q : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : ν (closedBall q ρ) ≠ ⊤) : ∫ z, bump q ρ z ∂ν ≤ ν.real (closedBall q ρ) := by
  rw [← integral_indicator_one measurableSet_closedBall]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => bump_nonneg)
    (integrable_indicator_closedBall hfin) (Eventually.of_forall fun _ => bump_le_indicator hρ)

theorem measureReal_le_integral_bump {ν : Measure (ℝ × ℝ)} {q : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : ν (closedBall q ρ) ≠ ⊤) : ν.real (closedBall q (ρ / 2)) ≤ ∫ z, bump q ρ z ∂ν := by
  rw [← integral_indicator_one measurableSet_closedBall]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    (integrable_bump hρ hfin) (Eventually.of_forall fun _ => indicator_le_bump hρ)

/-- **The limit vorticity is concentrated on the level set.**  If `ψₙ → ψ`
locally uniformly on the closed half plane, `ψEₙ → ψE`, `δₙ → 0`, the mass of
`μₙ` outside the layers `{x ≥ 0, |ψₙ - ψEₙ| ≤ δₙ}` tends to `0` on compact sets,
and `μₙ → μ` vaguely, then `μ` vanishes off `{x ≥ 0, r ≥ 0, ψ = ψE}`. -/
theorem measure_off_sheet_eq_zero {μn : ℕ → Measure (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)}
    (hfinn : ∀ n K, IsCompact K → μn n K ≠ ⊤) (hfin : ∀ K, IsCompact K → μ K ≠ ⊤)
    {ψn : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} {ψEn δn : ℕ → ℝ} {ψE : ℝ}
    (hψ : TendstoLocallyUniformlyOn ψn ψ atTop closedHalfPlane)
    (hcont : ContinuousOn ψ closedHalfPlane) (hE : Tendsto ψEn atTop (𝓝 ψE))
    (hδ : Tendsto δn atTop (𝓝 0)) (hconc : LayerConcentration μn ψn ψEn δn)
    (hvague : VagueTendsto μn μ) : μ (sheetSet ψ ψE)ᶜ = 0 := by
  apply measure_null_of_locally_null
  intro q hq
  obtain ⟨ρ, hρ, hev⟩ := eventually_ball_disjoint_layer hψ hcont hE hδ hq
  refine ⟨closedBall q (ρ / 2), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q (half_pos hρ)),
    ?_⟩
  have hB : IsCompact (closedBall q ρ) := isCompact_closedBall q ρ
  have hmass : Tendsto (fun n => (μn n).real (closedBall q ρ)) atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconc _ hB)
    rw [ENNReal.toReal_zero] at h0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · exact Eventually.of_forall fun n => measureReal_nonneg
    · filter_upwards [hev] with n hn
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top (hfinn n _ hB) (measure_mono sdiff_subset))
        (measure_mono fun z hz => ⟨hz, hn z hz⟩)
  have hint : Tendsto (fun n => ∫ z, bump q ρ z ∂(μn n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
      (fun n => integral_nonneg fun _ => bump_nonneg)
      (fun n => integral_bump_le hρ (hfinn n _ hB))
  have hzero : ∫ z, bump q ρ z ∂μ = 0 :=
    tendsto_nhds_unique (hvague _ (bump_continuous q ρ) (bump_hasCompactSupport hρ)) hint
  have hle := measureReal_le_integral_bump (ν := μ) hρ (hfin _ hB)
  rw [hzero] at hle
  exact (measureReal_eq_zero_iff (hfin _ (isCompact_closedBall _ _))).1
    (le_antisymm hle measureReal_nonneg)

/-! ### The weak equation off the level set -/

/-- Vorticity measure of a flow: density `L ψ / r` (the azimuthal vorticity up to
the sign convention) on the set where `ψ` is smooth. -/
def vortMeasure (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (smoothSet ψ ψE)).withDensity fun q => ENNReal.ofReal (stokesL ψ q / q.2)

/-- Formal adjoint of `L`: `L* φ = φ_rr + (φ / r)_r + φ_xx`. -/
def stokesLAdj (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  d22 φ q + d2 (fun p => φ p / p.2) q + d11 φ q

/-- `L ψ = r ν` weakly in the open half plane. -/
def WeakStokes (ψ : ℝ × ℝ → ℝ) (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ halfPlane →
    ∫ q, ψ q * stokesLAdj φ q = ∫ q, q.2 * φ q ∂ν

/-- The open half plane without the level set `{x ≥ 0, ψ = ψE}` (the set of
`SheetLimit.smooth`). -/
def offSheet (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ ¬(0 ≤ q.1 ∧ ψ q = ψE)}

theorem isOpen_offSheet {ψ : ℝ × ℝ → ℝ} {ψE : ℝ} (hcont : ContinuousOn ψ halfPlane) :
    IsOpen (offSheet ψ ψE) := by
  have hH : IsOpen halfPlane := isOpen_lt continuous_const continuous_snd
  have hc : ContinuousOn (fun q : ℝ × ℝ => (q.1, ψ q)) halfPlane :=
    continuous_fst.continuousOn.prodMk hcont
  have ho := hc.isOpen_inter_preimage hH
    (show IsClosed (Ici (0 : ℝ) ×ˢ ({ψE} : Set ℝ)) from isClosed_Ici.prod isClosed_singleton).isOpen_compl
  convert ho using 1
  ext q
  simp [offSheet, halfPlane]

/-- **Weak equation off the level set.**  If `L ψ = r ν` weakly and `ν` vanishes
off the level set, then `ψ` is weakly `L`-harmonic on `offSheet ψ ψE`. -/
theorem weakStokes_zero_off_sheet {ψ : ℝ × ℝ → ℝ} {ψE : ℝ} {ν : Measure (ℝ × ℝ)}
    (hW : WeakStokes ψ ν) (hν : ν (sheetSet ψ ψE)ᶜ = 0) :
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ offSheet ψ ψE →
      ∫ q, ψ q * stokesLAdj φ q = 0 := by
  intro φ h1 h2 h3
  rw [hW φ h1 h2 (h3.trans fun q hq => hq.1)]
  apply integral_eq_zero_of_ae
  have hae : ∀ᵐ q ∂ν, q ∈ sheetSet ψ ψE := mem_ae_iff.2 hν
  filter_upwards [hae] with q hq
  have : q ∉ tsupport φ := fun h => (h3 h).2 ⟨hq.1, hq.2.2⟩
  simp [image_eq_zero_of_notMem_tsupport this]

/-! ### Reduction of L1b-i -/

/-- **Named hypothesis (standard, not formalised): Weyl's lemma for `L`.**  A
continuous weak solution of `L ψ = 0` on an open subset of the open half plane
is `C²` there and solves `L ψ = 0` classically.  (`L` is elliptic with smooth
coefficients off the axis; `Weyl.lean` proves the case of the Laplacian.) -/
def StokesWeylLemma : Prop :=
  ∀ (U : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ), IsOpen U → U ⊆ halfPlane → ContinuousOn ψ U →
    (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ q, ψ q * stokesLAdj φ q = 0) →
    ContDiffOn ℝ 2 ψ U ∧ ∀ q ∈ U, stokesL ψ q = 0

/-- **K (open): compactness with vorticity measures.**  Every family as in L1a
has a sequence `εₙ → 0` along which the stream functions converge locally
uniformly, the vorticity measures (finite on compact sets) converge vaguely to a
locally finite `ν`, the limit solves `L ψ = r ν` weakly, and the limit has unit
speed upstream. -/
def OpenVorticityCompactness (gfam : ℝ → ℝ → ℝ) : Prop :=
  ∀ (ε₀ : ℝ) (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ)
    (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ), 0 < ε₀ → 0 < c →
    RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam →
    ∃ (εn : ℕ → ℝ) (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) (ν : Measure (ℝ × ℝ)),
      ConvergesAlong ε₀ ψfam ψEfam εn ψ ψE ∧
      (∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atBot (𝓝 (r ^ 2 / 2))) ∧
      (∀ n K, IsCompact K → vortMeasure (ψfam (εn n)) (ψEfam (εn n)) K ≠ ⊤) ∧
      (∀ K, IsCompact K → ν K ≠ ⊤) ∧
      VagueTendsto (fun n => vortMeasure (ψfam (εn n)) (ψEfam (εn n))) ν ∧
      WeakStokes ψ ν

/-- **C (open): the vorticity concentrates at the edge streamline.**  Along every
sequence `εₙ → 0` the mass of the vorticity outside layers of width `δₙ → 0`
around the edge streamline tends to `0` on compact sets. -/
def OpenLayerConcentration (gfam : ℝ → ℝ → ℝ) : Prop :=
  ∀ (ε₀ : ℝ) (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ)
    (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ), 0 < ε₀ → 0 < c →
    RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam →
    ∀ εn : ℕ → ℝ, Tendsto εn atTop (𝓝[>] 0) → (∀ n, εn n ∈ Ioo 0 ε₀) →
      ∃ δn : ℕ → ℝ, Tendsto δn atTop (𝓝 0) ∧
        LayerConcentration (fun n => vortMeasure (ψfam (εn n)) (ψEfam (εn n)))
          (fun n => ψfam (εn n)) (fun n => ψEfam (εn n)) δn

/-- **K ∧ C ∧ W ⊢ L1b-i.** -/
theorem openSheetCompactness_of_vorticity {gfam : ℝ → ℝ → ℝ}
    (hK : OpenVorticityCompactness gfam) (hC : OpenLayerConcentration gfam)
    (hW : StokesWeylLemma) : OpenSheetCompactness gfam := by
  intro ε₀ C c Cψ H₀ ψfam ψEfam Rfam hε₀ hc hfam
  obtain ⟨εn, ψ, ψE, ν, hconv, hup, hfinn, hfin, hvague, hweak⟩ :=
    hK ε₀ C c Cψ H₀ ψfam ψEfam Rfam hε₀ hc hfam
  obtain ⟨hεn, hεmem, hloc, hEconv⟩ := hconv
  obtain ⟨δn, hδ, hconc⟩ := hC ε₀ C c Cψ H₀ ψfam ψEfam Rfam hε₀ hc hfam εn hεn hεmem
  have hcont : ContinuousOn ψ closedHalfPlane :=
    hloc.continuousOn (Frequently.of_forall fun n => (hfam (εn n) (hεmem n)).1.cont)
  have hnull := measure_off_sheet_eq_zero hfinn hfin hloc hcont hEconv hδ hconc hvague
  have hcontH : ContinuousOn ψ halfPlane :=
    hcont.mono fun q (hq : 0 < q.2) => (le_of_lt hq : 0 ≤ q.2)
  obtain ⟨hsm, hharm⟩ := hW (offSheet ψ ψE) ψ (isOpen_offSheet hcontH) (fun q hq => hq.1)
    (hcontH.mono fun q hq => hq.1) (weakStokes_zero_off_sheet hweak hnull)
  refine ⟨εn, ψ, ψE, ⟨hεn, hεmem, hloc, hEconv⟩, hcont, ?_, hup, ?_, hsm,
    fun q hq hns => hharm q ⟨hq, hns⟩⟩
  · intro x
    have h := hloc.tendsto_at (a := (x, 0)) (by simp [closedHalfPlane])
    have h0 : ∀ n, ψfam (εn n) (x, 0) = 0 := fun n => (hfam (εn n) (hεmem n)).1.axis x
    simp only [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have h := hloc.tendsto_at (a := edgePt) (by simp [closedHalfPlane, edgePt])
    have h1 : ∀ n, ψfam (εn n) edgePt = ψEfam (εn n) := fun n =>
      (hfam (εn n) (hεmem n)).1.edge_value
    simp only [h1] at h
    exact tendsto_nhds_unique h hEconv

/-- **Reduction theorem with L1b-i replaced by K, C, W.** -/
theorem BADE_of_regularized_vorticity {gfam : ℝ → ℝ → ℝ}
    (h1a : OpenRegularizedExistence gfam) (hK : OpenVorticityCompactness gfam)
    (hC : OpenLayerConcentration gfam) (hW : StokesWeylLemma)
    (h1bii : OpenSheetStructure gfam) (h2 : OpenLipschitz) (h3 : OpenFroude)
    (h4 : OpenEdge) :
    ∃ (F : Flow) (ψe uw rw : ℝ),
      (IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
        BoundedAtEdge F ∧ FiniteWakeRadius F) ∧
      (∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) ∧
      uw = 1 / 3 ∧ 2 * ψe = 2 / 3 ∧ rw = Real.sqrt 2 :=
  BADE_of_regularized h1a (openSheetCompactness_of_vorticity hK hC hW) h1bii h2 h3 h4

end

end BADE
