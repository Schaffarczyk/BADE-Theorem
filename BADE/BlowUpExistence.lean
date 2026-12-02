/-
  BoCoScha paper, Sect. 6.2 – existence of blow-ups and the sheet ray
  ===================================================================

  Two pieces of the blow-up hypothesis are proved here (no `sorry`):

  * `exists_blowUpSeq_of_lipschitz`, `exists_blowUpSeq_of_lipschitzOn`
      (Arzelà–Ascoli by hand)  If `u` is Lipschitz near `z₀` and `u z₀ = 0`,
      every sequence of radii `rₙ ↓ 0` has a subsequence along which the
      blow-ups `u(z₀ + rₙ z)/rₙ` converge for every `z`; the limit is Lipschitz
      with the same constant and vanishes at `0`.

  * `blowUp_eq_zero_on_sheetRay`, `blowUp_eq_zero_on_polar_ray`
      If the zero set of `u` contains a graph `r = R(z)` entering the edge with
      a finite one-sided slope `s = R'(0⁺)`, every blow-up vanishes on the ray
      `θ = arctan s`.

  * `edgeBlowUpHypothesis_of_cone`
      `EdgeBlowUpHypothesis` (of `ACFFunctional.lean`) follows from the smaller
      `EdgeConeHypothesis`, which no longer asserts existence of a blow-up, and
      only concerns blow-ups that are Lipschitz, vanish at the vertex and vanish
      on the sheet ray.

  Still assumed (inside `EdgeConeHypothesis`): homogeneity of the blow-up
  (Weiss monotonicity), its harmonicity off the rays, the passive ray, and the
  transfer of the jump condition to the blow-up.
-/
import Mathlib
import BADE.ACFFunctional

open Real Set Filter Topology NNReal

namespace BADE

noncomputable section

/-! ### Existence of blow-ups -/

/-- **Existence of blow-ups (global Lipschitz form).** -/
theorem exists_blowUpSeq_of_lipschitz {u : ℂ → ℝ} {z₀ : ℂ} {K : ℝ≥0}
    (hu : LipschitzWith K u) (h0 : u z₀ = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧ LipschitzWith K v ∧ v 0 = 0 ∧
      ∀ z : ℂ, Tendsto (fun n => u (z₀ + r (φ n) • z) / r (φ n)) atTop (𝓝 (v z)) := by
  set F : ℕ → ℂ → ℝ := fun n z => u (z₀ + r n • z) / r n with hF
  -- equi-Lipschitz
  have hlip : ∀ n z w, dist (F n z) (F n w) ≤ K * dist z w := by
    intro n z w
    have h1 := hu.dist_le_mul (z₀ + r n • z) (z₀ + r n • w)
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (hr n).le] at h1
    rw [Real.dist_eq] at h1 ⊢
    show |u (z₀ + r n • z) / r n - u (z₀ + r n • w) / r n| ≤ K * dist z w
    rw [div_sub_div_same, abs_div, abs_of_pos (hr n), div_le_iff₀ (hr n)]
    calc |u (z₀ + r n • z) - u (z₀ + r n • w)| ≤ K * (r n * dist z w) := h1
      _ = K * dist z w * r n := by ring
  have hzero : ∀ n, F n 0 = 0 := by
    intro n; simp [hF, h0]
  have hbd : ∀ n z, F n z ∈ Icc (-(K * ‖z‖)) (K * ‖z‖) := by
    intro n z
    have := hlip n z 0
    rw [hzero, Real.dist_eq, sub_zero, dist_zero_right] at this
    exact abs_le.mp this
  -- countable dense set and diagonal subsequence
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have : Countable Q := hQc.to_subtype
  have hcomp : IsCompact (Set.pi univ fun q : Q => Icc (-(K * ‖(q : ℂ)‖)) (K * ‖(q : ℂ)‖)) :=
    isCompact_univ_pi fun q => isCompact_Icc
  obtain ⟨a, -, φ, hφ, ha⟩ := hcomp.tendsto_subseq
    (x := fun n => fun q : Q => F n q) (fun n q _ => hbd n q)
  have haq : ∀ q : Q, Tendsto (fun n => F (φ n) q) atTop (𝓝 (a q)) :=
    fun q => (tendsto_pi_nhds.mp ha) q
  -- Cauchy at every point
  have hcauchy : ∀ z : ℂ, CauchySeq fun n => F (φ n) z := by
    intro z
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    set η : ℝ := ε / 3 / (K + 1) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨q, hqQ, hq⟩ := hQd.exists_dist_lt z hηpos
    have hKη : (K : ℝ) * dist z q ≤ ε / 3 := by
      have h1 : (K : ℝ) * dist z q ≤ (K + 1) * η :=
        mul_le_mul (by linarith) hq.le dist_nonneg hK1.le
      have h2 : ((K : ℝ) + 1) * η = ε / 3 := by
        rw [hη]; field_simp
      linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (haq ⟨q, hqQ⟩).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hlip (φ m) z q
    have h2 := hlip (φ n) z q
    have h3 := hN m hm n hn
    simp only at h3
    calc dist (F (φ m) z) (F (φ n) z)
        ≤ dist (F (φ m) z) (F (φ m) q) + dist (F (φ m) q) (F (φ n) q)
          + dist (F (φ n) q) (F (φ n) z) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (F (φ n) q)]
          linarith
      _ = ε := by ring
  choose v hv using fun z => cauchySeq_tendsto_of_complete (hcauchy z)
  refine ⟨φ, v, hφ, ?_, ?_, hv⟩
  · refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have ht : Tendsto (fun n => dist (F (φ n) z) (F (φ n) w)) atTop (𝓝 (dist (v z) (v w))) :=
      (hv z).dist (hv w)
    exact le_of_tendsto' ht fun n => hlip (φ n) z w
  · have : Tendsto (fun n => F (φ n) 0) atTop (𝓝 0) := by
      simp only [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hv 0) this

/-- **Existence of blow-ups (local form).**  It suffices that `u` be Lipschitz
on a ball around `z₀`. -/
theorem exists_blowUpSeq_of_lipschitzOn {u : ℂ → ℝ} {z₀ : ℂ} {K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hu : LipschitzOnWith K u (Metric.ball z₀ δ)) (h0 : u z₀ = 0)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧ LipschitzWith K v ∧ v 0 = 0 ∧
      ∀ z : ℂ, Tendsto (fun n => u (z₀ + r (φ n) • z) / r (φ n)) atTop (𝓝 (v z)) := by
  obtain ⟨g, hg, hfg⟩ := hu.extend_real
  have hg0 : g z₀ = 0 := by rw [← hfg (Metric.mem_ball_self hδ), h0]
  obtain ⟨φ, v, hφ, hvl, hv0, hv⟩ := exists_blowUpSeq_of_lipschitz hg hg0 r hr
  refine ⟨φ, v, hφ, hvl, hv0, fun z => ?_⟩
  have hrφ : Tendsto (fun n => r (φ n)) atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
  have hpt : Tendsto (fun n => z₀ + r (φ n) • z) atTop (𝓝 z₀) := by
    have : Tendsto (fun n => z₀ + r (φ n) • z) atTop (𝓝 (z₀ + (0 : ℝ) • z)) :=
      tendsto_const_nhds.add (hrφ.smul_const z)
    simpa using this
  have hev : ∀ᶠ n in atTop, z₀ + r (φ n) • z ∈ Metric.ball z₀ δ :=
    hpt.eventually (Metric.ball_mem_nhds z₀ hδ)
  refine (hv z).congr' ?_
  filter_upwards [hev] with n hn
  rw [hfg hn]

/-! ### The sheet ray -/

/-- **The sheet ray.**  Let `u` be Lipschitz near the edge and vanish on the
graph `r = R(z)`, `0 < z < δ`, where `R(0) = 1` and `R` has the one-sided
derivative `s` at `0`.  If the blow-ups along `rₙ ↓ 0` converge at the point
`t (1 + i s)`, `t > 0`, the limit is `0`. -/
theorem blowUp_eq_zero_on_sheetRay {u : ℂ → ℝ} {K : ℝ≥0} {δ' δ s : ℝ} {R : ℝ → ℝ}
    (hδ' : 0 < δ') (hu : LipschitzOnWith K u (Metric.ball edge δ'))
    (hδ : 0 < δ) (hR0 : R 0 = 1) (hR : HasDerivWithinAt R s (Ici 0) 0)
    (hsheet : ∀ z ∈ Ioo 0 δ, u (sheetPt R z) = 0)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) {L : ℝ}
    (hL : Tendsto (fun n => u (edge + r n • (t • ((1 : ℂ) + s * Complex.I))) / r n)
      atTop (𝓝 L)) : L = 0 := by
  -- the axial positions zₙ = rₙ t ↓ 0
  set zn : ℕ → ℝ := fun n => r n * t with hzn
  have hznpos : ∀ n, 0 < zn n := fun n => mul_pos (hr n) ht
  have hzn0 : Tendsto zn atTop (𝓝 0) := by
    have := hr0.mul_const t
    simpa using this
  have hznI : Tendsto zn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn0
      (Eventually.of_forall hznpos)
  -- slopes qₙ → s
  have hslope : Tendsto (slope R 0) (𝓝[>] 0) (𝓝 s) := by
    have := hasDerivWithinAt_iff_tendsto_slope.mp hR
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
    rwa [hset] at this
  set q : ℕ → ℝ := fun n => slope R 0 (zn n) with hq
  have hq0 : Tendsto q atTop (𝓝 s) := hslope.comp hznI
  have hRz : ∀ n, R (zn n) = 1 + zn n * q n := by
    intro n
    have hne : zn n ≠ 0 := (hznpos n).ne'
    simp only [hq, slope, vsub_eq_sub, sub_zero, smul_eq_mul, hR0]
    field_simp
    ring
  -- the two points
  set P : ℕ → ℂ := fun n => edge + r n • (t • ((1 : ℂ) + s * Complex.I)) with hP
  set S : ℕ → ℂ := fun n => sheetPt R (zn n) with hS
  have hSeq : ∀ n, S n = edge + (zn n : ℂ) * ((1 : ℂ) + (q n : ℂ) * Complex.I) := by
    intro n
    simp only [hS, sheetPt, hRz n, edge]
    push_cast
    ring
  have hPeq : ∀ n, P n = edge + (zn n : ℂ) * ((1 : ℂ) + (s : ℂ) * Complex.I) := by
    intro n
    simp only [hP, hzn, Complex.real_smul]
    push_cast
    ring
  have hdist : ∀ n, dist (P n) (S n) = zn n * |s - q n| := by
    intro n
    rw [hPeq, hSeq, dist_add_left, dist_eq_norm, ← mul_sub]
    have : ((1 : ℂ) + (s : ℂ) * Complex.I) - ((1 : ℂ) + (q n : ℂ) * Complex.I)
        = ((s - q n : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hznpos n)]
  -- both points tend to the edge
  have hPt : Tendsto P atTop (𝓝 edge) := by
    have : Tendsto P atTop (𝓝 (edge + (0 : ℝ) • (t • ((1 : ℂ) + s * Complex.I)))) :=
      tendsto_const_nhds.add (hr0.smul_const _)
    simpa using this
  have hSt : Tendsto S atTop (𝓝 edge) := by
    have h1 : Tendsto (fun n => ((zn n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hzn0
    have h2 : Tendsto (fun n => ((q n : ℝ) : ℂ)) atTop (𝓝 ((s : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto s).comp hq0
    have h3 : Tendsto (fun n => edge + (zn n : ℂ) * ((1 : ℂ) + (q n : ℂ) * Complex.I)) atTop
        (𝓝 (edge + ((0 : ℝ) : ℂ) * ((1 : ℂ) + (s : ℂ) * Complex.I))) :=
      tendsto_const_nhds.add (h1.mul (tendsto_const_nhds.add (h2.mul_const _)))
    have h4 : (fun n => S n) = fun n => edge + (zn n : ℂ) * ((1 : ℂ) + (q n : ℂ) * Complex.I) :=
      funext hSeq
    rw [show S = fun n => S n from rfl, h4]
    simpa using h3
  have hball := Metric.ball_mem_nhds edge hδ'
  have hevδ : ∀ᶠ n in atTop, zn n ∈ Ioo 0 δ := by
    filter_upwards [hzn0.eventually (Iio_mem_nhds hδ)] with n hn
    exact ⟨hznpos n, hn⟩
  -- the estimate |u(Pₙ)/rₙ| ≤ K t |s - qₙ|
  have hbound : ∀ᶠ n in atTop, |u (P n) / r n| ≤ K * t * |s - q n| := by
    filter_upwards [hPt.eventually hball, hSt.eventually hball, hevδ] with n hPn hSn hzn'
    have h1 := hu.dist_le_mul (P n) hPn (S n) hSn
    rw [hsheet (zn n) hzn', Real.dist_eq, sub_zero, hdist] at h1
    rw [abs_div, abs_of_pos (hr n), div_le_iff₀ (hr n)]
    calc |u (P n)| ≤ K * (zn n * |s - q n|) := h1
      _ = K * t * |s - q n| * r n := by simp only [hzn]; ring
  have hto0 : Tendsto (fun n => (K : ℝ) * t * |s - q n|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => s - q n) atTop (𝓝 (s - s)) := tendsto_const_nhds.sub hq0
    rw [sub_self] at h1
    have h2 := h1.abs
    rw [abs_zero] at h2
    have h3 := h2.const_mul ((K : ℝ) * t)
    simpa using h3
  have habs : Tendsto (fun n => |u (P n) / r n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hbound hto0
  have hlim0 : Tendsto (fun n => u (P n) / r n) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  exact tendsto_nhds_unique hL hlim0

/-- The point `t (1 + i s)` in polar form: it lies on the ray `θ = arctan s`. -/
theorem polar_arctan (ρ s : ℝ) :
    polar ρ (arctan s) = (ρ / Real.sqrt (1 + s ^ 2)) • ((1 : ℂ) + s * Complex.I) := by
  have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [polar_eq_smul, polar_one_eq, Real.cos_arctan, Real.sin_arctan]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **The sheet ray in polar form.**  Every blow-up vanishes on the whole ray
`θ = arctan s`, `ρ > 0`. -/
theorem blowUp_eq_zero_on_polar_ray {u : ℂ → ℝ} {K : ℝ≥0} {δ' δ s : ℝ} {R : ℝ → ℝ}
    (hδ' : 0 < δ') (hu : LipschitzOnWith K u (Metric.ball edge δ'))
    (hδ : 0 < δ) (hR0 : R 0 = 1) (hR : HasDerivWithinAt R s (Ici 0) 0)
    (hsheet : ∀ z ∈ Ioo 0 δ, u (sheetPt R z) = 0)
    {v : ℂ → ℝ} (hv : IsBlowUpSeq u edge v) {ρ : ℝ} (hρ : 0 < ρ) :
    v (polar ρ (arctan s)) = 0 := by
  obtain ⟨r, hr, hr0, hlim⟩ := hv
  have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [polar_arctan]
  exact blowUp_eq_zero_on_sheetRay hδ' hu hδ hR0 hR hsheet hr hr0 (div_pos hρ hpos) (hlim _)

/-! ### Reduction of the blow-up hypothesis -/

/-- Edge minimizers are Lipschitz on a ball around the edge (immediate from the
admissible class of `ACFFunctional.lean`). -/
theorem IsEdgeMinimizer.lipschitzOn_ball {b : ℝ} {Ψ : ℂ → ℝ} (h : IsEdgeMinimizer b Ψ) :
    ∃ (K : ℝ≥0) (δ : ℝ), 0 < δ ∧ LipschitzOnWith K Ψ (Metric.ball edge δ) := by
  obtain ⟨D, hD, -, hE, -, hmin⟩ := h
  obtain ⟨K, t, ht, hlip⟩ := hmin.1.lip hE
  have ht' : t ∈ 𝓝 edge := by
    rwa [hD.nhdsWithin_eq hE] at ht
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ht'
  exact ⟨K, δ, hδ, hlip.mono hsub⟩

/-- **The remaining hypothesis.**  For an edge minimizer with a finite-slope
sheet of slope `s` carrying the full jump, every blow-up `v₀` of `Ψ - Ψ_e` at
the edge that is Lipschitz, vanishes at the vertex and vanishes on the sheet ray
`θ = arctan s` is a one-homogeneous cone (two-phase or degenerate) with jump
`-2b`.  Existence of a blow-up is *not* part of this hypothesis. -/
def EdgeConeHypothesis (b : ℝ) : Prop :=
  ∀ Ψ : ℂ → ℝ, IsEdgeMinimizer b Ψ → FiniteSlopeFullJump b Ψ →
    ∀ (v : ℂ → ℝ) (K : ℝ≥0) (s : ℝ),
      IsBlowUpSeq (fun x => Ψ x - Ψ edge) edge v → LipschitzWith K v → v 0 = 0 →
      (∀ ρ : ℝ, 0 < ρ → v (polar ρ (arctan s)) = 0) →
      IsHomogeneous v ∧
      ∃ (v' : ℂ → ℂ →L[ℝ] ℝ) (B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θs θp : ℝ),
        IsTwoPhaseCone v v' B θs θp (-2 * b) ∨ IsDegenerateCone v v' B θs θp (-2 * b)

/-- **Reduction.**  `EdgeConeHypothesis` implies `EdgeBlowUpHypothesis`:
existence of the blow-up, its Lipschitz bound and the sheet ray are proved. -/
theorem edgeBlowUpHypothesis_of_cone {b : ℝ} (H : EdgeConeHypothesis b) :
    EdgeBlowUpHypothesis b := by
  rintro ⟨Ψ, hΨ⟩ hfs
  obtain ⟨K, δ', hδ', hlipΨ⟩ := hΨ.lipschitzOn_ball
  set u : ℂ → ℝ := fun x => Ψ x - Ψ edge with hu
  have hulip : LipschitzOnWith K u (Metric.ball edge δ') := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have := hlipΨ.dist_le_mul x hx y hy
    simpa [hu, Real.dist_eq] using this
  have hu0 : u edge = 0 := by simp [hu]
  -- a blow-up exists
  obtain ⟨φ, v, hφ, hvl, hv0, hv⟩ := exists_blowUpSeq_of_lipschitzOn hδ' hulip hu0
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbu : IsBlowUpSeq u edge v :=
    ⟨fun n => 1 / ((φ n : ℝ) + 1), fun n => by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop, hv⟩
  -- it vanishes on the sheet ray
  have hfs' : FiniteSlopeFullJump b Ψ := hfs
  obtain ⟨δ, s, R, Gout, Gin, hδ, hR0, hRc, hR, hsheet⟩ := hfs'
  have hray : ∀ ρ : ℝ, 0 < ρ → v (polar ρ (arctan s)) = 0 := fun ρ hρ =>
    blowUp_eq_zero_on_polar_ray hδ' hulip hδ hR0 hR
      (fun z hz => by
        show Ψ (sheetPt R z) - Ψ edge = 0
        exact sub_eq_zero.mpr (hsheet z hz).1) hbu hρ
  obtain ⟨hhom, v', B, θs, θp, hcone⟩ :=
    H Ψ hΨ hfs v K s hbu hvl hv0 hray
  exact ⟨v, v', B, θs, θp, hbu, hhom, hcone⟩

/-- **Theorem 4, final sentence, under the reduced hypothesis.** -/
theorem no_edgeMinimizer_finiteSlope_of_cone {b : ℝ} (hb : b < 0)
    (H : EdgeConeHypothesis b) {Ψ : ℂ → ℝ} (hΨ : IsEdgeMinimizer b Ψ) :
    ¬ FiniteSlopeFullJump b Ψ :=
  no_edgeMinimizer_finiteSlope hb (edgeBlowUpHypothesis_of_cone H) hΨ

end

end BADE
