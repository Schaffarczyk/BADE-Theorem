/-
  BADE, L1a – the far wake of the regularised flow
  ================================================

  Setting of `RegularizedLoading.lean`: pressure jump `(4/9)·g(r)` with a load
  profile `g`, head behind the disc `H(ψ) = H₀ - (4/9) g(R(ψ))`, `R` the inverse of
  the disc trace `r ↦ ψ(0, r)`.

  Far downstream the flow is expected to be parallel, `ψ(x, r) → Φ(r)`, with
  axial speed `u(r) = Φ'(r)/r`.  For a parallel flow without swirl the radial
  momentum equation gives a constant pressure, equal to the ambient pressure `0`,
  and Bernoulli along streamlines gives
      `u(r)² / 2 = H(Φ(r))`,    i.e.   `u(r)² = 1 - (8/9) g(R(Φ(r)))`
  with the upstream normalisation `H₀ = 1/2` (unit speed, zero pressure).  These
  facts are NOT derived here from the Euler equations: they are collected in the
  named hypothesis `FarWakeProfile` (fields `bernoulli`, `head_up`, `forward`,
  `outer`).  `FarWakeBernoulli g H₀ R ψ ψE` says that `ψ` has such a far wake.

  Proved (no `sorry`, no `axiom`), for a far-wake profile with a load profile `g`:
  * `FarWakeProfile.farSpeed_sq`        `u² = 1 - (8/9) g(R(Φ r))`;
  * `FarWakeProfile.third_le_farSpeed`, `farSpeed_le_one`
        `1/3 ≤ u ≤ 1` in the whole wake, for every load profile, so uniformly in
        `ε` for `g_ε`;
  * `FarWakeProfile.farSpeed_outer`     `u = 1` outside the wake radius;
  * `FarWakeProfile.wakeRadius_sq_bounds`   mass conservation:
        `2 ψE ≤ rw² ≤ 6 ψE`;
  * `RegularizedBetzFlow.wakeRadius_bounds`   with S4 (`c ≤ ψE ≤ Cψ`):
        `2 c ≤ rw² ≤ 6 Cψ`, a bound on the far wake independent of the
        regularisation, and `regularizedFamily_wakeRadius_bounds` for families;
  * `FarWakeProfile.radius_unique`, `RegularizedBetzFlow.farWake_radius_bounds`
        the wake radius in the field `far_wake` of `RegularizedBetzFlow` is the
        radius of the Bernoulli profile, so it obeys the same bound;
  * `FarWakeProfile.flux_le_of_crossing_le`   on streamlines that crossed the disc
        inside radius `ρ₁ < 1`: `2 Φ(r₁) ≤ U(ρ₁) r₁²` with
        `U(ρ₁) = √(1 - (8/9) g(ρ₁))` (`speedOf`);
  * `farSpeed_tendsto_third`   for `g_ε = expLoad ε`: on streamlines that crossed
        the disc inside a fixed radius `ρ₁ < 1`, `u_ε → 1/3` as `ε → 0`; together
        with `farSpeed_outer` this is the Betz far-wake profile (1/3 inside, 1
        outside);
  * `wakeRadius_limit_ge`, `wakeRadius_limit_le`, `wakeRadius_limit_betz`
        if `rw_ε → rw₀`, `ψE_ε → ψE₀` and the flux inside the crossing radius
        `ρ₁` tends to `ψ₁`, then `6 ψ₁ ≤ rw₀² ≤ 6 ψE₀`; if the flux through the
        annulus `ρ₁ < r < 1` of the disc vanishes in the limit (`ψ₁ = ψE₀`), then
        `rw₀² = 6 ψE₀`, the Betz relation (`ψE₀ = 1/3`, `rw₀ = √2` for Betz).

  Not proved: that a regularised flow has a far wake of this form (this is part
  of L1a and stays a hypothesis), and that the flux through the annulus
  `ρ₁ < r < 1` vanishes as `ε → 0`.
-/
import Mathlib
import BADE.RegularizedLoading

open Filter Topology Set

namespace BADE

noncomputable section

/-- Axial speed `Φ'(r)/r` of the parallel far wake with stream function `Φ`. -/
def farSpeed (Φ : ℝ → ℝ) (r : ℝ) : ℝ := deriv Φ r / r

/-- Far-wake speed on a streamline that crossed the disc at radius `ρ`:
`√(1 - (8/9) g(ρ))`. -/
def speedOf (g : ℝ → ℝ) (ρ : ℝ) : ℝ := Real.sqrt (1 - 8 / 9 * g ρ)

/-- **Named hypothesis: the far wake is a parallel flow obeying Bernoulli.**
`Φ` is the far-wake stream function, `rw` the wake radius.  Inside the wake the
axial speed is positive (`forward`) and `u²/2 = H(Φ)` (`bernoulli`, pressure
equalised to the ambient value `0`); outside it is the unit stream (`outer`).
`head_up` is the upstream normalisation of the head (unit speed, zero
pressure).  None of these is derived from the Euler equations here. -/
structure FarWakeProfile (g : ℝ → ℝ) (H₀ : ℝ) (R : ℝ → ℝ) (ψE : ℝ) (Φ : ℝ → ℝ)
    (rw : ℝ) : Prop where
  rw_pos : 0 < rw
  origin : Φ 0 = 0
  edge : Φ rw = ψE
  cont : ContinuousOn Φ (Icc 0 rw)
  diff : DifferentiableOn ℝ Φ (Ioo 0 rw)
  forward : ∀ r ∈ Ioo 0 rw, 0 < deriv Φ r
  bernoulli : ∀ r ∈ Ioo 0 rw, farSpeed Φ r ^ 2 = 2 * headOf g H₀ R (Φ r)
  outer : ∀ r, rw ≤ r → Φ r = ψE + (r ^ 2 - rw ^ 2) / 2
  head_up : H₀ = 1 / 2

/-- **Named hypothesis:** `ψ` converges far downstream to a far-wake profile. -/
def FarWakeBernoulli (g : ℝ → ℝ) (H₀ : ℝ) (R : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Prop :=
  ∃ (Φ : ℝ → ℝ) (rw : ℝ), FarWakeProfile g H₀ R ψE Φ rw ∧
    ∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atTop (𝓝 (Φ r))

/-! ### An elementary comparison lemma -/

/-- If `f(0) = 0` and `f' ≥ k x` on `(0, b)`, then `f(b) ≥ k b²/2`. -/
theorem quadratic_le_of_deriv_ge {f : ℝ → ℝ} {k b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn f (Icc 0 b))
    (hd : DifferentiableOn ℝ f (Ioo 0 b)) (h0 : f 0 = 0)
    (h : ∀ x ∈ Ioo 0 b, k * x ≤ deriv f x) : k * b ^ 2 / 2 ≤ f b := by
  set F : ℝ → ℝ := fun x => f x - k * x ^ 2 / 2 with hF
  have hderiv : ∀ x ∈ Ioo 0 b, HasDerivAt F (deriv f x - k * x) x := by
    intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hp : HasDerivAt (fun x : ℝ => k * x ^ 2 / 2) (k * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul k).div_const 2
      convert this using 1
      push_cast; ring
    exact hfx.sub hp
  have hmono : MonotoneOn F (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    · exact hc.sub ((continuous_const.mul (continuous_pow 2)).div_const 2).continuousOn
    · rw [interior_Icc]
      intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hderiv x hx).deriv]
      linarith [h x hx]
  have := hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  simp only [hF, h0] at this
  linarith

/-- If `f(0) = 0` and `f' ≤ k x` on `(0, b)`, then `f(b) ≤ k b²/2`. -/
theorem le_quadratic_of_deriv_le {f : ℝ → ℝ} {k b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn f (Icc 0 b))
    (hd : DifferentiableOn ℝ f (Ioo 0 b)) (h0 : f 0 = 0)
    (h : ∀ x ∈ Ioo 0 b, deriv f x ≤ k * x) : f b ≤ k * b ^ 2 / 2 := by
  have := quadratic_le_of_deriv_ge (f := fun x => -f x) (k := -k) hb hc.neg hd.neg (by simp [h0])
    (fun x hx => by
      have : deriv (fun x => -f x) x = -deriv f x := deriv.neg
      rw [this]; linarith [h x hx])
  linarith

/-! ### The far-wake profile -/

namespace FarWakeProfile

variable {g R Φ : ℝ → ℝ} {H₀ ψE rw : ℝ}

/-- The far-wake stream function increases across the wake. -/
theorem strictMonoOn (hP : FarWakeProfile g H₀ R ψE Φ rw) : StrictMonoOn Φ (Icc 0 rw) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 rw) hP.cont
    (by rw [interior_Icc]; exact hP.forward)

theorem mem_Icc (hP : FarWakeProfile g H₀ R ψE Φ rw) {r : ℝ} (hr : r ∈ Icc 0 rw) :
    Φ r ∈ Icc 0 ψE := by
  have hm := hP.strictMonoOn.monotoneOn
  constructor
  · rw [← hP.origin]; exact hm ⟨le_rfl, hP.rw_pos.le⟩ hr hr.1
  · rw [← hP.edge]; exact hm hr ⟨hP.rw_pos.le, le_rfl⟩ hr.2

/-- The crossing radius of a far-wake streamline lies on the disc. -/
theorem crossing_mem (hP : FarWakeProfile g H₀ R ψE Φ rw) (hR : MapsTo R (Icc 0 ψE) (Icc 0 1))
    {r : ℝ} (hr : r ∈ Ioo 0 rw) : R (Φ r) ∈ Icc 0 1 :=
  hR (hP.mem_Icc (Ioo_subset_Icc_self hr))

/-- **Far-wake profile:** `u² = 1 - (8/9) g(R(Φ r))`. -/
theorem farSpeed_sq (hP : FarWakeProfile g H₀ R ψE Φ rw) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    farSpeed Φ r ^ 2 = 1 - 8 / 9 * g (R (Φ r)) := by
  rw [hP.bernoulli r hr, headOf, hP.head_up]; ring

theorem farSpeed_pos (hP : FarWakeProfile g H₀ R ψE Φ rw) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    0 < farSpeed Φ r :=
  div_pos (hP.forward r hr) hr.1

/-- **Uniform lower bound** `u ≥ 1/3` in the far wake, for every load profile. -/
theorem third_le_farSpeed (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    1 / 3 ≤ farSpeed Φ r := by
  have hsq := hP.farSpeed_sq hr
  have hle := hg.le_one _ (hP.crossing_mem hR hr)
  have hpos := hP.farSpeed_pos hr
  nlinarith

/-- `u ≤ 1` in the far wake. -/
theorem farSpeed_le_one (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    farSpeed Φ r ≤ 1 := by
  have hsq := hP.farSpeed_sq hr
  have hnn := hg.nonneg _ (hP.crossing_mem hR hr)
  have hpos := hP.farSpeed_pos hr
  nlinarith

/-- `u = 1` outside the wake radius. -/
theorem farSpeed_outer (hP : FarWakeProfile g H₀ R ψE Φ rw) {r : ℝ} (hr : rw < r) :
    farSpeed Φ r = 1 := by
  have hev : Φ =ᶠ[𝓝 r] fun s => ψE + (s ^ 2 - rw ^ 2) / 2 := by
    filter_upwards [lt_mem_nhds hr] with s hs using hP.outer s hs.le
  have hd : HasDerivAt (fun s : ℝ => ψE + (s ^ 2 - rw ^ 2) / 2) r r := by
    have := (((hasDerivAt_pow 2 r).sub_const (rw ^ 2)).div_const 2).const_add ψE
    convert this using 1
    push_cast; ring
  have hr0 : r ≠ 0 := (hP.rw_pos.trans hr).ne'
  rw [farSpeed, hev.deriv_eq, hd.deriv, div_self hr0]

theorem deriv_ge (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    1 / 3 * r ≤ deriv Φ r := by
  have := hP.third_le_farSpeed hg hR hr
  rwa [farSpeed, le_div_iff₀ hr.1] at this

theorem deriv_le (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioo 0 rw) :
    deriv Φ r ≤ 1 * r := by
  have := hP.farSpeed_le_one hg hR hr
  rwa [farSpeed, div_le_iff₀ hr.1] at this

/-- **Mass conservation in the far wake:** `2 ψE ≤ rw² ≤ 6 ψE`. -/
theorem wakeRadius_sq_bounds (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) : 2 * ψE ≤ rw ^ 2 ∧ rw ^ 2 ≤ 6 * ψE := by
  have h1 := quadratic_le_of_deriv_ge hP.rw_pos.le hP.cont hP.diff hP.origin
    (fun x hx => hP.deriv_ge hg hR hx)
  have h2 := le_quadratic_of_deriv_le hP.rw_pos.le hP.cont hP.diff hP.origin
    (fun x hx => hP.deriv_le hg hR hx)
  rw [hP.edge] at h1 h2
  constructor <;> linarith

/-- **Flux inside a crossing radius.**  If every streamline in `(0, r₁)` crossed
the disc inside radius `ρ₁`, then `2 Φ(r₁) ≤ U(ρ₁) r₁²`. -/
theorem flux_le_of_crossing_le (hP : FarWakeProfile g H₀ R ψE Φ rw) (hg : LoadProfile g)
    (hR : MapsTo R (Icc 0 ψE) (Icc 0 1)) {ρ₁ r₁ : ℝ} (hρ : ρ₁ ∈ Icc 0 1) (hr₁ : r₁ ∈ Ioc 0 rw)
    (hcross : ∀ s ∈ Ioo 0 r₁, R (Φ s) ≤ ρ₁) : 2 * Φ r₁ ≤ speedOf g ρ₁ * r₁ ^ 2 := by
  have hsub : Ioo 0 r₁ ⊆ Ioo 0 rw := Ioo_subset_Ioo_right hr₁.2
  have hb := le_quadratic_of_deriv_le (k := speedOf g ρ₁) hr₁.1.le
    (hP.cont.mono (Icc_subset_Icc_right hr₁.2)) (hP.diff.mono hsub) hP.origin ?_
  · linarith
  intro x hx
  have hxw := hsub hx
  have hsq := hP.farSpeed_sq hxw
  have hmem := hP.crossing_mem hR hxw
  have hgg : g ρ₁ ≤ g (R (Φ x)) := hg.anti hmem hρ (hcross x hx)
  have hu : farSpeed Φ x ≤ speedOf g ρ₁ := by
    apply le_trans (le_abs_self _)
    apply Real.abs_le_sqrt
    rw [hsq]; linarith
  rw [farSpeed, div_le_iff₀ hx.1] at hu
  linarith

end FarWakeProfile

/-! ### Bounds independent of the regularisation -/

/-- **Wake radius bounded uniformly via S4:** `2 c ≤ rw² ≤ 6 Cψ`. -/
theorem RegularizedBetzFlow.wakeRadius_bounds {g R Φ : ℝ → ℝ} {H₀ ψE rw c Cψ : ℝ}
    {ψ : ℝ × ℝ → ℝ} {C : Set (ℝ × ℝ) → ℝ} (hF : RegularizedBetzFlow g H₀ R ψ ψE)
    (hB : UniformBounds C c Cψ ψ ψE) (hg : LoadProfile g)
    (hP : FarWakeProfile g H₀ R ψE Φ rw) : 2 * c ≤ rw ^ 2 ∧ rw ^ 2 ≤ 6 * Cψ := by
  obtain ⟨h1, h2⟩ := hP.wakeRadius_sq_bounds hg hF.inv_maps
  obtain ⟨hc, hC⟩ := hB.psiE
  constructor <;> linarith

/-- The wake radius of a far-wake profile is the only radius `> 0` at which the
profile takes the edge value `ψE`. -/
theorem FarWakeProfile.radius_unique {g R Φ : ℝ → ℝ} {H₀ ψE rw : ℝ}
    (hP : FarWakeProfile g H₀ R ψE Φ rw) {r : ℝ} (hr : 0 < r) (hΦ : Φ r = ψE) : r = rw := by
  rcases lt_trichotomy r rw with h | h | h
  · have := hP.strictMonoOn ⟨hr.le, h.le⟩ ⟨hP.rw_pos.le, le_rfl⟩ h
    rw [hΦ, hP.edge] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hP.outer r h.le
    rw [hΦ] at this
    have : r ^ 2 = rw ^ 2 := by linarith
    nlinarith [hP.rw_pos]

/-- **The far wake of a regularised flow, bounded via S4.**  If `ψ` has a far
wake obeying Bernoulli (`FarWakeBernoulli`), then every far-wake description as
in the field `far_wake` of `RegularizedBetzFlow` (limit `Φ'`, radius `rw'` with
`Φ'(rw') = ψE`) has the same radius, and `2 c ≤ rw'² ≤ 6 Cψ`. -/
theorem RegularizedBetzFlow.farWake_radius_bounds {g R : ℝ → ℝ} {H₀ ψE c Cψ : ℝ}
    {ψ : ℝ × ℝ → ℝ} {C : Set (ℝ × ℝ) → ℝ} (hF : RegularizedBetzFlow g H₀ R ψ ψE)
    (hB : UniformBounds C c Cψ ψ ψE) (hg : LoadProfile g) (hW : FarWakeBernoulli g H₀ R ψ ψE)
    {Φ' : ℝ → ℝ} {rw' : ℝ} (hrw' : 0 < rw') (hedge : Φ' rw' = ψE)
    (hlim' : ∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atTop (𝓝 (Φ' r))) :
    2 * c ≤ rw' ^ 2 ∧ rw' ^ 2 ≤ 6 * Cψ := by
  obtain ⟨Φ, rw, hP, hlim⟩ := hW
  have hΦ : Φ rw' = ψE := by
    rw [← hedge]; exact tendsto_nhds_unique (hlim rw' hrw') (hlim' rw' hrw')
  rw [hP.radius_unique hrw' hΦ]
  exact hF.wakeRadius_bounds hB hg hP

/-- **For a family as in L1a**, every far wake that obeys Bernoulli has
`2 c ≤ rw² ≤ 6 Cψ` and speed `≥ 1/3`, with constants independent of `ε`. -/
theorem regularizedFamily_wakeRadius_bounds {gfam : ℝ → ℝ → ℝ} {ε₀ c Cψ H₀ : ℝ}
    {C : Set (ℝ × ℝ) → ℝ} {ψfam : ℝ → ℝ × ℝ → ℝ} {ψEfam : ℝ → ℝ} {Rfam : ℝ → ℝ → ℝ}
    (hfam : RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam)
    (hg : ∀ ε ∈ Ioo 0 ε₀, LoadProfile (gfam ε)) {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    {Φ : ℝ → ℝ} {rw : ℝ} (hP : FarWakeProfile (gfam ε) H₀ (Rfam ε) (ψEfam ε) Φ rw) :
    (2 * c ≤ rw ^ 2 ∧ rw ^ 2 ≤ 6 * Cψ) ∧ ∀ r ∈ Ioo 0 rw, 1 / 3 ≤ farSpeed Φ r := by
  obtain ⟨hF, hB⟩ := hfam ε hε
  exact ⟨hF.wakeRadius_bounds hB (hg ε hε) hP,
    fun r hr => hP.third_le_farSpeed (hg ε hε) hF.inv_maps hr⟩

/-! ### The limit `ε → 0` for `g_ε = expLoad ε` -/

/-- `U_ε(ρ₁) → 1/3` for `ρ₁ < 1`. -/
theorem speedOf_expLoad_tendsto {ρ₁ : ℝ} (hρ : ρ₁ < 1) :
    Tendsto (fun ε => speedOf (expLoad ε) ρ₁) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := ((expLoad_tendsto_one hρ).const_mul (8 / 9 : ℝ)).const_sub (1 : ℝ)
  have h2 := (Real.continuous_sqrt.tendsto _).comp h
  have h3 : Real.sqrt (1 - 8 / 9 * 1) = 1 / 3 := by
    rw [show (1 : ℝ) - 8 / 9 * 1 = (1 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h3] at h2
  exact h2

/-- **Betz profile in the limit.**  On far-wake streamlines that crossed the disc
inside a fixed radius `ρ₁ < 1`, the far-wake speed tends to `1/3`. -/
theorem farSpeed_tendsto_third {ε₀ H₀ ρ₁ : ℝ} (hε₀ : 0 < ε₀) (hρ : ρ₁ ∈ Ico 0 1)
    {Rfam : ℝ → ℝ → ℝ} {ψEfam rwfam rfam : ℝ → ℝ} {Φfam : ℝ → ℝ → ℝ}
    (hP : ∀ ε ∈ Ioo 0 ε₀, FarWakeProfile (expLoad ε) H₀ (Rfam ε) (ψEfam ε) (Φfam ε) (rwfam ε))
    (hR : ∀ ε ∈ Ioo 0 ε₀, MapsTo (Rfam ε) (Icc 0 (ψEfam ε)) (Icc 0 1))
    (hr : ∀ ε ∈ Ioo 0 ε₀, rfam ε ∈ Ioo 0 (rwfam ε))
    (hcross : ∀ ε ∈ Ioo 0 ε₀, Rfam ε (Φfam ε (rfam ε)) ≤ ρ₁) :
    Tendsto (fun ε => farSpeed (Φfam ε) (rfam ε)) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (speedOf_expLoad_tendsto hρ.2)
  · filter_upwards [hev] with ε hε
    exact (hP ε hε).third_le_farSpeed (expLoad_loadProfile hε.1) (hR ε hε) (hr ε hε)
  · filter_upwards [hev] with ε hε
    have hsq := (hP ε hε).farSpeed_sq (hr ε hε)
    have hgg : expLoad ε ρ₁ ≤ expLoad ε (Rfam ε (Φfam ε (rfam ε))) :=
      expLoad_antitone hε.1 (hcross ε hε)
    apply le_trans (le_abs_self _)
    apply Real.abs_le_sqrt
    rw [hsq]; linarith

/-- **Wake radius in the limit, lower bound.**  If every far-wake streamline in
`(0, r₁(ε))` crossed the disc inside radius `ρ₁ < 1`, `rw_ε → rw₀` and the flux
`Φ_ε(r₁(ε))` tends to `ψ₁`, then `6 ψ₁ ≤ rw₀²`. -/
theorem wakeRadius_limit_ge {ε₀ H₀ ρ₁ rw₀ ψ₁ : ℝ} (hε₀ : 0 < ε₀) (hρ : ρ₁ ∈ Ico 0 1)
    {Rfam : ℝ → ℝ → ℝ} {ψEfam rwfam r₁fam : ℝ → ℝ} {Φfam : ℝ → ℝ → ℝ}
    (hP : ∀ ε ∈ Ioo 0 ε₀, FarWakeProfile (expLoad ε) H₀ (Rfam ε) (ψEfam ε) (Φfam ε) (rwfam ε))
    (hR : ∀ ε ∈ Ioo 0 ε₀, MapsTo (Rfam ε) (Icc 0 (ψEfam ε)) (Icc 0 1))
    (hr₁ : ∀ ε ∈ Ioo 0 ε₀, r₁fam ε ∈ Ioc 0 (rwfam ε))
    (hcross : ∀ ε ∈ Ioo 0 ε₀, ∀ s ∈ Ioo 0 (r₁fam ε), Rfam ε (Φfam ε s) ≤ ρ₁)
    (hrw : Tendsto rwfam (𝓝[>] 0) (𝓝 rw₀))
    (hψ₁ : Tendsto (fun ε => Φfam ε (r₁fam ε)) (𝓝[>] 0) (𝓝 ψ₁)) :
    6 * ψ₁ ≤ rw₀ ^ 2 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hlim : Tendsto (fun ε => speedOf (expLoad ε) ρ₁ * rwfam ε ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 3 * rw₀ ^ 2)) :=
    (speedOf_expLoad_tendsto hρ.2).mul (hrw.pow 2)
  have hle : 2 * ψ₁ ≤ 1 / 3 * rw₀ ^ 2 := by
    apply le_of_tendsto_of_tendsto (hψ₁.const_mul 2) hlim
    filter_upwards [hev] with ε hε
    have hρ' : ρ₁ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.le⟩
    have h1 := (hP ε hε).flux_le_of_crossing_le (expLoad_loadProfile hε.1) (hR ε hε) hρ'
      (hr₁ ε hε) (hcross ε hε)
    have hU : 0 ≤ speedOf (expLoad ε) ρ₁ := Real.sqrt_nonneg _
    have hsq : r₁fam ε ^ 2 ≤ rwfam ε ^ 2 :=
      pow_le_pow_left₀ (hr₁ ε hε).1.le (hr₁ ε hε).2 2
    calc 2 * Φfam ε (r₁fam ε) ≤ speedOf (expLoad ε) ρ₁ * r₁fam ε ^ 2 := h1
      _ ≤ speedOf (expLoad ε) ρ₁ * rwfam ε ^ 2 := mul_le_mul_of_nonneg_left hsq hU
  linarith

/-- **Wake radius in the limit, upper bound:** `rw₀² ≤ 6 ψE₀`. -/
theorem wakeRadius_limit_le {ε₀ H₀ rw₀ ψE₀ : ℝ} (hε₀ : 0 < ε₀)
    {Rfam : ℝ → ℝ → ℝ} {ψEfam rwfam : ℝ → ℝ} {Φfam : ℝ → ℝ → ℝ}
    (hP : ∀ ε ∈ Ioo 0 ε₀, FarWakeProfile (expLoad ε) H₀ (Rfam ε) (ψEfam ε) (Φfam ε) (rwfam ε))
    (hR : ∀ ε ∈ Ioo 0 ε₀, MapsTo (Rfam ε) (Icc 0 (ψEfam ε)) (Icc 0 1))
    (hrw : Tendsto rwfam (𝓝[>] 0) (𝓝 rw₀)) (hψE : Tendsto ψEfam (𝓝[>] 0) (𝓝 ψE₀)) :
    rw₀ ^ 2 ≤ 6 * ψE₀ := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  apply le_of_tendsto_of_tendsto (hrw.pow 2) (hψE.const_mul 6)
  filter_upwards [hev] with ε hε
  exact ((hP ε hε).wakeRadius_sq_bounds (expLoad_loadProfile hε.1) (hR ε hε)).2

/-- **Betz relation in the limit.**  If in addition the flux through the annulus
`ρ₁ < r < 1` of the disc vanishes in the limit (`ψ₁ = ψE₀`), then
`rw₀² = 6 ψE₀` (for Betz: `ψE₀ = 1/3`, `rw₀ = √2`). -/
theorem wakeRadius_limit_betz {ε₀ H₀ ρ₁ rw₀ ψE₀ : ℝ} (hε₀ : 0 < ε₀) (hρ : ρ₁ ∈ Ico 0 1)
    {Rfam : ℝ → ℝ → ℝ} {ψEfam rwfam r₁fam : ℝ → ℝ} {Φfam : ℝ → ℝ → ℝ}
    (hP : ∀ ε ∈ Ioo 0 ε₀, FarWakeProfile (expLoad ε) H₀ (Rfam ε) (ψEfam ε) (Φfam ε) (rwfam ε))
    (hR : ∀ ε ∈ Ioo 0 ε₀, MapsTo (Rfam ε) (Icc 0 (ψEfam ε)) (Icc 0 1))
    (hr₁ : ∀ ε ∈ Ioo 0 ε₀, r₁fam ε ∈ Ioc 0 (rwfam ε))
    (hcross : ∀ ε ∈ Ioo 0 ε₀, ∀ s ∈ Ioo 0 (r₁fam ε), Rfam ε (Φfam ε s) ≤ ρ₁)
    (hrw : Tendsto rwfam (𝓝[>] 0) (𝓝 rw₀)) (hψE : Tendsto ψEfam (𝓝[>] 0) (𝓝 ψE₀))
    (hψ₁ : Tendsto (fun ε => Φfam ε (r₁fam ε)) (𝓝[>] 0) (𝓝 ψE₀)) :
    rw₀ ^ 2 = 6 * ψE₀ :=
  le_antisymm (wakeRadius_limit_le hε₀ hP hR hrw hψE)
    (wakeRadius_limit_ge hε₀ hρ hP hR hr₁ hcross hrw hψ₁)

end

end BADE
