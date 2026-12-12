/-
  BADE – the frozen spiral: Plemelj jump and the factor h(κ)
  ==========================================================

  Stage 1 of the derivation of the adiabatic law from the Plemelj representation
  (see `Adiabatic.lean`).  The turning rate `B > 0` is frozen (constant).  No `sorry`.

  Setting.  `a = 1 - iB`, `κ = 2B/a`, `h(κ) = 1/(1 - e^{-2πκ})` (from `Adiabatic.lean`).
  The sheet is the logarithmic spiral `z(ξ) = e^{aξ}` (`ρ = e^ξ`, `θ = -Bξ`).
  The unknown is `Q = q²`, the square of the conjugate velocity `q = u - iv`.
  Tangency and Bernoulli (`|q₊|² - |q₋|² = λ²`) prescribe the jump of `Q`
  across the sheet: `Q₊ - Q₋ = λ² (ā/a) e^{2iBξ}` (= `λ² T̄/T`, `T = z'`).

  The fluid region `ℂ ∖ (spiral ∪ {0})` is the bijective image of the strip
  `0 < Im u < 2π/(1+B²)` under `u ↦ e^{au}` (`fz_surj`, `fz_inj`, `fz_mem_domain`).
  On it, `P(z) = z^{iκ}` with branch cut along the spiral is `P(e^{au}) = e^{2iBu}`.

  Proved.
    * `fzQ_differentiableOn`: `Q = λ² (ā/a) h(κ) P` is holomorphic off the spiral.
    * `fzQ_bounded`: `Q` is bounded.
    * `fzQ_limP`, `fzQ_limM`: the one-sided limits of `Q` along the normal exist,
      `Q₊ = λ² (ā/a) h(κ) e^{2iBξ}`, `Q₋ = Q₊ e^{-2πκ}` (monodromy of `z^{iκ}`).
    * `fzQ_jump`: `Q₊ - Q₋ = λ² (ā/a) e^{2iBξ}`, the prescribed jump
      (this is where `h(κ)` comes from).
    * `fzQP_tangent`, `fzQM_tangent`: `Q₊ T/T̄ = λ² h(κ)`, `Q₋ T/T̄ = λ² (h(κ) - 1)`.
      So for tangential velocities `M + ½ = h(κ)`, `M - ½ = h(κ) - 1`.
    * `adH_kappa_im_neg`, `fz_not_tangent`: for `0 < B < 1/2` the frozen field is not
      tangent to the spiral; the defect is `λ² Im h(κ) < 0`.  This is the term
      that `B' K` must cancel in the first-order formula (`adRate`).

  NOT proved here.
    * That `Q` is the Cauchy integral of its jump (identification with the Plemelj
      representation; uniqueness up to a constant).  Stage 2.
    * The multiple-scale step to slowly varying `B` (the term `B' K`).  Stage 3, only
      as a conditional statement with a named remainder hypothesis.
    * The Sokhotski–Plemelj theorem in general: not in Mathlib and not needed here,
      because the boundary values of `z^{iκ}` are computed directly.
-/
import BADE.Adiabatic

open Filter Topology Set Complex

namespace BADE

noncomputable section


/-! ### The frozen spiral and the strip -/

/-- The frozen spiral `ξ ↦ e^{aξ}`, `a = 1 - iB`, i.e. `ρ = e^ξ`, `θ = -Bξ`. -/
def fzSpiral (B : ℝ) (ξ : ℝ) : ℂ := cexp (adA B * ξ)

/-- The fluid region: the plane without the spiral and the edge. -/
def fzDomain (B : ℝ) : Set ℂ := (range (fzSpiral B) ∪ {0})ᶜ

/-- Width of the strip, `Y = 2π / (1 + B²)`. -/
def fzWidth (B : ℝ) : ℝ := 2 * Real.pi / (1 + B ^ 2)

/-- The strip `0 < Im u < Y`.  `u ↦ e^{au}` maps it onto the fluid region. -/
def fzStrip (B : ℝ) : Set ℂ := {u | 0 < u.im ∧ u.im < fzWidth B}

/-- The period `2πi / a`: one turn of the spiral. -/
def fzPer (B : ℝ) : ℂ := 2 * (Real.pi : ℂ) * I / adA B

theorem fzWidth_pos (B : ℝ) : 0 < fzWidth B := by
  unfold fzWidth; positivity

theorem fzPer_eq (B : ℝ) :
    fzPer B = ((-(2 * Real.pi * B) / (1 + B ^ 2) : ℝ) : ℂ) + (fzWidth B : ℂ) * I := by
  have hne : (1 + (B : ℂ) ^ 2) ≠ 0 := by
    have : (1 + B ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [fzPer, div_eq_iff (adA_ne_zero B), adA, fzWidth]
  push_cast
  field_simp
  linear_combination (B : ℂ) * I_sq

theorem fzPer_im (B : ℝ) : (fzPer B).im = fzWidth B := by
  rw [fzPer_eq]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, add_zero]

theorem adA_mul_fzPer (B : ℝ) : adA B * fzPer B = 2 * (Real.pi : ℂ) * I := by
  rw [fzPer, mul_div_cancel₀ _ (adA_ne_zero B)]

theorem fz_exp_eq_iff (B : ℝ) (u v : ℂ) :
    cexp (adA B * u) = cexp (adA B * v) ↔ ∃ n : ℤ, u = v + n * fzPer B := by
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ (adA_ne_zero B) ?_⟩
    rw [hn, mul_add, ← adA_mul_fzPer]
    ring
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn, mul_add, ← adA_mul_fzPer]
    ring

theorem fz_shift_im (B : ℝ) (v : ℂ) (n : ℤ) :
    (v + n * fzPer B).im = v.im + n * fzWidth B := by
  simp [fzPer_im]

/-- An integer `n` with `|n Y| < Y` is zero. -/
theorem fz_int_eq_zero {n : ℤ} {Y : ℝ} (hY : 0 < Y) (h1 : -Y < n * Y) (h2 : n * Y < Y) :
    n = 0 := by
  have a1 : (n : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < n := by nlinarith
  have b1 : n < 1 := by exact_mod_cast a1
  have b2 : -1 < n := by exact_mod_cast a2
  omega

theorem fz_inj {B : ℝ} {u v : ℂ} (hu : u ∈ fzStrip B) (hv : v ∈ fzStrip B)
    (h : cexp (adA B * u) = cexp (adA B * v)) : u = v := by
  obtain ⟨n, hn⟩ := (fz_exp_eq_iff B u v).mp h
  have him := congrArg Complex.im hn
  rw [fz_shift_im] at him
  have hn0 : n = 0 := fz_int_eq_zero (fzWidth_pos B)
    (by linarith [hu.1, hu.2, hv.1, hv.2]) (by linarith [hu.1, hu.2, hv.1, hv.2])
  rw [hn, hn0]; simp

theorem fz_mem_domain {B : ℝ} {u : ℂ} (hu : u ∈ fzStrip B) :
    cexp (adA B * u) ∈ fzDomain B := by
  simp only [fzDomain, mem_compl_iff, mem_union, mem_range, mem_singleton_iff, not_or]
  refine ⟨?_, exp_ne_zero _⟩
  rintro ⟨ξ, hξ⟩
  obtain ⟨n, hn⟩ := (fz_exp_eq_iff B u ξ).mp (by rw [← hξ, fzSpiral])
  have him := congrArg Complex.im hn
  rw [fz_shift_im] at him
  simp only [ofReal_im, zero_add] at him
  have hY := fzWidth_pos B
  have a1 : (0 : ℝ) < n := by
    by_contra hc; push Not at hc; nlinarith [hu.1]
  have a2 : (n : ℝ) < 1 := by nlinarith [hu.2]
  have b1 : 0 < n := by exact_mod_cast a1
  have b2 : n < 1 := by exact_mod_cast a2
  omega

theorem fz_surj {B : ℝ} {z : ℂ} (hz : z ∈ fzDomain B) :
    ∃ u ∈ fzStrip B, cexp (adA B * u) = z := by
  simp only [fzDomain, mem_compl_iff, mem_union, mem_range, mem_singleton_iff, not_or,
    not_exists] at hz
  obtain ⟨hsp, hz0⟩ := hz
  set u₀ := Complex.log z / adA B with hu₀
  have he₀ : cexp (adA B * u₀) = z := by
    rw [hu₀, mul_div_cancel₀ _ (adA_ne_zero B), exp_log hz0]
  set Y := fzWidth B
  have hY := fzWidth_pos B
  set n : ℤ := ⌊u₀.im / Y⌋
  set u := u₀ + ((-n : ℤ) : ℂ) * fzPer B with hu
  have hum : u.im = u₀.im - n * Y := by
    rw [hu, fz_shift_im]; push_cast; ring
  have hlo : (n : ℝ) * Y ≤ u₀.im := by
    have := Int.floor_le (u₀.im / Y)
    rwa [le_div_iff₀ hY] at this
  have hhi : u₀.im < ((n : ℝ) + 1) * Y := by
    have := Int.lt_floor_add_one (u₀.im / Y)
    rwa [div_lt_iff₀ hY] at this
  have he : cexp (adA B * u) = z := by
    rw [← he₀]; exact (fz_exp_eq_iff B u u₀).mpr ⟨-n, by rw [hu]⟩
  refine ⟨u, ⟨?_, by rw [hum]; nlinarith⟩, he⟩
  rcases (show (0 : ℝ) ≤ u.im by rw [hum]; linarith).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hsp u.re
    rw [fzSpiral, ← he]
    congr 2
    apply Complex.ext <;> simp [← h]

/-! ### The strip coordinate and the field -/

/-- The strip coordinate `u` of a point `z` of the fluid region: `z = e^{au}`. -/
def fzCoord (B : ℝ) (z : ℂ) : ℂ := Function.invFunOn (fun u => cexp (adA B * u)) (fzStrip B) z

theorem fzCoord_spec {B : ℝ} {z : ℂ} (hz : z ∈ fzDomain B) :
    fzCoord B z ∈ fzStrip B ∧ cexp (adA B * fzCoord B z) = z :=
  Function.invFunOn_pos (fz_surj hz)

theorem fzCoord_eq {B : ℝ} {z u : ℂ} (hu : u ∈ fzStrip B) (h : cexp (adA B * u) = z) :
    fzCoord B z = u := by
  have hz : z ∈ fzDomain B := h ▸ fz_mem_domain hu
  exact fz_inj (fzCoord_spec hz).1 hu ((fzCoord_spec hz).2.trans h.symm)

/-- `P(z) = z^{iκ}` with the branch cut along the spiral: `P(e^{au}) = e^{2iBu}`
(note `iκ a = 2iB`). -/
def fzP (B : ℝ) (z : ℂ) : ℂ := cexp (2 * B * I * fzCoord B z)

/-- The frozen field `Q = q²` (square of the conjugate velocity):
`Q = λ² (ā/a) h(κ) P`. -/
def fzQ (B lam2 : ℝ) (z : ℂ) : ℂ :=
  lam2 * ((starRingEnd ℂ) (adA B) / adA B) * adH (adKappa B) * fzP B z

theorem fzStrip_isOpen (B : ℝ) : IsOpen (fzStrip B) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

/-- `P` is holomorphic on the fluid region. -/
theorem fzP_differentiableAt {B : ℝ} {z : ℂ} (hz : z ∈ fzDomain B) :
    DifferentiableAt ℂ (fzP B) z := by
  have hz0 : z ≠ 0 := fun h => hz (Or.inr h)
  obtain ⟨hu₀, he₀⟩ := fzCoord_spec hz
  set u₀ := fzCoord B z
  set L : ℂ → ℂ := fun w => u₀ + Complex.log (w / z) / adA B with hL
  have hLd : DifferentiableAt ℂ L z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w / z) z := differentiableAt_id.div_const z
    have h2 := h1.clog (by simp [div_self hz0])
    exact (h2.div_const (adA B)).const_add u₀
  have hLz : L z = u₀ := by simp [hL, div_self hz0]
  have hev : ∀ᶠ w in 𝓝 z, L w ∈ fzStrip B := by
    have ht : Tendsto L (𝓝 z) (𝓝 u₀) := by
      have := hLd.continuousAt.tendsto
      rwa [hLz] at this
    exact ht ((fzStrip_isOpen B).mem_nhds hu₀)
  have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 := eventually_ne_nhds hz0
  have heq : fzP B =ᶠ[𝓝 z] fun w => cexp (2 * B * I * L w) := by
    filter_upwards [hev, hne] with w hw hw0
    have hexp : cexp (adA B * L w) = w := by
      have : adA B * L w = adA B * u₀ + Complex.log (w / z) := by
        rw [hL]; field_simp [adA_ne_zero B]
      rw [this, Complex.exp_add, he₀, exp_log (div_ne_zero hw0 hz0)]
      field_simp
    simp only [fzP, fzCoord_eq hw hexp]
  have hd : DifferentiableAt ℂ (fun w => cexp (2 * B * I * L w)) z :=
    (hLd.const_mul _).cexp
  exact hd.congr_of_eventuallyEq heq

/-- **The frozen field is holomorphic off the spiral.** -/
theorem fzQ_differentiableOn (B lam2 : ℝ) : DifferentiableOn ℂ (fzQ B lam2) (fzDomain B) :=
  fun _ hz => ((fzP_differentiableAt hz).const_mul _).differentiableWithinAt

/-- **The frozen field is bounded** (for `B ≥ 0`). -/
theorem fzQ_bounded {B : ℝ} (hB : 0 ≤ B) (lam2 : ℝ) :
    ∃ M : ℝ, ∀ z ∈ fzDomain B, ‖fzQ B lam2 z‖ ≤ M := by
  refine ⟨‖(lam2 : ℂ) * ((starRingEnd ℂ) (adA B) / adA B) * adH (adKappa B)‖, fun z hz => ?_⟩
  have hu := (fzCoord_spec hz).1
  have hP : ‖fzP B z‖ ≤ 1 := by
    rw [fzP, norm_exp]
    have : (2 * (B : ℂ) * I * fzCoord B z).re = -(2 * B * (fzCoord B z).im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_le_one_iff]
    have := hu.1
    nlinarith
  rw [fzQ, norm_mul]
  calc _ ≤ ‖(lam2 : ℂ) * ((starRingEnd ℂ) (adA B) / adA B) * adH (adKappa B)‖ * 1 :=
        mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = _ := mul_one _

/-! ### One-sided limits on the spiral (the Plemelj jump) -/

theorem fzSpiral_hasDerivAt (B ξ : ℝ) :
    HasDerivAt (fzSpiral B) (adA B * fzSpiral B ξ) ξ := by
  have h : HasDerivAt (fun w : ℂ => cexp (adA B * w)) (cexp (adA B * ξ) * (adA B * 1)) ξ :=
    ((hasDerivAt_id (ξ : ℂ)).const_mul (adA B)).cexp
  have h2 := h.comp_ofReal
  refine h2.congr_deriv ?_
  rw [fzSpiral]; ring

theorem fzSpiral_deriv (B ξ : ℝ) : deriv (fzSpiral B) ξ = adA B * fzSpiral B ξ :=
  (fzSpiral_hasDerivAt B ξ).deriv

/-- The local strip coordinate along the normal: `g ε = log(1 + iεa) / a`. -/
def fzG (B : ℝ) (ε : ℝ) : ℂ := Complex.log (1 + I * ε * adA B) / adA B

theorem fzG_hasDerivAt (B : ℝ) : HasDerivAt (fzG B) I 0 := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + I * w * adA B) (I * 1 * adA B) ((0 : ℝ) : ℂ) :=
    (((hasDerivAt_id _).const_mul I).mul_const (adA B)).const_add 1
  have h2 := (h1.clog (by simp)).div_const (adA B)
  have h3 := h2.comp_ofReal
  refine h3.congr_deriv ?_
  field_simp [adA_ne_zero B]
  simp

theorem fzG_zero (B : ℝ) : fzG B 0 = 0 := by simp [fzG]

theorem fzG_tendsto (B : ℝ) : Tendsto (fzG B) (𝓝 0) (𝓝 0) := by
  have := (fzG_hasDerivAt B).continuousAt.tendsto
  rwa [fzG_zero] at this

/-- `t⁻¹ Im g(t) → 1`. -/
theorem fzG_im_slope (B : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (fzG B t).im) (𝓝[≠] 0) (𝓝 1) := by
  have h := (fzG_hasDerivAt B).tendsto_slope_zero
  have h2 := (continuous_im.tendsto I).comp h
  simp only [I_im] at h2
  refine h2.congr fun t => ?_
  simp [fzG_zero]

theorem fzG_im_pos (B : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (fzG B t).im := by
  have h := (fzG_im_slope B).mono_left (nhdsWithin_mono _ (fun t (ht : 0 < t) => ht.ne'))
  filter_upwards [h (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
    self_mem_nhdsWithin] with t ht (htp : 0 < t)
  have : 0 < t⁻¹ * (fzG B t).im := by linarith [show (1 : ℝ) / 2 < _ from ht]
  exact pos_of_mul_pos_right this (inv_pos.mpr htp).le

theorem fzG_im_neg (B : ℝ) : ∀ᶠ t in 𝓝[<] (0 : ℝ), (fzG B t).im < 0 := by
  have h := (fzG_im_slope B).mono_left (nhdsWithin_mono _ (fun t (ht : t < 0) => ht.ne))
  filter_upwards [h (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
    self_mem_nhdsWithin] with t ht (htn : t < 0)
  have : 0 < t⁻¹ * (fzG B t).im := by linarith [show (1 : ℝ) / 2 < _ from ht]
  by_contra hc
  push Not at hc
  have : t⁻¹ * (fzG B t).im ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr htn.le) hc
  linarith

theorem fzG_im_small (B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |(fzG B t).im| < c := by
  have h := (continuous_im.tendsto 0).comp (fzG_tendsto B)
  simp only [zero_im] at h
  filter_upwards [h (Metric.ball_mem_nhds 0 hc)] with t ht
  simpa [Real.dist_eq] using ht

/-- The point at distance `ε` along the normal `i z'(ξ)`. -/
theorem fz_normal_point (B ξ ε : ℝ) :
    fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ) = fzSpiral B ξ * (1 + I * ε * adA B) := by
  rw [fzSpiral_deriv]; ring

theorem fz_one_add_ne {B ε : ℝ} (hε : ε ≠ 0) : 1 + I * ε * adA B ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [adA, Complex.mul_im, Complex.mul_re] at this
  exact hε this

/-- Shifted strip points map to the normal points. -/
theorem fz_exp_normal (B ξ : ℝ) (c : ℂ) (hc : cexp (adA B * c) = 1) {ε : ℝ} (hε : ε ≠ 0) :
    cexp (adA B * ((ξ : ℂ) + c + fzG B ε)) = fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ) := by
  rw [fz_normal_point, fzG, fzSpiral]
  have : adA B * ((ξ : ℂ) + c + Complex.log (1 + I * ε * adA B) / adA B)
      = adA B * ξ + adA B * c + Complex.log (1 + I * ε * adA B) := by
    field_simp [adA_ne_zero B]
  rw [this, Complex.exp_add, Complex.exp_add, hc, exp_log (fz_one_add_ne hε), mul_one]

/-- `P` on the `+` side (`ε > 0`, the bottom edge of the strip). -/
theorem fzP_limP (B ξ : ℝ) :
    Tendsto (fun ε : ℝ => fzP B (fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ)))
      (𝓝[>] 0) (𝓝 (cexp (2 * B * I * ξ))) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      fzP B (fzSpiral B ξ + (ε : ℂ) * (I * deriv (fzSpiral B) ξ)) = cexp (2 * B * I * (ξ + 0 + fzG B ε)) := by
    filter_upwards [fzG_im_pos B, nhdsWithin_le_nhds (fzG_im_small B (fzWidth_pos B)),
      self_mem_nhdsWithin] with ε hpos hsmall (hε : 0 < ε)
    have hmem : (ξ : ℂ) + 0 + fzG B ε ∈ fzStrip B := by
      refine ⟨by simpa using hpos, ?_⟩
      have := (abs_lt.mp hsmall).2
      simpa using this
    rw [fzP, fzCoord_eq hmem (fz_exp_normal B ξ 0 (by simp) hε.ne')]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have ht : Tendsto (fun ε : ℝ => cexp (2 * B * I * (ξ + 0 + fzG B ε))) (𝓝 0)
      (𝓝 (cexp (2 * B * I * (ξ + 0 + 0)))) :=
    ((((fzG_tendsto B).const_add _).const_mul _).cexp)
  simpa using ht.mono_left nhdsWithin_le_nhds

theorem fzPer_exp (B : ℝ) : cexp (adA B * fzPer B) = 1 := by
  rw [adA_mul_fzPer, Complex.exp_two_pi_mul_I]

theorem fzPer_kappa (B : ℝ) : 2 * (B : ℂ) * I * fzPer B = -(2 * (Real.pi : ℂ) * adKappa B) := by
  rw [fzPer, adKappa]
  field_simp [adA_ne_zero B]
  linear_combination (B : ℂ) * I_sq

/-- `P` on the `−` side (`ε < 0`, the top edge of the strip). -/
theorem fzP_limM (B ξ : ℝ) :
    Tendsto (fun ε : ℝ => fzP B (fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ)))
      (𝓝[<] 0) (𝓝 (cexp (2 * B * I * ξ) * adE (adKappa B))) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[<] (0 : ℝ),
      fzP B (fzSpiral B ξ + (ε : ℂ) * (I * deriv (fzSpiral B) ξ))
        = cexp (2 * B * I * (ξ + fzPer B + fzG B ε)) := by
    filter_upwards [fzG_im_neg B, nhdsWithin_le_nhds (fzG_im_small B (fzWidth_pos B)),
      self_mem_nhdsWithin] with ε hneg hsmall (hε : ε < 0)
    have hmem : (ξ : ℂ) + fzPer B + fzG B ε ∈ fzStrip B := by
      have h1 := (abs_lt.mp hsmall).1
      refine ⟨?_, ?_⟩ <;> simp [fzPer_im] <;> linarith
    rw [fzP, fzCoord_eq hmem (fz_exp_normal B ξ _ (fzPer_exp B) hε.ne)]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have ht : Tendsto (fun ε : ℝ => cexp (2 * B * I * (ξ + fzPer B + fzG B ε))) (𝓝 0)
      (𝓝 (cexp (2 * B * I * (ξ + fzPer B + 0)))) :=
    ((((fzG_tendsto B).const_add _).const_mul _).cexp)
  have e : cexp (2 * B * I * (ξ + fzPer B + 0)) = cexp (2 * B * I * ξ) * adE (adKappa B) := by
    rw [adE, ← Complex.exp_add, ← fzPer_kappa]; ring_nf
  rw [← e]
  exact ht.mono_left nhdsWithin_le_nhds

/-- Boundary value of `Q` on the `+` side. -/
def fzQP (B lam2 ξ : ℝ) : ℂ :=
  lam2 * ((starRingEnd ℂ) (adA B) / adA B) * adH (adKappa B) * cexp (2 * B * I * ξ)

/-- Boundary value of `Q` on the `−` side. -/
def fzQM (B lam2 ξ : ℝ) : ℂ := fzQP B lam2 ξ * adE (adKappa B)

theorem fzQ_limP (B lam2 ξ : ℝ) :
    Tendsto (fun ε : ℝ => fzQ B lam2 (fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ)))
      (𝓝[>] 0) (𝓝 (fzQP B lam2 ξ)) :=
  (fzP_limP B ξ).const_mul _

theorem fzQ_limM (B lam2 ξ : ℝ) :
    Tendsto (fun ε : ℝ => fzQ B lam2 (fzSpiral B ξ + ε * (I * deriv (fzSpiral B) ξ)))
      (𝓝[<] 0) (𝓝 (fzQM B lam2 ξ)) := by
  have := (fzP_limM B ξ).const_mul
    ((lam2 : ℂ) * ((starRingEnd ℂ) (adA B) / adA B) * adH (adKappa B))
  rw [fzQM, fzQP]
  simpa [mul_assoc, fzQ] using this

/-! ### Jump and tangency -/

theorem adKappa_re (B : ℝ) : (adKappa B).re = 2 * B / (1 + B ^ 2) := by
  rw [adKappa_eq]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring

theorem adKappa_im (B : ℝ) : (adKappa B).im = 2 * B ^ 2 / (1 + B ^ 2) := by
  rw [adKappa_eq]; simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring

theorem two_pi_kappa (B : ℝ) :
    2 * (Real.pi : ℂ) * adKappa B = ((2 * Real.pi : ℝ) : ℂ) * adKappa B := by push_cast; ring

theorem adE_kappa_ne_one {B : ℝ} (hB : 0 < B) : 1 - adE (adKappa B) ≠ 0 := by
  intro h
  have h1 : ‖adE (adKappa B)‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [adE, norm_exp, Real.exp_eq_one_iff, two_pi_kappa, neg_re, re_ofReal_mul, adKappa_re] at h1
  have : 0 < 2 * B / (1 + B ^ 2) := by positivity
  nlinarith [Real.pi_pos]

/-- **The Plemelj jump.**  `Q₊ − Q₋` is the prescribed jump
`λ² (ā/a) e^{2iBξ}` of `q²` across the sheet: the factor `h(κ)` is exactly what
turns the monodromy `e^{−2πκ}` of `z^{iκ}` into this jump. -/
theorem fzQ_jump {B : ℝ} (hB : 0 < B) (lam2 ξ : ℝ) :
    fzQP B lam2 ξ - fzQM B lam2 ξ
      = lam2 * ((starRingEnd ℂ) (adA B) / adA B) * cexp (2 * B * I * ξ) := by
  have hd := adE_kappa_ne_one hB
  rw [fzQM, fzQP, adH]
  field_simp

theorem conj_adA (B : ℝ) : (starRingEnd ℂ) (adA B) = 1 + (B : ℂ) * I := by
  simp [adA, map_sub, conj_ofReal, conj_I]

theorem conj_adA_ne_zero (B : ℝ) : (starRingEnd ℂ) (adA B) ≠ 0 :=
  (map_ne_zero _).mpr (adA_ne_zero B)

/-- `T / T̄ = (a/ā) e^{−2iBξ}` for the tangent `T = z'(ξ)`. -/
theorem fz_tangent_ratio (B ξ : ℝ) :
    deriv (fzSpiral B) ξ / (starRingEnd ℂ) (deriv (fzSpiral B) ξ)
      = adA B / (starRingEnd ℂ) (adA B) * cexp (-(2 * B * I * ξ)) := by
  rw [fzSpiral_deriv, fzSpiral, map_mul, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) (adA B * ξ) = (starRingEnd ℂ) (adA B) * ξ := by
    simp [conj_ofReal]
  rw [hc]
  have e : adA B * ξ = (starRingEnd ℂ) (adA B) * ξ + -(2 * B * I * ξ) := by
    rw [conj_adA, adA]; ring
  rw [e, Complex.exp_add]
  field_simp [conj_adA_ne_zero B, exp_ne_zero]

/-- **Tangential form on the `+` side.**  `Q₊ T/T̄ = λ² h(κ)`.  For a velocity
`q₊` with `q₊² = Q₊`, tangency means `q₊ T ∈ ℝ`, i.e. `Q₊ T/T̄ ≥ 0`, and then
`|q₊|² = λ² h(κ)`, i.e. `M + ½ = h(κ)`. -/
theorem fzQP_tangent (B lam2 ξ : ℝ) :
    fzQP B lam2 ξ * (deriv (fzSpiral B) ξ / (starRingEnd ℂ) (deriv (fzSpiral B) ξ))
      = lam2 * adH (adKappa B) := by
  rw [fz_tangent_ratio, fzQP]
  have e : cexp (2 * B * I * ξ) * cexp (-(2 * B * I * ξ)) = 1 := by
    rw [← Complex.exp_add]; simp
  field_simp [adA_ne_zero B, conj_adA_ne_zero B]
  linear_combination (lam2 : ℂ) * adH (adKappa B) * e

/-- **Tangential form on the `−` side.**  `Q₋ T/T̄ = λ² (h(κ) − 1)`. -/
theorem fzQM_tangent {B : ℝ} (hB : 0 < B) (lam2 ξ : ℝ) :
    fzQM B lam2 ξ * (deriv (fzSpiral B) ξ / (starRingEnd ℂ) (deriv (fzSpiral B) ξ))
      = lam2 * (adH (adKappa B) - 1) := by
  have hd := adE_kappa_ne_one hB
  have h := fzQP_tangent B lam2 ξ
  calc fzQM B lam2 ξ * (deriv (fzSpiral B) ξ / (starRingEnd ℂ) (deriv (fzSpiral B) ξ))
      = (fzQP B lam2 ξ * (deriv (fzSpiral B) ξ / (starRingEnd ℂ) (deriv (fzSpiral B) ξ)))
          * adE (adKappa B) := by rw [fzQM]; ring
    _ = lam2 * adH (adKappa B) * adE (adKappa B) := by rw [h]
    _ = lam2 * (adH (adKappa B) - 1) := by rw [adH]; field_simp; ring

/-- `Im h(κ) < 0` for `0 < B < 1/2`. -/
theorem adH_kappa_im_neg {B : ℝ} (hB : 0 < B) (hB2 : B < 1 / 2) :
    (adH (adKappa B)).im < 0 := by
  have hd := adE_kappa_ne_one hB
  rw [adH, Complex.inv_im]
  have hn : 0 < Complex.normSq (1 - adE (adKappa B)) := Complex.normSq_pos.mpr hd
  have him : (adE (adKappa B)).im < 0 := by
    rw [adE, Complex.exp_im, adKappa_eq]
    simp only [mul_add, neg_add, add_re, add_im, neg_re, neg_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
    simp
    refine mul_pos (Real.exp_pos _) ?_
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h1 : 2 * B ^ 2 / (1 + B ^ 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      nlinarith [Real.pi_pos]
  have : -(1 - adE (adKappa B)).im = (adE (adKappa B)).im := by simp
  rw [this]
  exact div_neg_of_neg_of_pos him hn

/-- **The frozen spiral is not a solution.**  For `0 < B < 1/2` and `λ² > 0`,
no velocity `q₊` with `q₊² = Q₊` is tangent to the spiral: the tangency defect is
`λ² Im h(κ) ≠ 0`.  This defect is what the `B′`-term `B′ K` of the first-order
formula must cancel (`adRate`). -/
theorem fz_not_tangent {B lam2 : ℝ} (hB : 0 < B) (hB2 : B < 1 / 2) (hlam : 0 < lam2)
    (ξ : ℝ) (q : ℂ) (hq : q ^ 2 = fzQP B lam2 ξ) :
    (q * deriv (fzSpiral B) ξ).im ≠ 0 := by
  intro h0
  obtain ⟨T, hTdef⟩ : ∃ T, T = deriv (fzSpiral B) ξ := ⟨_, rfl⟩
  rw [← hTdef] at h0
  have hT : T ≠ 0 := by
    rw [hTdef, fzSpiral_deriv]
    exact mul_ne_zero (adA_ne_zero B) (exp_ne_zero _)
  have hTc : (starRingEnd ℂ) T ≠ 0 := (map_ne_zero _).mpr hT
  have ht := fzQP_tangent B lam2 ξ
  rw [← hTdef] at ht
  have key : (q * T) ^ 2 = lam2 * adH (adKappa B) * (Complex.normSq T : ℂ) := by
    calc (q * T) ^ 2 = fzQP B lam2 ξ * T ^ 2 := by rw [mul_pow, hq]
      _ = (fzQP B lam2 ξ * (T / (starRingEnd ℂ) T)) * (T * (starRingEnd ℂ) T) := by
          field_simp
      _ = _ := by rw [ht, Complex.mul_conj]
  have him := congrArg Complex.im key
  have l : ((q * T) ^ 2).im = 0 := by rw [pow_two, Complex.mul_im, h0]; ring
  rw [l] at him
  have : (lam2 * adH (adKappa B) * (Complex.normSq T : ℂ)).im
      = lam2 * Complex.normSq T * (adH (adKappa B)).im := by
    simp [Complex.mul_im]; ring
  rw [this] at him
  have hn : 0 < Complex.normSq T := Complex.normSq_pos.mpr hT
  have := adH_kappa_im_neg hB hB2
  have : lam2 * Complex.normSq T * (adH (adKappa B)).im < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hlam hn) this
  linarith

end

end BADE
