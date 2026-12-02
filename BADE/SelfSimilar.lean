/-
  BADE, part T6 – the Schmidt–Sparenberg spiral is the only self-similar edge state
  =================================================================================

  `PowerLawUniqueness.lean` shows uniqueness among the power laws
  `q̄ = C ζ^{-a + iβ}`.  Here the power-law form is no longer assumed: it is
  derived from self-similarity.

  Setting (log-coordinate `L = ln ζ` about the edge).  The sheet is a
  logarithmic spiral `θ = s ln ρ`, in log-coordinates the line `L = (1 + i s) ξ`;
  the fluid is the open strip between this line and its translate by `2π i`.
  The conjugate velocity `f = q̄` is holomorphic in the strip and continuous up
  to its two edges.  *Self-similar* means: a spiral similarity about the edge
  (`ζ ↦ e^{(1 + i s) t} ζ`, i.e. `L ↦ L + t (1 + i s)`) maps the flow to a
  multiple of itself, `f (L + t (1 + i s)) = e^{μ t} f (L)` with some complex `μ`.

  Proved (no `sorry`):

  * `selfSimilar_eq_powerLaw`
      A holomorphic function on a connected open set that is covariant under
      the translations `L ↦ L + t d` is a power law `C e^{(μ/d) L}`.
  * `selfSimilar_strip_eq_powerLaw`
      The same on the closed spiral strip, including the two sides of the sheet.
  * `selfSimilar_unique`
      A self-similar flow that is tangent to the sheet on both sides and
      carries a constant Bernoulli jump `λ² > 0` has `s = -1` and is
      `C ζ^{-1/2 + i/2}`: the Schmidt–Sparenberg spiral.

  What this does not show (the open core of T6): that the edge state of the
  global flow is self-similar at all, i.e. that a bounded solution of the local
  problem is asymptotically invariant under spiral similarities.
-/
import Mathlib
import BADE.PowerLawUniqueness
import BADE.SchmidtSparenberg

open Complex Filter Topology Set

namespace BADE

noncomputable section

/-! ### Self-similar holomorphic functions are power laws -/

/-- **Self-similar ⇒ power law.**  Let `f` be holomorphic on the connected open
set `U`, and let `f (L + t d) = e^{μ t} f L` for all `L ∈ U` and real `t`
(`d ≠ 0`).  Then `f = C e^{(μ/d) L}` on `U`. -/
theorem selfSimilar_eq_powerLaw {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {d μ : ℂ} (hd : d ≠ 0)
    (hcov : ∀ L ∈ U, ∀ t : ℝ, f (L + t * d) = cexp (μ * t) * f L)
    {L₀ : ℂ} (hL₀ : L₀ ∈ U) :
    ∀ L ∈ U, f L = plVel (f L₀ * cexp (-(μ / d) * L₀)) (μ / d) L := by
  set α : ℂ := μ / d with hα
  have hαd : α * d = μ := by rw [hα]; field_simp
  set g : ℂ → ℂ := fun L => f L * cexp (-α * L) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro L hL
    have h1 : DifferentiableAt ℂ (fun L : ℂ => cexp (-α * L)) L := by fun_prop
    exact (hf L hL).mul h1.differentiableWithinAt
  -- `g` is invariant along the direction `d`
  have hginv : ∀ L ∈ U, ∀ t : ℝ, g (L + t * d) = g L := by
    intro L hL t
    simp only [hg]
    rw [hcov L hL t]
    have : -α * (L + t * d) = -(μ * t) + -α * L := by
      rw [← hαd]; ring
    rw [this, Complex.exp_add, Complex.exp_neg]
    have hne : cexp (μ * t) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  -- hence `g' = 0`
  have hg0 : U.EqOn (deriv g) 0 := by
    intro L hL
    have hgL : HasDerivAt g (deriv g L) L :=
      ((hgd L hL).differentiableAt (hU.mem_nhds hL)).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ => L + (t : ℂ) * d) d 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).const_add L
      simpa using this
    have hgL' : HasDerivAt g (deriv g L) ((fun t : ℝ => L + (t : ℂ) * d) 0) := by
      simpa using hgL
    have h1 := hgL'.scomp (0 : ℝ) hc
    have h2 : HasDerivAt (g ∘ fun t : ℝ => L + (t : ℂ) * d) 0 0 := by
      have hconst : (g ∘ fun t : ℝ => L + (t : ℂ) * d) = fun _ => g L := by
        funext t
        exact hginv L hL t
      rw [hconst]
      exact hasDerivAt_const _ _
    have h3 := h1.unique h2
    rw [smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left hd
  intro L hL
  have hconst : g L = g L₀ := hU.is_const_of_deriv_eq_zero hUc hgd hg0 hL hL₀
  simp only [hg] at hconst
  rw [plVel, ← hconst]
  have : cexp (-α * L) * cexp (α * L) = 1 := by
    rw [← Complex.exp_add]; simp
  calc f L = f L * (cexp (-α * L) * cexp (α * L)) := by rw [this, mul_one]
    _ = f L * cexp (-α * L) * cexp (α * L) := by ring

/-! ### The spiral strip -/

/-- The fluid region between the two sides of the spiral sheet `θ = s ln ρ`, in
log-coordinates: `0 < Im L - s Re L < 2π`. -/
def spiralStrip (s : ℝ) : Set ℂ := {L | 0 < L.im - s * L.re ∧ L.im - s * L.re < 2 * Real.pi}

/-- The same including the two sides of the sheet. -/
def spiralStripClosed (s : ℝ) : Set ℂ :=
  {L | 0 ≤ L.im - s * L.re ∧ L.im - s * L.re ≤ 2 * Real.pi}

theorem isOpen_spiralStrip (s : ℝ) : IsOpen (spiralStrip s) := by
  have hc : Continuous fun L : ℂ => L.im - s * L.re := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem convex_spiralStrip (s : ℝ) : Convex ℝ (spiralStrip s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have e : (a • x + b • y).im - s * (a • x + b • y).re
      = a * (x.im - s * x.re) + b * (y.im - s * y.re) := by
    simp only [add_im, add_re, real_smul, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul,
      add_zero, sub_zero]
    ring
  have hb' : b = 1 - a := by linarith
  subst hb'
  constructor
  · show 0 < (a • x + (1 - a) • y).im - s * (a • x + (1 - a) • y).re
    rw [e]
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; simpa using hy1
    · nlinarith [mul_pos h0 hx1, mul_nonneg hb hy1.le]
  · show (a • x + (1 - a) • y).im - s * (a • x + (1 - a) • y).re < 2 * Real.pi
    rw [e]
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; simpa using hy2
    · nlinarith [mul_pos h0 (sub_pos.mpr hx2), mul_nonneg hb (sub_nonneg.mpr hy2.le)]

theorem spiralStrip_subset_closed (s : ℝ) : spiralStrip s ⊆ spiralStripClosed s :=
  fun _ hL => ⟨hL.1.le, hL.2.le⟩

/-- The strip is invariant under the spiral similarities. -/
theorem spiralStrip_invariant (s : ℝ) {L : ℂ} (hL : L ∈ spiralStrip s) (t : ℝ) :
    L + t * (1 + s * I) ∈ spiralStrip s := by
  have e : (L + t * (1 + s * I)).im - s * (L + t * (1 + s * I)).re = L.im - s * L.re := by
    simp
    ring
  exact ⟨by rw [e]; exact hL.1, by rw [e]; exact hL.2⟩

/-- The closed strip is the closure of the open one (one inclusion). -/
theorem spiralStripClosed_subset_closure (s : ℝ) :
    spiralStripClosed s ⊆ closure (spiralStrip s) := by
  intro L hL
  obtain ⟨h1, h2⟩ := hL
  set gL : ℝ := L.im - s * L.re with hgL
  set w : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hw
  have hw0 : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hwpos : ∀ n, 0 < w n := fun n => by
    show (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have hwle : ∀ n, w n ≤ 1 := fun n => by
    show 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set x : ℕ → ℂ := fun n => L + I * (((Real.pi - gL) * w n : ℝ) : ℂ) with hx
  have hxt : Tendsto x atTop (𝓝 L) := by
    have h3 : Tendsto (fun n => (((Real.pi - gL) * w n : ℝ) : ℂ)) atTop
        (𝓝 (((Real.pi - gL) * 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hw0.const_mul _)
    have h4 := (h3.const_mul I).const_add L
    have h5 : L + I * (((Real.pi - gL) * 0 : ℝ) : ℂ) = L := by simp
    rw [h5] at h4
    exact h4
  refine mem_closure_of_tendsto hxt (Eventually.of_forall fun n => ?_)
  have e : (x n).im - s * (x n).re = gL + (Real.pi - gL) * w n := by
    simp only [hx, hgL]
    simp
    ring
  have hπ := Real.pi_pos
  have hp := hwpos n
  have hl := hwle n
  constructor
  · show 0 < (x n).im - s * (x n).re
    rw [e]
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hl), mul_pos hπ hp]
  · show (x n).im - s * (x n).re < 2 * Real.pi
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hl), mul_pos hπ hp]

theorem spiral_mem_closed (s ξ : ℝ) : spiral s ξ ∈ spiralStripClosed s := by
  have e : (spiral s ξ).im - s * (spiral s ξ).re = 0 := by
    simp [spiral]
  exact ⟨by rw [e], by rw [e]; positivity⟩

theorem spiral_add_mem_closed (s ξ : ℝ) :
    spiral s ξ + 2 * Real.pi * I ∈ spiralStripClosed s := by
  have e : (spiral s ξ + 2 * Real.pi * I).im - s * (spiral s ξ + 2 * Real.pi * I).re
      = 2 * Real.pi := by
    simp [spiral]
  exact ⟨by rw [e]; positivity, by rw [e]⟩

/-- **Self-similar flow on the spiral strip.**  Holomorphic inside, continuous up
to both sides of the sheet, covariant under the spiral similarities: then it is
a power law on the closed strip. -/
theorem selfSimilar_strip_eq_powerLaw {f : ℂ → ℂ} {s : ℝ} {μ : ℂ}
    (hf : DifferentiableOn ℂ f (spiralStrip s))
    (hfc : ContinuousOn f (spiralStripClosed s))
    (hcov : ∀ L ∈ spiralStrip s, ∀ t : ℝ, f (L + t * (1 + s * I)) = cexp (μ * t) * f L) :
    ∃ C : ℂ, ∀ L ∈ spiralStripClosed s, f L = plVel C (μ / (1 + s * I)) L := by
  have hd : (1 + (s : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hL₀ : ((Real.pi : ℝ) : ℂ) * I ∈ spiralStrip s := by
    have hπ := Real.pi_pos
    constructor
    · show 0 < (((Real.pi : ℝ) : ℂ) * I).im - s * (((Real.pi : ℝ) : ℂ) * I).re
      simp; exact hπ
    · show (((Real.pi : ℝ) : ℂ) * I).im - s * (((Real.pi : ℝ) : ℂ) * I).re < 2 * Real.pi
      simp; linarith
  refine ⟨f (((Real.pi : ℝ) : ℂ) * I)
      * cexp (-(μ / (1 + s * I)) * (((Real.pi : ℝ) : ℂ) * I)), ?_⟩
  have hopen := selfSimilar_eq_powerLaw (isOpen_spiralStrip s)
    (convex_spiralStrip s).isPreconnected hf hd hcov hL₀
  have hpc : ContinuousOn (plVel (f (((Real.pi : ℝ) : ℂ) * I)
      * cexp (-(μ / (1 + s * I)) * (((Real.pi : ℝ) : ℂ) * I))) (μ / (1 + s * I)))
      (spiralStripClosed s) := by
    unfold plVel
    fun_prop
  exact Set.EqOn.of_subset_closure hopen hfc hpc (spiralStrip_subset_closed s)
    (spiralStripClosed_subset_closure s)

/-! ### Uniqueness of the Schmidt–Sparenberg state among self-similar flows -/

/-- **The only self-similar edge state.**  Let the conjugate velocity `f` be
holomorphic in the strip between the two sides of a logarithmic-spiral sheet
`θ = s ln ρ`, continuous up to both sides, and self-similar.  If it is tangent
to the sheet on both sides (`hT1`, `hT2`) and the squared speeds on the two
sides differ by the constant `λ² > 0` (`hB`), then `s = -1` and
`f = C ζ^{-1/2 + i/2}` – the Schmidt–Sparenberg spiral. -/
theorem selfSimilar_unique {f : ℂ → ℂ} {s lam2 : ℝ} {μ : ℂ} (hlam : 0 < lam2)
    (hf : DifferentiableOn ℂ f (spiralStrip s))
    (hfc : ContinuousOn f (spiralStripClosed s))
    (hcov : ∀ L ∈ spiralStrip s, ∀ t : ℝ, f (L + t * (1 + s * I)) = cexp (μ * t) * f L)
    (hT1 : ∀ ξ : ℝ, (f (spiral s ξ) * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hT2 : ∀ ξ : ℝ, (f (spiral s ξ + 2 * Real.pi * I)
        * ((1 + s * I) * cexp (spiral s ξ))).im = 0)
    (hB : ∀ ξ : ℝ, ‖f (spiral s ξ)‖ ^ 2 - ‖f (spiral s ξ + 2 * Real.pi * I)‖ ^ 2 = lam2) :
    s = -1 ∧ ∃ C : ℂ, ∀ L ∈ spiralStripClosed s, f L = plVel C ssExp L := by
  obtain ⟨C, hC⟩ := selfSimilar_strip_eq_powerLaw hf hfc hcov
  set α : ℂ := μ / (1 + s * I) with hα
  have hαab : α = -((-α.re : ℝ) : ℂ) + ((α.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have h1 : ∀ ξ : ℝ, f (spiral s ξ) = plVel C (-((-α.re : ℝ) : ℂ) + ((α.im : ℝ) : ℂ) * I)
      (spiral s ξ) := fun ξ => by
    rw [← hαab]; exact hC _ (spiral_mem_closed s ξ)
  have h2 : ∀ ξ : ℝ, f (spiral s ξ + 2 * Real.pi * I)
      = plVel C (-((-α.re : ℝ) : ℂ) + ((α.im : ℝ) : ℂ) * I) (spiral s ξ + 2 * Real.pi * I) :=
    fun ξ => by rw [← hαab]; exact hC _ (spiral_add_mem_closed s ξ)
  obtain ⟨ha, hβ, hs⟩ := powerLaw_unique (C := C) (a := -α.re) (β := α.im) (s := s) hlam
    (fun ξ => by rw [← h1]; exact hT1 ξ) (fun ξ => by rw [← h2]; exact hT2 ξ)
    (fun ξ => by rw [← h1, ← h2]; exact hB ξ)
  refine ⟨hs, C, fun L hL => ?_⟩
  have hαss : α = ssExp := by
    rw [hαab, ha, hβ, ssExp]
    push_cast
    ring
  rw [hC L hL, hαss]

end

end BADE
