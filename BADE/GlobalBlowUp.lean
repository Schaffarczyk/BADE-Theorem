/-
BADE: blow-up limits of the global stream function at the edge.

Nachtrag 14 (09.12.2026).  First item of the "rest of T7" list in `STAND.md`
(Nachtrag 11): compactness of the rescalings, here on the level of the stream function.

Setting: a Betz flow `F` with Stokes stream function `ψ` (`IsStreamFunction`), whose
velocity is bounded by `M` within distance `δ` of the edge (the field `edge_speed` of
`BADEHypotheses`), and whose sheet meets every axis-parallel line in a countable set
(`SheetMeetsLinesCountably`, a new named assumption; it holds for a logarithmic spiral
and for any analytic curve that contains no straight segment).

Proved (no `sorry`):

* `psi_lipschitz_box`: `ψ` is Lipschitz near the edge,
  `|ψ q - ψ p| ≤ (1 + d) M (|Δx| + |Δr|)` on the square of half side `d` about the edge.
  The velocity may jump across the sheet and across the disc; only `ψ` itself has to be
  continuous, which is part of `IsStreamFunction`.
* `psi_edge`: `ψ = ψe` at the edge.
* `psiC_lipschitzOnWith`: the same in complex notation, `z = x + i r`, with constant
  `√2 (1 + d) M` for the Euclidean distance.
* `global_blowUp_exists`: for every sequence `ρₙ ↓ 0` there are a subsequence and a
  Lipschitz function `Ψ₀ : ℂ → ℝ`, `Ψ₀ 0 = 0`, such that
  `(ψ(E + ρ X) - ψe) / ρ → Ψ₀(X)` along the subsequence, at every point `X`.

Not proved: that `Ψ₀` is harmonic off a limit sheet, that it satisfies the jump condition
`|∇Ψ₀⁺|² - |∇Ψ₀⁻|² = 8/9` in any sense, that its zero set is a logarithmic spiral, or that
`Ψ₀` does not depend on the subsequence.  Passing the free boundary condition to the limit
is the hard part (it needs non-degeneracy of `ψ` at the sheet).
-/
import Mathlib
import BADE.FlowDefs
import BADE.StreamTube
import BADE.BlowUpExistence
import BADE.EdgeScaling
import BADE.Conditional

open Real Set Filter Topology NNReal MeasureTheory

namespace BADE

noncomputable section

/-! ### A one-dimensional mean value inequality with countably many exceptions -/

/-- If `f` is continuous on `[a, b]`, has derivative `f' x` at every point of an open set
`U` inside `(a, b)`, `f'` is continuous on `U` and bounded by `K` there, and `[a, b] \ U` is
countable, then `|f b - f a| ≤ K (b - a)`. -/
theorem abs_sub_le_of_deriv_off_countable {f f' : ℝ → ℝ} {a b K : ℝ} {U S : Set ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hU : IsOpen U) (hS : S.Countable) (hUS : Icc a b \ U ⊆ S)
    (hc : ContinuousOn f (Icc a b)) (hf'c : ContinuousOn f' U)
    (hd : ∀ x ∈ Ioo a b, x ∈ U → HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc a b, x ∈ U → |f' x| ≤ K) :
    |f b - f a| ≤ K * (b - a) := by
  classical
  set g : ℝ → ℝ := U.indicator f' with hg
  have hgd : ∀ x ∈ Ioo a b \ S, HasDerivAt f (g x) x := by
    intro x hx
    have hxU : x ∈ U := by
      by_contra hxU
      exact hx.2 (hUS ⟨Ioo_subset_Icc_self hx.1, hxU⟩)
    simpa [hg, Set.indicator_of_mem hxU] using hd x hx.1 hxU
  have hgb : ∀ x ∈ Icc a b, |g x| ≤ K := by
    intro x hx
    by_cases hxU : x ∈ U
    · simpa [hg, Set.indicator_of_mem hxU] using hb x hx hxU
    · simpa [hg, Set.indicator_of_notMem hxU] using hK
  have hmeas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2
      (hf'c.aestronglyMeasurable hU.measurableSet)
  have hint : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine Measure.integrableOn_of_bounded (M := K) ?_ hmeas ?_
    · simp
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      simpa [Real.norm_eq_abs] using hgb x hx
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le f g hab hS hc hgd hint
  rw [← hftc]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := K)
    (f := g) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      simpa [Real.norm_eq_abs] using hgb x (Ioc_subset_Icc_self hx))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
  exact this

/-- Symmetric form of `abs_sub_le_of_deriv_off_countable`. -/
theorem abs_sub_le_of_deriv_off_countable' {f f' : ℝ → ℝ} {a b K : ℝ} {U S : Set ℝ}
    (hK : 0 ≤ K) (hU : IsOpen U) (hS : S.Countable) (hUS : uIcc a b \ U ⊆ S)
    (hc : ContinuousOn f (uIcc a b)) (hf'c : ContinuousOn f' U)
    (hd : ∀ x ∈ uIcc a b, x ∈ U → HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ uIcc a b, x ∈ U → |f' x| ≤ K) :
    |f b - f a| ≤ K * |b - a| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hUS hc hd hb
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact abs_sub_le_of_deriv_off_countable hab hK hU hS hUS hc hf'c
      (fun x hx => hd x (Ioo_subset_Icc_self hx)) hb
  · rw [uIcc_of_ge hab] at hUS hc hd hb
    rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.2 hab)]
    exact abs_sub_le_of_deriv_off_countable hab hK hU hS hUS hc hf'c
      (fun x hx => hd x (Ioo_subset_Icc_self hx)) hb

/-! ### The new assumption -/

/-- The sheet meets every line `r = const` and every line `x = const` in a countable set. -/
def SheetMeetsLinesCountably (F : Flow) : Prop :=
  (∀ r : ℝ, {x : ℝ | (x, r) ∈ F.sheetSet}.Countable) ∧
    (∀ x : ℝ, {r : ℝ | (x, r) ∈ F.sheetSet}.Countable)

/-! ### Lipschitz bound for `ψ` on a square about the edge -/

/-- The open square of half side `d` about the edge (the ball of the sup norm). -/
def edgeBox (d : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < d ∧ |q.2 - 1| < d}

section Box

variable {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}

theorem edgeBox_rho_lt (hd : 0 < d) (hdδ : 2 * d ≤ δ) {q : ℝ × ℝ} (hq : q ∈ edgeBox d) :
    rho q < δ := by
  obtain ⟨h1, h2⟩ := hq
  have hx : q.1 ^ 2 < d ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2; simpa using this
  have hr : (q.2 - 1) ^ 2 < d ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2; simpa using this
  unfold rho eucl
  have hδ : 0 < δ := by linarith
  rw [show (q - edgePt).1 = q.1 by simp [edgePt], show (q - edgePt).2 = q.2 - 1 by simp [edgePt]]
  rw [Real.sqrt_lt' hδ]
  nlinarith

theorem edgeBox_r_pos (hd1 : d ≤ 1 / 2) {q : ℝ × ℝ} (hq : q ∈ edgeBox d) : 0 < q.2 := by
  have := (abs_lt.1 hq.2).1; linarith

theorem edgeBox_r_le (hq : (q : ℝ × ℝ) ∈ edgeBox d) : q.2 ≤ 1 + d := by
  have := (abs_lt.1 hq.2).2; linarith

/-- Speed bound gives `|r v| ≤ (1 + d) M` and `|r u| ≤ (1 + d) M` in the box. -/
theorem edgeBox_flux_bound (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {q : ℝ × ℝ} (hq : q ∈ edgeBox d) (hqr : q ∈ F.region) :
    |q.2 * F.u q| ≤ (1 + d) * M ∧ |q.2 * F.v q| ≤ (1 + d) * M := by
  have hs := hspeed q hqr (edgeBox_rho_lt hd hdδ hq)
  have hr0 := edgeBox_r_pos hd1 hq
  have hr1 := edgeBox_r_le hq
  have hM : 0 ≤ M := le_trans (Real.sqrt_nonneg _) hs
  have hu : |F.u q| ≤ M := by
    refine le_trans ?_ hs
    unfold eucl Flow.vel
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (F.v q)])
  have hv : |F.v q| ≤ M := le_trans (abs_v_le_eucl F q) hs
  constructor
  · rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul hr1 hu (abs_nonneg _) (by linarith)
  · rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul hr1 hv (abs_nonneg _) (by linarith)

theorem edgeBox_subset_closedHalfPlane (hd1 : d ≤ 1 / 2) : edgeBox d ⊆ closedHalfPlane :=
  fun _ hq => (edgeBox_r_pos hd1 hq).le

/-- A horizontal segment `r = r₀` inside the box. -/
theorem psi_horizontal (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {a b r : ℝ} (ha : (a, r) ∈ edgeBox d) (hb : (b, r) ∈ edgeBox d) :
    |ψ (b, r) - ψ (a, r)| ≤ (1 + d) * M * |b - a| := by
  have hseg : ∀ x ∈ uIcc a b, (x, r) ∈ edgeBox d := by
    intro x hx
    refine ⟨?_, ha.2⟩
    have h1 := abs_lt.1 ha.1; have h2 := abs_lt.1 hb.1
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hx; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [uIcc_of_ge hab] at hx; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : Continuous fun x : ℝ => (x, r) := by fun_prop
  refine abs_sub_le_of_deriv_off_countable' (f := fun x => ψ (x, r))
    (f' := fun x => -(r * F.v (x, r))) (U := {x | (x, r) ∈ F.region})
    (S := insert 0 {x | (x, r) ∈ F.sheetSet}) (by positivity)
    (h.region_open.preimage hcont) ((hc.1 r).insert 0) ?_ ?_ ?_ ?_ ?_
  · rintro x ⟨hx, hxU⟩
    have hr : 0 < r := edgeBox_r_pos hd1 ha
    have hor : (x, r) ∈ disc ∨ (x, r) ∈ F.sheetSet := by
      by_contra hn
      exact hxU ⟨hr, hn⟩
    rcases hor with hdisc | hs
    · exact Or.inl hdisc.1
    · exact Or.inr hs
  · exact hψ.cont.comp hcont.continuousOn fun x hx =>
      edgeBox_subset_closedHalfPlane hd1 (hseg x hx)
  · have hv : ContinuousOn F.v F.region := h.v_smooth.continuousOn
    exact (continuousOn_const.mul (hv.comp hcont.continuousOn fun x hx => hx)).neg
  · intro x _ hxU
    simpa using hψ.deriv_x (x, r) hxU
  · intro x hx hxU
    rw [abs_neg]
    exact (edgeBox_flux_bound hd hd1 hdδ hspeed (hseg x hx) hxU).2

/-- A vertical segment `x = x₀ ≠ 0` inside the box (it does not meet the disc). -/
theorem psi_vertical (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {x a b : ℝ} (hx0 : x ≠ 0) (ha : (x, a) ∈ edgeBox d) (hb : (x, b) ∈ edgeBox d) :
    |ψ (x, b) - ψ (x, a)| ≤ (1 + d) * M * |b - a| := by
  have hseg : ∀ r ∈ uIcc a b, (x, r) ∈ edgeBox d := by
    intro r hr
    refine ⟨ha.1, ?_⟩
    have h1 := abs_lt.1 ha.2; have h2 := abs_lt.1 hb.2
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hr; exact abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · rw [uIcc_of_ge hab] at hr; exact abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcont : Continuous fun r : ℝ => (x, r) := by fun_prop
  refine abs_sub_le_of_deriv_off_countable' (f := fun r => ψ (x, r))
    (f' := fun r => r * F.u (x, r)) (U := {r | (x, r) ∈ F.region})
    (S := {r | (x, r) ∈ F.sheetSet}) (by positivity)
    (h.region_open.preimage hcont) (hc.2 x) ?_ ?_ ?_ ?_ ?_
  · rintro r ⟨hr, hrU⟩
    have hr0 : 0 < r := edgeBox_r_pos hd1 (hseg r hr)
    by_contra hs
    refine hrU ⟨hr0, ?_⟩
    rintro (hdisc | hs')
    · exact hx0 hdisc.1
    · exact hs hs'
  · exact hψ.cont.comp hcont.continuousOn fun r hr =>
      edgeBox_subset_closedHalfPlane hd1 (hseg r hr)
  · have hu : ContinuousOn F.u F.region := h.u_smooth.continuousOn
    exact continuousOn_id.mul (hu.comp hcont.continuousOn fun r hr => hr)
  · intro r _ hrU
    simpa using hψ.deriv_r (x, r) hrU
  · intro r hr hrU
    exact (edgeBox_flux_bound hd hd1 hdδ hspeed (hseg r hr) hrU).1

/-- **`ψ` is Lipschitz near the edge.**  On the square of half side `d` about the edge,
`|ψ q - ψ p| ≤ (1 + d) M (|Δx| + |Δr|)`. -/
theorem psi_lipschitz_box (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ edgeBox d) (hq : q ∈ edgeBox d) :
    |ψ q - ψ p| ≤ (1 + d) * M * (|q.1 - p.1| + |q.2 - p.2|) := by
  set K := (1 + d) * M with hK
  -- three segments through the vertical line `x = t`, `t ≠ 0`
  have key : ∀ t : ℝ, |t| < d → t ≠ 0 →
      |ψ q - ψ p| ≤ K * (|t - p.1| + |q.2 - p.2| + |q.1 - t|) := by
    intro t ht ht0
    have h1 : (t, p.2) ∈ edgeBox d := ⟨ht, hp.2⟩
    have h2 : (t, q.2) ∈ edgeBox d := ⟨ht, hq.2⟩
    have hp' : (p.1, p.2) ∈ edgeBox d := hp
    have hq' : (q.1, q.2) ∈ edgeBox d := hq
    have e1 := psi_horizontal h hψ hc hd hd1 hdδ hM hspeed hp' h1
    have e2 := psi_vertical h hψ hc hd hd1 hdδ hM hspeed ht0 h1 h2
    have e3 := psi_horizontal h hψ hc hd hd1 hdδ hM hspeed h2 hq'
    have : ψ q - ψ p = (ψ (q.1, q.2) - ψ (t, q.2)) + (ψ (t, q.2) - ψ (t, p.2)) +
        (ψ (t, p.2) - ψ (p.1, p.2)) := by simp
    rw [this]
    calc _ ≤ |ψ (q.1, q.2) - ψ (t, q.2)| + |ψ (t, q.2) - ψ (t, p.2)| +
          |ψ (t, p.2) - ψ (p.1, p.2)| := abs_add_three _ _ _
      _ ≤ K * |q.1 - t| + K * |q.2 - p.2| + K * |t - p.1| := by
          gcongr
      _ = _ := by ring
  -- let `t → p.1`
  have hev : ∀ᶠ t in 𝓝[≠] p.1, |t| < d ∧ t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] p.1, |t| < d :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hp.1)
    rcases eq_or_ne p.1 0 with h0 | h0
    · filter_upwards [h1, self_mem_nhdsWithin] with t ht ht'
      exact ⟨ht, by rw [h0] at ht'; exact ht'⟩
    · filter_upwards [h1, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with t ht ht'
      exact ⟨ht, ht'⟩
  have hlim : Tendsto (fun t => K * (|t - p.1| + |q.2 - p.2| + |q.1 - t|)) (𝓝[≠] p.1)
      (𝓝 (K * (|p.1 - p.1| + |q.2 - p.2| + |q.1 - p.1|))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((Continuous.tendsto (by fun_prop) p.1))
  have := ge_of_tendsto hlim (hev.mono fun t ht => key t ht.1 ht.2)
  simpa [add_comm] using this

/-- **`ψ = ψe` at the edge.** -/
theorem psi_edge (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) : ψ edgePt = ψe := by
  have hcont : ContinuousWithinAt ψ closedHalfPlane edgePt :=
    hψ.cont edgePt (by simp [closedHalfPlane, edgePt])
  have hmaps : Tendsto F.sheet (𝓝[>] 0) (𝓝[closedHalfPlane] edgePt) :=
    tendsto_nhdsWithin_iff.2 ⟨h.sheet_start, eventually_nhdsWithin_of_forall fun s hs =>
      show 0 ≤ (F.sheet s).2 from le_of_lt (h.sheet_in_halfPlane s hs)⟩
  have h1 : Tendsto (ψ ∘ F.sheet) (𝓝[>] 0) (𝓝 (ψ edgePt)) := hcont.tendsto.comp hmaps
  have h2 : Tendsto (ψ ∘ F.sheet) (𝓝[>] 0) (𝓝 ψe) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
      (hψ.sheet s hs).symm)
  exact tendsto_nhds_unique h1 h2

end Box

/-! ### Complex notation and the blow-up -/

/-- The stream function in complex notation `z = x + i r`, normalised to vanish on the sheet. -/
def psiC (ψ : ℝ × ℝ → ℝ) (ψe : ℝ) (z : ℂ) : ℝ := ψ (z.re, z.im) - ψe

theorem abs_add_abs_le_sqrt_two_mul (a b : ℝ) :
    |a| + |b| ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have := sq_abs a; have := sq_abs b
  nlinarith [sq_nonneg (|a| - |b|)]

theorem psiC_lipschitzOnWith {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ} (h : IsBetzFlow F)
    (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt 2 * ((1 + d) * M))) (psiC ψ ψe)
      (Metric.ball Complex.I d) := by
  have hK : 0 ≤ Real.sqrt 2 * ((1 + d) * M) := by positivity
  have inbox : ∀ z ∈ Metric.ball Complex.I d, ((z.re, z.im) : ℝ × ℝ) ∈ edgeBox d := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    refine ⟨?_, ?_⟩
    · have := Complex.abs_re_le_norm (z - Complex.I); simp at this; linarith
    · have := Complex.abs_im_le_norm (z - Complex.I); simp at this; linarith
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Complex.dist_eq]
  unfold psiC
  rw [show ψ (z.re, z.im) - ψe - (ψ (w.re, w.im) - ψe) = ψ (z.re, z.im) - ψ (w.re, w.im) by ring]
  have hL := psi_lipschitz_box h hψ hc hd hd1 hdδ hM hspeed (inbox w hw) (inbox z hz)
  simp only at hL
  have hn : |z.re - w.re| + |z.im - w.im| ≤ Real.sqrt 2 * ‖z - w‖ := by
    have := abs_add_abs_le_sqrt_two_mul (z - w).re (z - w).im
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simpa using this
  calc |ψ (z.re, z.im) - ψ (w.re, w.im)|
      ≤ (1 + d) * M * (|z.re - w.re| + |z.im - w.im|) := hL
    _ ≤ (1 + d) * M * (Real.sqrt 2 * ‖z - w‖) := by gcongr
    _ = _ := by ring

/-- **Blow-up limits of the global stream function exist.**  For every sequence `ρₙ ↓ 0`
there are a subsequence and a Lipschitz function `Ψ₀` on the plane, `Ψ₀ 0 = 0`, with
`(ψ(E + ρ X) - ψe)/ρ → Ψ₀(X)` along the subsequence at every point `X = (X₁, X₂)`, written
`X₁ + i X₂`. -/
theorem global_blowUp_exists {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ} (h : IsBetzFlow F)
    (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Ψ₀ : ℂ → ℝ), StrictMono φ ∧
      LipschitzWith (Real.toNNReal (Real.sqrt 2 * ((1 + d) * M))) Ψ₀ ∧ Ψ₀ 0 = 0 ∧
      ∀ X : ℂ, Tendsto (fun n => (ψ (edgePt + ρ (φ n) • ((X.re, X.im) : ℝ × ℝ)) - ψe) / ρ (φ n))
        atTop (𝓝 (Ψ₀ X)) := by
  have hL := psiC_lipschitzOnWith h hψ hc hd hd1 hdδ hM hspeed
  have h0 : psiC ψ ψe Complex.I = 0 := by
    have := psi_edge h hψ
    simp [psiC, edgePt] at this ⊢
    exact sub_eq_zero.2 this
  obtain ⟨φ, Ψ₀, hφ, hΨL, hΨ0, hconv⟩ := exists_blowUpSeq_of_lipschitzOn hd hL h0 ρ hρ hρ0
  refine ⟨φ, Ψ₀, hφ, hΨL, hΨ0, fun X => (hconv X).congr fun n => ?_⟩
  simp [psiC, edgePt]

/-- **The same under the hypotheses of the conditional BADE theorem**, plus
`SheetMeetsLinesCountably`.  The Lipschitz constant is `√2 (1 + d) M` with
`d = min (δ/2) (1/2)`. -/
theorem BADEHypotheses.blowUp_exists {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw M δ : ℝ}
    (H : BADEHypotheses F ψ ψe uw rw M δ) (hc : SheetMeetsLinesCountably F)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Ψ₀ : ℂ → ℝ), StrictMono φ ∧
      LipschitzWith (Real.toNNReal (Real.sqrt 2 * ((1 + min (δ / 2) (1 / 2)) * M))) Ψ₀ ∧
      Ψ₀ 0 = 0 ∧
      ∀ X : ℂ, Tendsto (fun n => (ψ (edgePt + ρ (φ n) • ((X.re, X.im) : ℝ × ℝ)) - ψe) / ρ (φ n))
        atTop (𝓝 (Ψ₀ X)) :=
  global_blowUp_exists H.betz H.stream hc (lt_min (by linarith [H.δ_pos]) (by norm_num))
    (min_le_right _ _) (by linarith [min_le_left (δ / 2) (1 / 2)]) H.M_pos.le H.edge_speed
    ρ hρ hρ0

end

end BADE
