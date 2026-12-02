/-
  BADE – two lemmas on holomorphic functions in a horizontal strip
  ================================================================

  Tools for `SpiralRigidity.lean`.  No `sorry`.

  * `eq_zero_of_zero_on_bottom`  (boundary uniqueness)
      A function that is holomorphic in the strip `0 < Im z < h`, continuous
      down to the real axis and zero on the real axis vanishes identically.
      Proof: glue it with `0` below the axis; the glued function is continuous
      and its integral round every rectangle vanishes (Cauchy–Goursat on the two
      halves), so it is holomorphic by Morera's theorem; it vanishes on an open
      set, hence everywhere.

  * `periodic_real_boundary_const`
      A function that is holomorphic in the strip, continuous on the closed
      strip, periodic in the real direction and real-valued on both boundary
      lines is a real constant.
      Proof: periodicity gives boundedness; Phragmén–Lindelöf applied to
      `exp(± i P)` gives `Im P = 0`; a holomorphic function with `|exp(iP)| = 1`
      is constant.
-/
import Mathlib

open Complex Filter Topology Set MeasureTheory
open scoped Interval

namespace BADE

noncomputable section

/-- The open strip `0 < Im z < h`, the closed strip, and the half-open one. -/
def hStrip (h : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < h}
def hStripClosed (h : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ h}

theorem isOpen_hStrip (h : ℝ) : IsOpen (hStrip h) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem hStrip_eq_preimage (h : ℝ) : hStrip h = im ⁻¹' Ioo 0 h := rfl

theorem hStripClosed_eq_preimage (h : ℝ) : hStripClosed h = im ⁻¹' Icc 0 h := rfl

theorem closure_hStrip {h : ℝ} (hh : 0 < h) : closure (hStrip h) = hStripClosed h := by
  rw [hStrip_eq_preimage, closure_preimage_im, closure_Ioo hh.ne, hStripClosed_eq_preimage]

theorem hStrip_subset_closed (h : ℝ) : hStrip h ⊆ hStripClosed h :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem convex_hStrip (h : ℝ) : Convex ℝ (hStrip h) := by
  rw [hStrip_eq_preimage]
  exact (convex_Ioo 0 h).is_linear_preimage Complex.imLm.isLinear

/-! ### Boundary uniqueness -/

section glue

variable {D : ℂ → ℂ} {h : ℝ}

/-- The boundary integral of `E` round the rectangle with corners `z`, `w`. -/
private def bdry (E : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, E (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, E (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, E (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, E (z.re + y * I))

/-- **Boundary uniqueness.**  Holomorphic in `0 < Im z < h`, continuous on
`0 ≤ Im z < h`, zero on the real axis ⇒ zero in the strip. -/
theorem eq_zero_of_zero_on_bottom (hh : 0 < h) (hd : DifferentiableOn ℂ D (hStrip h))
    (hc : ContinuousOn D {z | 0 ≤ z.im ∧ z.im < h}) (h0 : ∀ x : ℝ, D x = 0) :
    ∀ z ∈ hStrip h, D z = 0 := by
  classical
  set U : Set ℂ := {z | z.im < h} with hU
  have hUo : IsOpen U := isOpen_lt continuous_im continuous_const
  set E : ℂ → ℂ := fun z => if 0 ≤ z.im then D z else 0 with hE
  -- continuity of the glued function
  have hEc : ContinuousOn E U := by
    refine ContinuousOn.if (fun a ha => ?_) ?_ continuousOn_const
    · have h1 : a ∈ frontier {a : ℂ | 0 ≤ a.im} := ha.2
      rw [frontier_setOfPred_le_im] at h1
      have h2 : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h1)
      rw [h2]; exact h0 a.re
    · have hcl : closure {a : ℂ | 0 ≤ a.im} = {a : ℂ | 0 ≤ a.im} :=
        (isClosed_le continuous_const continuous_im).closure_eq
      rw [hcl]
      exact hc.mono fun a ha => ⟨ha.2, ha.1⟩
  -- differentiability off the real axis
  have hEd : ∀ a ∈ U, a.im ≠ 0 → DifferentiableAt ℂ E a := by
    intro a ha hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : E =ᶠ[𝓝 a] fun _ => (0 : ℂ) := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with b hb
        have hb' : b.im < 0 := hb
        simp [hE, not_le.mpr hb']
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq this
    · have hmem : a ∈ hStrip h := ⟨hpos, ha⟩
      have hDa : DifferentiableAt ℂ D a := (hd a hmem).differentiableAt ((isOpen_hStrip h).mem_nhds hmem)
      have : E =ᶠ[𝓝 a] D := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hpos] with b hb
        have hb' : 0 < b.im := hb
        simp [hE, hb'.le]
      exact hDa.congr_of_eventuallyEq this
  -- rectangles that do not cross the real axis
  have key : ∀ z w : ℂ, Rectangle z w ⊆ U →
      0 ∉ Ioo (min z.im w.im) (max z.im w.im) → bdry E z w = 0 := by
    intro z w hzw hnc
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn E z w
      (hEc.mono hzw) ?_
    intro a ha
    have haU : a ∈ U := hzw ⟨Ioo_subset_Icc_self ha.1, Ioo_subset_Icc_self ha.2⟩
    have hne : a.im ≠ 0 := by
      intro h1
      apply hnc
      have := ha.2
      rw [mem_preimage, h1] at this
      exact this
    exact (hEd a haU hne).differentiableWithinAt
  -- all rectangles
  have general : ∀ z w : ℂ, Rectangle z w ⊆ U → bdry E z w = 0 := by
    intro z w hzw
    by_cases hnc : 0 ∉ Ioo (min z.im w.im) (max z.im w.im)
    · exact key z w hzw hnc
    rw [not_not] at hnc
    have h0mem : (0 : ℝ) ∈ [[z.im, w.im]] := Ioo_subset_Icc_self hnc
    -- integrability along vertical segments
    have hvert : ∀ r : ℝ, r ∈ [[z.re, w.re]] → ∀ p q : ℝ, p ∈ [[z.im, w.im]] →
        q ∈ [[z.im, w.im]] → IntervalIntegrable (fun y : ℝ => E (r + y * I)) volume p q := by
      intro r hr p q hp hq
      have hcont : Continuous fun y : ℝ => (r : ℂ) + y * I := by fun_prop
      refine (hEc.comp hcont.continuousOn fun y hy => ?_).intervalIntegrable
      refine hzw ⟨?_, ?_⟩
      · simpa using hr
      · have : y ∈ [[z.im, w.im]] := uIcc_subset_uIcc hp hq hy
        simpa using this
    have hsub1 : Rectangle z (w.re : ℂ) ⊆ U := by
      intro a ha
      obtain ⟨h1, h2⟩ := ha
      simp only [ofReal_re, ofReal_im] at h1 h2
      exact hzw ⟨h1, uIcc_subset_uIcc left_mem_uIcc h0mem h2⟩
    have hsub2 : Rectangle (z.re : ℂ) w ⊆ U := by
      intro a ha
      obtain ⟨h1, h2⟩ := ha
      simp only [ofReal_re, ofReal_im] at h1 h2
      exact hzw ⟨h1, uIcc_subset_uIcc h0mem right_mem_uIcc h2⟩
    have hnc1 : 0 ∉ Ioo (min z.im (w.re : ℂ).im) (max z.im (w.re : ℂ).im) := by
      rintro ⟨h1, h2⟩
      simp only [ofReal_im] at h1 h2
      rcases le_total z.im 0 with hz | hz
      · rw [max_eq_right hz] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right hz] at h1; exact lt_irrefl _ h1
    have hnc2 : 0 ∉ Ioo (min (z.re : ℂ).im w.im) (max (z.re : ℂ).im w.im) := by
      rintro ⟨h1, h2⟩
      simp only [ofReal_im] at h1 h2
      rcases le_total w.im 0 with hw | hw
      · rw [max_eq_left hw] at h2; exact lt_irrefl _ h2
      · rw [min_eq_left hw] at h1; exact lt_irrefl _ h1
    have e1 := key z (w.re : ℂ) hsub1 hnc1
    have e2 := key (z.re : ℂ) w hsub2 hnc2
    have hsum : bdry E z w = bdry E z (w.re : ℂ) + bdry E (z.re : ℂ) w := by
      simp only [bdry, ofReal_re, ofReal_im]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hvert w.re right_mem_uIcc z.im 0 left_mem_uIcc h0mem)
          (hvert w.re right_mem_uIcc 0 w.im h0mem right_mem_uIcc),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hvert z.re left_mem_uIcc z.im 0 left_mem_uIcc h0mem)
          (hvert z.re left_mem_uIcc 0 w.im h0mem right_mem_uIcc)]
      simp only [smul_eq_mul]
      ring
    rw [hsum, e1, e2, add_zero]
  -- Morera
  have hcons : Complex.IsConservativeOn E U := by
    intro z w hzw
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    exact general z w hzw
  have hEdiff : DifferentiableOn ℂ E U :=
    (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hUo).mp ⟨hcons, hEc⟩
  -- identity theorem
  have hUconv : Convex ℝ U := (convex_Iio h).is_linear_preimage Complex.imLm.isLinear
  have hI : (-I : ℂ) ∈ U := by
    show (-I : ℂ).im < h
    simp; linarith
  have hloc : E =ᶠ[𝓝 (-I)] 0 := by
    have hneg : (-I : ℂ).im < 0 := by simp
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with b hb
    have hb' : b.im < 0 := hb
    simp [hE, not_le.mpr hb']
  have hzero := (hEdiff.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUconv.isPreconnected hI hloc
  intro z hz
  have := hzero hz.2
  simpa [hE, hz.1.le] using this

end glue

/-! ### Periodic and real on the boundary ⇒ constant -/

/-- A function on the closed strip that is periodic with a positive period is
bounded there, if it is continuous. -/
theorem bounded_of_periodic {P : ℂ → ℂ} {h T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn P (hStripClosed h))
    (hper : ∀ z ∈ hStripClosed h, P (z + T) = P z) :
    ∃ M : ℝ, ∀ z ∈ hStripClosed h, ‖P z‖ ≤ M := by
  -- integer shifts
  have hshift : ∀ n : ℕ, ∀ z ∈ hStripClosed h, P (z + n * T) = P z := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have hz' : z + k * T ∈ hStripClosed h := by
        have : (z + (k : ℂ) * (T : ℂ)).im = z.im := by simp
        exact ⟨by rw [this]; exact hz.1, by rw [this]; exact hz.2⟩
      have := hper (z + k * T) hz'
      rw [ih z hz] at this
      rw [← this]
      congr 1
      push_cast
      ring
  have hshift' : ∀ n : ℕ, ∀ z ∈ hStripClosed h, P (z - n * T) = P z := by
    intro n z hz
    have hz' : z - n * T ∈ hStripClosed h := by
      have : (z - (n : ℂ) * (T : ℂ)).im = z.im := by simp
      exact ⟨by rw [this]; exact hz.1, by rw [this]; exact hz.2⟩
    have := hshift n (z - n * T) hz'
    rw [← this]
    congr 1
    ring
  -- a compact period cell
  set K : Set ℂ := Icc 0 T ×ℂ Icc 0 h with hK
  have hKc : IsCompact K := by
    have : K = (fun z : ℂ => (z.re, z.im)) ⁻¹' (Icc 0 T ×ˢ Icc 0 h) := rfl
    have hcl : IsClosed K := (isClosed_Icc.reProdIm isClosed_Icc)
    have hbd : Bornology.IsBounded K := (Metric.isBounded_Icc 0 T).reProdIm (Metric.isBounded_Icc 0 h)
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKsub : K ⊆ hStripClosed h := fun z hz => hz.2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hc.mono hKsub)
  refine ⟨M, fun z hz => ?_⟩
  -- reduce to the cell
  set n : ℤ := ⌊z.re / T⌋ with hn
  have h1 : (n : ℝ) ≤ z.re / T := Int.floor_le _
  have h2 : z.re / T < n + 1 := Int.lt_floor_add_one _
  have h1' : (n : ℝ) * T ≤ z.re := by
    have := (le_div_iff₀ hT).mp h1
    linarith
  have h2' : z.re < (n : ℝ) * T + T := by
    have := (div_lt_iff₀ hT).mp h2
    linarith
  have hzK : z - n * T ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 ≤ (z - (n : ℂ) * (T : ℂ)).re
      simp; linarith
    · show (z - (n : ℂ) * (T : ℂ)).re ≤ T
      simp; linarith
    · have : (z - (n : ℂ) * (T : ℂ)).im = z.im := by simp
      exact ⟨by rw [this]; exact hz.1, by rw [this]; exact hz.2⟩
  have hPz : P (z - n * T) = P z := by
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n
    · rw [hm]
      exact_mod_cast hshift' m z hz
    · rw [hm]
      have := hshift m z hz
      rw [← this]
      congr 1
      push_cast
      ring
  rw [← hPz]
  exact hM _ hzK

/-- **Periodic, real on both boundary lines ⇒ real constant.** -/
theorem periodic_real_boundary_const {P : ℂ → ℂ} {h T : ℝ} (hh : 0 < h) (hT : T ≠ 0)
    (hd : DifferentiableOn ℂ P (hStrip h)) (hc : ContinuousOn P (hStripClosed h))
    (hper : ∀ z ∈ hStripClosed h, P (z + T) = P z)
    (h0 : ∀ z : ℂ, z.im = 0 → (P z).im = 0) (h1 : ∀ z : ℂ, z.im = h → (P z).im = 0) :
    ∃ p : ℝ, ∀ z ∈ hStripClosed h, P z = p := by
  -- a positive period
  have hper' : ∀ z ∈ hStripClosed h, P (z + |T|) = P z := by
    intro z hz
    rcases lt_or_gt_of_ne hT with hneg | hpos
    · rw [abs_of_neg hneg]
      have hz' : z + ((-T : ℝ) : ℂ) ∈ hStripClosed h := by
        have : (z + ((-T : ℝ) : ℂ)).im = z.im := by simp
        exact ⟨by rw [this]; exact hz.1, by rw [this]; exact hz.2⟩
      have := hper _ hz'
      rw [← this]
      congr 1
      push_cast
      ring
    · rw [abs_of_pos hpos]; exact hper z hz
  obtain ⟨M, hM⟩ := bounded_of_periodic (abs_pos.mpr hT) hc hper'
  -- the two exponentials
  have hPL : ∀ ε : ℂ, (ε = I ∨ ε = -I) → ∀ z ∈ hStripClosed h, ‖cexp (ε * P z)‖ ≤ 1 := by
    intro ε hε z hz
    have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
    have hfd : DiffContOnCl ℂ (fun z => cexp (ε * P z)) (im ⁻¹' Ioo 0 h) := by
      refine ⟨(hd.const_mul ε).cexp, ?_⟩
      rw [← hStrip_eq_preimage, closure_hStrip hh]
      exact (continuousOn_const.mul hc).cexp
    have hbound : ∀ w ∈ hStripClosed h, ‖cexp (ε * P w)‖ ≤ Real.exp M := by
      intro w hw
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (ε * P w).re ≤ ‖ε * P w‖ := Complex.re_le_norm _
        _ = ‖P w‖ := by rw [norm_mul, hεn, one_mul]
        _ ≤ M := hM w hw
    refine PhragmenLindelof.horizontal_strip (f := fun z => cexp (ε * P z)) (z := z)
      (a := 0) (b := h) (C := 1) hfd
      ⟨0, by rw [sub_zero]; positivity, 0, ?_⟩ ?_ ?_ hz.1 hz.2
    · refine Asymptotics.IsBigO.of_bound (Real.exp M) ?_
      refine Eventually.filter_mono inf_le_right ?_
      refine eventually_principal.mpr fun w hw => ?_
      have := hbound w (hStrip_subset_closed h hw)
      simpa using this
    · intro w hw
      show ‖cexp (ε * P w)‖ ≤ 1
      rw [Complex.norm_exp]
      have him : (P w).im = 0 := h0 w hw
      have : (ε * P w).re = 0 := by
        rcases hε with rfl | rfl <;> simp [Complex.mul_re, him]
      rw [this, Real.exp_zero]
    · intro w hw
      show ‖cexp (ε * P w)‖ ≤ 1
      rw [Complex.norm_exp]
      have him : (P w).im = 0 := h1 w hw
      have : (ε * P w).re = 0 := by
        rcases hε with rfl | rfl <;> simp [Complex.mul_re, him]
      rw [this, Real.exp_zero]
  -- `Im P = 0` on the closed strip
  have him : ∀ z ∈ hStripClosed h, (P z).im = 0 := by
    intro z hz
    have e1 := hPL I (Or.inl rfl) z hz
    have e2 := hPL (-I) (Or.inr rfl) z hz
    rw [Complex.norm_exp] at e1 e2
    have r1 : (I * P z).re = -(P z).im := by simp [Complex.mul_re]
    have r2 : (-I * P z).re = (P z).im := by simp [Complex.mul_re]
    rw [r1] at e1
    rw [r2] at e2
    have a1 : -(P z).im ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      have := Real.one_lt_exp_iff.mpr hcon
      linarith
    have a2 : (P z).im ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      have := Real.one_lt_exp_iff.mpr hcon
      linarith
    linarith
  -- `exp(iP)` has constant modulus, so it is constant, so `P' = 0`
  set c₀ : ℂ := ((h / 2 : ℝ) : ℂ) * I with hc₀
  have hc₀mem : c₀ ∈ hStrip h := by
    constructor
    · show 0 < (((h / 2 : ℝ) : ℂ) * I).im
      simp; linarith
    · show (((h / 2 : ℝ) : ℂ) * I).im < h
      simp; linarith
  have hgd : DifferentiableOn ℂ (fun z => cexp (I * P z)) (hStrip h) := (hd.const_mul I).cexp
  have hnorm : ∀ z ∈ hStrip h, ‖cexp (I * P z)‖ = 1 := by
    intro z hz
    rw [Complex.norm_exp]
    have : (I * P z).re = 0 := by
      simp [Complex.mul_re, him z (hStrip_subset_closed h hz)]
    rw [this, Real.exp_zero]
  have hmax : IsMaxOn (norm ∘ fun z => cexp (I * P z)) (hStrip h) c₀ := by
    intro z hz
    show ‖cexp (I * P z)‖ ≤ ‖cexp (I * P c₀)‖
    rw [hnorm z hz, hnorm c₀ hc₀mem]
  have hgconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_hStrip h).isPreconnected (isOpen_hStrip h) hgd hc₀mem hmax
  have hP0 : (hStrip h).EqOn (deriv P) 0 := by
    intro z hz
    have hPz : HasDerivAt P (deriv P z) z :=
      ((hd z hz).differentiableAt ((isOpen_hStrip h).mem_nhds hz)).hasDerivAt
    have hg1 : HasDerivAt (fun z => cexp (I * P z)) (cexp (I * P z) * (I * deriv P z)) z :=
      (hPz.const_mul I).cexp
    have hg2 : HasDerivAt (fun z => cexp (I * P z)) 0 z := by
      have : (fun z => cexp (I * P z)) =ᶠ[𝓝 z] fun _ => cexp (I * P c₀) := by
        filter_upwards [(isOpen_hStrip h).mem_nhds hz] with w hw
        exact hgconst hw
      exact (hasDerivAt_const z _).congr_of_eventuallyEq this
    have h3 := hg1.unique hg2
    have h4 : I * deriv P z = 0 := (mul_eq_zero.mp h3).resolve_left (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h4).resolve_left I_ne_zero
  have hconst : ∀ z ∈ hStrip h, P z = P c₀ := fun z hz =>
    (isOpen_hStrip h).is_const_of_deriv_eq_zero (convex_hStrip h).isPreconnected hd hP0 hz hc₀mem
  refine ⟨(P c₀).re, ?_⟩
  have hreal : P c₀ = ((P c₀).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him c₀ (hStrip_subset_closed h hc₀mem))
  have hEq : (hStrip h).EqOn P (fun _ => ((P c₀).re : ℂ)) := fun z hz => by
    show P z = ((P c₀).re : ℂ)
    rw [hconst z hz]; exact hreal
  have hsub : hStripClosed h ⊆ closure (hStrip h) := by rw [closure_hStrip hh]
  exact Set.EqOn.of_subset_closure hEq hc continuousOn_const (hStrip_subset_closed h) hsub

end

end BADE
