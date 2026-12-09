/-
BADE: the equation satisfied by a blow-up limit of the global stream function.

Nachtrag 15 (09.12.2026).  Second step of the global part of T6 (STAND.md: "Rest von T7").

`GlobalBlowUp.lean` gives a limit `Ψ₀ = lim (ψ(E + ρₙ X) - ψe)/ρₙ`.  Here: on every open
set `U` of the limit plane that is eventually free of the rescaled sheets and of the
rescaled disc, `Ψ₀` is weakly harmonic,

    ∫ Ψ₀ Δφ = 0   for every `C²` test function `φ` with compact support in `U`.

Mechanism: the Stokes stream function satisfies `Δψ = ψ_r / r = u` in the fluid region
(Stokes operator plus irrotationality), so the rescaled functions satisfy
`ΔΨₙ = ρₙ u(E + ρₙ X)`, which tends to zero uniformly because `|u| ≤ M` near the edge.

Proved (no `sorry`):

* `line_parts`: integration by parts twice on a line, `∫ f g'' = ∫ f'' g`, for `f` of
  class `C²` only on an open set containing the support of `g`.
* `weak_parts_x`, `weak_parts_r`: the same on the plane in each coordinate (Fubini).
* `weak_limit`: dominated convergence for `∫ Ψₙ Δφ`.
* `rescPsi_weak_identity`: `∫ Ψₙ Δφ = ρ ∫ u(E + ρX) φ(X) dX`.
* `blowUp_limit_weakHarmonic`: the statement above.

Not proved: that a weakly harmonic continuous function is harmonic (Weyl's lemma; not in
Mathlib as of v4.35.0, classical on paper); the behaviour of `Ψ₀` at the limit sheet
(jump condition 8/9, the sheet as zero set); the shape of the limit sheet.
-/
import Mathlib
import BADE.GlobalBlowUp

open Real Set Filter Topology MeasureTheory

namespace BADE

noncomputable section

/-! ### Partial derivatives along coordinate lines -/

/-- `∂φ/∂x` along the line `r = const`. -/
def d1 (φ : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := deriv (fun t => φ (t, X.2)) X.1
/-- `∂²φ/∂x²`. -/
def d11 (φ : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := deriv (fun t => d1 φ (t, X.2)) X.1
/-- `∂φ/∂r` along the line `x = const`. -/
def d2 (φ : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := deriv (fun t => φ (X.1, t)) X.2
/-- `∂²φ/∂r²`. -/
def d22 (φ : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := deriv (fun t => d2 φ (X.1, t)) X.2
/-- The Laplacian of a test function. -/
def lap (φ : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := d11 φ X + d22 φ X

theorem deriv_line_x {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    deriv (fun t => F (t, y)) x = fderiv ℝ F (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hF (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv

theorem deriv_line_r {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    deriv (fun t => F (x, t)) y = fderiv ℝ F (x, y) (0, 1) := by
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hF (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv

section TestFunction

variable {φ : ℝ × ℝ → ℝ}

theorem d1_eq (hφ : ContDiff ℝ 2 φ) : d1 φ = fun X => fderiv ℝ φ X (1, 0) := by
  funext X
  exact deriv_line_x (hφ.differentiable (by norm_num)) X.1 X.2

theorem d2_eq (hφ : ContDiff ℝ 2 φ) : d2 φ = fun X => fderiv ℝ φ X (0, 1) := by
  funext X
  exact deriv_line_r (hφ.differentiable (by norm_num)) X.1 X.2

theorem contDiff_fderiv_apply' (hφ : ContDiff ℝ 2 φ) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (fun X => fderiv ℝ φ X v) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem d11_eq (hφ : ContDiff ℝ 2 φ) :
    d11 φ = fun X => fderiv ℝ (fun Y => fderiv ℝ φ Y (1, 0)) X (1, 0) := by
  funext X
  unfold d11
  rw [d1_eq hφ]
  exact deriv_line_x ((contDiff_fderiv_apply' hφ _).differentiable (by norm_num)) X.1 X.2

theorem d22_eq (hφ : ContDiff ℝ 2 φ) :
    d22 φ = fun X => fderiv ℝ (fun Y => fderiv ℝ φ Y (0, 1)) X (0, 1) := by
  funext X
  unfold d22
  rw [d2_eq hφ]
  exact deriv_line_r ((contDiff_fderiv_apply' hφ _).differentiable (by norm_num)) X.1 X.2

theorem continuous_d11 (hφ : ContDiff ℝ 2 φ) : Continuous (d11 φ) := by
  rw [d11_eq hφ]
  exact ((contDiff_fderiv_apply' hφ _).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

theorem continuous_d22 (hφ : ContDiff ℝ 2 φ) : Continuous (d22 φ) := by
  rw [d22_eq hφ]
  exact ((contDiff_fderiv_apply' hφ _).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

theorem tsupport_fderiv_apply_subset (v : ℝ × ℝ) (G : ℝ × ℝ → ℝ) :
    tsupport (fun X => fderiv ℝ G X v) ⊆ tsupport G := by
  have h := tsupport_comp_subset (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) (by simp) (fderiv ℝ G)
  exact h.trans (tsupport_fderiv_subset ℝ)

/-- Off the support of `φ`, the second partials vanish. -/
theorem tsupport_d11_subset (hφ : ContDiff ℝ 2 φ) : tsupport (d11 φ) ⊆ tsupport φ := by
  rw [d11_eq hφ]
  exact (tsupport_fderiv_apply_subset _ _).trans (tsupport_fderiv_apply_subset _ _)

theorem tsupport_d22_subset (hφ : ContDiff ℝ 2 φ) : tsupport (d22 φ) ⊆ tsupport φ := by
  rw [d22_eq hφ]
  exact (tsupport_fderiv_apply_subset _ _).trans (tsupport_fderiv_apply_subset _ _)

end TestFunction

/-! ### Integration by parts on a line -/

/-- A function that is continuous on an open set and vanishes near every point outside it is
continuous. -/
theorem continuous_of_continuousOn_of_eventually_zero {α : Type*} [TopologicalSpace α]
    {F : α → ℝ} {V : Set α} (hV : IsOpen V) (hc : ContinuousOn F V)
    (h0 : ∀ x ∉ V, F =ᶠ[𝓝 x] 0) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ V
  · exact hc.continuousAt (hV.mem_nhds hx)
  · exact (continuousAt_const (y := (0 : ℝ))).congr (h0 x hx).symm

theorem eventually_zero_of_notMem_tsupport {α : Type*} [TopologicalSpace α] {g : α → ℝ}
    {x : α} (hx : x ∉ tsupport g) : g =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 hx

/-- **Integration by parts twice on a line.**  `f` needs to be `C²` only on an open set `V`
containing the support of `g`. -/
theorem line_parts {f f' f'' g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) (hgV : tsupport g ⊆ V)
    (hf : ContinuousOn f V) (hf'' : ContinuousOn f'' V)
    (hd : ∀ t ∈ V, HasDerivAt f (f' t) t) (hd' : ∀ t ∈ V, HasDerivAt f' (f'' t) t) :
    ∫ t, f t * deriv (deriv g) t = ∫ t, f'' t * g t := by
  have hg1 : ContDiff ℝ (1 + 1) g := hg.of_le (by norm_num)
  obtain ⟨hgd, -, hg'⟩ := contDiff_succ_iff_deriv.1 hg1
  have hg'' : ContDiff ℝ (0 + 1) (deriv g) := hg'.of_le (by norm_num)
  obtain ⟨hgd', -, hg''c⟩ := contDiff_succ_iff_deriv.1 hg''
  have hf'c : ContinuousOn f' V := fun t ht => (hd' t ht).continuousAt.continuousWithinAt
  -- outside `V`, `g`, `g'`, `g''` vanish near the point
  have hz : ∀ t ∉ V, g =ᶠ[𝓝 t] 0 ∧ deriv g =ᶠ[𝓝 t] 0 ∧ deriv (deriv g) =ᶠ[𝓝 t] 0 := by
    intro t ht
    have h0 : g =ᶠ[𝓝 t] 0 := eventually_zero_of_notMem_tsupport fun h => ht (hgV h)
    have h1 : deriv g =ᶠ[𝓝 t] 0 := by
      have := h0.deriv; simpa using this
    have h2 : deriv (deriv g) =ᶠ[𝓝 t] 0 := by
      have := h1.deriv; simpa using this
    exact ⟨h0, h1, h2⟩
  set H : ℝ → ℝ := fun t => f t * deriv g t - f' t * g t with hH
  set H' : ℝ → ℝ := fun t => f t * deriv (deriv g) t - f'' t * g t with hH'
  have hHd : ∀ t, HasDerivAt H (H' t) t := by
    intro t
    by_cases ht : t ∈ V
    · have e1 := (hd t ht).mul (hgd' t).hasDerivAt
      have e2 := (hd' t ht).mul (hgd t).hasDerivAt
      convert e1.sub e2 using 1
      simp only [hH']
      ring
    · obtain ⟨h0, h1, h2⟩ := hz t ht
      have hHz : H =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [h0, h1] with s hs1 hs2
        simp only [hH, Pi.zero_apply] at hs1 hs2 ⊢
        rw [hs1, hs2]; ring
      have hval : H' t = 0 := by
        simp only [hH', h0.eq_of_nhds, h2.eq_of_nhds, Pi.zero_apply]; ring
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hHz
  -- continuity and compact support
  have hsupp : ∀ F : ℝ → ℝ, (∀ t ∉ V, F =ᶠ[𝓝 t] 0) →
      (∀ t, t ∉ tsupport g → F t = 0) → HasCompactSupport F := by
    intro F _ hF
    exact hgs.mono' fun t ht => by_contra fun h => ht (hF t h)
  have hzt : ∀ t, t ∉ tsupport g → g t = 0 ∧ deriv g t = 0 ∧ deriv (deriv g) t = 0 := by
    intro t ht
    have h0 : g =ᶠ[𝓝 t] 0 := eventually_zero_of_notMem_tsupport ht
    have h1 : deriv g =ᶠ[𝓝 t] 0 := by have := h0.deriv; simpa using this
    have h2 : deriv (deriv g) =ᶠ[𝓝 t] 0 := by have := h1.deriv; simpa using this
    exact ⟨h0.eq_of_nhds, h1.eq_of_nhds, h2.eq_of_nhds⟩
  have hint : ∀ F : ℝ → ℝ, ContinuousOn F V → (∀ t ∉ V, F =ᶠ[𝓝 t] 0) →
      (∀ t, t ∉ tsupport g → F t = 0) → Integrable F := by
    intro F hc h0 hF
    exact (continuous_of_continuousOn_of_eventually_zero hV hc h0).integrable_of_hasCompactSupport
      (hsupp F h0 hF)
  have hA : Integrable (fun t => f t * deriv (deriv g) t) := by
    refine hint _ (hf.mul hg''c.continuous.continuousOn) (fun t ht => ?_) (fun t ht => ?_)
    · filter_upwards [(hz t ht).2.2] with s hs; simp [hs]
    · simp [(hzt t ht).2.2]
  have hB : Integrable (fun t => f'' t * g t) := by
    refine hint _ (hf''.mul hgd.continuous.continuousOn) (fun t ht => ?_) (fun t ht => ?_)
    · filter_upwards [(hz t ht).1] with s hs; simp [hs]
    · simp [(hzt t ht).1]
  have hHi : Integrable H := by
    refine hint _ ((hf.mul hgd'.continuous.continuousOn).sub
      (hf'c.mul hgd.continuous.continuousOn)) (fun t ht => ?_) (fun t ht => ?_)
    · filter_upwards [(hz t ht).1, (hz t ht).2.1] with s hs1 hs2
      simp [hH, hs1, hs2]
    · simp [hH, (hzt t ht).1, (hzt t ht).2.1]
  have hH'i : Integrable H' := hA.sub hB
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hHd hH'i hHi
  simp only [hH'] at h0
  rw [integral_sub hA hB] at h0
  linarith

/-! ### Integration by parts on the plane -/

section Plane

variable {φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}

theorem integrable_of_tsupport (hU : IsOpen U) (hφs : HasCompactSupport φ)
    {F : ℝ × ℝ → ℝ} (hc : ContinuousOn F U) (h0 : ∀ X ∉ U, F =ᶠ[𝓝 X] 0)
    (hF : ∀ X, X ∉ tsupport φ → F X = 0) : Integrable F :=
  (continuous_of_continuousOn_of_eventually_zero hU hc h0).integrable_of_hasCompactSupport
    (hφs.mono' fun X hX => by_contra fun h => hX (hF X h))

/-- `Ψ * ∂²φ` and `A * φ` are integrable. -/
theorem integrable_mul_of_tsupport (hU : IsOpen U) (hφs : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {Ψ D : ℝ × ℝ → ℝ} (hΨ : ContinuousOn Ψ U) (hD : Continuous D)
    (hDs : tsupport D ⊆ tsupport φ) : Integrable fun X => Ψ X * D X := by
  refine integrable_of_tsupport hU hφs (hΨ.mul hD.continuousOn) (fun X hX => ?_) (fun X hX => ?_)
  · filter_upwards [eventually_zero_of_notMem_tsupport (g := D) fun h => hX (hφU (hDs h))]
      with Y hY
    simp [hY]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hX (hDs h)]

theorem line_x_contDiff (hφ : ContDiff ℝ 2 φ) (y : ℝ) : ContDiff ℝ 2 fun t => φ (t, y) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

theorem line_r_contDiff (hφ : ContDiff ℝ 2 φ) (x : ℝ) : ContDiff ℝ 2 fun t => φ (x, t) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

theorem line_x_compact (hφs : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport fun t => φ (t, y) := by
  refine HasCompactSupport.intro (hφs.isCompact.image continuous_fst) fun t ht => ?_
  by_contra h
  exact ht ⟨(t, y), subset_tsupport _ h, rfl⟩

theorem line_r_compact (hφs : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport fun t => φ (x, t) := by
  refine HasCompactSupport.intro (hφs.isCompact.image continuous_snd) fun t ht => ?_
  by_contra h
  exact ht ⟨(x, t), subset_tsupport _ h, rfl⟩

theorem line_x_tsupport (hφU : tsupport φ ⊆ U) (y : ℝ) :
    tsupport (fun t => φ (t, y)) ⊆ {t | (t, y) ∈ U} := by
  have h := tsupport_comp_subset_preimage φ (f := fun t : ℝ => (t, y)) (by fun_prop)
  exact fun t ht => hφU (h ht)

theorem line_r_tsupport (hφU : tsupport φ ⊆ U) (x : ℝ) :
    tsupport (fun t => φ (x, t)) ⊆ {t | (x, t) ∈ U} := by
  have h := tsupport_comp_subset_preimage φ (f := fun t : ℝ => (x, t)) (by fun_prop)
  exact fun t ht => hφU (h ht)

/-- **Integration by parts twice in `x`.** -/
theorem weak_parts_x {Ψ P A : ℝ × ℝ → ℝ} (hU : IsOpen U) (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hΨ : ContinuousOn Ψ U) (hA : ContinuousOn A U)
    (hd : ∀ X ∈ U, HasDerivAt (fun t => Ψ (t, X.2)) (P X) X.1)
    (hd' : ∀ X ∈ U, HasDerivAt (fun t => P (t, X.2)) (A X) X.1) :
    ∫ X, Ψ X * d11 φ X = ∫ X, A X * φ X := by
  have i1 : Integrable (fun X => Ψ X * d11 φ X) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_mul_of_tsupport hU hφs hφU hΨ (continuous_d11 hφ) (tsupport_d11_subset hφ)
  have i2 : Integrable (fun X => A X * φ X) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_mul_of_tsupport hU hφs hφU hA (hφ.continuous) subset_rfl
  rw [Measure.volume_eq_prod, integral_prod_symm _ i1, integral_prod_symm _ i2]
  congr 1
  funext y
  have hV : IsOpen {t : ℝ | (t, y) ∈ U} := hU.preimage (by fun_prop)
  have hcont : Continuous fun t : ℝ => (t, y) := by fun_prop
  exact line_parts (f := fun t => Ψ (t, y)) (f' := fun t => P (t, y)) (f'' := fun t => A (t, y))
    hV (line_x_contDiff hφ y) (line_x_compact hφs y) (line_x_tsupport hφU y)
    (hΨ.comp hcont.continuousOn fun t ht => ht) (hA.comp hcont.continuousOn fun t ht => ht)
    (fun t ht => hd (t, y) ht) (fun t ht => hd' (t, y) ht)

/-- **Integration by parts twice in `r`.** -/
theorem weak_parts_r {Ψ Q B : ℝ × ℝ → ℝ} (hU : IsOpen U) (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hΨ : ContinuousOn Ψ U) (hB : ContinuousOn B U)
    (hd : ∀ X ∈ U, HasDerivAt (fun t => Ψ (X.1, t)) (Q X) X.2)
    (hd' : ∀ X ∈ U, HasDerivAt (fun t => Q (X.1, t)) (B X) X.2) :
    ∫ X, Ψ X * d22 φ X = ∫ X, B X * φ X := by
  have i1 : Integrable (fun X => Ψ X * d22 φ X) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_mul_of_tsupport hU hφs hφU hΨ (continuous_d22 hφ) (tsupport_d22_subset hφ)
  have i2 : Integrable (fun X => B X * φ X) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_mul_of_tsupport hU hφs hφU hB (hφ.continuous) subset_rfl
  rw [Measure.volume_eq_prod, integral_prod _ i1, integral_prod _ i2]
  congr 1
  funext x
  have hV : IsOpen {t : ℝ | (x, t) ∈ U} := hU.preimage (by fun_prop)
  have hcont : Continuous fun t : ℝ => (x, t) := by fun_prop
  exact line_parts (f := fun t => Ψ (x, t)) (f' := fun t => Q (x, t)) (f'' := fun t => B (x, t))
    hV (line_r_contDiff hφ x) (line_r_compact hφs x) (line_r_tsupport hφU x)
    (hΨ.comp hcont.continuousOn fun t ht => ht) (hB.comp hcont.continuousOn fun t ht => ht)
    (fun t ht => hd (x, t) ht) (fun t ht => hd' (x, t) ht)

end Plane

/-! ### The limit -/

theorem continuous_lap {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (lap φ) :=
  (continuous_d11 hφ).add (continuous_d22 hφ)

theorem lap_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {X : ℝ × ℝ}
    (hX : X ∉ tsupport φ) : lap φ X = 0 := by
  simp [lap, image_eq_zero_of_notMem_tsupport fun h => hX (tsupport_d11_subset hφ h),
    image_eq_zero_of_notMem_tsupport fun h => hX (tsupport_d22_subset hφ h)]

/-- **Dominated convergence for `∫ Ψₙ Δφ`.**  If `Ψₙ → Ψ₀` pointwise, `|Ψₙ| ≤ C` on the
support of `φ` eventually, and `∫ Ψₙ Δφ → 0`, then `∫ Ψ₀ Δφ = 0`. -/
theorem weak_limit {Ψ : ℕ → ℝ × ℝ → ℝ} {Ψ₀ φ : ℝ × ℝ → ℝ} {C : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ)
    (hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => Ψ n X * lap φ X))
    (hconv : ∀ X, Tendsto (fun n => Ψ n X) atTop (𝓝 (Ψ₀ X)))
    (hbound : ∀ᶠ n in atTop, ∀ X ∈ tsupport φ, |Ψ n X| ≤ C)
    (hsmall : Tendsto (fun n => ∫ X, Ψ n X * lap φ X) atTop (𝓝 0)) :
    ∫ X, Ψ₀ X * lap φ X = 0 := by
  have hlapc := continuous_lap hφ
  have hlaps : HasCompactSupport (lap φ) :=
    hφs.mono' fun X hX => by_contra fun h => hX (lap_eq_zero hφ h)
  have hbi : Integrable fun X => C * |lap φ X| :=
    ((hlapc.abs.integrable_of_hasCompactSupport hlaps.abs)).const_mul C
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun n X => Ψ n X * lap φ X) (f := fun X => Ψ₀ X * lap φ X)
    (fun X => C * |lap φ X|) hmeas ?_ hbi
    (Eventually.of_forall fun X => (hconv X).mul_const _)
  · exact tendsto_nhds_unique hlim hsmall
  · filter_upwards [hbound] with n hn
    refine Eventually.of_forall fun X => ?_
    by_cases hX : X ∈ tsupport φ
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hn X hX) (abs_nonneg _)
    · simp [lap_eq_zero hφ hX]

/-! ### The rescaled stream function -/

/-- The point `E + ρ X` in coordinates. -/
def rescPt (ρ : ℝ) (X : ℝ × ℝ) : ℝ × ℝ := (ρ * X.1, 1 + ρ * X.2)

/-- The rescaled stream function `(ψ(E + ρX) - ψe)/ρ`. -/
def rescPsi (ψ : ℝ × ℝ → ℝ) (ψe ρ : ℝ) (X : ℝ × ℝ) : ℝ := (ψ (rescPt ρ X) - ψe) / ρ

theorem rescPt_eq (ρ : ℝ) (X : ℝ × ℝ) : rescPt ρ X = edgePt + ρ • X := by
  simp [rescPt, edgePt, Prod.ext_iff, add_comm]

theorem continuous_rescPt (ρ : ℝ) : Continuous (rescPt ρ) := by
  unfold rescPt; fun_prop

section Rescaled

variable {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe ρ : ℝ}

/-- `∂Ψ/∂X₁ = -r v`. -/
def rescP (F : Flow) (ρ : ℝ) (X : ℝ × ℝ) : ℝ := -((rescPt ρ X).2 * F.v (rescPt ρ X))
/-- `∂²Ψ/∂X₁² = -ρ r ∂v/∂x`. -/
def rescA (F : Flow) (ρ : ℝ) (X : ℝ × ℝ) : ℝ :=
  -((rescPt ρ X).2 * (ρ * fderiv ℝ F.v (rescPt ρ X) (1, 0)))
/-- `∂Ψ/∂X₂ = r u`. -/
def rescQ (F : Flow) (ρ : ℝ) (X : ℝ × ℝ) : ℝ := (rescPt ρ X).2 * F.u (rescPt ρ X)
/-- `∂²Ψ/∂X₂² = ρ u + ρ r ∂u/∂r`. -/
def rescB (F : Flow) (ρ : ℝ) (X : ℝ × ℝ) : ℝ :=
  ρ * F.u (rescPt ρ X) + (rescPt ρ X).2 * (ρ * fderiv ℝ F.u (rescPt ρ X) (0, 1))

theorem line_x_hasDerivAt (ρ c x : ℝ) :
    HasDerivAt (fun t : ℝ => (ρ * t, c)) (ρ • ((1 : ℝ), (0 : ℝ))) x := by
  have := ((hasDerivAt_id x).const_mul ρ).prodMk (hasDerivAt_const x c)
  simpa using this

theorem line_r_hasDerivAt (ρ a y : ℝ) :
    HasDerivAt (fun t : ℝ => (a, 1 + ρ * t)) (ρ • ((0 : ℝ), (1 : ℝ))) y := by
  have := (hasDerivAt_const y a).prodMk (((hasDerivAt_id y).const_mul ρ).const_add 1)
  simpa using this

theorem rescPsi_hasDerivAt_x (hψ : IsStreamFunction F ψ ψe) (hρ : ρ ≠ 0) {X : ℝ × ℝ}
    (hX : rescPt ρ X ∈ F.region) :
    HasDerivAt (fun t => rescPsi ψ ψe ρ (t, X.2)) (rescP F ρ X) X.1 := by
  have h1 := hψ.deriv_x _ hX
  have h2 : HasDerivAt (fun t : ℝ => ρ * t) ρ X.1 := by
    simpa using (hasDerivAt_id X.1).const_mul ρ
  have h3 := ((h1.comp X.1 h2).sub_const ψe).div_const ρ
  convert h3 using 1
  · funext t; rfl
  · simp only [rescP, rescPt]; field_simp

theorem rescP_hasDerivAt_x (h : IsBetzFlow F) {X : ℝ × ℝ} (hX : rescPt ρ X ∈ F.region) :
    HasDerivAt (fun t => rescP F ρ (t, X.2)) (rescA F ρ X) X.1 := by
  have hv : DifferentiableAt ℝ F.v (rescPt ρ X) :=
    (h.v_smooth.differentiableOn (by norm_num)).differentiableAt (h.region_open.mem_nhds hX)
  have h1 := hv.hasFDerivAt.comp_hasDerivAt X.1 (line_x_hasDerivAt ρ (1 + ρ * X.2) X.1)
  have h2 := (h1.const_mul (1 + ρ * X.2)).neg
  convert h2 using 1
  · funext t; simp [rescP, rescPt]
  · simp only [rescA, rescPt, map_smul, smul_eq_mul]

theorem rescPsi_hasDerivAt_r (hψ : IsStreamFunction F ψ ψe) (hρ : ρ ≠ 0) {X : ℝ × ℝ}
    (hX : rescPt ρ X ∈ F.region) :
    HasDerivAt (fun t => rescPsi ψ ψe ρ (X.1, t)) (rescQ F ρ X) X.2 := by
  have h1 := hψ.deriv_r _ hX
  have h2 : HasDerivAt (fun t : ℝ => 1 + ρ * t) ρ X.2 := by
    simpa using ((hasDerivAt_id X.2).const_mul ρ).const_add 1
  have h3 := ((h1.comp X.2 h2).sub_const ψe).div_const ρ
  convert h3 using 1
  · funext t; rfl
  · simp only [rescQ, rescPt]; field_simp

theorem rescQ_hasDerivAt_r (h : IsBetzFlow F) {X : ℝ × ℝ} (hX : rescPt ρ X ∈ F.region) :
    HasDerivAt (fun t => rescQ F ρ (X.1, t)) (rescB F ρ X) X.2 := by
  have hu : DifferentiableAt ℝ F.u (rescPt ρ X) :=
    (h.u_smooth.differentiableOn (by norm_num)).differentiableAt (h.region_open.mem_nhds hX)
  have h1 := hu.hasFDerivAt.comp_hasDerivAt X.2 (line_r_hasDerivAt ρ (ρ * X.1) X.2)
  have h2 : HasDerivAt (fun t : ℝ => 1 + ρ * t) ρ X.2 := by
    simpa using ((hasDerivAt_id X.2).const_mul ρ).const_add 1
  have h3 := h2.mul h1
  convert h3 using 1
  · funext t; simp [rescQ, rescPt]
  · simp only [rescB, rescPt, map_smul, smul_eq_mul, Function.comp_apply]

/-- **`ΔΨ = ρ u`** for the rescaled stream function (Stokes operator plus irrotationality). -/
theorem rescA_add_rescB (h : IsBetzFlow F) {X : ℝ × ℝ} (hX : rescPt ρ X ∈ F.region) :
    rescA F ρ X + rescB F ρ X = ρ * F.u (rescPt ρ X) := by
  have hirr := h.irrotational _ hX
  simp only [rescA, rescB]
  rw [hirr]
  ring

theorem continuousOn_resc (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) {U : Set (ℝ × ℝ)}
    (hU : MapsTo (rescPt ρ) U F.region) :
    ContinuousOn (rescPsi ψ ψe ρ) U ∧ ContinuousOn (rescA F ρ) U ∧
      ContinuousOn (rescB F ρ) U := by
  have hc := (continuous_rescPt ρ).continuousOn (s := U)
  have hreg : F.region ⊆ closedHalfPlane := fun q hq => show (0 : ℝ) ≤ q.2 from le_of_lt hq.1
  have hψc : ContinuousOn ψ F.region := hψ.cont.mono hreg
  have hu : ContinuousOn F.u F.region := h.u_smooth.continuousOn
  have hdu : ContinuousOn (fun q => fderiv ℝ F.u q (0, 1)) F.region :=
    (h.u_smooth.continuousOn_fderiv_of_isOpen h.region_open le_rfl).clm_apply continuousOn_const
  have hdv : ContinuousOn (fun q => fderiv ℝ F.v q (1, 0)) F.region :=
    (h.v_smooth.continuousOn_fderiv_of_isOpen h.region_open le_rfl).clm_apply continuousOn_const
  have hsnd : ContinuousOn (fun X => (rescPt ρ X).2) U := (continuous_snd.comp (continuous_rescPt ρ)).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · exact ((hψc.comp hc hU).sub continuousOn_const).div_const ρ
  · exact (hsnd.mul (continuousOn_const.mul (hdv.comp hc hU))).neg
  · exact (continuousOn_const.mul (hu.comp hc hU)).add
      (hsnd.mul (continuousOn_const.mul (hdu.comp hc hU)))

theorem tsupport_lap_subset {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    tsupport (lap φ) ⊆ tsupport φ := by
  have : lap φ = d11 φ + d22 φ := rfl
  rw [this]
  exact (tsupport_add _ _).trans (union_subset (tsupport_d11_subset hφ) (tsupport_d22_subset hφ))

/-- **The weak identity** `∫ Ψ Δφ = ρ ∫ u(E + ρX) φ(X) dX` for the rescaled stream function,
for test functions supported where the rescaled point lies in the fluid region. -/
theorem rescPsi_weak_identity (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hρ : ρ ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUreg : MapsTo (rescPt ρ) U F.region)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ X, rescPsi ψ ψe ρ X * lap φ X = ∫ X, ρ * F.u (rescPt ρ X) * φ X := by
  obtain ⟨hΨc, hAc, hBc⟩ := continuousOn_resc h hψ hUreg
  have e1 := weak_parts_x (Ψ := rescPsi ψ ψe ρ) (P := rescP F ρ) (A := rescA F ρ) hU hφ hφs hφU
    hΨc hAc (fun X hX => rescPsi_hasDerivAt_x hψ hρ (hUreg hX))
    (fun X hX => rescP_hasDerivAt_x h (hUreg hX))
  have e2 := weak_parts_r (Ψ := rescPsi ψ ψe ρ) (Q := rescQ F ρ) (B := rescB F ρ) hU hφ hφs hφU
    hΨc hBc (fun X hX => rescPsi_hasDerivAt_r hψ hρ (hUreg hX))
    (fun X hX => rescQ_hasDerivAt_r h (hUreg hX))
  have i1 := integrable_mul_of_tsupport hU hφs hφU hΨc (continuous_d11 hφ) (tsupport_d11_subset hφ)
  have i2 := integrable_mul_of_tsupport hU hφs hφU hΨc (continuous_d22 hφ) (tsupport_d22_subset hφ)
  have i3 := integrable_mul_of_tsupport hU hφs hφU hAc hφ.continuous subset_rfl
  have i4 := integrable_mul_of_tsupport hU hφs hφU hBc hφ.continuous subset_rfl
  calc ∫ X, rescPsi ψ ψe ρ X * lap φ X
      = ∫ X, (rescPsi ψ ψe ρ X * d11 φ X + rescPsi ψ ψe ρ X * d22 φ X) := by
        congr 1; funext X; simp only [lap]; ring
    _ = (∫ X, rescPsi ψ ψe ρ X * d11 φ X) + ∫ X, rescPsi ψ ψe ρ X * d22 φ X :=
        integral_add i1 i2
    _ = (∫ X, rescA F ρ X * φ X) + ∫ X, rescB F ρ X * φ X := by rw [e1, e2]
    _ = ∫ X, (rescA F ρ X * φ X + rescB F ρ X * φ X) := (integral_add i3 i4).symm
    _ = ∫ X, ρ * F.u (rescPt ρ X) * φ X := by
        congr 1; funext X
        by_cases hX : X ∈ U
        · rw [← add_mul, rescA_add_rescB h (hUreg hX)]
        · have : φ X = 0 := image_eq_zero_of_notMem_tsupport fun h' => hX (hφU h')
          simp [this]

end Rescaled

/-! ### The main result -/

/-- **Blow-up limits are weakly harmonic off the limit sheet.**  Let `Ψ₀` be a pointwise
limit of the rescaled stream functions `(ψ(E + ρₙX) - ψe)/ρₙ`, `ρₙ → 0⁺`, and let `U` be an
open set whose rescaled image `E + ρₙ U` lies in the fluid region for all large `n` (it
avoids the rescaled sheet and disc).  Then `∫ Ψ₀ Δφ = 0` for every `C²` test function `φ`
with compact support in `U`. -/
theorem blowUp_limit_weakHarmonic {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {Ψ₀ : ℝ × ℝ → ℝ} (hconv : ∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ n) X) atTop (𝓝 (Ψ₀ X)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUreg : ∀ᶠ n in atTop, MapsTo (rescPt (ρ n)) U F.region)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ X, Ψ₀ X * lap φ X = 0 := by
  -- a bound for the support of `φ`
  obtain ⟨R₀, hR₀⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 1 with hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hXR : ∀ X ∈ tsupport φ, |X.1| ≤ R ∧ |X.2| ≤ R := by
    intro X hX
    have h1 := hR₀ hX
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖X‖ ≤ R := h1.trans (le_max_left _ _)
    exact ⟨(norm_fst_le X).trans h2, (norm_snd_le X).trans h2⟩
  -- eventually the support of `φ` is mapped into the square about the edge
  have hsmallρ : ∀ᶠ n in atTop, ρ n < d / R := hρ0.eventually (gt_mem_nhds (by positivity))
  have hbox : ∀ n, ρ n < d / R → ∀ X ∈ tsupport φ, rescPt (ρ n) X ∈ edgeBox d := by
    intro n hn X hX
    obtain ⟨h1, h2⟩ := hXR X hX
    have hρR : ρ n * R < d := by rwa [lt_div_iff₀ hRpos] at hn
    have hρn := hρ n
    refine ⟨?_, ?_⟩
    · simp only [rescPt]
      rw [abs_mul, abs_of_pos hρn]
      calc ρ n * |X.1| ≤ ρ n * R := by gcongr
        _ < d := hρR
    · simp only [rescPt, add_sub_cancel_left]
      rw [abs_mul, abs_of_pos hρn]
      calc ρ n * |X.2| ≤ ρ n * R := by gcongr
        _ < d := hρR
  have hedge := psi_edge h hψ
  have hEbox : edgePt ∈ edgeBox d := ⟨by simp [edgePt, hd], by simp [edgePt, hd]⟩
  refine weak_limit (Ψ := fun n => rescPsi ψ ψe (ρ n)) (C := (1 + d) * M * (2 * R)) hφ hφs
    ?_ hconv ?_ ?_
  · -- measurability
    filter_upwards [hUreg] with n hn
    exact (integrable_mul_of_tsupport hU hφs hφU (continuousOn_resc h hψ hn).1
      (continuous_lap hφ) (tsupport_lap_subset hφ)).aestronglyMeasurable
  · -- uniform bound from the Lipschitz estimate
    filter_upwards [hsmallρ] with n hn X hX
    have hq := hbox n hn X hX
    have hL := psi_lipschitz_box h hψ hc hd hd1 hdδ hM hspeed hEbox hq
    rw [hedge] at hL
    obtain ⟨h1, h2⟩ := hXR X hX
    have hρn := hρ n
    have e1 : |(rescPt (ρ n) X).1 - edgePt.1| = ρ n * |X.1| := by
      simp [rescPt, edgePt, abs_mul, abs_of_pos hρn]
    have e2 : |(rescPt (ρ n) X).2 - edgePt.2| = ρ n * |X.2| := by
      simp [rescPt, edgePt, abs_mul, abs_of_pos hρn]
    rw [e1, e2] at hL
    simp only [rescPsi]
    rw [abs_div, abs_of_pos hρn, div_le_iff₀ hρn]
    have hK : 0 ≤ (1 + d) * M := by positivity
    calc |ψ (rescPt (ρ n) X) - ψe| ≤ (1 + d) * M * (ρ n * |X.1| + ρ n * |X.2|) := hL
      _ = (1 + d) * M * (|X.1| + |X.2|) * ρ n := by ring
      _ ≤ (1 + d) * M * (2 * R) * ρ n := by gcongr; linarith
  · -- `∫ Ψₙ Δφ = ρₙ ∫ u φ → 0`
    have hφi : Integrable fun X => |φ X| :=
      hφ.continuous.abs.integrable_of_hasCompactSupport hφs.abs
    set I := ∫ X, |φ X| with hI
    have hlim : Tendsto (fun n => ρ n * (M * I)) atTop (𝓝 0) := by
      simpa using hρ0.mul_const (M * I)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hUreg, hsmallρ] with n hn hn'
    rw [rescPsi_weak_identity h hψ (hρ n).ne' hU hn hφ hφs hφU]
    have hρn := hρ n
    calc ‖∫ X, ρ n * F.u (rescPt (ρ n) X) * φ X‖
        ≤ ∫ X, ρ n * M * |φ X| := by
          refine norm_integral_le_of_norm_le (hφi.const_mul _) (Eventually.of_forall fun X => ?_)
          by_cases hX : X ∈ tsupport φ
          · have hq := hbox n hn' X hX
            have hreg := hn (hφU hX)
            have hs := hspeed _ hreg (edgeBox_rho_lt hd hdδ hq)
            have hu : |F.u (rescPt (ρ n) X)| ≤ M := by
              refine le_trans ?_ hs
              unfold eucl Flow.vel
              exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (F.v (rescPt (ρ n) X))])
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρn]
            gcongr
          · simp [image_eq_zero_of_notMem_tsupport hX]
      _ = ρ n * (M * I) := by
          rw [hI, ← integral_const_mul, ← integral_const_mul]; congr 1; funext X; ring

/-- **Existence and equation together.**  Under the hypotheses of `global_blowUp_exists`,
every sequence `ρₙ → 0⁺` has a subsequence along which the rescaled stream functions converge
to a continuous `Ψ₀` with `Ψ₀ 0 = 0`, and `Ψ₀` is weakly harmonic on every open set that the
rescaled sheets and disc eventually avoid. -/
theorem blowUp_exists_weakHarmonic {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (Ψ₀ : ℝ × ℝ → ℝ), StrictMono σ ∧ Continuous Ψ₀ ∧ Ψ₀ 0 = 0 ∧
      (∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ (σ n)) X) atTop (𝓝 (Ψ₀ X))) ∧
      ∀ (U : Set (ℝ × ℝ)), IsOpen U →
        (∀ᶠ n in atTop, MapsTo (rescPt (ρ (σ n))) U F.region) →
        ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∫ X, Ψ₀ X * lap φ X = 0 := by
  obtain ⟨σ, Ψc, hσ, hL, h0, hconv⟩ :=
    global_blowUp_exists h hψ hc hd hd1 hdδ hM hspeed ρ hρ hρ0
  set Ψ₀ : ℝ × ℝ → ℝ := fun X => Ψc ((X.1 : ℂ) + (X.2 : ℂ) * Complex.I) with hΨ₀
  have hconv' : ∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ (σ n)) X) atTop (𝓝 (Ψ₀ X)) := by
    intro X
    convert hconv ((X.1 : ℂ) + (X.2 : ℂ) * Complex.I) using 2 with n
    simp [rescPsi, rescPt_eq]
  refine ⟨σ, Ψ₀, hσ, hL.continuous.comp (by fun_prop), ?_, hconv', ?_⟩
  · simpa [hΨ₀] using h0
  · intro U hU hUreg φ hφ hφs hφU
    have hρσ : Tendsto (fun n => ρ (σ n)) atTop (𝓝 0) := hρ0.comp hσ.tendsto_atTop
    exact blowUp_limit_weakHarmonic h hψ hc hd hd1 hdδ hM hspeed (fun n => hρ (σ n)) hρσ
      hconv' hU hUreg hφ hφs hφU

end

end BADE
