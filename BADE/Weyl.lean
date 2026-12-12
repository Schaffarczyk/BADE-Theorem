/-
BADE: Weyl's lemma in the plane, and harmonic blow-up limits.

Nachtrag 20 (12.12.2026).  Supplement to the second step of the global part of T6 (STAND.md).

`BlowUpEquation.lean` shows that a blow-up limit `Ψ₀` of the stream function is *weakly*
harmonic, `∫ Ψ₀ Δφ = 0`, on every open set that the rescaled sheets and disc eventually
avoid.  Here the missing step to a classical statement is proved: a continuous weakly
harmonic function on an open subset of the plane is harmonic (Weyl's lemma).

Proof of Weyl's lemma (`weyl_lemma`):

* transfer to `ℂ` (`integral_mul_laplacian_eq_zero`), where Mathlib's `Δ` and
  `InnerProductSpace.HarmonicAt` live;
* the mollified functions `gₙ = g ⋆ φₙ` are smooth, `Δ gₙ (x) = ∫ g(t) (Δφₙ)(x - t) dt`
  (`laplacian_convolution`), hence harmonic where the ball of radius `1/(n+1)` fits into
  the open set;
* the Poisson formula holds for `gₙ` and passes to the limit (`poisson_of_weak`);
* the Poisson integral of a continuous function is the real part of an analytic function
  (`harmonicAt_of_poisson`).

Application: `blowUp_limit_harmonic`, `blowUp_exists_harmonic`.

Not proved: anything about `Ψ₀` *at* the limit sheet or the limit disc; the shape of the
limit sheet; that the avoided set `U` is non-empty in a given situation (it is a hypothesis
on `U`).
-/
import Mathlib
import BADE.BlowUpEquation

open Real Set Filter Topology MeasureTheory InnerProductSpace Laplacian

open scoped Convolution

namespace BADE

noncomputable section

/-! ### The Laplacian on `ℂ` by directional derivatives -/

/-- Second directional derivative `∂ᵥ∂ᵥψ`. -/
def dirD2 (v : ℂ) (ψ : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ (fun y => fderiv ℝ ψ y v) z v

theorem contDiff_fderiv_dir {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (v : ℂ) :
    ContDiff ℝ 1 (fun y => fderiv ℝ ψ y v) :=
  (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_dirD2 {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (v : ℂ) :
    Continuous (dirD2 v ψ) :=
  ((contDiff_fderiv_dir hψ v).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem hasCompactSupport_fderiv_dir {ψ : ℂ → ℝ} (hs : HasCompactSupport ψ) (v : ℂ) :
    HasCompactSupport (fun y => fderiv ℝ ψ y v) :=
  (hs.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)

theorem laplacian_eq_dirD2 {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : ℂ) :
    Δ ψ z = dirD2 1 ψ z + dirD2 Complex.I ψ z := by
  have key : ∀ v : ℂ, iteratedFDeriv ℝ 2 ψ z ![v, v] = dirD2 v ψ z := by
    intro v
    have hd : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
    rw [iteratedFDeriv_two_apply, dirD2, fderiv_clm_apply hd (by fun_prop)]
    simp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [key]

/-! ### Transfer from `ℝ × ℝ` to `ℂ` -/

/-- The coordinate Laplacian `lap` of `BlowUpEquation` is Mathlib's Laplacian on `ℂ`. -/
theorem lap_comp_equivRealProd {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (X : ℝ × ℝ) :
    lap (ψ ∘ Complex.equivRealProdCLM.symm) X = Δ ψ (Complex.equivRealProdCLM.symm X) := by
  have hφ : ContDiff ℝ 2 (ψ ∘ Complex.equivRealProdCLM.symm) :=
    hψ.comp Complex.equivRealProdCLM.symm.contDiff
  have h1 : ∀ (G : ℂ → ℝ) (Y : ℝ × ℝ) (w : ℝ × ℝ),
      fderiv ℝ (G ∘ Complex.equivRealProdCLM.symm) Y w
        = fderiv ℝ G (Complex.equivRealProdCLM.symm Y) (Complex.equivRealProdCLM.symm w) := by
    intro G Y w
    rw [ContinuousLinearEquiv.comp_right_fderiv]; rfl
  have h2 : ∀ w : ℝ × ℝ,
      fderiv ℝ (fun Y => fderiv ℝ (ψ ∘ Complex.equivRealProdCLM.symm) Y w) X w
        = dirD2 (Complex.equivRealProdCLM.symm w) ψ (Complex.equivRealProdCLM.symm X) := by
    intro w
    have h3 : (fun Y => fderiv ℝ (ψ ∘ Complex.equivRealProdCLM.symm) Y w)
        = (fun y => fderiv ℝ ψ y (Complex.equivRealProdCLM.symm w))
            ∘ Complex.equivRealProdCLM.symm := by
      funext Y; exact h1 ψ Y w
    rw [h3, h1]; rfl
  have e1 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have e2 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [lap, d11_eq hφ, d22_eq hφ, laplacian_eq_dirD2 hψ]
  simp only [h2, e1, e2]

/-- Weak harmonicity on `U ⊆ ℝ × ℝ` in the sense of `BlowUpEquation`, read on `ℂ`. -/
theorem integral_mul_laplacian_eq_zero {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hw : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ X, f X * lap φ X = 0)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψs : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ {z : ℂ | (z.re, z.im) ∈ U}) :
    ∫ z : ℂ, f (z.re, z.im) * Δ ψ z = 0 := by
  have hsub : tsupport (ψ ∘ Complex.equivRealProdCLM.symm) ⊆ U := by
    intro X hX
    have h1 := tsupport_comp_subset_preimage ψ Complex.equivRealProdCLM.symm.continuous hX
    have h2 := hψU h1
    simpa [Complex.equivRealProdCLM_symm_apply] using h2
  have h := hw (ψ ∘ Complex.equivRealProdCLM.symm)
    (hψ.comp Complex.equivRealProdCLM.symm.contDiff)
    (hψs.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph) hsub
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hz : Complex.equivRealProdCLM.symm (z.re, z.im) = z := by
    simp [Complex.equivRealProdCLM_symm_apply]
  simp only [Complex.measurableEquivRealProd_apply, lap_comp_equivRealProd hψ, hz]

/-! ### Mollification -/

/-- The Laplacian of a convolution falls on the smooth factor. -/
theorem laplacian_convolution {g φ : ℂ → ℝ} (hg : Continuous g) (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (x : ℂ) :
    Δ (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x = ∫ t, g t * Δ φ (x - t) := by
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable
  have step : ∀ (χ : ℂ → ℝ), ContDiff ℝ 1 χ → HasCompactSupport χ → ∀ v y : ℂ,
      fderiv ℝ (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] χ) y v
        = (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun a => fderiv ℝ χ a v) y := by
    intro χ hχ hχs v y
    rw [(hχs.hasFDerivAt_convolution_right _ hgl hχ y).fderiv]
    exact convolution_precompR_apply _ hgl (hχs.fderiv ℝ) (hχ.continuous_fderiv (by norm_num)) y v
  have h2 : ∀ v : ℂ, dirD2 v (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x
      = ∫ t, g t * dirD2 v φ (x - t) := by
    intro v
    have h3 : (fun y => fderiv ℝ (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) y v)
        = (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun a => fderiv ℝ φ a v) := by
      funext y; exact step φ (hφ.of_le (by norm_num)) hφs v y
    rw [dirD2, h3, step _ (contDiff_fderiv_dir hφ v) (hasCompactSupport_fderiv_dir hφs v)]
    rfl
  have hint : ∀ v : ℂ, Integrable (fun t => g t * dirD2 v φ (x - t)) := by
    intro v
    exact (hasCompactSupport_fderiv_dir (hasCompactSupport_fderiv_dir hφs v) v).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hgl (continuous_dirD2 hφ v) x
  have hsm : ContDiff ℝ 2 (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) :=
    hφs.contDiff_convolution_right (n := 2) _ hgl hφ
  rw [laplacian_eq_dirD2 hsm, h2, h2, ← integral_add (hint _) (hint _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [laplacian_eq_dirD2 hφ]
  ring

theorem laplacian_comp_const_sub {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (x t : ℂ) :
    Δ (fun s => φ (x - s)) t = Δ φ (x - t) := by
  have h1 : ∀ (G : ℂ → ℝ), Differentiable ℝ G → ∀ s v : ℂ,
      fderiv ℝ (fun s => G (x - s)) s v = -fderiv ℝ G (x - s) v := by
    intro G hG s v
    have h := (hG (x - s)).hasFDerivAt.comp s ((hasFDerivAt_id s).const_sub x)
    have h' : fderiv ℝ (fun s => G (x - s)) s = _ := h.fderiv
    rw [h']; simp
  have h2 : ∀ v, dirD2 v (fun s => φ (x - s)) t = dirD2 v φ (x - t) := by
    intro v
    have h3 : (fun y => fderiv ℝ (fun s => φ (x - s)) y v)
        = fun y => -(fun z => fderiv ℝ φ z v) (x - y) := by
      funext y; exact h1 φ (hφ.differentiable (by norm_num)) y v
    rw [dirD2, h3, fderiv_fun_neg, _root_.neg_apply,
      h1 _ ((contDiff_fderiv_dir hφ v).differentiable (by norm_num)), neg_neg]
    rfl
  have hc : ContDiff ℝ 2 fun s => φ (x - s) := hφ.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_dirD2 hc, laplacian_eq_dirD2 hφ, h2, h2]

/-- A mollified weakly harmonic function is harmonic where the mollifier fits into the set. -/
theorem laplacian_mollify_eq_zero {V : Set ℂ} {g φ : ℂ → ℝ} (hg : Continuous g)
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ z, g z * Δ ψ z = 0)
    (hφ : ContDiff ℝ 2 φ) {r : ℝ} (hφr : tsupport φ ⊆ Metric.closedBall 0 r)
    {x : ℂ} (hx : Metric.closedBall x r ⊆ V) :
    Δ (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x = 0 := by
  have hφs : HasCompactSupport φ :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_tsupport φ) hφr
  have hsub : tsupport (fun s => φ (x - s)) ⊆ Metric.closedBall x r := by
    intro s hs
    have h1 : x - s ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (f := fun s => x - s) (by fun_prop) hs
    have h2 := hφr h1
    rw [mem_closedBall_zero_iff] at h2
    rwa [mem_closedBall_iff_norm']
  rw [laplacian_convolution hg hφ hφs]
  have h := hw (fun s => φ (x - s)) (hφ.comp (contDiff_const.sub contDiff_id))
    ((isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hx)
  simpa only [laplacian_comp_const_sub hφ] using h

/-! ### Poisson formula for continuous weakly harmonic functions -/

/-- The standard mollifier with support radius `1/(n+1)`. -/
def weylBump (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := 1 / (n + 1) / 2
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem tendsto_weylBump_rOut : Tendsto (fun n => (weylBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The mollified function `gₙ = g ⋆ φₙ`. -/
def mollify (g : ℂ → ℝ) (n : ℕ) : ℂ → ℝ :=
  g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (weylBump n).normed volume

theorem mollify_eq (g : ℂ → ℝ) (n : ℕ) :
    mollify g n = (weylBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [mollify, convolution_lsmul_swap, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [mul_comm]

theorem tendsto_mollify {g : ℂ → ℝ} (hg : Continuous g) (x : ℂ) :
    Tendsto (fun n => mollify g n x) atTop (𝓝 (g x)) := by
  simp only [mollify_eq]
  exact ContDiffBump.convolution_tendsto_right_of_continuous tendsto_weylBump_rOut hg x

theorem contDiff_mollify {g : ℂ → ℝ} (hg : Continuous g) (n : ℕ) : ContDiff ℝ 2 (mollify g n) :=
  (weylBump n).hasCompactSupport_normed.contDiff_convolution_right (n := 2) _
    hg.locallyIntegrable (weylBump n).contDiff_normed

/-- `gₙ` is bounded on a ball by three times a bound of `g` on the ball of radius one larger. -/
theorem abs_mollify_le {g : ℂ → ℝ} (hg : Continuous g) {c : ℂ} {R C : ℝ}
    (hC : ∀ z ∈ Metric.closedBall c (R + 1), |g z| ≤ C) (n : ℕ) {x : ℂ}
    (hx : x ∈ Metric.closedBall c R) : |mollify g n x| ≤ 3 * C := by
  have hr : (weylBump n).rOut ≤ 1 := by
    change (1 : ℝ) / (n + 1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Metric.mem_closedBall] at hx
  have hx' : |g x| ≤ C := hC x (by rw [Metric.mem_closedBall]; linarith)
  have h := ContDiffBump.dist_normed_convolution_le (φ := weylBump n) (μ := volume) (g := g)
    (x₀ := x) (ε := 2 * C) hg.aestronglyMeasurable (by
      intro y hy
      rw [Metric.mem_ball] at hy
      have hy' : |g y| ≤ C := hC y (by
        rw [Metric.mem_closedBall]; linarith [dist_triangle y x c])
      rw [Real.dist_eq]
      calc |g y - g x| ≤ |g y| + |g x| := abs_sub _ _
        _ ≤ 2 * C := by linarith)
  rw [← mollify_eq, Real.dist_eq] at h
  calc |mollify g n x| = |(mollify g n x - g x) + g x| := by ring_nf
    _ ≤ |mollify g n x - g x| + |g x| := abs_add_le _ _
    _ ≤ 3 * C := by linarith

/-- **Poisson formula** for a continuous weakly harmonic function on a closed disc in `V`. -/
theorem poisson_of_weak {V : Set ℂ} {g : ℂ → ℝ} (hV : IsOpen V) (hg : Continuous g)
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ z, g z * Δ ψ z = 0)
    {c w : ℂ} {R : ℝ} (hcR : Metric.closedBall c R ⊆ V) (hwR : w ∈ Metric.ball c R) :
    Real.circleAverage (poissonKernel c w • g) c R = g w := by
  have hR : 0 < R := Metric.pos_of_mem_ball hwR
  -- a margin around the closed disc
  obtain ⟨e, he, heV⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open hV hcR
  have hharm : ∀ᶠ n in atTop, HarmonicOnNhd (mollify g n) (Metric.closedBall c R) := by
    have hsmall : ∀ᶠ n in atTop, (weylBump n).rOut < e / 2 :=
      tendsto_weylBump_rOut.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hsmall] with n hn x hx
    refine ⟨(contDiff_mollify hg n).contDiffAt, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (half_pos he)] with y hy
    refine laplacian_mollify_eq_zero hg hw (weylBump n).contDiff_normed
      (weylBump n).tsupport_normed_eq.subset ?_
    intro z hz
    apply heV
    refine Metric.mem_cthickening_of_dist_le z x e _ hx ?_
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball] at hy
    linarith [dist_triangle z y x]
  -- the Poisson formula for `gₙ`
  have hP : ∀ᶠ n in atTop,
      Real.circleAverage (poissonKernel c w • mollify g n) c R = mollify g n w := by
    filter_upwards [hharm] with n hn using hn.circleAverage_poissonKernel_smul hwR
  -- bounds on the circle
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (R + 1)).exists_bound_of_continuousOn hg.continuousOn
  have hcirc : ∀ θ, circleMap c R θ ∈ Metric.sphere c R := fun θ => circleMap_mem_sphere c hR.le θ
  have hKc : Continuous fun θ => poissonKernel c w (circleMap c R θ) := by
    simp only [poissonKernel_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ => ?_
    have hne : circleMap c R θ ≠ w := by
      intro h
      have h1 := hcirc θ
      rw [h, Metric.mem_sphere] at h1
      rw [Metric.mem_ball] at hwR
      exact hwR.ne h1
    rw [sub_sub_sub_cancel_right]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  -- passage to the limit
  have hlim : Tendsto (fun n => Real.circleAverage (poissonKernel c w • mollify g n) c R) atTop
      (𝓝 (Real.circleAverage (poissonKernel c w • g) c R)) := by
    simp only [Real.circleAverage_def]
    refine Tendsto.const_smul ?_ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ => |poissonKernel c w (circleMap c R θ)| * (3 * C)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      exact (hKc.mul ((contDiff_mollify hg n).continuous.comp
        (continuous_circleMap c R))).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      simp only [Pi.smul_apply', smul_eq_mul, norm_mul, Real.norm_eq_abs]
      gcongr
      exact abs_mollify_le hg hC n (Metric.sphere_subset_closedBall (hcirc θ))
    · exact (hKc.abs.mul continuous_const).intervalIntegrable _ _
    · refine Eventually.of_forall fun θ _ => ?_
      simp only [Pi.smul_apply', smul_eq_mul]
      exact (tendsto_mollify hg _).const_mul _
  exact tendsto_nhds_unique (hlim.congr' hP) (tendsto_mollify hg w)

/-- A continuous function that is given by its Poisson integral on a disc is harmonic at the
centre. -/
theorem harmonicAt_of_poisson {g : ℂ → ℝ} (hg : Continuous g) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hP : ∀ w ∈ Metric.ball c R, Real.circleAverage (poissonKernel c w • g) c R = g w) :
    HarmonicAt g c := by
  have hcont : Continuous fun ζ : ℂ => g (ζ + c) := by fun_prop
  have hci : CircleIntegrable (fun ζ => g (ζ + c)) 0 R := hcont.continuousOn.circleIntegrable hR.le
  have hciC : CircleIntegrable (fun ζ => ((g (ζ + c) : ℝ) : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp hcont).continuousOn.circleIntegrable hR.le
  set H : ℂ → ℂ := fun w =>
    Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • ((g (ζ + c) : ℝ) : ℂ)) 0 R with hH
  have h0 : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, norm_zero]
    exact (abs_pos.2 hR.ne').ne
  have hHan : AnalyticAt ℂ H 0 :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hciC 0 h0
  have hHc : AnalyticAt ℂ (fun w => H (w - c)) c := by
    have hH0 : AnalyticAt ℂ H (c - c) := by rwa [sub_self]
    exact AnalyticAt.comp (g := H) (f := fun w => w - c) hH0 (by fun_prop)
  refine (harmonicAt_congr_nhds ?_).1 hHc.harmonicAt_re
  filter_upwards [Metric.ball_mem_nhds c hR] with w hw
  have hw' : w - c ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR]
    exact hw.ne
  rw [← hP w hw, hH]
  simp only
  rw [re_circleAverage_herglotzRieszKernel_smul hci hw',
    ← Real.circleAverage_map_add_const (c := c)]
  congr 1
  funext ζ
  simp [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel_add_const]

/-- Weyl's lemma on `ℂ`. -/
theorem weyl_lemma_complex {V : Set ℂ} {g : ℂ → ℝ} (hV : IsOpen V) (hg : Continuous g)
    (hw : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ z, g z * Δ ψ z = 0) :
    HarmonicOnNhd g V := by
  intro c hc
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hc)
  exact harmonicAt_of_poisson hg hR fun w hwR => poisson_of_weak hV hg hw hRV hwR

/-! ### Weyl's lemma in the coordinates of the meridian plane -/

/-- **Weyl's lemma.**  A continuous function `f` on the plane that is weakly harmonic on an
open set `U`, i.e. `∫ f Δφ = 0` for every `C²` test function with compact support in `U`, is
harmonic on `U`. -/
theorem weyl_lemma {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hU : IsOpen U) (hf : Continuous f)
    (hw : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ X, f X * lap φ X = 0) :
    HarmonicOnNhd (fun z : ℂ => f (z.re, z.im)) {z : ℂ | (z.re, z.im) ∈ U} :=
  weyl_lemma_complex (hU.preimage (by fun_prop)) (by fun_prop)
    fun _ hψ hψs hψU => integral_mul_laplacian_eq_zero hw hψ hψs hψU

/-- Under the hypotheses of Weyl's lemma, `f` is real-analytic on `U`. -/
theorem weyl_lemma_analyticAt {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hU : IsOpen U)
    (hf : Continuous f)
    (hw : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ X, f X * lap φ X = 0) :
    AnalyticOnNhd ℝ f U := by
  intro X hX
  have h1 : HarmonicAt (fun z : ℂ => f (z.re, z.im)) (Complex.equivRealProdCLM.symm X) :=
    weyl_lemma hU hf hw _ (by simpa [Complex.equivRealProdCLM_symm_apply] using hX)
  have h2 := (HarmonicAt.analyticAt h1).comp
    ((Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).analyticAt X)
  convert h2 using 1
  funext Y
  simp [Complex.equivRealProdCLM_symm_apply]

/-! ### Application: blow-up limits are harmonic -/

/-- **Blow-up limits are harmonic off the limit sheet.**  Under the hypotheses of
`blowUp_limit_weakHarmonic`, a continuous limit `Ψ₀` of the rescaled stream functions is
harmonic on every open set `U` that the rescaled sheets and disc eventually avoid. -/
theorem blowUp_limit_harmonic {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {Ψ₀ : ℝ × ℝ → ℝ} (hΨ₀ : Continuous Ψ₀)
    (hconv : ∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ n) X) atTop (𝓝 (Ψ₀ X)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUreg : ∀ᶠ n in atTop, MapsTo (rescPt (ρ n)) U F.region) :
    HarmonicOnNhd (fun z : ℂ => Ψ₀ (z.re, z.im)) {z : ℂ | (z.re, z.im) ∈ U} :=
  weyl_lemma hU hΨ₀ fun _ hφ hφs hφU =>
    blowUp_limit_weakHarmonic h hψ hc hd hd1 hdδ hM hspeed hρ hρ0 hconv hU hUreg hφ hφs hφU

/-- **Existence of harmonic blow-up limits.**  Every sequence `ρₙ → 0⁺` has a subsequence
along which the rescaled stream functions converge to a continuous `Ψ₀` with `Ψ₀(0) = 0`
that is harmonic on every open set eventually free of the rescaled sheets and disc. -/
theorem blowUp_exists_harmonic {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe M δ d : ℝ}
    (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe) (hc : SheetMeetsLinesCountably F)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hdδ : 2 * d ≤ δ) (hM : 0 ≤ M)
    (hspeed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (Ψ₀ : ℝ × ℝ → ℝ), StrictMono σ ∧ Continuous Ψ₀ ∧ Ψ₀ 0 = 0 ∧
      (∀ X, Tendsto (fun n => rescPsi ψ ψe (ρ (σ n)) X) atTop (𝓝 (Ψ₀ X))) ∧
      ∀ (U : Set (ℝ × ℝ)), IsOpen U →
        (∀ᶠ n in atTop, MapsTo (rescPt (ρ (σ n))) U F.region) →
        HarmonicOnNhd (fun z : ℂ => Ψ₀ (z.re, z.im)) {z : ℂ | (z.re, z.im) ∈ U} := by
  obtain ⟨σ, Ψ₀, hσ, hcont, h0, hconv, hweak⟩ :=
    blowUp_exists_weakHarmonic h hψ hc hd hd1 hdδ hM hspeed ρ hρ hρ0
  exact ⟨σ, Ψ₀, hσ, hcont, h0, hconv, fun U hU hUreg =>
    weyl_lemma hU hcont (hweak U hU hUreg)⟩

end

end BADE
