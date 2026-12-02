/-
  BADE, part T1 – the Bernoulli jump on the sheet
  ===============================================

  Goal of T1: on the sheet of a Betz flow `|v⁺|² - |v⁻|² = 8/9`.

  Proved here (no `sorry`):

  1. `IsBetzFlow.head_const_on_streamline`
       The total head `H = p + (u² + v²)/2` is constant along every streamline
       that stays in the fluid region (integration of `head_transport`).
  2. `IsBetzFlow.head_upstream_line`, `head_eq_half_of_upstream`
       `H → 1/2` far upstream along every line `r = const`; and `H = 1/2` on
       every streamline that comes from upstream infinity.
  3. `DiscRegular.head_jump`, `head_drop_across_disc`
       `H` drops by `4/9` across the disc, and so does `H` along every
       streamline that crosses the disc at a point not met by the sheet.
  4. `IsBetzFlow.head_sheet_plus`, `head_sheet_minus`, `sheet_jump_of_head`
       On the sheet `|v⁺|² - |v⁻|² = 2 (H⁺ - H⁻)`, where `H⁺`, `H⁻` are the
       values of `H` next to the sheet on its two sides.
  5. `sheet_jump_betz`, `sheet_gamma_bounds_betz`
       With `H = 1/2` on the `+` side and `H = 1/2 - 4/9` on the `-` side:
       `|v⁺|² - |v⁻|² = 8/9`, and `4/(9M) ≤ γ ≤ 2M` for speeds at most `M`.

  `IsBetzFlow` was strengthened for this on 30.11.2026 by two fields
  (`FlowDefs.lean`): `upstream_uniform` (the upstream limit of `H` is uniform
  in `r`) and `disc_regular` (limits at the disc from both sides in the plane,
  at disc points not met by the sheet).

  Still open in T1 (streamline topology): that every point next to the `+` side
  of the sheet lies on a streamline from upstream infinity that misses the
  disc, and every point next to the `-` side on one that crosses the disc
  exactly once.  In `sheet_jump_betz` this enters as the two hypotheses on `H`.
-/
import Mathlib
import BADE.FlowParts

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### 1. The head is constant along streamlines -/

theorem IsBetzFlow.differentiableAt_head {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : q ∈ F.region) : DifferentiableAt ℝ F.head q := by
  have hn : F.region ∈ 𝓝 q := h.region_open.mem_nhds hq
  have hu : DifferentiableAt ℝ F.u q := (h.u_smooth.contDiffAt hn).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ F.v q := (h.v_smooth.contDiffAt hn).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ F.p q := (h.p_smooth.contDiffAt hn).differentiableAt (by norm_num)
  have h1 := hp.add (((hu.pow 2).add (hv.pow 2)).mul_const (2 : ℝ)⁻¹)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [Flow.head, div_eq_mul_inv]

/-- The derivative of the head in the direction of the velocity vanishes. -/
theorem IsBetzFlow.fderiv_head_vel {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : q ∈ F.region) : fderiv ℝ F.head q (F.vel q) = 0 := by
  have e : F.vel q = F.u q • ((1 : ℝ), (0 : ℝ)) + F.v q • ((0 : ℝ), (1 : ℝ)) := by
    simp [Flow.vel]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact h.head_transport hq

/-- **Bernoulli along a streamline.**  `c` is a streamline (`c' = velocity`)
on a parameter interval `I`, staying in the fluid region.  Then the total head
is the same at all its points. -/
theorem IsBetzFlow.head_const_on_streamline {F : Flow} (h : IsBetzFlow F) {c : ℝ → ℝ × ℝ}
    {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ t ∈ I, c t ∈ F.region ∧ HasDerivAt c (F.vel (c t)) t)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : F.head (c x) = F.head (c y) := by
  have hder : ∀ t ∈ I, HasDerivAt (fun t => F.head (c t)) 0 t := by
    intro t ht
    have h1 := ((h.differentiableAt_head (hc t ht).1).hasFDerivAt).comp_hasDerivAt t (hc t ht).2
    rw [h.fderiv_head_vel (hc t ht).1] at h1
    exact h1
  have key : ∀ x y, x ∈ I → y ∈ I → x < y → F.head (c x) = F.head (c y) := by
    intro x y hx hy hxy
    have hsub : Icc x y ⊆ I := hI.out hx hy
    have hcont : ContinuousOn (fun t => F.head (c t)) (Icc x y) := fun t ht =>
      (hder t (hsub ht)).continuousAt.continuousWithinAt
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun t => F.head (c t)) (fun _ => (0 : ℝ))
      hxy hcont (fun t ht => hder t (hsub (Ioo_subset_Icc_self ht)))
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have := (eq_div_iff hne).mp ht
    simp only [zero_mul] at this
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact key x y hx hy hxy
  · rw [hxy]
  · exact (key y x hy hx hxy).symm

/-! ### 2. The head far upstream -/

/-- Limits of velocity and pressure give the limit of the head. -/
theorem Flow.tendsto_head {F : Flow} {α : Type*} {l : Filter α} {g : α → ℝ × ℝ}
    {w : ℝ × ℝ} {P : ℝ} (hv : Tendsto (fun a => F.vel (g a)) l (𝓝 w))
    (hp : Tendsto (fun a => F.p (g a)) l (𝓝 P)) :
    Tendsto (fun a => F.head (g a)) l (𝓝 (P + (w.1 ^ 2 + w.2 ^ 2) / 2)) := by
  have hu : Tendsto (fun a => F.u (g a)) l (𝓝 w.1) := (continuous_fst.tendsto w).comp hv
  have hv' : Tendsto (fun a => F.v (g a)) l (𝓝 w.2) := (continuous_snd.tendsto w).comp hv
  exact hp.add (((hu.pow 2).add (hv'.pow 2)).div_const 2)

/-- Along every line `r = const` the head tends to `1/2` far upstream. -/
theorem IsBetzFlow.head_upstream_line {F : Flow} (h : IsBetzFlow F) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => F.head (x, r)) atBot (𝓝 (1 / 2)) := by
  have hv : Tendsto (fun x : ℝ => F.vel (x, r)) atBot (𝓝 ((1 : ℝ), (0 : ℝ))) :=
    (h.upstream_u r hr).prodMk_nhds (h.upstream_v r hr)
  have := Flow.tendsto_head hv (h.upstream_p r hr)
  convert this using 2
  norm_num

/-- **`H = 1/2` on streamlines from upstream.**  A streamline in the fluid
region whose axial position tends to `-∞` along a filter `l` of parameters
carries the head `1/2` at all its points. -/
theorem IsBetzFlow.head_eq_half_of_upstream {F : Flow} (h : IsBetzFlow F)
    {c : ℝ → ℝ × ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ t ∈ I, c t ∈ F.region ∧ HasDerivAt c (F.vel (c t)) t)
    {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ t in l, t ∈ I)
    (hx : Tendsto (fun t => (c t).1) l atBot) {x : ℝ} (hxI : x ∈ I) :
    F.head (c x) = 1 / 2 := by
  have h1 : Tendsto c l (comap Prod.fst atBot ⊓ 𝓟 halfPlane) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hx, tendsto_principal.mpr ?_⟩
    filter_upwards [hl] with t ht
    exact (hc t ht).1.1
  have h2 : Tendsto (fun t => F.head (c t)) l (𝓝 (1 / 2)) := h.upstream_uniform.comp h1
  have h3 : Tendsto (fun t => F.head (c t)) l (𝓝 (F.head (c x))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with t ht
    exact h.head_const_on_streamline hI hc hxI ht
  exact tendsto_nhds_unique h3 h2

/-! ### 3. The head drops by `4/9` across the disc -/

/-- The head has one-sided limits at the disc that differ by `4/9`. -/
theorem DiscRegular.head_jump {F : Flow} (h : DiscRegular F) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (hns : ((0 : ℝ), r) ∉ F.sheetSet) :
    ∃ Hm Hp : ℝ, Tendsto F.head (𝓝[upSide] ((0 : ℝ), r)) (𝓝 Hm) ∧
      Tendsto F.head (𝓝[downSide] ((0 : ℝ), r)) (𝓝 Hp) ∧ Hm - Hp = 4 / 9 := by
  obtain ⟨w, pm, pp, hvm, hvp, hpm, hpp, hd⟩ := h r h0 h1 hns
  refine ⟨pm + (w.1 ^ 2 + w.2 ^ 2) / 2, pp + (w.1 ^ 2 + w.2 ^ 2) / 2,
    Flow.tendsto_head (g := id) hvm hpm, Flow.tendsto_head (g := id) hvp hpp, ?_⟩
  linarith

/-- **Head drop along a streamline through the disc.**  The streamline `c`
passes the interior disc point `c t₀ = (0, r)`, coming from `x < 0` and going
to `x > 0`.  Then the head before the disc exceeds the head behind it by
`4/9`. -/
theorem IsBetzFlow.head_drop_across_disc {F : Flow} (h : IsBetzFlow F)
    {c : ℝ → ℝ × ℝ} {a t₀ b r : ℝ} (hat : a < t₀) (htb : t₀ < b)
    (h0 : 0 < r) (h1 : r < 1) (hns : ((0 : ℝ), r) ∉ F.sheetSet)
    (hct : ContinuousAt c t₀) (hc0 : c t₀ = ((0 : ℝ), r))
    (hleft : ∀ t ∈ Ioo a t₀, (c t ∈ F.region ∧ HasDerivAt c (F.vel (c t)) t) ∧ (c t).1 < 0)
    (hright : ∀ t ∈ Ioo t₀ b, (c t ∈ F.region ∧ HasDerivAt c (F.vel (c t)) t) ∧ 0 < (c t).1)
    {x y : ℝ} (hx : x ∈ Ioo a t₀) (hy : y ∈ Ioo t₀ b) :
    F.head (c x) - F.head (c y) = 4 / 9 := by
  obtain ⟨Hm, Hp, hHm, hHp, hjump⟩ := h.disc_regular.head_jump h0 h1 hns
  have hcl : Tendsto c (𝓝[<] t₀) (𝓝[upSide] ((0 : ℝ), r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hc0]; exact hct.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hat] with t ht
      exact (hleft t ht).2
  have hcr : Tendsto c (𝓝[>] t₀) (𝓝[downSide] ((0 : ℝ), r)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hc0]; exact hct.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT htb] with t ht
      exact (hright t ht).2
  have e1 : F.head (c x) = Hm := by
    have h3 : Tendsto (fun t => F.head (c t)) (𝓝[<] t₀) (𝓝 (F.head (c x))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hat] with t ht
      exact h.head_const_on_streamline ordConnected_Ioo (fun t ht => (hleft t ht).1) hx ht
    exact tendsto_nhds_unique h3 (hHm.comp hcl)
  have e2 : F.head (c y) = Hp := by
    have h3 : Tendsto (fun t => F.head (c t)) (𝓝[>] t₀) (𝓝 (F.head (c y))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT htb] with t ht
      exact h.head_const_on_streamline ordConnected_Ioo (fun t ht => (hright t ht).1) hy ht
    exact tendsto_nhds_unique h3 (hHp.comp hcr)
  rw [e1, e2, hjump]

/-! ### 4. The head next to the sheet -/

theorem eucl_sq (a : ℝ × ℝ) : eucl a ^ 2 = a.1 ^ 2 + a.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Head next to the `+` side of the sheet: `p + |v⁺|²/2`. -/
theorem IsBetzFlow.head_sheet_plus {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => F.head (F.sheet s + ε • F.normal s)) (𝓝[>] 0)
      (𝓝 (F.pSheet s + eucl (F.velPlus s) ^ 2 / 2)) := by
  rw [eucl_sq]
  exact Flow.tendsto_head (h.sheet_velPlus s hs)
    ((h.sheet_pressure s hs).mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx))

/-- Head next to the `-` side of the sheet: `p + |v⁻|²/2`. -/
theorem IsBetzFlow.head_sheet_minus {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => F.head (F.sheet s + ε • F.normal s)) (𝓝[<] 0)
      (𝓝 (F.pSheet s + eucl (F.velMinus s) ^ 2 / 2)) := by
  rw [eucl_sq]
  exact Flow.tendsto_head (h.sheet_velMinus s hs)
    ((h.sheet_pressure s hs).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx))

/-- **Jump of the speed from the jump of the head.**  If the head equals
`Hplus` next to the `+` side and `Hminus` next to the `-` side of the sheet at
`s`, then `|v⁺|² - |v⁻|² = 2 (Hplus - Hminus)` (the pressure is continuous
across the sheet). -/
theorem IsBetzFlow.sheet_jump_of_head {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s)
    {Hplus Hminus : ℝ}
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = Hplus)
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = Hminus) :
    eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 2 * (Hplus - Hminus) := by
  have e1 : F.pSheet s + eucl (F.velPlus s) ^ 2 / 2 = Hplus :=
    tendsto_nhds_unique (h.head_sheet_plus hs)
      (tendsto_const_nhds.congr' (hplus.mono fun ε hε => hε.symm))
  have e2 : F.pSheet s + eucl (F.velMinus s) ^ 2 / 2 = Hminus :=
    tendsto_nhds_unique (h.head_sheet_minus hs)
      (tendsto_const_nhds.congr' (hminus.mono fun ε hε => hε.symm))
  linarith

/-! ### 5. The Betz disc -/

/-- **T1 for the Betz disc (conditional on the streamline topology).**
If next to the `+` side of the sheet the head is the free-stream value `1/2`,
and next to the `-` side it is `1/2 - 4/9` (fluid that has passed the disc),
then `|v⁺|² - |v⁻|² = 8/9`. -/
theorem IsBetzFlow.sheet_jump_betz {F : Flow} (h : IsBetzFlow F) {s : ℝ} (hs : 0 < s)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = 1 / 2)
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = 1 / 2 - 4 / 9) :
    eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9 := by
  rw [h.sheet_jump_of_head hs hplus hminus]
  norm_num

/-- With speeds at most `M` on both sides: `4/(9M) ≤ γ ≤ 2M`. -/
theorem IsBetzFlow.sheet_gamma_bounds_betz {F : Flow} (h : IsBetzFlow F) {s M : ℝ}
    (hs : 0 < s) (hM : 0 < M)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = 1 / 2)
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), F.head (F.sheet s + ε • F.normal s) = 1 / 2 - 4 / 9)
    (hp : eucl (F.velPlus s) ≤ M) (hm : eucl (F.velMinus s) ≤ M) :
    4 / (9 * M) ≤ F.gamma s ∧ F.gamma s ≤ 2 * M :=
  F.gamma_bounds_betz hM hp hm (h.sheet_jump_betz hs hplus hminus)

end

end BADE
