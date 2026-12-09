/-
BADE: the jump condition 8/9 at the rescaled sheets and in the blow-up limit.

Nachtrag 17 (09.12.2026).  Fourth step of the global part of T6.

The free boundary condition `|∇ψ⁺|² - |∇ψ⁻|² = (8/9) r²` (`sheet_jump_psi`) is scale
invariant except for the factor `r²`, which tends to `1` at the edge.

Proved (no `sorry`):

* `psiGradSq_rescPsi`: `|∇Ψ_ρ|²(X) = |∇ψ|²(E + ρX)` (the rescaling `(ψ(E + ρX) - ψe)/ρ`
  keeps gradients).
* `rescaled_sheet_jump`: at every scale `ρ`, at every rescaled sheet point, the one-sided
  limits of `|∇Ψ_ρ|²` along the normal exist and differ by `(8/9) r²`.
* `blowUp_jump_of_convergence`: if rescaled sheet points converge to a point `X₀` and the
  one-sided values of `|∇Ψₙ|²` there converge to `G⁺`, `G⁻`, then `G⁺ - G⁻ = 8/9`.

The hypothesis of the last theorem ("the one-sided gradients converge") is exactly what is
not known.  It would follow from non-degeneracy of `ψ` at the sheet and `C¹` convergence up
to the sheet from both sides; this is the hard step of free boundary regularity and is
open here.  The statement for the blow-up limit itself is recorded as a conjecture in
`JumpStatement.lean` (with `sorry`, not part of the library).
-/
import Mathlib
import BADE.BlowUpSpiral

open Real Set Filter Topology

namespace BADE

noncomputable section

variable {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ}

/-- **Rescaling keeps gradients.**  `|∇Ψ_ρ|²(X) = |∇ψ|²(E + ρX)`. -/
theorem psiGradSq_rescPsi {ρ : ℝ} (hρ : ρ ≠ 0) (X : ℝ × ℝ) :
    psiGradSq (rescPsi ψ ψe ρ) X = psiGradSq ψ (rescPt ρ X) := by
  simp only [psiGradSq, rescPsi, rescPt]
  have h1 : deriv (fun x => (ψ (ρ * x, 1 + ρ * X.2) - ψe) / ρ) X.1 =
      deriv (fun x => ψ (x, 1 + ρ * X.2)) (ρ * X.1) := by
    rw [deriv_div_const, deriv_sub_const]
    have := deriv_comp_mul_left (f := fun x => ψ (x, 1 + ρ * X.2)) (c := ρ) (x := X.1)
    simp only [smul_eq_mul] at this
    rw [this]; field_simp
  have h2 : deriv (fun r => (ψ (ρ * X.1, 1 + ρ * r) - ψe) / ρ) X.2 =
      deriv (fun r => ψ (ρ * X.1, r)) (1 + ρ * X.2) := by
    rw [deriv_div_const, deriv_sub_const]
    have := deriv_comp_mul_left (f := fun r => ψ (ρ * X.1, 1 + r)) (c := ρ) (x := X.2)
    simp only [smul_eq_mul] at this
    rw [this, deriv_comp_const_add (f := fun r => ψ (ρ * X.1, r))]
    field_simp
  rw [h1, h2]

/-- The rescaled point of the sheet parameter `s` at scale `ρ`. -/
def rescSheet (F : Flow) (ρ s : ℝ) : ℝ × ℝ :=
  (ρ⁻¹ * (F.sheet s).1, ρ⁻¹ * ((F.sheet s).2 - 1))

theorem rescPt_rescSheet {ρ : ℝ} (hρ : ρ ≠ 0) (s ε : ℝ) :
    rescPt ρ (rescSheet F ρ s + ε • F.normal s) = F.sheet s + (ρ * ε) • F.normal s := by
  simp only [rescPt, rescSheet, Prod.fst_add, Prod.snd_add]
  ext
  · simp; field_simp
  · simp; field_simp; ring

theorem tendsto_mul_nhdsGT {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ => ρ * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ε : ℝ => ρ * ε) (𝓝 0) (𝓝 (ρ * 0)) := (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hρ hε

theorem tendsto_mul_nhdsLT {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ => ρ * ε) (𝓝[<] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ε : ℝ => ρ * ε) (𝓝 0) (𝓝 (ρ * 0)) := (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_neg_of_pos_of_neg hρ hε

/-- **The jump at every scale.**  At the rescaled sheet point of parameter `s`, the
one-sided limits of `|∇Ψ_ρ|²` along the normal exist and differ by `(8/9) r²`, `r` the
distance of the sheet point from the axis. -/
theorem rescaled_sheet_jump (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : 0 < s)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    ∃ Gp Gm : ℝ,
      Tendsto (fun ε : ℝ => psiGradSq (rescPsi ψ ψe ρ) (rescSheet F ρ s + ε • F.normal s))
        (𝓝[>] 0) (𝓝 Gp) ∧
      Tendsto (fun ε : ℝ => psiGradSq (rescPsi ψ ψe ρ) (rescSheet F ρ s + ε • F.normal s))
        (𝓝[<] 0) (𝓝 Gm) ∧
      Gp - Gm = 8 / 9 * (F.sheet s).2 ^ 2 := by
  obtain ⟨Gp, Gm, hp, hm, hj⟩ := sheet_jump_psi h hψ hs hplus hminus
  have e : ∀ ε : ℝ, psiGradSq (rescPsi ψ ψe ρ) (rescSheet F ρ s + ε • F.normal s) =
      (fun ε => psiGradSq ψ (F.sheet s + ε • F.normal s)) (ρ * ε) := by
    intro ε
    rw [psiGradSq_rescPsi hρ.ne', rescPt_rescSheet hρ.ne']
  refine ⟨Gp, Gm, ?_, ?_, hj⟩
  · simp only [e]; exact hp.comp (tendsto_mul_nhdsGT hρ)
  · simp only [e]; exact hm.comp (tendsto_mul_nhdsLT hρ)

/-- **The jump survives in the limit, if the one-sided gradients converge.**  Let rescaled
sheet points `rescSheet F ρₙ sₙ` converge to `X₀` as `ρₙ → 0`, and let the one-sided
values `Gₙ^±` of `|∇Ψₙ|²` there converge to `G^±`.  Then `G⁺ - G⁻ = 8/9`. -/
theorem blowUp_jump_of_convergence (h : IsBetzFlow F) (hψ : IsStreamFunction F ψ ψe)
    (hplus : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hminus : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0))
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {X₀ : ℝ × ℝ}
    (hX : Tendsto (fun n => rescSheet F (ρ n) (s n)) atTop (𝓝 X₀))
    {Gp Gm : ℕ → ℝ} {Gp₀ Gm₀ : ℝ}
    (hGp : ∀ n, Tendsto (fun ε : ℝ =>
      psiGradSq (rescPsi ψ ψe (ρ n)) (rescSheet F (ρ n) (s n) + ε • F.normal (s n)))
      (𝓝[>] 0) (𝓝 (Gp n)))
    (hGm : ∀ n, Tendsto (fun ε : ℝ =>
      psiGradSq (rescPsi ψ ψe (ρ n)) (rescSheet F (ρ n) (s n) + ε • F.normal (s n)))
      (𝓝[<] 0) (𝓝 (Gm n)))
    (hGp₀ : Tendsto Gp atTop (𝓝 Gp₀)) (hGm₀ : Tendsto Gm atTop (𝓝 Gm₀)) :
    Gp₀ - Gm₀ = 8 / 9 := by
  -- at each scale the jump is `(8/9) r²`
  have hjump : ∀ n, Gp n - Gm n = 8 / 9 * (F.sheet (s n)).2 ^ 2 := by
    intro n
    obtain ⟨Gp', Gm', hp', hm', hj'⟩ :=
      rescaled_sheet_jump h hψ (hρ n) (hs n) (hplus _ (hs n)) (hminus _ (hs n))
    rw [tendsto_nhds_unique (hGp n) hp', tendsto_nhds_unique (hGm n) hm', hj']
  -- the sheet points tend to the edge, so `r → 1`
  have hr : Tendsto (fun n => (F.sheet (s n)).2) atTop (𝓝 1) := by
    have e : ∀ n, (F.sheet (s n)).2 = 1 + ρ n * (rescSheet F (ρ n) (s n)).2 := by
      intro n; simp only [rescSheet]; field_simp [(hρ n).ne']; ring
    have h2 : Tendsto (fun n => (rescSheet F (ρ n) (s n)).2) atTop (𝓝 X₀.2) :=
      (continuous_snd.tendsto X₀).comp hX
    have h3 := (hρ0.mul h2).const_add 1
    simp only [zero_mul, add_zero] at h3
    exact h3.congr fun n => (e n).symm
  have hlim1 : Tendsto (fun n => Gp n - Gm n) atTop (𝓝 (Gp₀ - Gm₀)) := hGp₀.sub hGm₀
  have hlim2 : Tendsto (fun n => Gp n - Gm n) atTop (𝓝 (8 / 9 * 1 ^ 2)) := by
    have := (hr.pow 2).const_mul (8 / 9 : ℝ)
    exact this.congr fun n => (hjump n).symm
  have := tendsto_nhds_unique hlim1 hlim2
  simpa using this

end

end BADE
