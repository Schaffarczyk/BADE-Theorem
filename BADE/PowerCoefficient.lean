/-
  BADE – the power coefficient of the uniformly loaded disc
  =========================================================

  Statement of the paper:  "For uniform load, c_P = 4 |b| Ψ_e; it is fixed by the
  flux through the disc alone."

  Units: density 1, free stream 1, disc radius 1.  A pressure drop `dp(r)` across
  the disc extracts the power  P = ∫_disc dp · u dA = 2π ∫₀¹ dp(r) u r dr,  and
  c_P = P / (½ · 1³ · π · 1²) = 4 ∫₀¹ dp(r) r u dr.

  As in `StreamTube.disc_flux`, the disc is approached through the sections
  `x → 0⁻`, `0 ≤ r ≤ 1`.

  Proved here (no `sorry`):

  1. `cPSection_uniform`   for a uniform drop `dp ≡ b` the integral factorises:
                           c_P(x) = 4 b ∫₀¹ r u dr.
  2. `cP_uniform`          c_P = 4 b ψ_e  (limit `x → 0⁻`), for every flow with a
                           stream function whose value on the sheet is ψ_e.
  3. `cP_indep_of_sheet`   two flows with different sheets but the same ψ_e have
                           the same c_P.
  4. `cP_betz`, `cP_betz_value`   b = 4/9:  c_P = (16/9) ψ_e, and c_P = 16/27
                           when the mean disc velocity is 2 ψ_e = 2/3.
  5. `BadeCp`, `BadeCp_betz`      the two statements above as one theorem.

  What this does and does not say.  The sheet enters c_P only through the one
  number ψ_e.  It does not say that ψ_e is independent of the sheet: ψ_e is fixed
  by the whole flow.  For a non-uniform load the factorisation 1 fails and c_P
  depends on the velocity profile on the disc.

  Hypotheses as in `StreamTube.lean`: existence of the stream function
  (`IsStreamFunction`) and regularity of the sections close to the disc
  (`DiscSectionsRegular`).
-/
import Mathlib
import BADE.StreamTube

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-- Power coefficient of the pressure drop `dp(r)` evaluated with the velocity on
the section `x = const`, `0 ≤ r ≤ 1`:  `4 ∫₀¹ dp(r) · r u(x, r) dr`. -/
def cPSection (F : Flow) (dp : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * ∫ r in (0 : ℝ)..1, dp r * (r * F.u (x, r))

/-- The sections `x = const < 0`, `0 ≤ r ≤ 1` close to the disc meet the sheet at most
in a countable set, and `r u` is integrable on them.  (Hypothesis of
`IsStreamFunction.disc_flux`.) -/
def DiscSectionsRegular (F : Flow) : Prop :=
  ∀ᶠ x in 𝓝[<] (0 : ℝ), ∃ S : Set ℝ, S.Countable ∧
    (∀ r ∈ Ioo (0 : ℝ) 1 \ S, (x, r) ∈ F.region) ∧
    IntervalIntegrable (fun r => r * F.u (x, r)) volume 0 1

/-- **Uniform load factorises.**  `c_P(x) = 4 b ∫₀¹ r u dr`. -/
theorem cPSection_uniform (F : Flow) (b x : ℝ) :
    cPSection F (fun _ => b) x = 4 * b * ∫ r in (0 : ℝ)..1, r * F.u (x, r) := by
  rw [cPSection, intervalIntegral.integral_const_mul]
  ring

/-- **`c_P = 4 b ψ_e` for uniform load.** -/
theorem cP_uniform {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (hψ : IsStreamFunction F ψ ψe)
    (h : IsBetzFlow F) (b : ℝ)
    (hgood : DiscSectionsRegular F) :
    Tendsto (cPSection F (fun _ => b)) (𝓝[<] 0) (𝓝 (4 * b * ψe)) := by
  have h1 := (hψ.disc_flux h hgood).const_mul (4 * b)
  refine h1.congr fun x => ?_
  rw [cPSection_uniform]

/-- **Independence of the sheet.**  Two flows (different velocity fields, different
sheets) with the same flux `ψ_e` through the disc have the same power coefficient
under the same uniform load. -/
theorem cP_indep_of_sheet {F₁ F₂ : Flow} {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {ψe : ℝ}
    (hψ₁ : IsStreamFunction F₁ ψ₁ ψe) (hψ₂ : IsStreamFunction F₂ ψ₂ ψe)
    (h₁ : IsBetzFlow F₁) (h₂ : IsBetzFlow F₂) (b : ℝ)
    (hgood₁ : DiscSectionsRegular F₁)
    (hgood₂ : DiscSectionsRegular F₂) :
    ∃ cP : ℝ, Tendsto (cPSection F₁ (fun _ => b)) (𝓝[<] 0) (𝓝 cP) ∧
      Tendsto (cPSection F₂ (fun _ => b)) (𝓝[<] 0) (𝓝 cP) :=
  ⟨4 * b * ψe, cP_uniform hψ₁ h₁ b hgood₁, cP_uniform hψ₂ h₂ b hgood₂⟩

/-- **Betz load.**  `c_P = (16/9) ψ_e`. -/
theorem cP_betz {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (hψ : IsStreamFunction F ψ ψe)
    (h : IsBetzFlow F)
    (hgood : DiscSectionsRegular F) :
    Tendsto (cPSection F (fun _ => (4 / 9 : ℝ))) (𝓝[<] 0) (𝓝 (16 / 9 * ψe)) := by
  have := cP_uniform hψ h (4 / 9) hgood
  convert this using 2
  ring

/-- **The Betz value.**  If the mean axial velocity through the disc is
`2 ψ_e = 2/3` (conclusion of `betz_far_wake_of_flow`), then `c_P = 16/27`. -/
theorem cP_betz_value {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (hψ : IsStreamFunction F ψ ψe)
    (h : IsBetzFlow F) (hud : 2 * ψe = 2 / 3)
    (hgood : DiscSectionsRegular F) :
    Tendsto (cPSection F (fun _ => (4 / 9 : ℝ))) (𝓝[<] 0) (𝓝 (16 / 27)) := by
  have := cP_betz hψ h hgood
  convert this using 2
  linarith

/-- **BadeCp – the power coefficient of the uniformly loaded actuator disc.**

For a uniform pressure drop `b` across the disc, `c_P = 4 b ψ_e`, where `ψ_e` is the
value of the Stokes stream function on the vortex sheet, i.e. the flux through the
disc divided by `2π`.  The shape and position of the sheet enter `c_P` only through
this one number: every other flow `F'` with a stream function taking the same value
`ψ_e` on its own sheet has the same power coefficient.

Hypotheses: a stream function exists (`IsStreamFunction`), and the sections close to
the disc are regular (`DiscSectionsRegular`).  Of `IsBetzFlow` only the facts that
the sheet starts at the edge and lies in the half plane are used, so `b` need not be
the Betz value. -/
theorem BadeCp {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (hψ : IsStreamFunction F ψ ψe)
    (h : IsBetzFlow F) (hgood : DiscSectionsRegular F) (b : ℝ) :
    Tendsto (cPSection F (fun _ => b)) (𝓝[<] 0) (𝓝 (4 * b * ψe)) ∧
    ∀ (F' : Flow) (ψ' : ℝ × ℝ → ℝ), IsStreamFunction F' ψ' ψe → IsBetzFlow F' →
      DiscSectionsRegular F' →
      Tendsto (cPSection F' (fun _ => b)) (𝓝[<] 0) (𝓝 (4 * b * ψe)) :=
  ⟨cP_uniform hψ h b hgood, fun _ _ hψ' h' hgood' => cP_uniform hψ' h' b hgood'⟩

/-- **BadeCp at the Betz load.**  `c_P = 16/27` when the mean axial velocity through
the disc is `2 ψ_e = 2/3`. -/
theorem BadeCp_betz {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (hψ : IsStreamFunction F ψ ψe)
    (h : IsBetzFlow F) (hgood : DiscSectionsRegular F) (hud : 2 * ψe = 2 / 3) :
    Tendsto (cPSection F (fun _ => (4 / 9 : ℝ))) (𝓝[<] 0) (𝓝 (16 / 27)) :=
  cP_betz_value hψ h hud hgood

end

end BADE
