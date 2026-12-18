import New.Period.Display.CanonicalSubgroup
import New.Period.Display.Spreading

/-!
# Frobenius divided by an isogeny modulo `p`

If an isogeny `A → A'` of abelian varieties over `𝔽̄_p` is given, Frobenius divided by it is a
quasi-isogeny `A' → A^(p)`. This file proves the analogue for a Shimura variety, with no moduli
interpretation. The setting is that of `Display.Points`: `p` is a large split prime of good
reduction, `W = W(𝔽̄_p)`, and a *framed Witt point* `t` is a `W`-point of the integral model with a
level structure and a basis of its isocrystal. An isogeny (`IsIsogenous`) is a *symmetry* of the
tower, a Hecke map times a deck transformation, that carries one such point to another, with their
bases, after parallel transport of each to a given Hodge filtration; it *lifts* at this filtration.
`J` is the ideal that a `(p - 2)`-th root of `p` generates in the integers of `ℂ_p`. Its divided
powers are topologically nilpotent, and it is the range of parallel transport.

Let an isogeny from `t` to `t'` lift at a filtration very near that of `t'` (`IsIsogenousNear`).
Then `t'` is isogenous to the image of `t` under Frobenius, at a filtration that depends on `t'`
only through its lattice (`IsIsogenousNear.exists_isIsogenous_frobenius`).
For a translation along a line
between these two lattices (`MinusculeChevalleyLattice.Line`) makes the filtration nearly ordinary,
so that Frobenius lifts there (`Display.CanonicalSubgroup`). This imitates the Eichler–Shimura
congruence relation. `Display.IsogenyClass` deduces that the lattice determines `t'` modulo `p`.
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice Chart.FrobeniusStructure
  NilpotentDividedPowers
open WittVector (isFrobeniusLift_frobenius)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {ψ : T.Symmetry}

local notation "ω" => PadicPlace.ofWitt v
local notation "𝔠" => PadicPlace.toComplexGL v
local notation "J" => PadicPlace.dividedPowerIdeal v
local notation "ϖ" => PadicPlace.dividedPowerRoot v
local notation "μ" => e.hodge.cocharacterAtPrime p e.hodge.μ
local notation "exp" Z:max =>
  GeneralLinearGroup.rationalize (MinusculeChevalleyLattice.translation e.hodge Z)

variable (e) in
/-- The symmetry that lifts Frobenius lies in the isogeny group: it is a Frobenius element of a
Gauss place, so its component at `p` fixes the compact factors. -/
theorem frobeniusStep_mem_isogenyGroup : e.frobeniusStep ∈ e.isogenyGroup :=
  have ⟨_, lift⟩ := e.isFrobeniusStep.exists_isCanonicalLift
  Subgroup.mem_sup_right lift.mem_fixingCompact

namespace FramedWittPoint

variable {t t' : e.FramedWittPoint}

/-- **Frobenius lifts where the Hasse invariant is nearly a unit.** Let `z` be a deformation of `t`.
A display of `z` is a matrix `g μ(p)`, with `g` integral, such that for a basis `u` adapted to `z`
the basis `u g μ(p)` is adapted modulo `p` to the image of `t` under Frobenius. If `p` never divides
the cube of the Hasse invariant of `g`, the Hecke map `frobeniusStep`, the analogue of the quotient
by the canonical subgroup, carries `z` to a deformation of the image of `t`. -/
theorem isIsogenous_frobenius {z} (moved : t.IsParallelTransport z)
    (hasse : ∀ u (g : GL _ v.ring), t.c.bundle.IsStandardIn z u ⊥ →
      t.c.bundle.IsStandardIn (t.frobenius.y.map ω) (u * (g.rationalize * μ)) →
        ¬↑p ∣ e.hodge.hasseInvariant g.1 ^ 3) :
    t.IsIsogenous t.frobenius e.frobeniusStep (z.flag e.hodge) := by
  -- The image of `z` is a parallel transport modulo `p` of the image of `t`.
  have twist : t.c.bundle.IsParallelTransport t.frobenius.y (t.c.frobeniusStructure.image t.y) :=
    (isParallelTransport_isocrystal isFrobeniusLift_frobenius t.y).symm
  have image : t.c.bundle.IsParallelTransport (t.frobenius.y.map ω)
      (t.c.frobeniusStructure.image z) :=
    (twist.map ω).trans (by simpa using isParallelTransport_image moved)
  -- Up to a change of basis `g`, the point `z` is a value `θ` of the Taylor family `y`, with a
  -- display `d μ(p)`.
  obtain ⟨θ, -, -, value : θ.comp (t.c.bundle.taylor t.y.x) = z.x⟩ :=
    t.c.bundle.exists_comp_taylor_eq moved.eqModIdeal
  obtain ⟨k, family⟩ := Chart.exists_isStandardIn_taylor t.y.x
  set y : Framed m t.c.ring _ := ⟨t.c.bundle.taylor t.y.x, k⟩
  obtain ⟨g, rfl⟩ : ∃ g : GL (Fin m) ℂ, z = g • y.map θ :=
    ⟨z.h * (y.map θ).h⁻¹, Framed.ext value.symm (by simp)⟩
  have hφ := MvPowerSeries.isFrobeniusLift_frobenius (σ := Fin D.dim)
    (isFrobeniusLift_frobenius (p := p) (k := v.Residue))
  obtain ⟨d, hd, display⟩ := (isDisplay_isocrystal (Fr := t.c.frobeniusStructure) hφ
    (family.mono bot_le)).exists_mem_autGroup (isocrystal_mem_autGroup hφ (family.mono bot_le))
  have frame : t.c.bundle.IsStandardIn (t.c.frobeniusStructure.image y) (d.rationalize * μ) := by
    simpa [← display] using isStandardIn_image hφ (family.mono bot_le)
  -- At `θ` this is a display of `z` in the basis `g`.
  have cube : ¬↑p ∣ θ (e.hodge.hasseInvariant d.1) ^ 3 :=
    map_hasseInvariant θ d.1 ▸ hasse g (d.map θ)
      (by simpa using (family.map (π := θ) bot_le).smul g)
      (.of_isParallelTransport
        (by simpa using (frame.map θ.span_natCast_le_comap).smul g) image.symm)
  -- The family is generic modulo `p`. So `frobeniusStep` lifts Frobenius at `z`.
  obtain ⟨w, parallel, link : t.c.IsHeckeTranslate t.c e.frobeniusStep (y.map θ) w⟩ :=
    Chart.exists_isHeckeTranslate_frobeniusStep (Chart.isGenericIdeal_comap_taylor t.y.x)
      family.flag_eq hd frame cube
  exact {
    mem := e.frobeniusStep_mem_isogenyGroup
    a_eq := by simp [frobenius, e.away_frobeniusStep]
    matrix_eq := t.matrix_frobenius
    lifts := ⟨_, g • w, moved, (image.mono span_le).trans (by simpa using parallel.smul),
      rfl, link.smul g⟩ }

/-- **An isogeny can be divided by Frobenius after a small deformation.** Let `t₁` be the image of
`t` under Frobenius, and `Λ` a family of filtrations ending at that of `t₁`, given from its start by
the bases `a exp (τ Z)` with the parameter `τ` (`MinusculeChevalleyLattice.Line`). Let `a` give the
lattice of `t'` and its Hodge filtration modulo `p` (`start`). Let `ϖ ^ (p - 2) = p`, write `π` for
`ϖ ^ (p - 4) = p / ϖ ^ 2`, and let `U` be an integral tangent vector. If `ψ` is an isogeny from `t`
to `t'` that lifts at the filtration of the basis `a exp (π U)` (`IsIsogenous`), then some isogeny
from `t₁` to `t'` lifts at that of `a exp (ϖ ^ 2 Z) exp (π U)`, the step `τ = ϖ ^ 2` further on. -/
theorem IsIsogenous.exists_frobenius_of_line {h} (Λ : e.hodge.Line h t.frobenius.f)
    (start : t'.c.bundle.IsStandardIn t'.y Λ.start.a) {U : Fin D.dim → v.ring}
    (isogeny : t.IsIsogenous t' ψ ↑(𝔠 Λ.start.a * exp (ϖ ^ (p - 4) • U))) :
    ∃ χ, t.frobenius.IsIsogenous t' χ ↑(Λ.start.frame ω (ϖ ^ 2) * exp (ϖ ^ (p - 4) • U)) := by
  -- Let `τ = ϖ ^ 2`. The direction `Z` of the line is integral for both lattices. So the isogeny
  -- follows the translation `a exp (τ Z) a⁻¹`.
  obtain ⟨ε, hε, deep : ϖ ^ (p - 4) = ϖ ^ 2 * (ϖ ^ 2 * ε), prime : ϖ ^ 2 * ϖ ^ (p - 4) = p,
    large : ¬(p : v.ring) ∣ (ϖ ^ 2) ^ (12 * D.dim)⟩ := e.exists_dividedPowerRoot_pow_eq
  have hτ : ϖ ^ 2 ∈ J := (J).pow_mem_of_mem v.dividedPowerRoot_mem 2 two_pos
  set τ := ϖ ^ 2
  have witt := e.isLargeCharacteristic_witt
  have source : t'.IsAdapted (𝔠 Λ.start.a) := start.map (ω).span_natCast_le_comap
  have near : e.hodge.IsDisplay p v.Witt (t.f⁻¹ * Λ.stop.a) := by
    simpa [frobenius, mul_assoc] using t.isHodgeFrame.isDisplay.mul_parahoric witt Λ.stop.near
  obtain ⟨Y, integral : (t.f⁻¹ * Λ.start.a).1 *ᵥ algebraMap _ _ ∘ e.hodge.tangentVector Λ.start.Z =
    algebraMap v.Witt _ ∘ Y⟩ := Λ.integral near
  have vector : ((𝔠 t.f)⁻¹ * 𝔠 Λ.start.a).1 *ᵥ
      algebraMap _ ℂ ∘ e.hodge.tangentVector (τ • ω ∘ Λ.start.Z) =
      algebraMap _ ℂ ∘ (τ • ω ∘ Y) := by
    simpa only [map_mul, map_inv] using map_mulVec_tangentVector_smul integral ω τ
  have small {ι : Type} (X : ι → v.ring) (i) : (τ • X) i ∈ J := (J).mul_mem_right _ hτ
  have spread : t.IsIsogenous t' ψ ↑(Λ.start.frame ω τ * exp (ϖ ^ (p - 4) • U)) := by
    simpa [mul_assoc] using
      (isogeny.symm.smul_of_mulVec_eq source t.isAdapted (small _) (small _) vector 1).symm
  -- The deformation `z` of `t` with the new filtration is nearly ordinary, so Frobenius lifts
  -- there. Compose.
  obtain ⟨z, -, moved : t.IsParallelTransport z, -,
    flag : z.flag e.hodge = ↑(Λ.start.frame ω τ * exp (ϖ ^ (p - 4) • U)), -⟩ := spread.lifts
  have display : e.hodge.IsDisplay p v.Witt (Λ.start.a⁻¹ * t.matrix * v.frobeniusGL Λ.start.a) :=
    isogeny.matrix_eq ▸ isDisplay_isocrystal isFrobeniusLift_frobenius start
  have stop : t.c.bundle.IsStandardIn t.frobenius.y Λ.stop.a := by
    simpa using! t.frobenius.isStandardIn.mul Λ.stop.near
  have ordinary (u) (g : GL _ v.ring) (exact : t.c.bundle.IsStandardIn z u ⊥)
      (image : t.c.bundle.IsStandardIn (t.frobenius.y.map ω) (u * (g.rationalize * μ))) :
      ¬↑p ∣ e.hodge.hasseInvariant g.1 ^ 3 := by
    -- Up to a parahoric factor, which keeps the bound, the display is the matrix `g' μ(p)` of the
    -- basis `a'` at the end of the line.
    let a' := 𝔠 Λ.stop.a
    have factor : (u * (g.rationalize * μ))⁻¹ * a' ∈ e.hodge.parahoric (.span {(p : v.ring)}) :=
      (stop.map (ω).span_natCast_le_comap).inv_mul_mem_iff.2 image
    obtain ⟨g', eq, multiple⟩ := exists_mul_parahoric_eq (u := g) (witt.map ω) factor
    replace eq : u⁻¹ * a' = g'.rationalize * μ := by simpa [mul_assoc] using eq
    replace multiple : ↑p ∣ e.hodge.hasseInvariant g.1 ^ 3 → ↑p ∣ e.hodge.hasseInvariant g'.1 ^ 3 :=
      multiple 3
    -- Translated back along the line, the basis `u` is adapted to `t` modulo `J`. This bounds the
    -- Hasse invariant by a power of `τ` that is far from `p`.
    have back : t.IsAdapted (𝔠 Λ.start.a * (Λ.start.frame ω τ)⁻¹ * u) := by
      simpa [translation_neg, mul_assoc] using isStandardIn_conj_mul (F := ℂ) t.isAdapted
        (moved.isAdapted exact) (mem_autGroup source) (small _) vector (.id _) (-1)
    have same : (u : e.hodge.Flag ℂ) = ↑(Λ.start.frame ω τ * exp (ϖ ^ (p - 4) • U)) :=
      exact.flag_eq.symm.trans flag
    have bound : e.hodge.hasseInvariant g'.1 ∣ τ ^ (4 * D.dim) :=
      Λ.hasseInvariant_dvd_pow witt display prime deep ((J).mul_mem_left τ hε)
        (t.isAdapted.inv_mul_mem_iff.2 back) same eq
    have cube : e.hodge.hasseInvariant g'.1 ^ 3 ∣ τ ^ (12 * D.dim) :=
      (pow_dvd_pow_of_dvd bound 3).trans (Eq.dvd (by ring))
    exact fun dvd ↦ large ((multiple dvd).trans cube)
  have step : t.IsIsogenous t.frobenius e.frobeniusStep (z.flag e.hodge) :=
    isIsogenous_frobenius moved ordinary
  rw [flag] at step
  obtain ⟨ι, -, composite⟩ := step.symm.exists_trans spread
  exact ⟨_, composite⟩

/-- A frame that is standard for `t` modulo `p` is adapted to it modulo the divisor of `p` that
`IsIsogenousNear` reads. -/
theorem isAdapted_pow {f} (hf : t.c.bundle.IsStandardIn t.y f) :
    t.IsAdapted (𝔠 f) (.span {ϖ ^ (p - 4)}) :=
  hf.map (by simpa using v.natCast_mem_span_dividedPowerRoot_pow)

namespace IsIsogenousNear

theorem matrix_eq : t.IsIsogenousNear t' → t'.matrix = t.matrix :=
  fun ⟨_, _, _, isogeny⟩ ↦ isogeny.matrix_eq

variable (near : t.IsIsogenousNear t')
include near

/-- If `t` is isogenous to `t'` at a filtration near that of `t'` (`IsIsogenousNear`), a line leads
from `t'` to the image of `t` under Frobenius, since the three points have one isocrystal. -/
theorem nonempty_line : Nonempty (e.hodge.Line t'.f t.frobenius.f) :=
  MinusculeChevalleyLattice.nonempty_line e.isLargeCharacteristic_witt e.noncompact
    (near.matrix_eq ▸ t'.isHodgeFrame) (t.matrix_frobenius ▸ t.frobenius.isHodgeFrame)

/-- **Frobenius factors through each isogeny that lifts near its target**, in this form. Let
`ϖ ^ (p - 2) = p` and `π = ϖ ^ (p - 4) = p / ϖ ^ 2`. Let an isogeny from `t` to `t'` lift at a
filtration congruent to that of `t'` modulo `π` (`IsIsogenousNear`), let `t₁` be the image of `t`
under Frobenius, and let the basis `h` give the lattice of `t'` and its Hodge filtration modulo `p`.
Let `Λ` be a family of filtrations from that of `h` to that of `t₁`
(`MinusculeChevalleyLattice.Line`). Then some isogeny from `t₁` to `t'` lifts (`IsIsogenous`) at the
member with the parameter `π` counted from the end at `t₁` (`Λ.stop`), which is congruent to the
filtration of `t₁` modulo `π`. -/
theorem exists_isIsogenous_frobenius {h} (Λ : e.hodge.Line h t.frobenius.f)
    (base : t'.c.bundle.IsStandardIn t'.y h) :
    ∃ χ, t.frobenius.IsIsogenous t' χ (Λ.stop.frame ω (ϖ ^ (p - 4)) : GL _ ℂ) := by
  -- Let `g` be the frame of this filtration.
  let π := ϖ ^ (p - 4)
  obtain ⟨ε, hε, deep : π = ϖ ^ 2 * (ϖ ^ 2 * ε), prime : ϖ ^ 2 * π = p, -⟩ :=
    e.exists_dividedPowerRoot_pow_eq
  have hτ : ϖ ^ 2 ∈ J := (J).pow_mem_of_mem v.dividedPowerRoot_mem 2 two_pos
  have hπ : π ∈ J := deep ▸ (J).mul_mem_right _ hτ
  have witt := e.isLargeCharacteristic_witt
  let g : GL _ ℂ := Λ.stop.frame ω π
  have target : t.frobenius.IsAdapted g :=
    t.frobenius.isStandardIn.halfLine Λ.stop ω (natCast_mem p J) hπ
  -- The given isogeny lifts at some `a exp (π U)`. So one from `t₁` lifts at its translate.
  obtain ⟨ψ, f, hf : t'.IsAdapted f (.span {π}), isogeny : t.IsIsogenous t' ψ f⟩ := near
  have start : t'.c.bundle.IsStandardIn t'.y Λ.start.a := by simpa using base.mul Λ.start.near
  obtain ⟨U, eq : (f : e.hodge.Flag ℂ) = ↑(𝔠 Λ.start.a * exp (π • U))⟩ :=
    Flag.exists_eq_mul_translation_smul (witt.map ω) (IsAdicComplete.le_jacobson J hπ)
      ((isAdapted_pow start).inv_mul_mem_iff.2 hf)
  rw [eq] at isogeny
  let g' : GL _ ℂ := Λ.start.frame ω (ϖ ^ 2)
  have source : t'.IsAdapted g' := base.halfLine Λ.start ω (natCast_mem p J) hτ
  obtain ⟨χ, quotient : t.frobenius.IsIsogenous t' χ ↑(g' * exp (π • U))⟩ :=
    isogeny.exists_frobenius_of_line Λ start
  -- This filtration is some `g exp V`, and `V` lies in `J` in both bases `g` and `g'`.
  obtain ⟨V, hV, -, same : (↑(g' * exp (π • U)) : e.hodge.Flag ℂ) = ↑(g * exp V)⟩ :=
    quotient.exists_eq_mul_translation target
  obtain ⟨y, hy, vector : (g'⁻¹ * g).1 *ᵥ _ ∘ e.hodge.tangentVector V = _ ∘ y⟩ :=
    Λ.exists_mem_dividedPowerIdeal_mulVec_eq witt prime deep hε same
  -- So the isogeny follows the flow of `V` back from `g exp V` to `g`.
  rw [same] at quotient
  exact ⟨χ, quotient.of_mul_translation target source hV hy vector⟩

/-- If an isogeny from `t` to `t'` lifts at a filtration near that of its target
(`IsIsogenousNear`), then so does one from `t'` to the image of `t` under Frobenius, and one from
this image to `t'`. -/
theorem frobenius : t'.IsIsogenousNear t.frobenius ∧ t.frobenius.IsIsogenousNear t' := by
  obtain ⟨Λ⟩ := near.nonempty_line
  obtain ⟨χ, onLine⟩ := near.exists_isIsogenous_frobenius Λ t'.isStandardIn
  obtain ⟨ε, -, deep, prime, -⟩ := e.exists_dividedPowerRoot_pow_eq
  constructor
  · -- The filtration on the line is near that of the image of `t`.
    exact ⟨_, _, t.frobenius.isStandardIn.halfLine Λ.stop ω
      v.natCast_mem_span_dividedPowerRoot_pow (Ideal.mem_span_singleton_self _), onLine.symm⟩
  · -- The isogeny follows the line to a filtration near that of `t'`.
    exact onLine.isIsogenousNear_of_line Λ t'.isStandardIn t.frobenius.isStandardIn prime
      ((J).pow_mem_of_mem v.dividedPowerRoot_mem 2 two_pos) ⟨_, deep⟩

end IsIsogenousNear

end FramedWittPoint

end HermitianDatum.CongruenceTower.DeRhamPrime
