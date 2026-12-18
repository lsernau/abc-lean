import Lib.Padic.Period.Invariant
import New.Period.Crystalline.Main
import New.Period.Display.Spreading

/-!
# Isogenies from lattices in an isocrystal

This file shows that Dieudonné lattices in the isocrystal of a point modulo `p` come from isogenous
points, as is known for abelian varieties by Dieudonné theory.
`T` is the tower of all congruence covers of a
Shimura variety, `v` an isomorphism `ℂ ≃ ℂ_p`, `p > 15` a large split prime of good reduction
(`DeRhamPrime`), and `W = W(𝔽̄_p)`. A point `t` of the integral model over `W` has an isocrystal
`b σ` and a Dieudonné lattice (`FramedWittPoint`). A *symmetry* `ψ` is a Hecke map times a change of
level structure; it moves a point `ξ` of `T` to `ξ ψ`, and `ψ_p` is its component at `p`.

Main results: a lattice in `b σ` with a basis adapted to its Hodge filtration, at distance `p ^ N`,
is the lattice of a point isogenous to `t` by a `ψ` with `p ^ N ψ_p` and `p ^ N ψ_p⁻¹` integral
(`exists_isIsogenousNear`); an isogeny between points with equal lattices is integral at `p`
(`IsIsogenous.mem_integralGroup`). Deform `t` to a filtration over `W[√p]` congruent modulo `√p` to
those of both lattices, and take `ξ` above it. If `Y` is the basis of the Tate module at `ξ`, in the
crystalline sense of `FlatFrame`, the second lattice gives a Galois stable lattice `Y ψ_p`, so `ξ ψ`
lies over a point congruent modulo `√p` to one over `W`. Read by `Period.Display.IsogenyClass`,
`HodgeTate.AtPrime`.
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice Chart.FrobeniusStructure PadicPlace
  GeneralLinearGroup DeRham AInf
open WittVector (frobenius isFrobeniusLift_frobenius fontaineTheta)

noncomputable section

variable {n m p N : ℕ} [Fact p.Prime] {v : PadicPlace p} {ϖ : v.ring} {τ : v.inertia}
  {b b' f f' : GL (Fin m) v.WittField} {h h' : GL (Fin m) (Rationalization (Cris p v.ring))}
  {Γ : GL (Fin m) (DeRhamPlus p v.ring)}
  {X Y : GL (Fin m) (DeRham p v.ring)} {g : GL (Fin m) ℂ}

/-! Notation. `B` is the crystalline period ring `Cris` of the valuation ring `O` of `v`, `𝔞` its
ideal with divided powers, `𝔪 = (ξ)` the kernel of `θ` on `B_dR⁺`, and `σ` the Frobenius of `W`. The
maps are `ω : W → O`, `ι : A_inf → B`, `J : W → B`, `θ : B → O`, `ϑ : B_dR⁺ → ℂ`, `𝔭 : B → B_dR⁺`
and `𝔡 : B → B_dR`. On matrices, `f⁎h` applies `f ⊗ ℚ` to the entries, `𝔢` and `𝔧` give the images
over `B_dR` of matrices over `B_dR⁺` and `W[1 / p]`, and `𝔰 τ` is the action of inertia. -/

local notation "B" => Cris p (PadicPlace.ring v)
local notation "𝔞" => Cris.dividedPowerIdeal p (PadicPlace.ring v)
local notation "𝔪" => Ideal.span {DeRhamPlus.fontaineXi p (PadicPlace.ring v)}
/-- The inertia group over `W[ϖ]`: the elements of inertia that fix `ϖ`. -/
local notation "𝓘" ϖ:max => MulAction.stabilizer (PadicPlace.inertia v) (Subtype.val ϖ)
local notation "ω" => PadicPlace.ofWitt v
local notation "σ" => WittVector.frobenius (p := p) (R := PadicPlace.Residue v)
local notation "ι" => algebraMap (AInf p (PadicPlace.ring v)) B
local notation "J" => Cris.ofWitt v
local notation "θ" => Cris.theta p (PadicPlace.ring v)
local notation "ϑ" => DeRhamPlus.theta p (PadicPlace.ring v) ℂ
local notation "𝔭" => DeRhamPlus.ofCris p (PadicPlace.ring v)
local notation "𝔡" => DeRham.ofCris p (PadicPlace.ring v)
local notation "𝔢" => GeneralLinearGroup.map (algebraMap _ (DeRham p (PadicPlace.ring v)))
local notation:max f:max "⁎" h:max => GeneralLinearGroup.map (RingHom.rationalize f) h
local notation:max "𝔧" f:max => 𝔡⁎(J⁎f)
local notation:max "𝔰" τ:max Y:max => GeneralLinearGroup.map (DeRham.map p (inertiaHom τ)) Y

/-! ### Period frames of crystals over `W` -/

/-- Let `γ` be an invertible matrix over `W`, and let the matrix `b` over `W[1 / p]` be `φ(γ)` in
the sense of fractions over `B_dR`: `φ(s γ) = φ(s) b` (`IsFrobeniusImage`). If `φ(s)` is a unit of
`B_dR`, then `b = σ(γ)` for the Frobenius `σ` of `W`. -/
theorem DeRham.IsFrobeniusImage.eq_map_frobenius {s : B} {γ : GL (Fin m) v.Witt}
    (h : IsFrobeniusImage s (𝔧 γ.rationalize) (𝔧 b)) (unit : IsUnit (𝔡 (Cris.frobenius p _ s))) :
    σ⁎γ.rationalize = b := by
  -- The numerator is `V = s γ`, so `φ(s) σ(γ) = φ(V) = φ(s) b`. Cancel `φ(s)`, and descend.
  obtain ⟨V, -, value, -, image⟩ := h
  obtain rfl : V = s • γ.1.map J :=
    Matrix.map_injective ofCris_injective (by simpa [Matrix.map_smul'] using! value)
  have cancelled : 𝔧 (σ⁎γ.rationalize) = 𝔧 b := Units.ext <| unit.smul_left_cancel.1 <| by
    simpa [Matrix.map_smul', ← RingHom.coe_comp, frobenius_comp_ofWitt] using! image
  simp only [map_rationalize_map_rationalize J] at cancelled
  exact GeneralLinearGroup.map_injective (RingHom.injective _) cancelled

namespace MinusculeChevalleyLattice

variable [large : Fact (15 < p)] {d : ℕ} {H : MinusculeChevalleyLattice m d}
  (good : H.IsLargeCharacteristic v.Witt) (root : ϖ ^ 2 = p)
include good root

local notation "π" => Cris.fontainePi p (PadicPlace.ring v)
local notation "τ₀" => fontaineTau p (PadicPlace.ring v)

/-- **A fullness theorem of Fontaine–Laffaille type**, for isomorphisms of the Lie algebra of `H`.
Let `p > 15` be large for `H` (`IsLargeCharacteristic`). Let `Y` and `Γ Y` be period frames
(`IsPeriodFrame`: bases of the `ℤ_p`-lattices of Fontaine and Laffaille) of the isocrystals `b σ`
and `b' σ` over `W[1 / p]` with the standard lattice, where `Γ` is an automorphism of the Lie
algebra over `B_dR⁺`. If inertia over `W[√p]` fixes `Γ`, then `Γ` is an automorphism `δ` over `W`,
and `δ b σ(δ)⁻¹ = b'`. -/
theorem IsPeriodFrame.exists_map_eq_of_invariant (hY : H.IsPeriodFrame J⁎b 1 h Y)
    (hY' : H.IsPeriodFrame J⁎b' 1 h' (𝔢 Γ * Y)) (aut : Γ ∈ H.autGroup _)
    (fixed : ∀ τ : 𝓘 ϖ, 𝔰 τ (𝔢 Γ) = 𝔢 Γ) :
    ∃ δ ∈ H.integralAutGroup v.Witt, δ * b * (σ⁎δ)⁻¹ = b' ∧ 𝔭⁎(J⁎δ) = Γ := by
  -- With the denominator `π` we have `φ(Y) = b⁻¹ Y` and `φ(Γ Y) = b'⁻¹ Γ Y`.
  have first : IsFrobeniusImage π Y ((𝔧 b)⁻¹ * Y) := by simpa using hY.isFrobeniusImage
  have second : IsFrobeniusImage π (𝔢 Γ * Y) ((𝔧 b')⁻¹ * (𝔢 Γ * Y)) := by
    simpa using hY'.isFrobeniusImage
  -- So `φ(Γ) = b'⁻¹ Γ b` with the denominator `π ^ 2`: the matrix `V = π ^ 2 Γ` lies over `B`.
  have unit : IsUnit (𝔡 (Cris.frobenius p _ π)) := Cris.isUnit_frobenius_pi
  have quotient : IsFrobeniusImage (π * π) (𝔢 Γ) ((𝔧 b')⁻¹ * 𝔢 Γ * 𝔧 b) := by
    simpa [mul_assoc] using second.mul (first.inv unit)
  have ⟨V, _, (value : V.map 𝔡 = 𝔡 (π * π) • (𝔢 Γ).1), _⟩ := quotient
  -- By Fontaine's theorem the entries of `Γ`, invariant fractions `x / π ^ 2`, lie in `W`.
  have fraction (i j) : 𝔭 (V i j) = 𝔭 π ^ 2 * Γ.1 i j :=
    algebraMap_injective (by simpa [sq] using! congr($value i j))
  have entries (i j) : ∃ z, 𝔭 (J z) = Γ.1 i j := exists_ofWitt_eq (fraction i j) root
    fun τ ↦ algebraMap_injective (by simpa using congr($(fixed τ).1 i j))
  -- So `Γ` is the image of an automorphism `γ` over `W`.
  have injective : Function.Injective J := .of_comp (f := θ) <| by
    simpa only [← RingHom.coe_comp, theta_comp_ofWitt] using v.ofWitt_injective
  obtain ⟨γ, hγ, rfl : (γ.map J).map 𝔭 = Γ⟩ := good.exists_mem_autGroup_map_eq (f := (𝔭).comp J)
    (DeRhamPlus.ofCris_injective.comp injective) aut entries
  -- Then `φ(Γ) = b'⁻¹ Γ b` reads `σ(γ) = b'⁻¹ γ b`.
  have twist : σ⁎γ.rationalize = b'⁻¹ * γ.rationalize * b :=
    IsFrobeniusImage.eq_map_frobenius (by simpa using! quotient) (by simpa using unit)
  exact ⟨γ.rationalize, ⟨γ, hγ, rfl⟩, by rw [twist]; group, by simp⟩

/-- Let `p > 15` be large for `H` (`IsLargeCharacteristic`). An integral automorphism `g` over `ℂ`
that preserves the Hodge filtration modulo `√p` takes it to the same flag as `θ(exp (ad (τ ^ 7 z)))`
(`translation`), for some vector `z` of degree `-1` over `A_inf`. Here `τ = [ε ^ (1 / p)] - 1`
(`fontaineTau`), and `θ(τ) ^ 7` divides `√p` because `14 ≤ p - 1`. -/
theorem exists_flag_eq_map_translation (near : g ∈ H.parahoric (.span {ϖ})) :
    ∃ z : Fin d → AInf p v.ring, (g : H.Flag ℂ) =
      ((H.translation (τ₀ ^ 7 • z)).map (fontaineTheta _ p)).rationalize := by
  -- The filtration is that of some `exp (ϖ Z)`.
  have small : ϖ ∈ Ring.jacobson v.ring := by
    simpa [IsLocalRing.ringJacobson_eq_maximalIdeal, ← root] using
      Fact.out (p := ¬IsUnit (p : v.ring))
  obtain ⟨Z, cell : (g : H.Flag ℂ) = ↑(1 * (H.translation (ϖ • Z)).rationalize)⟩ :=
    Flag.exists_eq_mul_translation_smul (good.map ω) small (mul_mem (inv_mem near) (one_mem _))
  -- The element `θ(τ) ^ 14` divides `θ(τ) ^ (p - 1)`, so `p`. Hence `ϖ Z = θ(τ ^ 7 z)`.
  have dvd : fontaineTheta _ p τ₀ ^ 7 ∣ ϖ := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero, root, ← pow_mul]
    exact (pow_dvd_pow _ (by grind [large.out] : 7 * 2 ≤ p - 1)).trans fontaineTheta_tau_pow_dvd
  have lift (i) : ∃ z, ϖ * Z i = fontaineTheta _ p τ₀ ^ 7 * fontaineTheta _ p z :=
    fontaineTheta_surjective.exists.1 (dvd.mul_right (Z i))
  choose z lifts using lift
  have vector : fontaineTheta _ p ∘ (τ₀ ^ 7 • z) = ϖ • Z := funext (by simp [lifts])
  refine ⟨z, ?_⟩
  rw [map_translation (good.map (WittVector.map v.toTilt)), vector, cell, one_mul]

/-- **Period frames for nearby filtrations.** Let `p > 15` be large for `H`
(`IsLargeCharacteristic`). Let the standard basis span a Dieudonné lattice in the isocrystal `b σ`
and be adapted to its Hodge filtration (`IsHodgeFrame`), and let `g` be an integral automorphism
that preserves the filtration modulo `√p`. Let `h` be an automorphism over `B[1 / p]` such that
`θ(h)` and `g` take the Hodge filtration to the same flag. Then the standard lattice with the
filtration of `h` has a period frame, a basis of its `ℤ_p`-lattice of Fontaine and Laffaille. -/
theorem exists_isPeriodFrame_of_isHodgeFrame (frame : H.IsHodgeFrame v b 1) (aut : h ∈ H.autGroup _)
    (near : g ∈ H.parahoric (.span {ϖ})) (flag : (g : H.Flag ℂ) = (θ⁎h : GL _ ℂ)) :
    ∃ X, H.IsPeriodFrame J⁎b 1 h X := by
  -- The filtration is that of `θ(k)`, for some `k = exp (τ ^ 7 z)`.
  obtain ⟨z, cell⟩ := exists_flag_eq_map_translation good root near
  set k := H.translation (τ₀ ^ 7 • z)
  -- The isocrystal is a display in the identity component, also over `A_inf`.
  let j := WittVector.map (p := p) v.toTilt
  have display : H.IsDisplay p (AInf p v.ring) j⁎b := by simpa using frame.isDisplay.map j
  have inner : b ∈ H.identityComponent _ := by
    simpa using frame.mul_mem.mem_identityComponent
  -- So it has a period frame `X` for the filtration of the image `h'` of `k`.
  let h' : GL _ (Rationalization B) := (k.map ι).rationalize
  obtain ⟨X, hX⟩ : ∃ X, H.IsPeriodFrame J⁎b 1 h' X := by
    simpa only [map_rationalize_map_rationalize] using!
      display.exists_isPeriodFrame (good.map j) bijective_pi_id
        (fun _ ↦ map_mem_identityComponent _ (map_mem_identityComponent _ inner)) z
  -- The bases `h` and `h'` give one filtration under `θ`.
  have same : ((θ⁎h : GL _ ℂ) : H.Flag ℂ) = (θ⁎h' : GL _ ℂ) := by
    rw [← flag, cell]
    exact congrArg _ (ext (by simp [h']))
  have triangular : (𝔭⁎(h⁻¹ * h')).map ϑ ∈ H.triangularMod H.μ ⊥ := by
    simpa only [map_map_theta, map_mul, map_inv] using! QuotientGroup.eq.1 same
  -- So the automorphism `h⁻¹ h'` preserves the filtration modulo `ξ`, which generates `ker θ`.
  have aut' : h' ∈ H.autGroup _ := (H.expAdUnit_mem_autGroup.map _).map _
  have filtered : 𝔭⁎(h⁻¹ * h') ∈ H.parabolic _ H.μ 𝔪 :=
    ⟨H.map_mem_autGroup _ (mul_mem (inv_mem aut) aut'),
      fun i j lt ↦ (DeRhamPlus.ker_theta ℂ).le (triangular i j lt)⟩
  exact ⟨X, hX.of_mem_filtered filtered⟩

end MinusculeChevalleyLattice

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

open PeriodPoint

variable {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] [T.GoodReduction v]
  {e : T.DeRhamPrime v m} {c c' : e.Chart} {ψ κ : T.Symmetry} {ξ : T.Point ℂ}
  {y : Framed m c.ring v.Witt} {y' : Framed m c'.ring v.Witt} {P : c.PeriodPoint v.ring}

local notation "ℂᵥ" => PadicPlace.completeField v
local notation "𝔮" ψ:max =>
  𝔢 (GeneralLinearGroup.map (DeRhamPlus.ofPadic p (PadicPlace.ring v)) (hodgeComponent e ψ))

/-- Let `Y` and `Y ψ_p` be period frames for one isocrystal and one lattice, possibly with different
filtrations, where `ψ` is integral at `p` on the compact factors (`isogenyGroup`). Then `ψ` is
integral at `p` (`integralGroup`). -/
theorem mem_integralGroup_of_isPeriodFrame {b f} (hψ : ψ ∈ e.isogenyGroup)
    (hY : e.hodge.IsPeriodFrame b f h Y) (hY' : e.hodge.IsPeriodFrame b f h' (Y * 𝔮 ψ)) :
    ψ ∈ T.integralGroup p :=
  have := Fact.mk e.lt_prime
  mem_integralGroup_of_hodgeComponent hψ <| padicIntegralGroup_le_generalLinear <|
    hY.mem_padicIntegralGroup_of_mul e.isLargeCharacteristic_hodge
      (e.hodgeComponent_mem_conjClassStabilizer ψ) hY'

/-- **Commensurable lattices.** Let `Y` and `X` be period frames for two lattices of one filtered
isocrystal, and let `p ^ N` times each lattice lie in the other. Then the second lattice has the
period frame `Y ψ_p` for some `ψ` in the isogeny group, and `p ^ N` times the component of `ψ` at
`p` and `p ^ N` times its inverse are integral. -/
theorem exists_isPeriodFrame_mul {b f f'} (hY : e.hodge.IsPeriodFrame b f h Y)
    (hX : e.hodge.IsPeriodFrame b f' h X) (within : (f'⁻¹ * f).IsIntegralUpToPow p N B) :
    ∃ ψ ∈ e.isogenyGroup, (ψ.component p).IsIntegralUpToPow p N ℤ_[p] ∧
      e.hodge.IsPeriodFrame b f' h (Y * 𝔮 ψ) := by
  -- We have `Y = X a`, where `a` lies over `ℚ_p`.
  have := Fact.mk e.lt_prime
  obtain ⟨a, ha, bounded, rfl⟩ := hY.exists_map_ofPadic_eq hX within
  -- Choose `ψ` so that `u = a ψ_p` is integral.
  obtain ⟨ψ, hψ, ⟨u, hu, u_eq : u.rationalize = a * e.hodgeComponent ψ⟩, -⟩ :=
    exists_mul_hodgeComponent_mem ha
  -- Then `ψ_p = a⁻¹ u` has the denominator of `a`, and `Y ψ_p = X u`.
  have den : (e.hodgeComponent ψ).IsIntegralUpToPow p N ℤ_[p] := by
    simpa [u_eq] using bounded.inv.mul u.isIntegralUpToPow_rationalize
  exact ⟨ψ, hψ, isIntegralUpToPow_of_hodgeComponent hψ den,
    by simpa only [map_mul, mul_assoc] using! hX.mul_ofPadic ⟨u, hu, u_eq⟩⟩

/-- The fibre at a point over `W` has a basis that identifies it with the split Lie algebra and its
Hodge filtration (`IsStandardIn`), as the residue field is algebraically closed. -/
theorem exists_isStandardIn_witt (x : c.ring →+* v.Witt) :
    ∃ z : Framed m c.ring v.Witt, z.x = x ∧ c.bundle.IsStandardIn z 1 ⊥ :=
  have ⟨h, standard⟩ := c.bundle.exists_isStandardIn x (WittVector.constantCoeff_surjective p)
    (c.bundle.isSplitBracket_of_isAlgClosed _)
  ⟨⟨x, h⟩, rfl, standard⟩

/-- A point `x` of the integral model that inertia over `W[√p]` fixes is congruent modulo `√p` to a
point over `W`. -/
theorem exists_dvd_sub_ofWitt_sq {x : c.ring →+* v.ring} (root : ϖ ^ 2 = p)
    (fixed : ∀ τ : 𝓘 ϖ, (inertiaHom τ.1).comp x = x) :
    ∃ z : c.ring →+* v.Witt, ∀ a, ↑p ∣ (x a - ω (z a)) ^ 2 := by
  -- The chart is étale over affine space, so the reduction of `x` lifts to a point `z` over `W`.
  obtain ⟨z, lifts⟩ :=
    c.bundle.exists_lift ((IsLocalRing.residue _).comp x) (WittVector.constantCoeff_surjective p)
  refine ⟨z, fun a ↦ ?_⟩
  -- As `W[√p]` has ramification index two, `p` divides the square of a nonunit that its inertia
  -- group fixes.
  have nonunit : v.abs (x a - ω (z a)) < 1 := by
    rw [← residue_eq_residue_iff, residue_ofWitt]
    exact congr($lifts a).symm
  have invariant : (x a - ω (z a)).1 ∈ FixedPoints.subfield (𝓘 ϖ) ℂ :=
    sub_mem (fun τ ↦ congr($(fixed τ) a)) fun τ ↦ τ.1.2.map_ofWitt _
  exact natCast_dvd_pow congr($root) invariant nonunit

variable (ξ y) in
/-- A *flat frame* at a point `ξ` of the tower, relative to a framed point `y` over `W` (a point
with a basis of its rational fibre, `Framed`): a lift to `A_inf` of the point of the chart under
`ξ`, with the period frame that the level structure of `ξ` defines (`IsCrystalline`), and a parallel
transport from `y` to this lift over `Cris`. It expresses the period frame in the isocrystal of `y`.
For an abelian scheme, its matrix compares the Tate module at `ξ` with the Dieudonné module of the
reduction. -/
structure FlatFrame where
  /-- The lift to `A_inf` with a period frame. -/
  P : c.PeriodPoint v.ring
  /-- The change of basis from the frame of `P` to the frame that is transported from `y`. -/
  h : GL (Fin m) (Rationalization B)
  /-- The period frame is that of the level structure of `ξ`. -/
  isCrystalline : P.IsCrystalline (L := ℂᵥ) ξ
  /-- The lift, with its frame multiplied by `h`, is the parallel transport of `y` modulo the ideal
  `𝔞` with divided powers. -/
  isParallelTransport : c.bundle.IsParallelTransport (y.map J) (h • P.y.map ι) 𝔞

namespace FlatFrame

variable (F : FlatFrame ξ y) (F' : FlatFrame (ξ.translate ψ) y')

/-- The lift as a framed point over `Cris`, with the frame transported from `y`. -/
abbrev lift : Framed m c.ring B := F.h • F.P.y.map ι

/-- The point of the chart under `ξ`, with the frame transported from `y`: the image of `F.lift`
under `θ`. -/
abbrev point : Framed m c.ring v.ring := F.lift.map θ

/-- The period frame of `F`, written in the basis of the fibre that is transported from `y`. -/
def matrix : GL (Fin m) (DeRham p v.ring) := 𝔡⁎F.h * F.P.X

theorem point_x : F.point.x = F.P.value := RingHom.ext fun _ ↦ Cris.theta_algebraMap _

/-- The matrix `F.h` gives the lattice and the Hodge filtration of the lift (`IsStandardIn`). -/
theorem isStandardIn_lift : c.bundle.IsStandardIn F.lift F.h ⊥ := by
  simpa using (F.P.isStandardIn_map ι).smul F.h

theorem map_lift : F.lift.map 𝔭 = 𝔭⁎F.h • F.P.toDeRhamPlus := by simp [PeriodPoint.toDeRhamPlus]

theorem map_point : F.point.map v.ring.subtype = (F.lift.map 𝔭).map ϑ := by
  simp only [Framed.map_map F.lift, DeRhamPlus.theta_comp_ofCris]
  rfl

/-- The point of `F` is a parallel transport of `y` modulo a `(p - 2)`-th root of `p`. -/
theorem isParallelTransport_point :
    c.bundle.IsParallelTransport (y.map ω) F.point v.dividedPowerIdeal := by
  have := Fact.mk e.lt_prime
  simpa only [Framed.map_map y, theta_comp_ofWitt] using
    F.isParallelTransport.map_of_le (v.le_comap_dividedPowerIdeal θ)

/-- If the point `x` under `ξ` is congruent to `y` modulo `√p`, there is a flat frame at `ξ`
relative to `y`, whose point is `x`. -/
theorem exists_point_x_eq {x : c.ring →+* v.ring} (under : ξ.IsAbove x)
    (near : ∀ a, ↑p ∣ (x a - ω (y.x a)) ^ 2) : ∃ F : FlatFrame ξ y, F.point.x = x := by
  obtain ⟨P : c.PeriodPoint v.ring, rfl : P.value = x, crystalline⟩ :=
    exists_isCrystalline (L := ℂᵥ) under
  obtain ⟨h, moved⟩ :=
    P.exists_isParallelTransport (y := y.map (WittVector.map v.toTilt)) (by simpa using near)
  exact ⟨⟨P, h, crystalline, by simpa using moved⟩, point_x _⟩

/-- Let `ϖ = √p`, and let the complex frame `g` give the lattice of `y` and its Hodge filtration
modulo `ϖ`. Then some flat frame relative to `y` has a point with exactly the filtration of `g`. -/
theorem exists_isStandardIn_point (root : ϖ ^ 2 = p) [NilpotentDividedPowers p (.span {ϖ})]
    (near : c.bundle.IsStandardIn (y.map ω) g (.span {ϖ})) :
    ∃ (ξ : T.Point ℂ) (F : FlatFrame ξ y), c.bundle.IsStandardIn F.point g ⊥ := by
  -- A transport `w` of `y` has this filtration (Grothendieck–Messing). Take `ξ` over `w`.
  obtain ⟨w, moved : c.bundle.IsParallelTransport (y.map ω) w (.span {ϖ}), exact⟩ :=
    near.exists_isParallelTransport
  obtain ⟨ξ, under : ξ.IsAbove w.x⟩ := c.exists_point_isAbove (v.ring.subtype.comp w.x)
  obtain ⟨F : FlatFrame ξ y, value : F.point.x = w.x⟩ := exists_point_x_eq under fun a ↦
    (v.dvd_iff_natCast_dvd_pow root).1 (Ideal.mem_span_singleton.1 (moved.eqModIdeal a))
  -- Two transports of `y` to one point are equal.
  have le : .span {ϖ} ≤ v.dividedPowerIdeal := v.le_comap_dividedPowerIdeal (.id _)
  obtain rfl : F.point = w :=
    (moved.mono le).unique F.isParallelTransport_point fun i ↦ congr($value _)
  exact ⟨ξ, F, exact⟩

/-- If `ξ` lies over the point `y` itself, there is a flat frame at `ξ` whose lift, over `B_dR⁺`, is
a parallel transport of `y` modulo the kernel of `θ`. -/
theorem exists_isParallelTransport_lift (under : ξ.IsAbove (y.map ω).x) :
    ∃ F : FlatFrame ξ y, c.bundle.IsParallelTransport ((y.map J).map 𝔭) (F.lift.map 𝔭) 𝔪 := by
  obtain ⟨F, value⟩ := exists_point_x_eq (y := y) under (by simp)
  rw [← theta_comp_ofWitt] at value
  exact ⟨F, F.isParallelTransport.map_ofCris value.symm⟩

section

variable {I} (lattice : c.bundle.IsStandardIn y f I)
include lattice

/-- Let `f` be a basis of the lattice of `y` (`IsStandardIn`). The matrix of `F` is a period frame
for the isocrystal of `y`, the lattice of `f`, and the filtration of the lift, given by `F.h`. -/
theorem isPeriodFrame : e.hodge.IsPeriodFrame J⁎(c.frobeniusStructure.isocrystal frobenius y) J⁎f
    F.h F.matrix := by
  -- Apply the statement for points over `A_inf` to the image of `y` under `j : W → A_inf`.
  let j := WittVector.map (p := p) v.toTilt
  have frame : e.hodge.IsPeriodFrame ι⁎(c.frobeniusStructure.isocrystal frobenius (y.map j))
      ι⁎(j⁎f) F.h F.matrix :=
    isPeriodFrame_of_isParallelTransport (lattice.map le_top)
      (by simpa [j] using F.isParallelTransport)
  -- As `j` commutes with Frobenius, it carries isocrystal to isocrystal. And `ι ∘ j = J`.
  rwa [← map_isocrystal isFrobeniusLift_frobenius (WittVector.frobenius_comp_map _),
    map_rationalize_map_rationalize, map_rationalize_map_rationalize] at frame

/-- If the basis `f` of the lattice of `y` is an automorphism of the split Lie algebra, then so is
`F.h`, because parallel transport preserves the bracket. -/
theorem mem_autGroup (mem : f ∈ e.hodge.autGroup _) : F.h ∈ e.hodge.autGroup _ :=
  (mul_mem_cancel_left (inv_mem (e.hodge.map_mem_autGroup _ mem))).1 <|
    F.isStandardIn_lift.inv_mul_mem_autGroup_iff.2
      ((lattice.map (J' := ⊤) le_top).of_isParallelTransport F.isParallelTransport).smul_table

end

/-- If the element `τ` of inertia fixes the Hodge filtration of `F.point`, it fixes the point of the
chart under `ξ`. This uses the uniqueness part of Grothendieck–Messing theory. -/
theorem comp_value_eq (fixed : (F.point.map (inertiaHom τ)).flag e.hodge = F.point.flag e.hodge) :
    (inertiaHom τ).comp F.P.value = F.P.value := by
  -- The point and its conjugate are parallel transports of `y` with the same filtration.
  let s := inertiaHom τ
  have conjugate : c.bundle.IsParallelTransport (y.map ω) (F.point.map s) v.dividedPowerIdeal := by
    simpa only [s, Framed.map_map y, inertiaHom_comp_ofWitt] using
      F.isParallelTransport_point.map_of_le (v.le_comap_dividedPowerIdeal s)
  have same : F.point.map s = F.point := (F.isStandardIn_lift.map bot_le).eq_of_flag_eq
    (F.isParallelTransport_point.of_left conjugate) fixed
  simpa only [← point_x] using! congr($(same).x)

variable (hψ : ψ ∈ e.isogenyGroup)
include hψ

/-- Let `z`, `z'` be parallel transports over `B_dR⁺`, modulo the kernel of `θ`, of the lifts of
flat frames at `ξ` and `ξ ψ`, for `ψ` in the isogeny group. If `z'` is a Hecke translate of `z` by
`ψ`, with its frame (`IsHeckeTranslate`), the matrices `Y`, `Y'` satisfy `Y ψ_p = Y'`. -/
theorem matrix_mul_hodgeComponent {z z'} (link : c.IsHeckeTranslate c' ψ z z')
    (source : c.bundle.IsParallelTransport z (F.lift.map 𝔭) 𝔪)
    (target : c'.bundle.IsParallelTransport z' (F'.lift.map 𝔭) 𝔪) : F.matrix * 𝔮 ψ = F'.matrix := by
  rw [map_lift] at source target
  have eq : 𝔢 𝔭⁎F.h * F.P.X * 𝔮 ψ = 𝔢 𝔭⁎F'.h * F'.P.X :=
    (F.isCrystalline.isHeckeMatrix hψ F'.isCrystalline).mul_eq link source target
  simpa only [map_map_algebraMap] using! eq

omit hψ in
/-- **Galois equivariance.** If `τ(ξ) = ξ κ` up to a scalar (`IsMarking`), where `κ` changes only
the level structure at `p` (`inertiaGroup`), then `τ(Y) = Y κ_p` for the matrix `Y` of `F`. -/
theorem map_matrix_of_isMarking (hκ : κ ∈ T.inertiaGroup p) (marking : ξ.IsMarking τ κ) :
    𝔰 τ F.matrix = F.matrix * 𝔮 κ := by
  -- The conjugate of `F` is a flat frame at `ξ κ`, over the same point.
  let s := inertiaHom τ
  have comm : (Cris.map p s).comp ι = (ι).comp (AInf.map p s) := RingHom.ext (by simp)
  let F' : FlatFrame (ξ.translate κ) y :=
    { P := F.P.map s
      h := F.h.map (Cris.map p s).rationalize
      isCrystalline := F.isCrystalline.map (L' := ℂᵥ) s (rationalize_inertiaHom τ ▸ marking)
      isParallelTransport := by
        simpa [s, map_comp_ofWitt, comm, PeriodPoint.map] using
          F.isParallelTransport.map_of_le (Cris.dividedPowerIdeal_le_comap_map s) }
  have same : F.point.x = F'.point.x := by
    rw [point_x, point_x, value_map]
    exact ((inertiaHom_comp_eq_iff F.isCrystalline.under).2 ⟨κ, hκ, marking⟩).symm
  -- The deck map `κ` takes the lift of `F` to itself, and the lift of `F'` is parallel to it, as
  -- both are transports of `y` over the same point.
  have := Fact.mk e.lt_prime
  have link : c.IsHeckeTranslate c κ (F.lift.map 𝔭) (F.lift.map 𝔭) := .of_mem_inertiaGroup hκ
  have parallel : c.bundle.IsParallelTransport (F.lift.map 𝔭) (F'.lift.map 𝔭) 𝔪 :=
    (F.isParallelTransport.of_left F'.isParallelTransport).map_ofCris same
  have isogeny : κ ∈ e.isogenyGroup :=
    integralGroup_le_isogenyGroup (deckGroup_le_integralGroup hκ.1)
  calc 𝔰 τ F.matrix = 𝔰 τ 𝔡⁎F.h * 𝔰 τ F.P.X := map_mul ..
    _ = F'.matrix := by rw [map_map_ofCris]; rfl
    _ = F.matrix * 𝔮 κ := (F.matrix_mul_hodgeComponent F' isogeny link .refl parallel).symm

/-- **Comparison with the de Rham fibres.** Let `Y`, `Y'` be the matrices of flat frames at `ξ` and
`ξ ψ`, for `ψ` in the isogeny group (`isogenyGroup`), and let `F.h` and `F'.h` preserve the bracket.
Then `Γ = Y ψ_p Y'⁻¹` is an automorphism over `B_dR⁺`, and `θ(Γ)` is the map that `ψ` induces on de
Rham fibres: the second framed point, with its frame multiplied by `θ(Γ)`, is a Hecke translate of
the first (`IsHeckeTranslate`). -/
theorem exists_isHeckeTranslate_smul_point (source : F.h ∈ e.hodge.autGroup _)
    (target : F'.h ∈ e.hodge.autGroup _) : ∃ Γ ∈ e.hodge.autGroup (DeRhamPlus p v.ring),
    Γ.map (algebraMap ..) * F'.matrix = F.matrix * 𝔮 ψ ∧
      c.IsHeckeTranslate c' ψ F.point (Γ.map ϑ • F'.point) := by
  -- Over `B_dR⁺` the translate `z` of `P` is parallel to `G P'`, so has the same image under `θ`.
  obtain ⟨G, z, link : c.IsHeckeTranslate c' ψ F.P.toDeRhamPlus z, parallel,
      eq : F.P.X * 𝔮 ψ = 𝔢 G * F'.P.X⟩ : F.P.IsHeckeMatrix ψ F'.P _ :=
    F.isCrystalline.isHeckeMatrix hψ F'.isCrystalline
  have same : z.map ϑ = (G • F'.P.toDeRhamPlus).map ϑ :=
    (parallel.map_eq_of_le_ker (DeRhamPlus.ker_theta ℂ).ge).symm
  -- The Hecke translate and the transport preserve the bracket, so `G` does.
  have aut : G ∈ e.hodge.autGroup _ :=
    (mem_filtered_of_isParallelTransport (isStandardIn_of_isHeckeTranslate link) parallel).1
  -- Change to the transported bases `h`, `h'`: take `Γ = h G h'⁻¹`.
  let Γ := 𝔭⁎F.h * G * (𝔭⁎F'.h)⁻¹
  have mem : Γ ∈ e.hodge.autGroup _ := mul_mem (mul_mem (e.hodge.map_mem_autGroup _ source) aut)
    (inv_mem (e.hodge.map_mem_autGroup _ target))
  -- The matrix identity is `eq` in the new bases. The translate can be tested in `ℂ`.
  refine ⟨Γ, mem, by simp [Γ, matrix, eq, map_map_algebraMap, mul_assoc],
    .of_map v.ring.subtype_injective ?_⟩
  -- The translate of `h P` is `h z`, and `θ(h z) = θ(h G P') = θ(Γ h' P')`.
  have image : (𝔭⁎F.h • z).map ϑ = Γ.map ϑ • (F'.lift.map 𝔭).map ϑ := by
    simp [Γ, F'.map_lift, same, smul_smul, -Framed.map_map]
  -- In `ℂ` the framed points are `θ(h P)` and `θ(h' P')`: apply `h` and `θ` to `link`.
  rw [Framed.map_smul F'.point, map_point, map_point, map_lift]
  simpa [image] using (link.smul 𝔭⁎F.h).map ϑ

/-- Let `F` be a flat frame at the point `ξ` of the tower. Let `τ(ξ) = ξ κ` up to a scalar
(`IsMarking`), where `τ` lies in inertia and `κ` changes only the level structure at `p`
(`inertiaGroup`). Let `Y ψ_p` be a period frame for an isocrystal `b` and the standard lattice over
`W[1 / p]`, where `Y` is the matrix of `F` and `ψ` lies in the isogeny group. Then `ψ⁻¹ κ ψ`, by
which `τ` translates `ξ ψ`, also changes only the level structure at `p`. So `τ` fixes the point
under `ξ ψ` (`inertiaHom_comp_eq_iff`). -/
theorem conj_mem_inertiaGroup (frame' : e.hodge.IsPeriodFrame J⁎b 1 h (F.matrix * 𝔮 ψ))
    (hκ : κ ∈ T.inertiaGroup p) (marking : ξ.IsMarking τ κ) : ψ⁻¹ * κ * ψ ∈ T.inertiaGroup p := by
  -- The element `τ` moves `Y ψ_p` by `χ = ψ⁻¹ κ ψ`, and preserves its lattice. So `χ` is integral.
  set χ := ψ⁻¹ * κ * ψ
  have moves : 𝔰 τ (F.matrix * 𝔮 ψ) = F.matrix * 𝔮 ψ * 𝔮 χ := by
    simp [χ, F.map_matrix_of_isMarking hκ marking, mul_assoc]
  have conjugate : e.hodge.IsPeriodFrame J⁎b 1 (Cris.map p (inertiaHom τ))⁎h
      (F.matrix * 𝔮 ψ * 𝔮 χ) := by
    simpa only [map_rationalize_map_rationalize, map_comp_ofWitt, map_one, moves] using
      frame'.map (inertiaHom τ)
  have mem : χ ∈ e.isogenyGroup := mul_mem (mul_mem (inv_mem hψ)
    (integralGroup_le_isogenyGroup (deckGroup_le_integralGroup hκ.1))) hψ
  have integral : χ ∈ T.integralGroup p := mem_integralGroup_of_isPeriodFrame mem frame' conjugate
  exact mem_inertiaGroup_of_mem_integralGroup integral (by simp [χ, hκ.2])

/-- **A second lattice gives an isogeny.** Let `F` be a flat frame at a point `ξ` over a deformation
of `t`, with the matrix `Y`, and let inertia over `W[√p]` fix the Hodge filtration of this
deformation. Let the standard basis of the isocrystal of `t` span a second Dieudonné lattice and be
adapted to its Hodge filtration (`IsHodgeFrame`), and let `Y ψ_p` be a basis of its lattice of
Fontaine and Laffaille (`IsPeriodFrame`), where `ψ` lies in the isogeny group (`isogenyGroup`). Then
`ψ` is an isogeny from `t` to a point `t'` with the standard lattice, and it carries the deformation
to one of `t'` (`IsIsogenous`). -/
theorem exists_isIsogenous {t : e.FramedWittPoint} (F : FlatFrame ξ t.y)
    (frame : e.hodge.IsHodgeFrame v t.matrix 1)
    (frame' : e.hodge.IsPeriodFrame J⁎t.matrix 1 h (F.matrix * 𝔮 ψ)) (root : ϖ ^ 2 = p)
    (fixed : ∀ τ : 𝓘 ϖ, (F.point.map (inertiaHom τ.1)).flag e.hodge = F.point.flag e.hodge) :
    ∃ t' : e.FramedWittPoint, t'.f = 1 ∧ t.IsIsogenous t' ψ (F.point.flag e.hodge) := by
  -- Each `τ` in inertia over `W[ϖ]` fixes the point under `ξ`, so translates `ξ` by some `κ τ`.
  choose κ (hκ : ∀ τ, κ τ ∈ T.inertiaGroup p)
    (marking : ∀ τ : 𝓘 ϖ, ξ.IsMarking τ.1 (κ τ)) using fun τ ↦
    (inertiaHom_comp_eq_iff F.isCrystalline.under).1 (F.comp_value_eq (fixed τ))
  -- It also fixes the point under `ξ ψ`, which is therefore congruent to a point over `W`. Call it
  -- `z`, in a standard frame.
  have hκ' τ : ψ⁻¹ * κ τ * ψ ∈ T.inertiaGroup p :=
    F.conj_mem_inertiaGroup hψ frame' (hκ τ) (marking τ)
  have marking' (τ : 𝓘 ϖ) : (ξ.translate ψ).IsMarking τ.1 (ψ⁻¹ * κ τ * ψ) := (marking τ).translate ψ
  obtain ⟨c', x, under : (ξ.translate ψ).IsAbove x⟩ :=
    exists_isAbove_translate_of_mem v.valuation_natCast_lt_one F.isCrystalline.under ψ
  have fixed' (τ : 𝓘 ϖ) : (inertiaHom τ.1).comp x = x :=
    (inertiaHom_comp_eq_iff under).2 ⟨_, hκ' τ, marking' τ⟩
  obtain ⟨x₀, near : ∀ a, (p : v.ring) ∣ (x a - ω (x₀ a)) ^ 2⟩ :=
    exists_dvd_sub_ofWitt_sq root fixed'
  obtain ⟨z, rfl, lattice : c'.bundle.IsStandardIn z 1 ⊥⟩ := exists_isStandardIn_witt x₀
  obtain ⟨F' : FlatFrame (ξ.translate ψ) z, -⟩ := exists_point_x_eq under near
  -- Let `Y'` be the matrix of `F'`, and `Γ = Y ψ_p Y'⁻¹`. It preserves the bracket.
  obtain ⟨Γ, aut, Γ_eq : 𝔢 Γ * F'.matrix = F.matrix * 𝔮 ψ,
    link : t.c.IsHeckeTranslate c' ψ F.point (Γ.map ϑ • F'.point)⟩ :=
      F.exists_isHeckeTranslate_smul_point F' hψ
        (F.mem_autGroup t.isStandardIn t.mem) (F'.mem_autGroup lattice (one_mem _))
  -- Inertia acts on `Y'` and on `Y ψ_p` by `ψ⁻¹ κ ψ`, so it fixes `Γ`.
  have invariant (τ : 𝓘 ϖ) : 𝔰 τ (𝔢 Γ) = 𝔢 Γ := by
    simp [eq_mul_inv_of_mul_eq Γ_eq, F.map_matrix_of_isMarking (hκ τ) (marking τ),
      F'.map_matrix_of_isMarking (hκ' τ) (marking' τ), mul_assoc]
  -- So `Γ` is an automorphism `γ` over `W`, which takes the crystal of `z` to the isocrystal of `t`
  -- with the standard lattice.
  have := Fact.mk e.lt_prime
  obtain ⟨γ, integral, keeps : γ * _ * (σ⁎γ)⁻¹ = t.matrix, rfl : 𝔭⁎(J⁎γ) = Γ⟩ :=
    IsPeriodFrame.exists_map_eq_of_invariant e.isLargeCharacteristic_witt root
      (by simpa using F'.isPeriodFrame lattice) (Γ_eq ▸ frame') aut invariant
  have same : c'.frobeniusStructure.isocrystal frobenius (γ • z) = t.matrix :=
    (isocrystal_smul isFrobeniusLift_frobenius).trans keeps
  have lattice' : c'.bundle.IsStandardIn (γ • z) 1 ⊤ :=
    (Chart.IsStandardIn.inv_mul_mem_iff ((lattice.mono le_top).smul γ)).1 (by simpa using integral)
  -- The point is `t' = γ z`, and `ψ` joins the transports `F.point` of `t` and `γ F'.point` of
  -- `t'`.
  let t' : e.FramedWittPoint := ⟨c', γ • z, 1, t.a * ψ.away p, one_mem _,
    isStandardIn_of_isDisplay isFrobeniusLift_frobenius lattice' (same ▸ frame.isDisplay)⟩
  let w := (ω⁎γ : GL _ ℂ) • F'.point
  have moved : c'.bundle.IsParallelTransport ((γ • z).map ω) w v.dividedPowerIdeal := by
    rw [z.map_smul]
    exact F'.isParallelTransport_point.smul
  replace link : t.c.IsHeckeTranslate c' ψ F.point w := by
    rwa [map_map_theta, map_rationalize_map_rationalize, theta_comp_ofWitt] at link
  exact ⟨t', rfl,
    { mem := hψ
      a_eq := rfl
      matrix_eq := same
      lifts := ⟨F.point, w, F.isParallelTransport_point, moved, rfl, link⟩ }⟩

end FlatFrame

variable (v) in
/-- Let `p > 15` and `ϖ₀ ^ (p - 2) = p` (`dividedPowerRoot`). Some square root of `p` in the
valuation ring generates an ideal with nilpotent divided powers and divides
`ϖ₀ ^ (p - 4) = p / ϖ₀ ^ 2`, the modulus in `IsIsogenousNear`. -/
theorem _root_.PadicPlace.exists_sq_eq_natCast [Fact (15 < p)] : ∃ ϖ : v.ring,
    ϖ ∣ v.dividedPowerRoot ^ (p - 4) ∧ ϖ ^ 2 = p ∧ NilpotentDividedPowers p (.span {ϖ}) := by
  obtain ⟨ϖ, root⟩ := v.exists_pow_eq_natCast two_ne_zero
  have large : 15 < p := Fact.out
  have dvd : ϖ ∣ v.dividedPowerRoot ^ (p - 4) := by
    rw [v.dvd_iff_natCast_dvd_pow root, ← v.dividedPowerRoot_pow, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  exact ⟨ϖ, dvd, root,
    .span_singleton_of_dvd_of_dvd_pow (by omega) (root ▸ dvd_pow_self _ two_ne_zero) root.symm.dvd⟩

open FlatFrame

/-- **Existence of isogenies to the standard lattice**: the case `f' = 1` of
`FramedWittPoint.exists_isIsogenousNear`. -/
theorem exists_isIsogenousNear_one {t : e.FramedWittPoint}
    (frame : e.hodge.IsHodgeFrame v t.matrix 1) (within : t.f.IsIntegralUpToPow p N v.Witt) :
    ∃ t' : e.FramedWittPoint, t'.f = 1 ∧ t.IsIsogenousNear t' ∧
      ∃ ψ g, t.IsIsogenous t' ψ g ∧ (ψ.component p).IsIntegralUpToPow p N ℤ_[p] := by
  -- A line (`Line`) from `1` to the frame of `t` is a family of filtrations on an annulus that
  -- joins the two. At the parameter `ϖ = √p` the filtration `g` lies over `W[ϖ]`.
  have := Fact.mk e.lt_prime
  have good := e.isLargeCharacteristic_witt
  obtain ⟨Λ : e.hodge.Line 1 t.f⟩ := nonempty_line good e.noncompact frame t.isHodgeFrame
  obtain ⟨ϖ, dvd : ϖ ∣ v.dividedPowerRoot ^ (p - 4), root : ϖ ^ 2 = p,
    _ : NilpotentDividedPowers p (.span {ϖ})⟩ := v.exists_sq_eq_natCast
  have prime : ϖ * ϖ = p := (sq ϖ).symm.trans root
  have hp : ↑p ∈ Ideal.span {ϖ} := NilpotentDividedPowers.natCast_mem ..
  have mem : ϖ ∈ Ideal.span {ϖ} := Ideal.mem_span_singleton_self ϖ
  let g : GL _ ℂ := Λ.stop.frame ω ϖ
  -- Modulo `ϖ` it is that of `t`, so it is that of the point of a flat frame `F`, with matrix `Y`.
  obtain ⟨ξ, F : FlatFrame ξ t.y, exact : t.c.bundle.IsStandardIn F.point g ⊥⟩ :=
    exists_isStandardIn_point root (t.isStandardIn.halfLine Λ.stop ω hp mem)
  -- Modulo `p / ϖ = ϖ` it is the standard filtration, as one sees in the frame `g'` from the other
  -- end. So the standard lattice with the filtration of `F` has a period frame `X`.
  let g' : GL _ ℂ := Λ.start.frame ω ϖ
  have near : g' ∈ e.hodge.parahoric (.span {ϖ}) := by
    simpa using Λ.start.inv_mul_frame_mem ω hp mem (good.map ω)
  have flag : (g' : e.hodge.Flag ℂ) = (θ⁎F.h : GL _ ℂ) :=
    calc _ = (g : e.hodge.Flag ℂ) := Λ.coe_frame_eq ω prime
      _ = F.point.flag e.hodge := exact.flag_eq.symm
      _ = _ := (F.isStandardIn_lift.map bot_le).flag_eq
  obtain ⟨X, hX : e.hodge.IsPeriodFrame J⁎t.matrix 1 F.h X⟩ :=
    exists_isPeriodFrame_of_isHodgeFrame good root frame (F.mem_autGroup t.isStandardIn t.mem)
      near flag
  -- The lattices of `X` and `Y` are commensurable, so the first has a basis `Y ψ_p`.
  obtain ⟨ψ, hψ : ψ ∈ e.isogenyGroup, bounded : (ψ.component p).IsIntegralUpToPow p N ℤ_[p],
      frame' : e.hodge.IsPeriodFrame J⁎t.matrix 1 F.h (F.matrix * 𝔮 ψ)⟩ :=
    exists_isPeriodFrame_mul (F.isPeriodFrame t.isStandardIn) hX
      (by simpa using within.map (R := B) (J).rationalize)
  -- Inertia over `W[ϖ]` fixes `g`, so `ψ` is an isogeny to a point `t'` with the standard lattice.
  have invariant (τ : 𝓘 ϖ) : g.map (inertiaHom τ.1).rationalize = g := by
    rw [Λ.stop.map_frame ω (good.map ω) (inertiaHom_comp_ofWitt τ.1),
      show inertiaHom τ.1 ϖ = ϖ from Subtype.ext τ.2]
  have fixed (τ : 𝓘 ϖ) : (F.point.map (inertiaHom τ.1)).flag e.hodge = F.point.flag e.hodge := by
    rw [(exact.map bot_le).flag_eq, invariant, exact.flag_eq]
  obtain ⟨t', eq : t'.f = 1, isogeny : t.IsIsogenous t' ψ (F.point.flag e.hodge)⟩ :=
    F.exists_isIsogenous hψ frame frame' root fixed
  rw [exact.flag_eq] at isogeny
  -- The isogeny follows the line to a filtration near that of `t'`.
  have small : ϖ ∈ v.dividedPowerIdeal := v.le_comap_dividedPowerIdeal (.id _) mem
  have standard : t'.c.bundle.IsStandardIn t'.y 1 := eq ▸ t'.isStandardIn
  exact ⟨t', eq, isogeny.isIsogenousNear_of_line Λ standard t.isStandardIn prime small dvd,
    ψ, g, isogeny, bounded⟩

/-- **Existence of isogenies.** Let `f'` be a Hodge frame of the isocrystal of `t`, that is, a basis
of a Dieudonné lattice that is adapted to its Hodge filtration. Let this lattice and that of `t`
each contain `p ^ N` times the other. Then `f'` is the basis of the lattice of a point `t'` with two
properties. Some isogeny carries a deformation of `t` to a deformation of `t'` whose filtration is
that of `t'` almost modulo `p` (`IsIsogenousNear`). Some isogeny `ψ` from `t` to `t'` has a
component `a` at `p` with `p ^ N a` and `p ^ N a⁻¹` integral. -/
theorem _root_.HermitianDatum.CongruenceTower.DeRhamPrime.FramedWittPoint.exists_isIsogenousNear
    {t : e.FramedWittPoint} (frame : e.hodge.IsHodgeFrame v t.matrix f')
    (within : (f'⁻¹ * t.f).IsIntegralUpToPow p N v.Witt) : ∃ t' : e.FramedWittPoint,
      t'.f = f' ∧ t.IsIsogenousNear t' ∧
        ∃ ψ g, t.IsIsogenous t' ψ g ∧ (ψ.component p).IsIntegralUpToPow p N ℤ_[p] := by
  -- Change the frame of `t` by `k⁻¹ = f'⁻¹`. In the new frame the second lattice is standard.
  let k : e.StructureGroup := (1, ⟨f', frame.mem⟩)
  have standard : e.hodge.IsHodgeFrame v (k⁻¹ • t).matrix 1 :=
    ⟨one_mem _, by simpa [t.matrix_smul] using! frame.mul_mem⟩
  obtain ⟨s, eq : s.f = 1, near : (k⁻¹ • t).IsIsogenousNear s, ψ, u,
      isogeny : (k⁻¹ • t).IsIsogenous s ψ u, bounded⟩ := exists_isIsogenousNear_one standard within
  -- Change the frames back: the point is `k s`.
  have lattice : (k • s).f = f' := congr(f' * $eq).trans (mul_one _)
  exact ⟨k • s, lattice, by simpa using near.smul k, ψ, _, by simpa using isogeny.smul k, bounded⟩

/-- **Rigidity.** An isogeny between points with the same Dieudonné lattice is prime to `p`: its
component at `p` lies over `ℤ_p` (`integralGroup`). -/
theorem _root_.HermitianDatum.CongruenceTower.DeRhamPrime.FramedWittPoint.IsIsogenous.mem_integralGroup
    {t t' : e.FramedWittPoint} {u} (h : t.IsIsogenous t' ψ u) (same : t'.lattice = t.lattice) :
    ψ ∈ T.integralGroup p := by
  -- Let `z'` be the parallel transport of `t'` over `W` to the filtration of `t`, that of some
  -- `t.f * k`.
  have near : t'.c.bundle.IsStandardIn t'.y t.f :=
    FramedWittPoint.isStandardIn_of_eq h.matrix_eq same
  obtain ⟨k, hk, exact : t.c.bundle.IsStandardIn t.y (t.f * k) ⊥⟩ :=
    t.isStandardIn.exists_mul (IsAdicComplete.le_jacobson _)
  obtain ⟨z', parallel, exact' : t'.c.bundle.IsStandardIn z' (t.f * k) ⊥⟩ :=
    (near.mul hk).exists_isParallelTransport
  have flag : z'.flag e.hodge = t.y.flag e.hodge := exact'.flag_eq.trans exact.flag_eq.symm
  -- As the lattices agree, the isogeny lifts at this filtration, so carries `t.y` to `z'`.
  have isogeny : t.IsIsogenous t' ψ ((t.y.map ω).flag e.hodge) := h.of_lattice_eq same .refl
  have moved : t'.IsParallelTransport (z'.map ω) := parallel.map_of_le (ω).span_natCast_le_comap
  have link : t.c.IsHeckeTranslate t'.c ψ t.y z' := .of_map v.ofWitt_injective <|
    isogeny.isHeckeTranslate .refl moved rfl (Flag.map_eq _ flag)
  -- Take flat frames at points `ξ` over `t.y` and `ξ ψ` over `z'`. Their lifts are parallel to the
  -- points `t.y` and `z'`, so their matrices are some `Y` and `Y ψ_p`.
  obtain ⟨ξ, linkAt⟩ := (link.map ω).specialise v.ring.subtype
  obtain ⟨F : FlatFrame ξ t.y, source⟩ := exists_isParallelTransport_lift linkAt.source
  obtain ⟨F' : FlatFrame (ξ.translate ψ) z', target⟩ :=
    exists_isParallelTransport_lift linkAt.target
  have eq : F.matrix * 𝔮 ψ = F'.matrix :=
    F.matrix_mul_hodgeComponent F' h.mem ((link.map J).map 𝔭) source target
  -- Both are period frames of one crystal.
  have isocrystal : t'.c.frobeniusStructure.isocrystal frobenius z' = t.matrix :=
    (isocrystal_eq_of_isParallelTransport isFrobeniusLift_frobenius parallel).trans h.matrix_eq
  have frame' : e.hodge.IsPeriodFrame J⁎t.matrix J⁎(t.f * k) F'.h (F.matrix * 𝔮 ψ) := by
    rw [eq, ← isocrystal]
    exact F'.isPeriodFrame exact'
  exact mem_integralGroup_of_isPeriodFrame h.mem (F.isPeriodFrame exact) frame'

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart

