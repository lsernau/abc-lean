import Lib.Padic.Period.TateTwist
import Lib.Padic.Display.Witt
import Lib.Padic.Ramification.Tate

/-!
# Invariants of inertia in the period rings

This file proves, for the variant `Cris` of `A_cris`, a special case of Fontaine's theorem that the
Galois invariants of `B_cris` lie in the maximal unramified subfield. Let `v` be a field isomorphism
`ℂ ≃ ℂ_p`, and `W` the Witt vectors of its residue field. Its inertia group acts on the period rings
`Cris ⊆ B_dR⁺` of its valuation ring (`Lib.Padic.Period.Cris`). Let `θ : B_dR⁺ → ℂ_p` be Fontaine's
map, `ξ` the generator of its kernel, `φ` the Frobenius map of `Cris`, and `π = [ε] - 1` for a
system `ε` of `p`-power roots of unity.

The main result (`exists_ofWitt_eq`) is for `p > 15`: if `g ∈ B_dR⁺` is fixed by the stabiliser of
`√p` in inertia and `π ^ 2 g` lies in `Cris`, then `g` lies in `W`. Inertia acts on `π` modulo
`ξ ^ 2` by the cyclotomic character (`exists_map_pi_eq`), so by Tate's theorem an invariant is
determined by its image under `θ`. Hence `p ^ N g = a + b √p` with `a` and `b` in `W`, and an
argument with `φ` removes the term in `√p` and the denominator. The results are used in
`New.Period.Crystalline.Isogeny` and `Lib.Padic.Period.HodgeTate`.

Reference: Fontaine, Le corps des périodes p-adiques, 1994, 1.5.4 to 1.5.7 and Théorème 4.2.4.
-/

open WittVector AInf
open MulAction (stabilizer)

noncomputable section

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p}

/-- After inverting `p`, the action of `τ` on the valuation ring gives back the automorphism `τ` of
`ℂ`. -/
theorem rationalize_inertiaHom (τ : v.inertia) : (inertiaHom τ).rationalize = (τ.1 : ℂ →+* ℂ) :=
  RingHom.rationalize_eq_of_map_algebraMap fun _ ↦ rfl

/-- Inertia fixes the image of `W` in the valuation ring pointwise. -/
theorem inertiaHom_comp_ofWitt (τ : v.inertia) : (inertiaHom τ).comp v.ofWitt = v.ofWitt :=
  RingHom.ext fun a ↦ Subtype.ext (τ.2.map_ofWitt a)

/-! ### The image of `W` in the period rings -/

/-- Inertia fixes pointwise the image of `W`, the Witt vectors of the residue field, in Fontaine's
ring `A_inf`, the Witt vectors of the tilt. -/
@[simp] theorem map_map_toTilt (τ : v.inertia) (a) :
    AInf.map p (inertiaHom τ) (WittVector.map v.toTilt a) = WittVector.map v.toTilt a := by
  -- A map to the tilt is determined by the untilts of its values. Those of `toTilt` are Teichmüller
  -- lifts in `W`, which inertia fixes.
  have fixed : (PreTilt.map p (inertiaHom τ)).comp v.toTilt = v.toTilt :=
    PreTilt.ringHom_ext fun x ↦ by
      simpa [ofWitt, map_teichmuller] using congr($(inertiaHom_comp_ofWitt τ) (teichmuller p x))
  -- The maps of Witt vectors act on each component.
  exact WittVector.ext fun n ↦ congr($fixed (a.coeff n))

variable (v) in
/-- The map `W → A_inf → Cris` induced by the map from the residue field to the tilt. -/
abbrev _root_.Cris.ofWitt : v.Witt →+* Cris p v.ring :=
  (algebraMap (AInf p v.ring) _).comp (WittVector.map v.toTilt)

local notation "J" => Cris.ofWitt v

/-- Inertia fixes the image of `W` in `Cris` pointwise. -/
theorem map_comp_ofWitt (τ : v.inertia) : (Cris.map p (inertiaHom τ)).comp J = J :=
  RingHom.ext (by simp)

/-- The composite of `W → Cris` with `θ` is the embedding of `W` in the valuation ring. -/
theorem theta_comp_ofWitt : (Cris.theta p v.ring).comp J = v.ofWitt :=
  RingHom.ext (by simp)

/-- The map `W → Cris` commutes with Frobenius. -/
theorem frobenius_comp_ofWitt :
    (Cris.frobenius p v.ring).comp J = (J).comp WittVector.frobenius :=
  RingHom.ext (by simp [frobenius_map])

/-! ### The cyclotomic character -/

local notation "y" => fontaineTau p v.ring

/-- Inertia acts on `[ε] - 1` modulo `ξ ^ 2` by the cyclotomic character `χ`. Precisely, write
`[ε] - 1 = ξ y` in `A_inf`. Then `τ([ε] - 1) = ξ z` for some `z` with `θ(z) = χ(τ) θ(y)`. -/
theorem exists_fontaineTheta_eq_cyclotomic_mul (τ : v.inertia) :
    ∃ z, map p (inertiaHom τ) (fontaineXi p _ * y) = fontaineXi p _ * z ∧
      fontaineTheta _ p z = fontaineTheta _ p (ofPadicInt p _ (v.cyclotomic τ).1 * y) := by
  obtain ⟨z, z_eq⟩ : fontaineXi p _ ∣ map p (inertiaHom τ) (fontaineXi p _ * y) := by
    simp [← fontaineTheta_eq_zero_iff, fontaineTheta_map]
  refine ⟨z, z_eq, sub_eq_zero.1 <|
    IsHausdorff.eq_zero_of_forall_pow_dvd (π := (p : v.ring)) fun n : ℕ ↦ ?_⟩
  -- It suffices that `p ^ n` divides `θ z - χ(τ) θ y`. Let `ρ ^ p ^ n = ε` and
  -- `χ(τ) = m + p ^ n c`. Then `θ` takes `a = τ [ρ]` and `b = [ρ] ^ m` to the same value, so
  -- `a = b + ξ d`.
  obtain ⟨ρ, root : ρ ^ p ^ n = _⟩ :=
    (iterateFrobeniusEquiv _ p n).surjective (unityRoot p v.ring ^ p)
  have y_eq : teichmuller p (ρ ^ p ^ n) - 1 = fontaineXi p _ * y := root ▸ xi_mul_tau.symm
  rw [← y_eq, map_sub, map_one] at z_eq
  let m := ((v.cyclotomic τ).1.toZModPow n).val
  obtain ⟨c, near⟩ : (p : ℤ_[p]) ^ n ∣ v.cyclotomic τ - m := by
    simp [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, m]
  let a := map p (inertiaHom τ) (teichmuller p ρ)
  let b := teichmuller p ρ ^ m
  have same : fontaineTheta _ p a = fontaineTheta _ p b := by
    simpa [a, b, fontaineTheta_map] using Subtype.ext
      (cyclotomicCharacter.spec p τ.1 ρ.untilt (by simpa using congr(($root).untilt.1)))
  obtain ⟨d, d_eq⟩ : fontaineXi p _ ∣ a - b := by simp [← fontaineTheta_eq_zero_iff, same]
  -- Modulo `ξ ^ 2`, first `τ [ε] = (b + ξ d) ^ p ^ n ≡ b ^ p ^ n + p ^ n b ^ (p ^ n - 1) ξ d`, and
  -- second `b ^ p ^ n = [ε] ^ m = (1 + ξ y) ^ m ≡ 1 + m ξ y`. Add, and divide by `ξ`.
  obtain ⟨e, first⟩ := sq_dvd_add_pow_sub_sub (fontaineXi p _ * d) b (p ^ n)
  obtain ⟨e', second⟩ := sq_dvd_add_pow_sub_sub (fontaineXi p _ * y) 1 m
  have leading : z = m • y + p ^ n • (b ^ (p ^ n - 1) * d) +
      fontaineXi p _ * (d ^ 2 * e + y ^ 2 * e') := by
    rw [← eq_add_of_sub_eq' d_eq, ← map_pow, ← map_pow] at first
    rw [← eq_add_of_sub_eq' y_eq, map_pow, pow_right_comm] at second
    simp only [nsmul_eq_mul]
    exact isRegular_xi.left (by linear_combination first + second - z_eq)
  -- So `θ z - χ(τ) θ y = p ^ n θ(b ^ (p ^ n - 1) d - c y)`.
  refine ⟨fontaineTheta _ p (b ^ (p ^ n - 1) * d - ofPadicInt p _ c * y), ?_⟩
  rw [leading, eq_add_of_sub_eq near]
  simp
  ring

open DeRhamPlus hiding fontaineXi ofPadic

local notation "θ" => theta p v.ring ℂ
local notation "ι" => ofAInf p v.ring
local notation "𝔮" => DeRhamPlus.ofPadic p v.ring
local notation "𝔠" => ofCris p v.ring
local notation:max "𝔰" τ:max => DeRhamPlus.map p (inertiaHom τ)

/-- The map `θ : B_dR⁺ → ℂ_p` commutes with inertia. -/
@[simp] theorem theta_map (τ : v.inertia) (x) : θ (𝔰 τ x) = τ • θ x :=
  congr($(theta_comp_map (inertiaHom τ)) x).trans congr($(rationalize_inertiaHom τ) _)

/-- On `ℚ_p`, the map `θ` is the embedding in `ℂ` given by `v`. -/
@[simp] theorem theta_ofPadic (q) : θ (𝔮 q) = v.ofPadic q := by
  have eq : (θ).comp 𝔮 = v.ofPadic := IsFractionRing.ringHom_ext (A := ℤ_[p]) fun a ↦ by
    simpa [← ofWittField_ofPadic, ofWittField_algebraMap] using
      fontaineTheta_map_toTilt (ofPadicInt p _ a)
  exact congr($eq q)

local notation "π" => Cris.fontainePi p v.ring

/-- An element `τ` of inertia multiplies the uniformiser `π = [ε] - 1` of `B_dR⁺` by a unit `u` with
`θ(u) = χ(τ)`, where `χ` is the cyclotomic character. -/
theorem exists_map_pi_eq (τ : v.inertia) : ∃ u : (DeRhamPlus p v.ring)ˣ,
    𝔰 τ (𝔠 π) = 𝔠 π * u ∧ θ u = v.ofPadic (v.cyclotomic τ).1 := by
  -- We have `π = ξ y` and `τ π = ξ z`. Take `u = z / y`.
  obtain ⟨z, z_eq, value⟩ := exists_fontaineTheta_eq_cyclotomic_mul τ
  obtain ⟨u, eq⟩ : ι y ∣ ι z := isUnit_ofAInf_tau.dvd
  replace value : θ u = v.ofPadic (v.cyclotomic τ).1 :=
    (isUnit_ofAInf_tau.map θ).mul_left_cancel <| by
      simpa [value, ← theta_ofPadic, mul_comm] using congr(θ $eq).symm
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit θ u (by simp [value])
  exact ⟨u, by simpa [Cris.fontainePi, eq, mul_assoc, ← map_ofAInf] using congr(ι $z_eq), value⟩

/-! ### Invariants -/

variable {g : DeRhamPlus p v.ring}

/-- If `g ∈ B_dR⁺` is fixed by a subgroup of finite index in inertia and `θ(g) = 0`, then `g = 0`.
This follows from Tate's theorem that `ℂ_p(j)` has no nonzero invariants for `j ≠ 0`. -/
theorem eq_zero_of_theta_eq_zero (G : Subgroup v.inertia) [G.FiniteIndex]
    (fixed : ∀ τ : G, 𝔰 τ g = g) (zero : θ g = 0) : g = 0 := by
  -- Otherwise `g = π ^ j u` with `j > 0` and a unit `u`. The subgroup acts on `θ u` by `χ ^ (-j)`.
  by_contra ne
  obtain ⟨j, order⟩ := exists_associated ne
  obtain ⟨u, u_eq⟩ := Cris.associated_pi.symm.pow_pow.trans order
  have value : θ u ≠ 0 := (u.isUnit.map θ).ne_zero
  have positive : (0 : ℤ) ≠ j := fun eq ↦ by
    simpa [show j = 0 by omega, value, zero] using congr(θ $u_eq)
  refine value (eq_zero_of_smul_mul_eq (G := G) positive fun τ hτ ↦ ?_)
  obtain ⟨c, image : _ = 𝔠 π * c, character : θ c = _⟩ := exists_map_pi_eq τ
  have leading : 𝔰 τ u * c ^ j = u := (Cris.isRegular_pi.pow j).left <| by
    simpa only [← u_eq, map_mul, map_pow, image, mul_pow, mul_assoc, mul_comm (𝔰 τ u)]
      using fixed ⟨τ, hτ⟩
  simpa [character] using congr(θ $leading)

variable [Fact (15 < p)] {x : Cris p v.ring}
  (eq : ofCris p _ x = ofCris p _ (Cris.fontainePi p _) ^ 2 * g)
include eq

local notation "φ" => Cris.frobenius p v.ring
local notation "q" => φ (algebraMap _ _ (fontaineXi p v.ring))

/-- For `p > 15`, an eigenvector of Frobenius with a unit eigenvalue lies in the Witt ring `W`.
Precisely, let `x` in the crystalline period ring and `g ∈ B_dR⁺` satisfy `x = π ^ 2 g`, where
`π = [ε] - 1`, and put `q = φ(ξ) = φ(π) / π`. If `c φ(x) = q ^ 2 x` for a unit `c` of `W`, then `g`
lies in `W`. -/
theorem exists_ofWitt_eq_of_frobenius_eq (c : v.Wittˣ) (eigen : J c * φ x = q ^ 2 * x) :
    ∃ z : v.Witt, 𝔠 (J z) = g := by
  -- By Lang's theorem `φ(s) = s c` for a unit `s` of `W`. By Fontaine's lemma `s g` lies in `ℤ_p`.
  obtain ⟨s, lang⟩ := exists_map_frobenius_eq_mul c
  have image : φ (J s) = J s * J c := by
    simpa [frobenius_map] using congr(J $(lang).1)
  have twisted : φ (J s * x) = q ^ 2 * (J s * x) := by
    rw [map_mul, image, mul_assoc, eigen, mul_left_comm]
  obtain ⟨a, value : 𝔮 a = 𝔠 (J s) * g⟩ :=
    Cris.exists_ofPadic_eq twisted (by rw [map_mul, eq, mul_left_comm])
  refine ⟨s⁻¹.1 * ofPadicInt p _ a, ?_⟩
  rw [map_mul, map_mul, show 𝔠 (J (ofPadicInt p _ a)) = 𝔮 a by simp, value]
  simp [← mul_assoc, ← map_mul]

/-- Let `p > 15`, and let `x` in the crystalline period ring and `g ∈ B_dR⁺` satisfy `x = π ^ 2 g`,
where `π = [ε] - 1`. If `p ^ N g ^ 2 = p ^ k e ^ 2` with `e` in the Witt ring `W`, then `g` lies in
`W`. This one statement excludes both a factor `√p` and a denominator in `g`. -/
theorem exists_ofWitt_eq_of_sq_eq {N k : ℕ} {e} (square : p ^ N * g ^ 2 = p ^ k * 𝔠 (J e) ^ 2) :
    ∃ z : v.Witt, 𝔠 (J z) = g := by
  -- Let `e = φ(e) c` with a unit `c`. Frobenius multiplies `x` by `± q ^ 2 / c`.
  have := ofCris_injective.isDomain 𝔠
  obtain ⟨c, hc⟩ := associated_frobenius e
  have ratio : φ (J e) * J c = J e := by
    simpa [frobenius_map] using congr(J $hc)
  have power : p ^ N * x ^ 2 = p ^ k * (J e * π ^ 2) ^ 2 := ofCris_injective <| by
    simp only [map_mul, map_pow, map_natCast, eq] at square ⊢
    linear_combination 𝔠 π ^ 4 * square
  have image : p ^ N * φ x ^ 2 = p ^ k * (φ (J e) * (q * π) ^ 2) ^ 2 := by
    simpa using congr(φ $power)
  -- Multiply these equations by `q ^ 4` and `c ^ 2`, compare, and cancel `p ^ N`.
  rw [← ratio] at power
  have twice : (J c * φ x) ^ 2 = (q ^ 2 * x) ^ 2 :=
    ((IsRegular.natCast p).pow N).left (by linear_combination J c ^ 2 * image - q ^ 4 * power)
  obtain plus | minus := sq_eq_sq_iff_eq_or_eq_neg.1 twice
  · exact exists_ofWitt_eq_of_frobenius_eq eq c plus
  · exact exists_ofWitt_eq_of_frobenius_eq eq (-c) (by simpa [neg_eq_iff_eq_neg] using minus)

/-- **Invariant fractions `x / π ^ 2` lie in `W`.** Let `p > 15`, and let `x ∈ Cris` and `g ∈ B_dR⁺`
satisfy `x = π ^ 2 g`. If the stabiliser of `ϖ = √p` in inertia fixes `g`, then `g` lies in the
image of the Witt ring `W`. This is a form, for `K = K₀(√p)` and the variant `Cris` of `A_cris`, of
Fontaine's theorem that the invariants of `G_K` in `B_cris` are `K₀ = W[1 / p]`. No denominator
appears because Fontaine's lemma (`Cris.exists_ofPadic_eq`) gives values in `ℤ_p`. -/
theorem exists_ofWitt_eq {ϖ : v.ring} (root : ϖ ^ 2 = p)
    (fixed : ∀ τ : stabilizer v.inertia ϖ.1, 𝔰 τ g = g) : ∃ z : v.Witt, 𝔠 (J z) = g := by
  -- Write `p ^ N θ g = a + b ϖ` with `a`, `b` in `W`.
  obtain ⟨N, w, scaled : w.1 = p ^ N • θ g⟩ :=
    (IsRationalization.eventually_pow_smul_mem_range p v.ring (θ g)).exists
  have invariant (τ : stabilizer v.inertia ϖ.1) : τ • w.1 = w := by
    rw [scaled, smul_comm, Subgroup.smul_def τ, ← theta_map, fixed τ]
  obtain ⟨c, value : ∑ i : Fin 2, v.ofWitt (c i) * ϖ ^ i.1 = w⟩ :=
    exists_sum_ofWitt_mul_pow_eq root invariant
  let a := c 0
  let b := c 1
  -- Then `r = p ^ N g - a` has `θ r = b ϖ`. So `r ^ 2 - p b ^ 2` is an invariant in the
  -- kernel of `θ`.
  let r := p ^ N * g - 𝔠 (J a)
  have root_value : θ r = ϖ * v.ofWitt b := by
    simpa [r, scaled, sub_eq_iff_eq_add', mul_comm] using congr(($value).1).symm
  have := finiteIndex_stabilizer_of_pow_eq_prime (v := v) congr(($root).1)
  have square : p ^ 0 * r ^ 2 = p ^ 1 * 𝔠 (J b) ^ 2 := sub_eq_zero.1 <|
    eq_zero_of_theta_eq_zero (stabilizer v.inertia ϖ.1) (fun τ ↦ by simp [r, fixed])
      (by simp [root_value, mul_pow, ← v.ring.coe_pow ϖ, root])
  -- Like `g`, the element `r` is a quotient by `π ^ 2`, so `r = z` lies in `W`.
  have integral : 𝔠 (p ^ N * x - π ^ 2 * J a) = 𝔠 π ^ 2 * r := by
    simp [r, eq, mul_sub, mul_left_comm]
  obtain ⟨z, hz : 𝔠 (J z) = r⟩ := exists_ofWitt_eq_of_sq_eq integral square
  -- Then `p ^ N g = z + a`, and `g` lies in `W` by the same lemma.
  have scaled_square : p ^ (N * 2) * g ^ 2 = p ^ 0 * 𝔠 (J (z + a)) ^ 2 := by
    rw [map_add, map_add, hz]
    simp [r, mul_pow, pow_mul]
  exact exists_ofWitt_eq_of_sq_eq eq scaled_square

end PadicPlace
