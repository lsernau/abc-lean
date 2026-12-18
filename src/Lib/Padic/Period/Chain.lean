import Lib.Padic.Period.Tilt
import Lib.Padic.Ring.Dense

/-!
# Points over `A_inf` from chains of preimages under Frobenius

This file builds a ring map to Fontaine's ring `A_inf = W(O♭)` from a family of ring maps to `O`.
Here `O` is an absolutely integrally closed perfectoid ring without `p`-torsion in which
`a ^ n ∣ b ^ n` with `n > 0` implies `a ∣ b` (`IsClosedPerfectoid`), such as the integers of `ℂ_p`;
`φ` is the Frobenius map of `A_inf`, and `θ : A_inf → O` is Fontaine's map. An element of `A_inf` is
determined by its images under the maps `θ φʲ`, `j ∈ ℤ` (`AInf.thetaTwist`).

Let `f, β : A → B` be ring maps with `β(a) ≡ f(a) ^ p` modulo `p`, so that `β` lifts Frobenius. Let
`f` be dense away from `g` (`IsDenseAway`): it is injective modulo `p`, and the elements of `B` are
`p`-adic limits of fractions `f(a) / f(g) ^ k`. A *chain* is a family of maps `zⱼ : B → O`, `j ∈ ℤ`,
with `zⱼ₊₁ ∘ f = zⱼ ∘ β`. The main result (`IsDenseAway.exists_thetaTwist_eq`) is that each chain
has the form `zⱼ = θ φʲ y` for a map `y : B → A_inf` with `y β = φ y f`. For example, the `pʲ`-th
powers and roots of `q ∈ O` give the Teichmüller lift `[q♭]`. Modulo `p` a chain is a map to `O♭`,
and each step along the chain gains a power of `p`. The result is used in
`New.Period.Crystalline.Igusa`.

Reference: Bhatt, Morrow, Scholze, Integral p-adic Hodge theory, 2018, Lemmas 3.2 and 3.3.
-/

open WittVector hiding map
open Ideal hiding map

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O O' : Type} [CommRing O] [IsClosedPerfectoid p O] [CommRing O']
  [IsClosedPerfectoid p O']

namespace AInf

variable (p O) in
/-- The map `θ φʲ : A_inf → O`, for an integer `j`. For `j = -n` it takes the Teichmüller lift of a
system `(x₀, x₁, …)` of elements of `O` with `xₖ₊₁ ^ p = xₖ` to its term `xₙ`. -/
def thetaTwist (j : ℤ) : AInf p O →+* O :=
  (fontaineTheta O p).comp (frobeniusEquiv p (PreTilt O p) ^ j : RingAut _)

/-- The recursion `θ φʲ φ = θ φʲ⁺¹`. -/
@[simp] theorem thetaTwist_frobenius (j a) :
    thetaTwist p O j (frobenius a) = thetaTwist p O (j + 1) a := by
  simp [thetaTwist, zpow_add_one]

/-- Modulo `p`, the element `θ φ⁻ⁿ(a)` is the `n`-th component of the image of `a` in the tilt
`O♭ = lim O / p`. -/
theorem mk_thetaTwist_neg (n : ℕ) (a) :
    Ideal.Quotient.mk _ (thetaTwist p O (-n) a) = PreTilt.coeff n (a.coeff 0) := by
  induction n generalizing a with
  | zero => exact mk_fontaineTheta a
  | succ n ih =>
    obtain ⟨a, rfl⟩ := (frobenius_bijective p _).2 a
    simp [add_comm, ih, coeff_frobenius_charP]

/-- The maps `θ φʲ` commute with the maps induced by a ring homomorphism `O → O'`. -/
theorem thetaTwist_map (f : O →+* O') (j a) :
    thetaTwist p O' j (map p f a) = f (thetaTwist p O j a) := by
  induction j generalizing a with
  | zero => exact fontaineTheta_map f a
  | succ j ih => simpa [← frobenius_map] using ih (frobenius a)
  | pred j ih =>
    obtain ⟨a, rfl⟩ := (frobenius_bijective p _).2 a
    simp [← frobenius_map, ih]

/-- If `p` divides `θ φʲ(a)` for every `j`, then `p` divides `a` in `A_inf`. -/
theorem isInjectiveMod_pi_thetaTwist : (RingHom.pi (thetaTwist p O)).IsInjectiveMod p := by
  intro a dvd
  -- The `n`-th component of the image of `a` in `O♭ = A_inf / p` is `θ φ⁻ⁿ(a)` modulo `p`.
  have component (n : ℕ) : PreTilt.coeff n (a.coeff 0) = 0 := by
    rw [← mk_thetaTwist_neg, Quotient.eq_zero_iff_dvd]
    exact pi_dvd_iff.1 dvd (-n)
  exact natCast_dvd_iff_coeff_zero_eq_zero.2 (Perfection.ext component)

/-- An element `a` of `A_inf` is a unit if all `θ φʲ(a)` are, as `θ(a)` is one of them. -/
theorem isLocalHom_pi_thetaTwist : IsLocalHom (RingHom.pi (thetaTwist p O)) :=
  ⟨fun a unit ↦ isUnit_of_map_unit (fontaineTheta O p) a (unit.apply 0)⟩

/-- Let `x j`, `j ∈ ℤ`, be elements of `O` with `x (j + 1) ≡ x j ^ p` modulo `p`. Then some `w` in
`A_inf` has `θ φʲ(w) ≡ x j` modulo `p` for all `j`. -/
theorem exists_dvd_sub_thetaTwist {x : ℤ → O} (power : ∀ j, ↑p ∣ x (j + 1) - x j ^ p) :
    ∃ w, ∀ j, ↑p ∣ x j - thetaTwist p O j w := by
  -- Modulo `p` the `x (-n)` form an element `t` of the tilt. Take its Teichmüller lift `w`.
  let π := Ideal.Quotient.mk (span {(p : O)})
  replace power (j) : π (x (j + 1)) = π (x j) ^ p := by
    simpa [sub_eq_zero] using map_dvd π (power j)
  let t : PreTilt O p := ⟨fun n ↦ π (x (-n)), fun n ↦ by simp [← power, add_comm]⟩
  let w := teichmuller p t
  have roots (n : ℕ) : π (x (-n)) = π (thetaTwist p O (-n) w) := (mk_thetaTwist_neg n w).symm
  -- One step up raises both sides to the `p`-th power.
  have equal (j : ℤ) : π (x j) = π (thetaTwist p O j w) := by
    induction j with
    | zero => exact roots 0
    | succ n ih => simp [power, ih, w, ← thetaTwist_frobenius, frobenius_teichmuller]
    | pred n => simpa [sub_eq_neg_add] using roots (n + 1)
  exact ⟨w, fun j ↦ mem_span_singleton.1 (Ideal.Quotient.eq.1 (equal j))⟩

end AInf

namespace RingHom.IsDenseAway

open AInf

variable {A B : Type} [CommRing A] [CommRing B] {f β : A →+* B} {g : A} (h : f.IsDenseAway p g)
  (power : ∀ a, ↑p ∣ β a - f a ^ p) {z : ℤ → B →+* O}
  (chain : ∀ j a, z (j + 1) (f a) = z j (β a))
include h power chain

local notation "Θ" => RingHom.pi (thetaTwist p O)

/-- **Chains come from `A_inf` modulo each power of `p`.** Let the fractions `f a / f g ^ k` be
`p`-adically dense in `B` (`IsDenseAway`), let `β : A → B` satisfy `β a ≡ f a ^ p` modulo `p`, and
let the maps `z j : B → O`, `j ∈ ℤ`, satisfy `z (j + 1) ∘ f = z j ∘ β`. Then for each `b` in `B`
some `w` in `A_inf` has `θ φʲ(w) ≡ z j b` modulo `p ^ (m + 1)` for all `j`. -/
theorem mem_rangeMod_thetaTwist (m : ℕ) (b) : RingHom.pi z b ∈ (Θ).rangeMod p (m + 1) := by
  -- The maps `θ φʲ` detect units. So in each step it suffices, by density, to treat the `f a`.
  have := isLocalHom_pi_thetaTwist (p := p) (O := O)
  induction m generalizing b with
  | zero =>
    refine h.map_mem_rangeMod (fun a ↦ mem_rangeMod.2 ?_) b
    have step (j) : ↑p ∣ z (j + 1) (f a) - z j (f a) ^ p := by
      simpa [chain j] using map_dvd (z j) (power a)
    simpa [pi_dvd_iff] using exists_dvd_sub_thetaTwist step
  | succ m ih =>
    refine h.map_mem_rangeMod (fun a ↦ mem_rangeMod.2 ?_) b
    -- Write `β a = f a ^ p + p c`. If `u` and `v` serve for `f a` and `c`, take
    -- `w = φ⁻¹ (u ^ p + p v)`.
    obtain ⟨c, eq : β a - f a ^ p = p * c⟩ := power a
    obtain ⟨u, hu⟩ := mem_rangeMod.1 (ih (f a))
    obtain ⟨v, hv⟩ := mem_rangeMod.1 (ih c)
    obtain ⟨w, root⟩ := (frobenius_bijective p (PreTilt O p)).2 (u ^ p + p * v)
    have source (j) : z (j + 1) (f a) = z j (f a) ^ p + p * z j c := by
      simp [chain j, eq_add_of_sub_eq' eq]
    have target (j) : Θ w (j + 1) = Θ u j ^ p + p * Θ v j := by
      simp [← thetaTwist_frobenius j w, root]
    -- Frobenius contracts, so we gain a power of `p`.
    have close (j) : (p : O) ^ (m + 2) ∣ z (j + 1) (f a) - Θ w (j + 1) := by
      rw [source, target]
      exact pow_succ_dvd_pow_add_mul_sub (pi_dvd_iff.1 hu j) (pi_dvd_iff.1 hv j)
    exact ⟨w, pi_dvd_iff.2 ((add_right_surjective 1).forall.2 close)⟩

/-- Let `f : A → B` be dense away from `g`, so that each element of `B` is a `p`-adic limit of
fractions `f a / f g ^ k`. Let `β : A → B` satisfy `β a ≡ f a ^ p` modulo `p`, and let the maps
`z j : B → O`, `j ∈ ℤ`, satisfy `z (j + 1) ∘ f = z j ∘ β`. Then there is a map `y : B → A_inf` with
`θ φʲ ∘ y = z j` for all `j` and `y ∘ β = φ ∘ y ∘ f`. -/
theorem exists_thetaTwist_eq : ∃ y : B →+* AInf p O,
    (∀ j b, thetaTwist p O j (y b) = z j b) ∧ ∀ a, y (β a) = frobenius (y (f a)) := by
  -- The values `Θ` of `A_inf` form a closed ring, so those of the `z j` come from a point `y`.
  have saturated : (Θ).IsInjectiveMod p := isInjectiveMod_pi_thetaTwist
  have near (b) (m : ℕ) : ∃ w, (p : ℤ → O) ^ m ∣ RingHom.pi z b - Θ w := by
    obtain ⟨w, close⟩ := mem_rangeMod.1 (h.mem_rangeMod_thetaTwist power chain m b)
    exact ⟨w, (pow_dvd_pow _ m.le_succ).trans close⟩
  have mem (b) : RingHom.pi z b ∈ (Θ).range :=
    mem_range_of_forall_pow_dvd_sub saturated.pow_dvd_iff (near b)
  obtain ⟨y, value⟩ := RingHom.exists_comp_eq_of_forall_mem_range saturated.injective _ mem
  replace value (j b) : thetaTwist p O j (y b) = z j b := congr($(value b) j)
  -- The elements `y (β a)` and `φ (y (f a))` have the same values.
  exact ⟨y, value, fun a ↦ saturated.injective <| funext fun j ↦ by simp [value, chain j]⟩

end RingHom.IsDenseAway
