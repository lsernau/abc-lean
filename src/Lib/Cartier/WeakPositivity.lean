import Lib.Cartier.Generation
import Lib.Cartier.Period.SecondKind
import Lib.Pluricanonical.Relative

/-!
# Weak positivity

This file proves a form of the weak positivity of direct images of pluricanonical bundles, for
function fields. Let `k ⊆ Ω ⊆ L` be fields of characteristic zero, with `L` finitely generated over
`k`, and `t` a transcendence basis, with `q` elements, of the base `Ω / k`. On the total space
`L / k` let `K` be the canonical divisor and `H` the divisor of poles of `t`. For `m > 0` the
sections of `m (K + (q + 2) H)` span, over `Ω`, the regular `m`-canonical forms of the fibre
(`span_twistedPluriforms_eq`).

A form `f` on the fibre is a multiple over `Ω` of a section of `m K + e H` for some *twist* `e`. We
compute in the ultraproduct of the reductions modulo the primes `p = m i + 1`. There a section `f`
is the image, under the Cartier operator `Φ`, of a sum of terms `a f^(p - i) r`, where `r` is a
polynomial of degree `O(p)` in functions on the base and `a` is of the second kind: its poles on the
fibre are those of exact forms, which `Φ` kills. At other divisors almost all multipliers in `t`
remove the pole of `a` (`multipliers`). The operator divides pole orders by `p`, so any twist above
`(q + 2) m` can be lowered. A *combination* has its coefficients in the ultraproduct of the
constants (`constantSpan`). The theorem is used in `Lib.Pluricanonical.FibrePower`.

Reference: Viehweg, Weak positivity and the additivity of the Kodaira dimension for certain fibre
spaces, 1983, 3; Popa, Schnell, On direct images of pluricanonical bundles, 2014, Prop. 1.2, Thm
1.4; Ejiri, Weak positivity theorem and Frobenius stable canonical rings of geometric generic
fibers, arXiv 1508.00484, Thm 1.1, 1.4(iii).
-/

open Cartier Reduction Filter Set Submodule IsScalarTower

namespace FunctionField

variable {k Ω L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L]
  [Algebra Ω L] [Fintype τ] [Fintype κ] [DecidableEq κ] {d m e : ℕ} {f : L}
  {t : τ → Ω} (ht : IsTranscendenceBasis k t)
include ht

/-- **The Cartier operator divides poles by `p`.** Write the primes as `p = (m + 1) i + 1`. The
Cartier operator `Φ` of `dz` takes forms `y (dz)^(p m + 1)` to forms `Φ y (dz)^(m + 1)`. Let `H` be
the poles of the coordinates `t` of `Ω`, and let `e ≥ (|τ| + 2) (m + 1)`. At a prime divisor `O` let
`f (dz)^(m + 1)` have poles at most `(e + 1) H`, and let `a` be regular in case `O` contains `Ω`.
Then for `y = a f^(p - i) w` the form `Φ y (dz)^(m + 1)` has poles at most `e H`. Here
`f^(p - i) = f (f^i)^m` (`powPredDiv` is `f^i`), and `w` runs over almost all multipliers in `t`
(`multipliers`). Poles are tested by a function `β` with `β, β tᵢ ∈ O` and by vector fields `v` that
preserve `O`. -/
theorem eventually_cartier_poles_le {R : Reduction k L} {z : κ → L}
    (hz : IsTranscendenceBasis k z) (large : (Fintype.card τ + 2) * (m + 1) ≤ e)
    {O : ValuationSubring L} (hO : IsDivisorial k O) {β : L} (hβ : β ∈ O)
    (cancels : ∀ l, β * algebraMap Ω L (t l) ∈ O)
    (hf : β ^ (e + 1) * f ∈ formsAt k ∅ O z (m + 1)) {a : L} (ha : O.IsOver Ω → a ∈ O)
    {v : κ → Derivation k L L} (tangent : ∀ i, IsTangentAt ∅ O (v i)) :
    ∀ᶠ w in R.multipliers t, (β ^ e * jacobian v z ^ (m + 1)) •
      R.cartier z (a • f • R.powPredDiv (m + 1) f ^ m * w) ∈ R.constantSpan O := by
  -- Let `φ(s) = s^i`, and let `g` and `b` be the values of `dz` and of the form on `v`. The known
  -- bound has poles `β^(q + 1) g`; apply it to `u^p y`, where `β^(q + 1) g u = β^e g^(m + 1)`.
  set q := Fintype.card τ
  set φ : L →* R.Ultraproduct := R.powPredDiv (m + 1)
  set g := jacobian v z
  let b := β ^ (e + 1) * f * g ^ (m + 1)
  have hb : b ∈ O := hf v tangent
  obtain ⟨r, he : e = (q + 2) * (m + 1) + r⟩ := Nat.exists_eq_add_of_le large
  let u := β ^ ((q + 2) * m + 1 + r) * g ^ m
  have factor : β ^ (q + 1) * g * u = β ^ e * g ^ (m + 1) := by
    simp only [u, he]
    ring
  -- As `Φ (u^p y) = u Φ y`, it suffices to bound the image of `u^p y`.
  suffices ∀ᶠ w in R.multipliers t, (β ^ (q + 1) * g) •
      R.cartier z (R.frob u * a • f • φ f ^ m * w) ∈ R.constantSpan (algebraMap L L '' O) by
    simpa [mul_assoc (R.frob u), cartier_frob_mul, smul_smul (_ * g), factor,
      -Algebra.mul_smul_comm] using this
  -- With one more `g`, the factor `u^p` turns `f^(p - i)` into `b^(p - i)`, at the cost of a power
  -- `β^(q + 2)` that one factor `φ(β)` holds. So the product is `a` times a regular function.
  obtain ⟨ρ, ρ_mem : ρ ∈ R.internalRing O, divisible : φ β = β ^ (q + 2) • ρ⟩ :=
    R.exists_powPredDiv_eq_pow_smul m.add_one_pos hβ _
  have factors : g • (R.frob u * a • f • φ f ^ m) = a • b • (φ (b ^ m * β ^ r) * ρ) := by
    have power : ∀ s : L, R.frob s = s • φ s ^ (m + 1) :=
      R.frob_eq_smul_powPredDiv_pow m.add_one_pos
    simp only [b, u, he, map_mul, map_pow, Algebra.smul_def, power, divisible]
    ring
  have regular : b • (φ (b ^ m * β ^ r) * ρ) ∈ R.internalRing O :=
    smul_mem_internalRing hb
      (mul_mem (powPredDiv_mem_internalRing (mul_mem (pow_mem hb m) (pow_mem hβ r))) ρ_mem)
  -- Its image has poles at most `β^(q + 1) g`, as the multipliers remove the pole of `a`.
  exact eventually_smul_cartier_mem_constantSpan hz hO ht tangent hβ cancels ha
    (by simpa using regular) factors

variable [IsScalarTower k Ω L] [DecidableEq τ] (fg : Algebra.EssFiniteType k L)
include fg

/-- **Lowering the twist.** Let `K` be the canonical divisor of `L / k`, and `H` the divisor of
poles of the `|τ|` coordinates `x` of the base `Ω`. For `e ≥ (|τ| + 2) (m + 1)`, a section of
`(m + 1) K + (e + 1) H` is a linear combination over `Ω` of sections of `(m + 1) K + e H`. -/
theorem mem_span_twistedPluriforms {y : Fin d → L} (hy : IsTranscendenceBasis Ω y)
    (large : (Fintype.card τ + 2) * (m + 1) ≤ e) {x} (hx : x = algebraMap Ω L ∘ t)
    (hf : f ∈ twistedPluriforms k (Sum.elim x y) (m + 1) (e + 1) x) :
    f ∈ span Ω (twistedPluriforms k (Sum.elim x y) (m + 1) e x : Set L) := by
  -- Put `φ = f^i`, where `p = (m + 1) i + 1`. Take `η` with `Φ η = 1` and `φ η = ∑ a rₐ`, where the
  -- `a ∈ L` are of the second kind: at each divisor of the fibre, regular up to an exact
  -- coefficient.
  obtain rfl | ne := eq_or_ne f 0
  · simp
  subst hx
  set x := algebraMap Ω L ∘ t
  have : CharZero Ω := Algebra.charZero_of_charZero k Ω
  obtain ⟨R⟩ := nonempty_reduction fg
  let Φ := R.cartier (Sum.elim x y)
  let φ := R.powPredDiv (m + 1) f
  obtain ⟨η, one : Φ η = 1, expansion : φ * η ∈ _⟩ := R.exists_period hy m.add_one_pos ne
    (mem_pluriforms_of_mem_twistedPluriforms fg ht hf) ht
  -- With `ψ = f^p / φ`, the form `f` is the image of `f^p η = ψ φ η`.
  let ψ := f • φ ^ m
  have power : R.frob f = ψ * φ := by
    rw [R.frob_eq_smul_powPredDiv_pow m.add_one_pos, smul_mul_assoc, pow_succ]
  have image : Φ (ψ * (φ * η)) = f • 1 := by rw [← mul_assoc, ← power, cartier_frob_mul, one]
  have basis := ht.sumElim_algebraMap hy
  have polynomial : ψ ∈ R.internalRing univ :=
    smul_mem_internalRing trivial (pow_mem (powPredDiv_mem_internalRing trivial) m)
  refine mem_span_twistedPluriforms_of_cartier_eq basis ht polynomial expansion
    (fun a second O hO β hβ cancels v tangent ↦ ?_) image
  -- Let `a` be of the second kind. If `O` contains `Ω`, it is a prime divisor of the fibre.
  -- There replace `a` by a regular `s`.
  obtain ⟨s, regular, exact⟩ :
      ∃ s, (O.IsOver Ω → s ∈ O) ∧ a - s ∈ R.exactCoeffs Ω (m + 1) y f := by
    by_cases base : O.IsOver Ω
    · obtain ⟨_, exact, s, regular, rfl⟩ := mem_sup.1 (second O (hO.of_isOver fg base))
      exact ⟨s, fun _ ↦ regular, by simpa⟩
    · exact ⟨a, base.elim, by simp⟩
  have bound : ∀ᶠ w in R.multipliers t,
      (β ^ e * jacobian v (Sum.elim x y) ^ (m + 1)) • Φ (s • ψ * w) ∈ R.constantSpan O :=
    eventually_cartier_poles_le ht basis large hO hβ cancels (hf O hO β hβ cancels) regular tangent
  -- The operator kills the exact forms `w (a - s) / φ`, as the multipliers `w` come from the base.
  filter_upwards [bound, eventually_mem_internalRing t] with w bound hw
  have killed : Φ (w * (a - s) • φ⁻¹) = 0 := cartier_mul_eq_zero_of_mem_exactTopForms hy ht hw exact
  have split : a • ψ * w = s • ψ * w + R.frob f * (w * (a - s) • φ⁻¹) := by
    simp only [power, Algebra.smul_def, map_sub]
    field [show φ ≠ 0 from powPredDiv_ne_zero ne]
  rwa [split, map_add, cartier_frob_mul, killed, smul_zero, add_zero]

/-- **Weak positivity** (Viehweg; Popa, Schnell). Let `m > 0`. Over the base, the sections of
`m (K + (|τ| + 2) H)` on the total space span the regular `m`-canonical forms of the fibre. Here `K`
is the canonical divisor and `H` the polar divisor of the base coordinates `t`. The source has
`|τ| + 1` in place of `|τ| + 2`. -/
theorem span_twistedPluriforms_eq {y : κ → L} (hy : IsTranscendenceBasis Ω y) (pos : 0 < m) :
    span Ω (twistedPluriforms k (Sum.elim (algebraMap Ω L ∘ t) y) m ((Fintype.card τ + 2) * m)
      (algebraMap Ω L ∘ t) : Set L) = pluriforms Ω y m := by
  refine le_antisymm (span_le.2 fun _ ↦ mem_pluriforms_of_mem_twistedPluriforms fg ht)
    fun f hf ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 pos
  -- A multiple `δ f` is a section with some twist `e`.
  obtain ⟨δ, δ_ne, e, cleared⟩ := exists_smul_mem_twistedPluriforms fg ht hy hf
  -- Number the coordinates of the fibre. The spaces of sections do not depend on the numbering.
  set x := algebraMap Ω L ∘ t
  let n := (Fintype.equivFin κ).symm
  let order := (Equiv.refl τ).sumCongr n
  have numbered : Sum.elim x y ∘ order = Sum.elim x (y ∘ n) := Sum.elim_comp_map ..
  rw [← twistedPluriforms_comp_equiv order, numbered] at cleared ⊢
  -- Lower the twist step by step.
  set c := (Fintype.card τ + 2) * (m + 1)
  let M (e) := span Ω (twistedPluriforms k (Sum.elim x (y ∘ n)) (m + 1) (c + e) x : Set L)
  have first : f ∈ M e :=
    (smul_mem_iff _ δ_ne).1 (subset_span (twistedPluriforms_mono le_add_self cleared))
  have lower : Antitone M := antitone_nat_of_succ_le fun _ ↦
    span_le.2 fun _ ↦ mem_span_twistedPluriforms ht fg (hy.comp_equiv n) le_self_add rfl
  exact lower e.zero_le first

end FunctionField
