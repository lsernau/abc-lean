import Lib.Chevalley.Group.Conjugacy
import Lib.Padic.Ring.WittValuation

/-!
# Lang's theorem over the Witt vectors

This file proves Lang's theorem for split adjoint groups and their Levi subgroups over the Witt
vectors `W` of an algebraically closed field `k` of large characteristic `p`.
Let `σ` be Frobenius and `H` a Chevalley lattice. For
a group `Λ` of weights, `𝔤_Λ` is the sum of the weight spaces with weights in `Λ`. An automorphism
is *graded* if it preserves weights modulo `Λ`, and *elementary* if it is a product of exponentials
of nilpotent elements of `𝔤_Λ`. Let `G` be the identity component.

If `s` is graded and `e` is elementary, then `e s σ` and `s σ` are conjugate under a graded element
of `G(W)` (`IsLargeCharacteristic.lang_steinberg`). For the proof, join `1` to `e` by a polynomial
path in `t`, which is read in `W(k[t])`. Dwork's trivialisation (`exists_mul_eq_mul_map_frobenius`)
gives a conjugation over `W(k⟦t⟧)`. This has a value at `t = 1`, because Frobenius would raise the
order of a pole. As Levi subgroups are connected, the case of the torus shows that each of their
points in `G(W)` is of the form `h⁻¹ σ(h)` (`IsLargeCharacteristic.exists_lang`). The results are
used for quasi-splitness at good primes (`Lib.Chevalley.Witt.QuasiSplit`) and for ordinary displays
(`Lib.Padic.Display.Ordinary`). The map `W(R) → W(S)` induced by `f : R → S` is `𝒲(f)`.

Reference: Lang, *Algebraic groups over finite fields*, 1956; Steinberg, *Endomorphisms of linear
algebraic groups*, 1968, Thm 10.1; over `W`: Greenberg, *Schemata over local rings II*, 1963, Prop.
3.
-/

open Matrix GeneralLinearGroup IsLocalRing

variable {n p : ℕ} [Fact p.Prime] {H : ChevalleyLattice n} {Λ : AddSubgroup (Fin H.rank → ℤ)}

local notation "σ" => WittVector.frobenius
local notation:max "𝒲(" f ")" => WittVector.map (p := p) f

/-- **Dwork's trivialisation.** Let `R` have characteristic `p` and be complete for the kernel of
a local homomorphism `π`. Let `a` and `b` be automorphisms over `W(R)` that preserve weights modulo
`Λ` and have the same image under `𝒲(π)`. Then there is another one, `G`, with image `1` and
`G b = a σ(G)`. -/
theorem ChevalleyLattice.exists_mul_eq_mul_map_frobenius {R S : Type} [CommRing R] [CommRing S]
    [CharP R p] (π : R →+* S) [IsLocalHom π] [IsAdicComplete (RingHom.ker π) R]
    {a b : GL (Fin n) (WittVector p R)} (ha : a ∈ H.gradedAut _ Λ) (hb : b ∈ H.gradedAut _ Λ)
    (near : a.map 𝒲(π) = b.map 𝒲(π)) :
    ∃ G ∈ H.gradedAut _ Λ, G.map 𝒲(π) = 1 ∧ G * b = a * G.map σ := by
  -- Let `q m` reduce the components modulo `I ^ (m + 1)`. For these maps `W(R)` is separated and
  -- complete, and Frobenius gains one order, as `x ^ p - y ^ p = (x - y) ^ p` for components.
  let I := RingHom.ker π
  let q (m : ℕ) := 𝒲(Ideal.Quotient.mk (I ^ (m + 1)))
  have q_eq_iff {m x y} : q m x = q m y ↔ ∀ d, x.coeff d - y.coeff d ∈ I ^ (m + 1) := by
    simp [q, WittVector.ext_iff, Ideal.Quotient.eq]
  have zero_iff {x y} : q 0 x = q 0 y ↔ 𝒲(π) x = 𝒲(π) y := by
    simp [q_eq_iff, I, sub_eq_zero, WittVector.ext_iff (x := 𝒲(π) x)]
  have separated {x y} (same : ∀ m, q (m + 1) x = q (m + 1) y) : x = y :=
    WittVector.ext <| congrFun <| IsHausdorff.StrictMono.funext' I (strictMono_id.add_const 2)
      fun m d ↦ congr(($(same m)).coeff d)
  have complete {z : ℕ → _} (cauchy : ∀ m, q m (z (m + 1)) = q m (z m)) :
      ∃ x, ∀ m, q m x = q m (z m) := by
    choose c close using fun d ↦ IsPrecomplete.exists_limit_of_succ_sub_mem_pow
      (z := fun m ↦ (z m).coeff d) fun m ↦ q_eq_iff.1 (cauchy m) d
    exact ⟨.mk p c, fun m ↦ q_eq_iff.2 (close · m)⟩
  have power {m x y} (same : q m x = q m y) : q (m + 1) (σ x) = q (m + 1) (σ y) := by
    refine q_eq_iff.2 fun d ↦
      Ideal.pow_le_pow_right (lt_mul_right m.succ_pos (Fact.out : p.Prime).one_lt) ?_
    simpa [WittVector.coeff_frobenius_charP, ← sub_pow_char, pow_mul] using
      Ideal.pow_mem_pow (q_eq_iff.1 same d) p
  -- So the map `T` gains one order, and its iterates `u m` at `1` converge.
  let T (g : GL _ _) := a * g.map σ * b⁻¹
  have gains {m g g'} (same : g.map (q m) = g'.map (q m)) :
      (T g).map (q (m + 1)) = (T g').map (q (m + 1)) := by
    have twisted : (g.map σ).map (q (m + 1)) = (g'.map σ).map (q (m + 1)) :=
      ext fun i j ↦ power congr($same i j)
    simp only [T, map_mul, twisted]
  have start : (T 1).map 𝒲(π) = (1 : GL _ _).map 𝒲(π) := by simp [T, near]
  let u : ℕ → GL _ _ := Nat.rec 1 fun _ ↦ T
  have cauchy : ∀ m, (u (m + 1)).map (q m) = (u m).map (q m) :=
    Nat.rec (ext fun i j ↦ zero_iff.2 congr($start i j)) fun _ ↦ gains
  choose M converges using fun i j ↦ complete (z := (u · i j)) fun m ↦ congr($(cauchy m) i j)
  -- The limit `G` has the image `1`, so it is invertible, and `T` fixes it.
  have one : (of M).map 𝒲(π) = (u 0).map 𝒲(π) := Matrix.ext fun i j ↦ zero_iff.1 (converges i j 0)
  let G : GL _ _ := (isUnit_of_map 𝒲(π) (one.symm.subst (Units.isUnit _))).unit
  have limit (m) : G.map (q m) = (u m).map (q m) := ext (converges · · m)
  have fixed : T G = G := ext fun i j ↦ separated fun m ↦
    congr($((gains (limit m)).trans (limit (m + 1)).symm) i j)
  -- The iterates are graded automorphisms, so `G` is one to every order.
  have mem (m) : G.map (q m) ∈ H.gradedAut _ Λ := limit m ▸ map_mem_gradedAut _
    (m.rec (one_mem _) fun _ _ ↦ by apply_rules [mul_mem, inv_mem, map_mem_gradedAut])
  have aut : G ∈ H.autGroup _ := fun x ↦ Matrix.ext fun i j ↦ separated fun m ↦ by
    simpa only [← map_apply, Matrix.map_mul, H.map_ad, RingHom.comp_mulVec] using!
      congr($((mem (m + 1)).1 _) i j)
  have graded (i j) (outside : H.wt i - H.wt j ∉ Λ) : G.1 i j = 0 :=
    separated fun m ↦ ((mem (m + 1)).2 i j outside).trans (map_zero _).symm
  exact ⟨G, ⟨aut, graded⟩, (Units.ext one).trans (map_one _), (eq_mul_of_mul_inv_eq fixed).symm⟩

open Polynomial

/-- Power series over a field of characteristic `p` have characteristic `p`. -/
instance {k ι : Type} [Field k] [CharP k p] : CharP (MvPowerSeries ι k) p :=
  charP_of_injective_ringHom MvPowerSeries.C_injective p

namespace ChevalleyLattice

/-! ### Lang's equation -/

section

variable {A B : Type} [CommRing A] {a b : GL (Fin n) (WittVector p A)}

/-- Frobenius commutes with the maps `𝒲(f)`. -/
theorem map_map_frobenius [CommRing B] (f : A →+* B) :
    (a.map 𝒲(f)).map σ = (a.map σ).map 𝒲(f) :=
  congr(a.map $(WittVector.frobenius_comp_map f))

variable (hA : H.IsLargeCharacteristic (WittVector p A))
include hA

/-- **Solvability of Lang's equation descends to a valuation ring.** Let `A` be a perfect valuation
ring with the fraction field `B`, let `W(A)` have large characteristic for `H`, and let `a` and
`b` be invertible matrices over `W(A)`. Let `σ` be
Frobenius and `G` the identity component. If `h b = a σ(h)` has a solution in `G(W(B))` that
preserves weights modulo `Λ`, then it has one in `G(W(A))`. -/
theorem IsLargeCharacteristic.exists_map_frobenius_eq_of_isFractionRing [IsDomain A]
    [ValuationRing A] [CharP A p] [PerfectRing A p] [Field B] [CharP B p] [Algebra A B]
    [IsFractionRing A B] {h} (hh : h ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ)
    (eq : h * b.map 𝒲(algebraMap A B) = a.map 𝒲(algebraMap A B) * h.map σ) :
    ∃ κ ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ, κ * b = a * κ.map σ := by
  -- The entries of `h` lie in `W(A)`, since Frobenius would raise the order of a pole.
  have injective := WittVector.map_injective (p := p) _ (IsFractionRing.injective A B)
  have solved : h.map σ = a⁻¹.map 𝒲(algebraMap A B) * h * b.map 𝒲(algebraMap A B) := by
    simp [mul_assoc, eq]
  have integral : h.1 ∈ 𝒲(algebraMap A B).range.matrix :=
    WittVector.mem_range_of_map_frobenius_eq (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
      (congrArg Units.val solved)
  obtain ⟨κ, inner, rfl⟩ := (hA.mem_map_classStabilizer_iff injective hh.1).2 integral
  exact ⟨κ, ⟨inner, (map_mem_gradedAut_iff injective).1 hh.2⟩,
    map_injective injective (by rw [map_mul, map_mul, eq, map_map_frobenius])⟩

/-- **Solutions of Lang's equation specialise.** Let `W(A)` have large characteristic for `H`, and
let `a`, `b` be invertible matrices over it. Let `i` embed `A` in a domain `B` of characteristic
`p`, and let `x` be a ring map from `A` to an algebraically closed field `k`. If `h b = a σ(h)`,
read through `i`, has a graded solution in `G(W(B))`, then read through `x` it has one in
`G(W(k))`. -/
theorem IsLargeCharacteristic.exists_map_frobenius_eq [CommRing B] [IsDomain B] [CharP B p]
    {i : A →+* B} (injective : Function.Injective i) {k : Type} [Field k] [IsAlgClosed k]
    (x : A →+* k) {h} (hh : h ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ)
    (eq : h * b.map 𝒲(i) = a.map 𝒲(i) * h.map σ) :
    ∃ κ ∈ H.identityComponent _ ⊓ H.gradedAut _ Λ, κ * b.map 𝒲(x) = a.map 𝒲(x) * κ.map σ := by
  -- Embed `B` in an algebraically closed field `K`. The map `x` extends to a valuation ring `V` of
  -- `K`.
  let K := AlgebraicClosure (FractionRing B)
  let e := algebraMap B K
  obtain ⟨V, ψ, π, -, restricts, rfl⟩ := (e.comp i).exists_valuationSubring_comp_eq x
    (by simp +contextual [e, map_eq_zero_iff i injective])
  -- Over `W(K)` the equation has coefficients in `W(V)`, so it has a solution `κ` there.
  have restrict (g : GL (Fin n) _) :
      (g.map 𝒲(ψ)).map 𝒲(algebraMap V K) = (g.map 𝒲(i)).map 𝒲(e) :=
    congr(g.map 𝒲($restricts))
  obtain ⟨κ, hκ, integral⟩ : ∃ κ ∈ _, κ * b.map 𝒲(ψ) = a.map 𝒲(ψ) * κ.map σ :=
    (hA.map 𝒲(ψ)).exists_map_frobenius_eq_of_isFractionRing (map_mem_inf 𝒲(e) hh)
      (by rw [restrict, restrict, map_map_frobenius, ← map_mul, eq, map_mul])
  -- Specialise it.
  refine ⟨κ.map 𝒲(π), map_mem_inf _ hκ, ?_⟩
  simpa only [map_mul, ← map_map_frobenius] using! congr(($integral).map 𝒲(π))

end

variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  (hW : H.IsLargeCharacteristic (WittVector p k)) {e g s : GL (Fin n) (WittVector p k)}
include hW

local notation "𝕎" => WittVector p k

/-- **The theorem of Lang and Steinberg.** Let the automorphism `s` over `W` preserve weights modulo
`Λ`, and let `e` be a product of exponentials of nilpotent elements of `𝔤_Λ`. Then some graded
`h ∈ G(W)` conjugates `e s σ` to `s σ`, that is, `h e s = s σ(h)`. -/
theorem IsLargeCharacteristic.lang_steinberg (hs : s ∈ H.gradedAut 𝕎 Λ)
    (he : e ∈ H.elementaryGroup (H.weightSpace 𝕎 Λ)) :
    ∃ h ∈ H.identityComponent 𝕎 ⊓ H.gradedAut 𝕎 Λ, h * (e * s) = s * h.map σ := by
  -- Let the path `B` lead from `1` to `e`. Put the Teichmüller representative `[t]` for `t`.
  obtain ⟨B, hB, start : B.map (evalRingHom 0) = 1, finish : B.map (evalRingHom 1) = e⟩ :=
    exists_polynomial_path_of_mem_elementaryGroup he
  let τ : 𝕎[X] →+* WittVector p k[X] := eval₂RingHom 𝒲(C) (WittVector.teichmuller p X)
  have value (t) (g : GL (Fin n) _) :
      (g.map τ).map 𝒲(evalRingHom t) = g.map (evalRingHom (WittVector.teichmuller p t)) := by
    have comm : 𝒲(evalRingHom t).comp τ = evalRingHom (WittVector.teichmuller p t) :=
      ringHom_ext (fun w ↦ WittVector.ext fun _ ↦ by simp [τ]) (by simp [τ])
    exact congr(g.map $comm)
  let a := (s.map C).map τ
  let b := (B * s.map C).map τ
  -- So `a` is the constant `s`, and `b` leads from `s` to `e s`.
  have a_at (t) : a.map 𝒲(evalRingHom t) = s := by simp [a, value]
  have b_zero : b.map 𝒲(evalRingHom 0) = s := by simp [b, value, start]
  have b_one : b.map 𝒲(evalRingHom 1) = e * s := by simp [b, value, finish]
  have ha : a ∈ H.gradedAut _ Λ := map_mem_gradedAut τ (map_mem_gradedAut C hs)
  have hb : b ∈ H.gradedAut _ Λ :=
    map_mem_gradedAut τ (mul_mem (elementaryGroup_le_gradedAut hB) (map_mem_gradedAut C hs))
  -- Expand in power series. The trivialisation `G` lies in the identity component, as `G(0) = 1`.
  let c : _ →+* WittVector p (MvPowerSeries Unit k) := 𝒲(coeToPowerSeries.ringHom)
  let π : MvPowerSeries Unit k →+* k := MvPowerSeries.constantCoeff
  have origin (g : GL (Fin n) _) : (g.map c).map 𝒲(π) = g.map 𝒲(evalRingHom 0) :=
    ext fun _ _ ↦ WittVector.ext fun _ ↦ (constantCoeff_coe _).trans (coeff_zero_eq_eval_zero _)
  obtain ⟨G, hG, one : G.map 𝒲(π) = 1, formal : G * b.map c = a.map c * G.map σ⟩ :=
    exists_mul_eq_mul_map_frobenius π (map_mem_gradedAut c ha) (map_mem_gradedAut c hb)
      (by rw [origin, origin, a_at, b_zero])
  have : IsLocalRing (WittVector p _) := (π.comp WittVector.constantCoeff).domain_isLocalRing
  have inner : G ∈ H.identityComponent _ := by
    -- This group is the class stabiliser for `Λ = ⊥`, so test at the point `π`, where `G` is `1`.
    rw [← (hW.map (c.comp 𝒲(C))).map_mem_classStabilizer_iff 𝒲(π) hG.1, one]
    exact one_mem _
  -- The solution `G` over `W(k⟦t⟧)` specialises to a solution `κ` at `t = 1`.
  obtain ⟨κ, hκ, eq : κ * b.map 𝒲(evalRingHom 1) = a.map 𝒲(evalRingHom 1) * κ.map σ⟩ :=
    (hW.map 𝒲(C)).exists_map_frobenius_eq (coe_injective k) (evalRingHom 1) ⟨inner, hG⟩ formal
  exact ⟨κ, hκ, by rwa [a_at, b_one] at eq⟩

/-- **Frobenius fixes a chamber.** Let `s` preserve weights modulo `Λ`. For some graded `h ∈ G(W)`
the element `h⁻¹ s σ(h)` normalises the torus, and no wall of a root in `Λ` separates a given
cocharacter `ρ` from its image `w ρ`. For a regular `ρ`, the action `w` fixes the chamber of `ρ` for
the roots in `Λ`. -/
theorem IsLargeCharacteristic.exists_frobenius_conj_preserving_chamber (ρ)
    (hs : s ∈ H.gradedAut 𝕎 Λ) : ∃ h ∈ H.identityComponent 𝕎 ⊓ H.gradedAut 𝕎 Λ, ∃ w,
      H.Induces (h⁻¹ * (s * h.map σ)) w ∧ H.SameSide ρ (w ρ) (H.wt ⁻¹' Λ) := by
  -- Some elementary multiple `g s` normalises the torus, and a lift `r` of the Weyl group moves the
  -- chamber back.
  obtain ⟨g, hg, w, normalises : H.Induces (g * s) w⟩ := hW.exists_mul_normalizes_torus hs
  obtain ⟨z, hz, side⟩ := H.exists_mem_reflectionGroup_sameSide (w ρ) ρ (H.wt ⁻¹' Λ)
  obtain ⟨r, hr, lift : H.Induces r z⟩ := hW.exists_induces_of_mem_reflectionGroup hz
  obtain ⟨h, hh, lang : h * (r * g * s) = s * h.map σ⟩ := hW.lang_steinberg hs (mul_mem hr hg)
  exact ⟨h, hh, z * w, by simpa [← lang, mul_assoc] using lift.mul normalises, side⟩

omit hW in
/-- Lang's theorem for units: every unit of `W` is `c⁻¹ σ(c)` for some unit `c`. -/
theorem _root_.WittVector.exists_map_frobenius_eq_mul (u : 𝕎ˣ) :
    ∃ c : 𝕎ˣ, c.map (σ).toMonoidHom = c * u := by
  -- There is a nonzero solution `x`. It is a unit times a power of `p`, which cancels.
  have digit : u.1.coeff 0 ≠ 0 := (u.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨x, ne, rotation⟩ : ∃ x ≠ 0, σ x * 1 = x * u.1 :=
    ⟨_, WittVector.frobeniusRotation_ne_zero p (a₁ := 1) (by simp) digit,
      WittVector.frobenius_frobeniusRotation p (by simp) digit⟩
  obtain ⟨m, c, rfl⟩ := WittVector.exists_eq_pow_p_mul' x ne
  exact ⟨c, Units.ext (by simpa [mul_assoc, NeZero.ne p] using rotation)⟩

/-- Lang's theorem for the split torus: every point of `T(W)` is `c⁻¹ σ(c)` for some `c ∈ T(W)`. -/
theorem IsLargeCharacteristic.exists_lang_of_mem_torus (hg : g ∈ H.torus _) :
    ∃ c ∈ H.torus _, c * g = c.map σ := by
  obtain ⟨u, rfl⟩ := hW.mem_torus_iff.1 hg
  choose c hc using fun a ↦ WittVector.exists_map_frobenius_eq_mul (u a)
  exact ⟨H.torusPoint c, torusPoint_mem, by simp only [map_torusPoint, hc, ← map_mul, Pi.mul_def]⟩

/-- **Lang's theorem** for a Levi subgroup: every `g ∈ G(W)` that centralises a cocharacter `ν` is
`h⁻¹ σ(h)` for some `h ∈ G(W)` that centralises `ν`. -/
theorem IsLargeCharacteristic.exists_lang {ν} (inner : g ∈ H.identityComponent 𝕎)
    (levi : g ∈ H.levi 𝕎 ν) :
    ∃ h ∈ H.identityComponent 𝕎 ⊓ H.levi 𝕎 ν, h * g = h.map σ := by
  -- Write `g = e t` with `e` elementary and `t = c⁻¹ σ(c)` in the torus. It is conjugate to `t`.
  obtain ⟨e, he, t, ht, rfl⟩ := hW.exists_mul_eq_of_mem_levi inner levi
  obtain ⟨c, hc, torus : c * t = c.map σ⟩ := hW.exists_lang_of_mem_torus ht
  obtain ⟨h, hh, lang : h * (e * t) = t * h.map σ⟩ :=
    hW.lang_steinberg (gradedAut_mono bot_le ht) he
  exact ⟨c * h, mul_mem (torus_le_inf hc) hh, by rw [mul_assoc, lang, ← mul_assoc, torus, map_mul]⟩

end ChevalleyLattice
