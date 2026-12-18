import Lib.Chevalley.Group.Bruhat
import Lib.Chevalley.RootSystem.ReflectionGroup

/-!
# The identity component

This file decides which automorphisms of a split semisimple Lie algebra `H` over `ℤ` lie in its
Chevalley group `G`, the *identity component*, over rings of large characteristic (the positive
integers up to `H.characteristicBound` are units). Let `W` be the Weyl group. An automorphism
*induces* `w` if it normalises the torus and acts on the cocharacters by `w`, and is *graded* if it
preserves weights modulo a subgroup `Λ` of the root lattice. A cocharacter `ρ` is *regular* if it
vanishes on no root; two cocharacters lie in one closed chamber if no wall separates them.

The invariant is the *type* of a filtration: if an element of `G` maps the filtration by degrees for
`ν` into that for `μ`, then `ν` and `μ` are conjugate under `W`
(`MapsFiltration.exists_mem_weylGroup`). For the proof, a general translate of the filtration is
opposite to those of `-ν` and `-μ`. So an element of `G` induces only elements of `W`
(`Induces.mem_weylGroup`), and over a local ring Levi subgroups are connected
(`exists_mul_eq_of_mem_levi`). Over such a ring, membership in `G`, or in `G` times the graded
automorphisms, can be tested at any one point (`map_mem_classStabilizer_iff`), so it descends to
subrings. This is used in `Lib.Chevalley.Building` and `Lib.Chevalley.Witt`.

Reference: Bourbaki, Lie Groups and Lie Algebras, VI §1.5;
Humphreys, Introduction to Lie Algebras and Representation Theory, 1972, Thm 10.3; Steinberg,
Lectures on Chevalley Groups, 1967.
-/

open Matrix IsLocalRing

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R S k : Type} [CommRing R] [CommRing S] [Field k]
  {ν μ : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)} {g : GL (Fin n) R}
  {w : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)}

/-! ### The type of a filtration -/

/-- Let `g` map the filtration of `ν` into that of `μ`, and let `v` preserve the opposite
filtration, that of `-ν`. If the principal minors of `v g` are units, then `ν = μ`. -/
theorem MapsFiltration.eq_of_isUnit_principalMinor [Nontrivial R] (hg : H.MapsFiltration ν μ g) {v}
    (hv : v ∈ H.parabolic R (-ν)) (unit : ∀ S, IsUnit ((v * g).1.principalMinor S)) : ν = μ := by
  suffices le : ∀ i, H.degree ν i ≤ H.degree μ i from
    H.degree_injective (funext fun i ↦ by grind [le i, le (H.oppositeRoot i)])
  -- Otherwise the row `i` of `g` vanishes on the set `S` of the degrees at least that of `i`. As
  -- `v` is triangular, the block of `v g` on `S` is the product of the blocks of `v` and `g`.
  refine fun i ↦ le_of_not_gt fun lt ↦ ?_
  let S : Finset (Fin n) := {j | H.degree ν i ≤ H.degree ν j}
  have singular : g.1.principalMinor S = 0 :=
    det_eq_zero_of_row_eq_zero ⟨i, by simp [S]⟩ fun j ↦ hg i j (by grind)
  have product : (v * g).1.principalMinor S = v.1.principalMinor S * g.1.principalMinor S :=
    principalMinor_mul fun a _ _ _ c _ ↦ mul_eq_zero_of_left (hv.2 a c (by grind [degree_neg])) _
  exact (unit S).ne_zero (by rw [product, singular, mul_zero])

/-- Over a nonzero ring of large characteristic, let `g ∈ G` map the filtration by degrees for `ν`
into that for `μ`. If `ν` and `μ` lie in one closed Weyl chamber, that is no wall separates them,
then `ν = μ`. -/
theorem MapsFiltration.eq_of_sameSide [Nontrivial R] (hg : H.MapsFiltration ν μ g)
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R) (side : H.SameSide ν μ) :
    ν = μ := by
  -- Both `-ν` and `-μ` lie in the closed chamber of some `ρ`. Pass to an infinite field `K` and to
  -- an elementary multiple `e` of `g`.
  obtain ⟨ρ, hρ, hν : H.SameSide ρ (-ν), hμ : H.SameSide ρ (-μ)⟩ := side.neg.exists_isRegular
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal R
  let K := AlgebraicClosure 𝔪.ResidueField
  let f := algebraMap R K
  obtain ⟨e, elementary, t, ht, eq : e * t = g.map f⟩ := exists_mul_eq_of_mem_sup (mem.2 K f)
  have he : H.MapsFiltration ν μ e :=
    eq_mul_inv_of_mul_eq eq ▸ (hg.map f).mul (torus_le_parabolic (inv_mem ht)).2
  -- Choose `x = v c` such that `x` and `x e` have unit principal minors, with `v` in `U_ρ`. As
  -- `c` and `c e` map the filtrations of `μ` and `ν` into that of some `η`, we get `μ = η = ν`.
  have : Infinite (ResidueField K) := .of_injective _ (residue K).injective
  obtain ⟨x, hx, units : ∀ S, IsUnit (x.1.principalMinor S) ∧
      IsUnit ((x * e).1.principalMinor S)⟩ :=
    exists_isUnit_principalMinor (Λ := ⊤) (by simpa using elementary)
  obtain ⟨v, hv, c, η, rfl, maps : H.MapsFiltration μ η c⟩ :=
    (hR.map f).exists_mapsFiltration (π := .id K) Function.surjective_id hρ μ hx
  calc ν = η := (maps.mul he).eq_of_isUnit_principalMinor (unipotentRadical_le_parabolic hν hv)
        fun S ↦ mul_assoc v c e ▸ (units S).2
    _ = μ := .symm <| maps.eq_of_isUnit_principalMinor (unipotentRadical_le_parabolic hμ hv)
        fun S ↦ (units S).1

/-- **The type of a filtration.** Over a nonzero ring of large characteristic, if `g ∈ G` maps the
filtration of `ν` into that of `μ`, then `w ν = μ` for some `w` in `W`. -/
theorem MapsFiltration.exists_mem_weylGroup [Nontrivial R] (hg : H.MapsFiltration ν μ g)
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R) :
    ∃ w : H.weylGroup, w ν = μ := by
  -- Some `w ν` lies in a closed chamber that holds `μ`, and a lift `r` of `w⁻¹` moves it back to
  -- `ν`.
  obtain ⟨w, -, side : H.SameSide μ (w ν)⟩ := H.exists_mem_reflectionGroup_sameSide ν μ
  obtain ⟨r, hr, induces⟩ := hR.exists_induces_weylGroup w⁻¹
  have back : H.MapsFiltration (w ν) ν r := by simpa using induces.mapsFiltration (w ν)
  exact ⟨w, (hg.mul back).eq_of_sameSide hR
    (mul_mem mem (H.elementaryGroup_le_identityComponent hr)) side.symm⟩

/-! ### The normaliser of the torus -/

/-- Over a nonzero ring of large characteristic, an element of `G` that normalises the torus acts on
the cocharacters by an element of the Weyl group. -/
theorem Induces.mem_weylGroup [Nontrivial R] (hg : H.Induces g w) (hR : H.IsLargeCharacteristic R)
    (mem : g ∈ H.identityComponent R) : w ∈ H.weylGroup := by
  -- Otherwise some `ν` has `z ν ≠ w ν` for all `z` in `W`. But `ν` and `w ν` have the same type.
  by_contra notMem
  have differ (z : H.weylGroup) : ∃ a η, (z η - w η) a ≠ 0 := by
    by_contra! same
    obtain rfl : z = w := LinearEquiv.ext fun η ↦ sub_eq_zero.1 (funext (same · η))
    exact notMem z.2
  choose a differ using differ
  obtain ⟨ν, generic : ∀ z : H.weylGroup, (z ν - w ν) (a z) ≠ 0⟩ :=
    Module.Dual.exists_forall_apply_ne_zero
      (fun z ↦ .proj (a z) ∘ₗ (z.1.toLinearMap - w.toLinearMap)) differ
  obtain ⟨z, same : z ν = w ν⟩ := (hg.mapsFiltration ν).exists_mem_weylGroup hR mem
  simpa [same] using generic z

/-- **Levi subgroups are connected.** Over a local ring of large characteristic, an element of `G`
that centralises the cocharacter `ν` is a product `e t`, where `t` lies in the torus and `e` is a
product of exponentials of nilpotent elements of degree zero. -/
theorem IsLargeCharacteristic.exists_mul_eq_of_mem_levi [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (mem : g ∈ H.identityComponent R)
    (levi : g ∈ H.levi R ν) :
    ∃ e ∈ H.elementaryGroup (H.weightSpace R (AddSubgroup.perp ν)), ∃ t ∈ H.torus R, e * t = g := by
  -- Some `e g` normalises the torus. It acts by an element of `W` that fixes `ν`, a product of
  -- reflections in roots of degree zero. Lift these.
  obtain ⟨e, he, w, induces : H.Induces (e * g) w⟩ := hR.exists_mul_normalizes_torus levi
  have weyl : w ∈ H.weylGroup :=
    induces.mem_weylGroup hR (mul_mem (H.elementaryGroup_le_identityComponent he) mem)
  have fixes : w ν = ν :=
    induces.mem_gradedAut_iff_apply_eq.1 (mul_mem (elementaryGroup_le_gradedAut he) levi)
  obtain ⟨r, hr, lift : H.Induces r w⟩ := hR.exists_induces_of_mem_reflectionGroup
    (mem_reflectionGroup_of_apply_eq (w := ⟨w, weyl⟩) fixes)
  exact ⟨e⁻¹ * r, mul_mem (inv_mem he) hr, _, lift.inv_mul_mem_torus induces, by simp [mul_assoc]⟩

/-- Whether an element of the normaliser of the torus keeps the weights modulo `Λ` depends only on
its action on the cocharacters. -/
theorem Induces.mem_gradedAut_of_induces [Nontrivial S] (hg : H.Induces g w) {s : GL (Fin n) S}
    (hs : H.Induces s w) (graded : s ∈ H.gradedAut S Λ) : g ∈ H.gradedAut R Λ := by
  refine ⟨hg.mem, fun i j ↦ not_imp_comm.1 fun ne ↦ ?_⟩
  -- Both `j` and the index `σ i` given by `s` carry the weight that `w` takes to that of `i`.
  obtain ⟨σ, perm⟩ := hs.exists_perm graded
  have same : H.wt j = H.wt (σ i) := dotProduct_eq _ _ fun τ ↦
    (hg.degree_eq_of_apply_ne_zero ne τ).symm.trans ((perm i).2 τ)
  exact same ▸ (perm i).1

/-- A unipotent radical for the roots in `Λ` lies in `G` and consists of graded automorphisms. -/
theorem unipotentRadical_le_inf :
    H.unipotentRadical R ν Λ ≤ H.identityComponent R ⊓ H.gradedAut R Λ :=
  le_inf H.elementaryGroup_le_identityComponent unipotentRadical_le_gradedAut

/-- So does the torus. -/
theorem torus_le_inf : H.torus R ≤ H.identityComponent R ⊓ H.gradedAut R Λ :=
  le_inf torus_le_identityComponent (gradedAut_mono bot_le)

/-- A closed chamber meets each orbit of the Weyl group at most once: if no wall separates `ν` from
a conjugate `μ = w ν`, then `ν = μ`. -/
theorem SameSide.eq_of_apply_eq {w : H.weylGroup} (side : H.SameSide ν μ) (eq : w ν = μ) :
    ν = μ := by
  subst eq
  obtain ⟨s, hs, induces⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_induces_weylGroup (R := ℚ) w
  exact (induces.mapsFiltration ν).eq_of_sameSide H.isLargeCharacteristic_of_charZero
    (H.elementaryGroup_le_identityComponent hs) side

/-! ### Descent -/

/-- Let `π` map a local ring `R` of large characteristic to a field. An automorphism `g` over `R`
lies in the group generated by the exponentials and the graded automorphisms if `π(g)` does. -/
theorem IsLargeCharacteristic.mem_elementaryGroup_sup_gradedAut [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (π : R →+* k) (hg : g ∈ H.autGroup R)
    (mem : g.map π ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut k Λ) :
    g ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut R Λ := by
  -- The image of `g` is `e₀ t`, with `e₀` elementary and `t` graded.
  obtain ⟨e₀, he₀, t, ht, eq : e₀ * t = g.map π⟩ := exists_mul_eq_of_mem_sup mem
  -- Let `a g` and the graded `e t` normalise the torus. Their quotient lies in `G`, so it acts by
  -- an element of the Weyl group, which has a lift `r`.
  obtain ⟨a, ha, w, induces : H.Induces (a * g) w⟩ :=
    hR.exists_mul_normalizes_torus (mem_gradedAut_top hg)
  obtain ⟨e, he, z, induces' : H.Induces (e * t) z⟩ := (hR.map π).exists_mul_normalizes_torus ht
  have inner : e * t * ((a * g).map π)⁻¹ ∈ H.elementaryGroup ⊤ := by
    simpa [← eq, mul_assoc] using mul_mem (H.elementaryGroup_mono le_top he)
      (inv_mem (mul_mem (H.map_mem_elementaryGroup π (by simp) ha) he₀))
  obtain ⟨r, hr, lift : H.Induces r (z * w⁻¹)⟩ := hR.exists_induces_weylGroup
    ⟨_, (induces'.mul (induces.map π).inv).mem_weylGroup (hR.map π)
      (H.elementaryGroup_le_identityComponent inner)⟩
  -- Then `r a g` acts as `e t` does, so it is graded.
  have graded : r * (a * g) ∈ H.gradedAut R Λ := (lift.mul induces).mem_gradedAut_of_induces
    (by simpa) (mul_mem (elementaryGroup_le_gradedAut he) ht)
  have elementary : r * a ∈ H.elementaryGroup ⊤ := mul_mem hr (H.elementaryGroup_mono le_top ha)
  -- So `g = (r a)⁻¹ (r a g)` is an elementary times a graded automorphism.
  simpa [mul_assoc] using Subgroup.mul_mem_sup (inv_mem elementary) graded

/-- Let `f` map a local ring `R` of large characteristic to a nonzero ring `S`, for example its
residue field. An automorphism `g` over `R` keeps the grading modulo `Λ` up to conjugacy if and only
if `f(g)` does. For `Λ = ⊥` this says that `g ∈ G(R)` if and only if `f(g) ∈ G(S)`. -/
theorem IsLargeCharacteristic.map_mem_classStabilizer_iff [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) [Nontrivial S] (f : R →+* S) (hg : g ∈ H.autGroup R) :
    GeneralLinearGroup.map f g ∈ H.classStabilizer S Λ ↔ g ∈ H.classStabilizer R Λ := by
  refine ⟨fun mem ↦ ?_, map_mem_classStabilizer f⟩
  -- Test at a residue field of `S`.
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal S
  let π := algebraMap S 𝔪.ResidueField
  exact sup_le (H.elementaryGroup_le_identityComponent.trans identityComponent_le_classStabilizer)
    gradedAut_le_classStabilizer
    (hR.mem_elementaryGroup_sup_gradedAut (π.comp f) hg (mem.2 _ π))

/-- Let `j` embed a ring `R` of large characteristic in a ring `S`. An invertible matrix `g` over
`R` lies in `classStabilizer` if `j(g)` does. This is the group of the automorphisms whose values in
fields are products of elementary automorphisms and of automorphisms graded modulo `Λ`. -/
theorem IsLargeCharacteristic.mem_classStabilizer_of_map (hR : H.IsLargeCharacteristic R)
    {j : R →+* S} (injective : Function.Injective j) (mem : g.map j ∈ H.classStabilizer S Λ) :
    g ∈ H.classStabilizer R Λ := by
  have hg : g ∈ H.autGroup R := .of_map mem.1 injective
  refine ⟨hg, fun k _ f ↦ ?_⟩
  -- Localise at the kernel of the given point `f`. The local ring `M⁻¹ R` embeds in `M⁻¹ S`.
  have := RingHom.ker_isPrime f
  let M := (RingHom.ker f).primeCompl
  let e := algebraMap R (Localization M)
  let J : Localization M →+* Localization (M.map j) := IsLocalization.map _ j M.le_comap_map
  have embeds : Function.Injective J := IsLocalization.map_injective_of_injective M _ _ injective
  have := embeds.nontrivial
  have value : (g.map e).map J = (g.map j).map (algebraMap ..) :=
    congr(g.map $(IsLocalization.map_comp M.le_comap_map))
  -- So the class is kept over `M⁻¹ R`, through which `f` factors.
  have keeps : g.map e ∈ H.classStabilizer _ Λ := by
    rw [← (hR.map e).map_mem_classStabilizer_iff J (hg.map e), value]
    exact map_mem_classStabilizer _ mem
  obtain ⟨s, factors⟩ : ∃ s : _ →+* k, s.comp e = f :=
    ⟨_, IsLocalization.lift_comp fun a : M ↦ IsUnit.mk0 (f a) a.2⟩
  rw [← factors]
  exact keeps.2 k s

/-- Let `j` embed a ring `R` of large characteristic in a ring `S`. An automorphism over `S` that
keeps the grading modulo `Λ` up to conjugacy comes from one over `R` if and only if its entries
do. -/
theorem IsLargeCharacteristic.mem_map_classStabilizer_iff (hR : H.IsLargeCharacteristic R)
    {j : R →+* S} (injective : Function.Injective j) {u} (hu : u ∈ H.classStabilizer S Λ) :
    u ∈ (H.classStabilizer R Λ).map (GeneralLinearGroup.map j) ↔ ∀ a b, u.1 a b ∈ j.range := by
  refine ⟨fun ⟨g, _, eq⟩ a b ↦ ⟨g.1 a b, congr(($eq).1 a b)⟩, fun mem ↦ ?_⟩
  obtain ⟨g, -, rfl⟩ := hR.exists_mem_autGroup_map_eq injective hu.1 mem
  exact ⟨g, hR.mem_classStabilizer_of_map injective hu, rfl⟩

/-- Let `f` embed a ring `R` of large characteristic in a ring `S`. An invertible matrix `g` over
`R` has `f(g) ∈ G(S)` if and only if `g ∈ G(R)`. -/
theorem IsLargeCharacteristic.map_mem_identityComponent_iff_of_injective
    (hR : H.IsLargeCharacteristic R) {f : R →+* S} (injective : Function.Injective f) :
    GeneralLinearGroup.map f g ∈ H.identityComponent S ↔ g ∈ H.identityComponent R :=
  ⟨hR.mem_classStabilizer_of_map injective, map_mem_identityComponent f⟩

/-- Let `φ` be an endomorphism of a field of large characteristic and `g` an automorphism of the Lie
algebra. Then `g b φ(g)⁻¹` lies in `G` if `b` does. The case `φ = id` says that `G` is a normal
subgroup of the automorphism group. -/
theorem IsLargeCharacteristic.mul_mul_map_inv_mem_identityComponent
    (hk : H.IsLargeCharacteristic k) (φ : k →+* k) {g b : GL (Fin n) k} (hg : g ∈ H.autGroup k)
    (hb : b ∈ H.identityComponent k) : g * b * (g.map φ)⁻¹ ∈ H.identityComponent k := by
  -- Write `b = e₀ t` with `e₀` elementary (a product of exponentials) and `t` in the torus, and let
  -- `s = e g` normalise the torus. Then `g e₀ g⁻¹` is elementary, and `s t φ(s)⁻¹` lies in the
  -- torus.
  obtain ⟨e₀, he₀, t, ht, rfl : e₀ * t = b⟩ := exists_mul_eq_of_mem_sup (hb.2 k (.id k))
  obtain ⟨e, he, w, hs : H.Induces (e * g) w⟩ :=
    hk.exists_mul_normalizes_torus (mem_gradedAut_top hg)
  replace he := H.elementaryGroup_le_identityComponent he
  have elementary : g * e₀ * g⁻¹ ∈ H.elementaryGroup ⊤ :=
    H.conj_mem_elementaryGroup hg (by simp) he₀
  have torus : e * g * t * ((e * g).map φ)⁻¹ ∈ H.torus k :=
    induces_one_iff.1 (by simpa using (hs.mul (induces_one_iff.2 ht)).mul (hs.map φ).inv)
  -- The given element is the product of the first, `e⁻¹`, the second and `φ(e)`.
  simpa [mul_assoc] using
    mul_mem (mul_mem (H.elementaryGroup_le_identityComponent elementary) (inv_mem he))
      (mul_mem (torus_le_identityComponent torus) (map_mem_identityComponent φ he))

/-! ### Lifts from the residue field -/

/-- **Lifting from the residue field.** Let `π` map a local ring `R` of large characteristic onto a
field `k`. Every element of `G(k)` that preserves the weights modulo the subgroup `Λ` of the root
lattice (`gradedAut`) lifts to an element of `G(R)` that does so. For `Λ = ⊤` there is no
condition. -/
theorem IsLargeCharacteristic.exists_map_eq [IsLocalRing R] (hR : H.IsLargeCharacteristic R)
    {π : R →+* k} (surjective : Function.Surjective π) {c : GL (Fin n) k}
    (hc : c ∈ H.identityComponent k ⊓ H.gradedAut k Λ) :
    ∃ g ∈ H.identityComponent R ⊓ H.gradedAut R Λ, g.map π = c := by
  -- The elements that lift form a group `L`, which contains the radical and the torus.
  let L := (H.identityComponent R ⊓ H.gradedAut R Λ).map (GeneralLinearGroup.map π)
  have good := hR.map π
  have radical : H.unipotentRadical k 1 Λ ≤ L :=
    (hR.unipotentRadical_le_map surjective).trans (Subgroup.map_mono unipotentRadical_le_inf)
  have torus : H.torus k ≤ L := fun t ht ↦ by
    obtain ⟨a, rfl⟩ := good.mem_torus_iff.1 ht
    choose b lifts using fun i ↦
      surjective_units_map_of_local_ringHom π surjective surjective.isLocalHom (a i)
    exact ⟨H.torusPoint b, torus_le_inf torusPoint_mem, by simp only [map_torusPoint, lifts]⟩
  -- In the Bruhat decomposition `u s u'` the factor `s` is graded and in `G` as well. So it induces
  -- an element of the Weyl group, whose lift `r` is graded and differs from `s` by the torus.
  obtain ⟨u, hu, s, w, hs, u', hu', rfl⟩ := good.exists_bruhat isRegular_one isRegular_one hc.2
  have middle : s ∈ H.identityComponent k ⊓ H.gradedAut k Λ := by
    rwa [mul_mem_cancel_right (unipotentRadical_le_inf hu'),
      mul_mem_cancel_left (unipotentRadical_le_inf hu)] at hc
  obtain ⟨r, elementary, hr : H.Induces r w⟩ :=
    hR.exists_induces_weylGroup ⟨w, hs.mem_weylGroup good middle.1⟩
  have weyl : r.map π ∈ L := ⟨r, ⟨H.elementaryGroup_le_identityComponent elementary,
    hr.mem_gradedAut_of_induces hs middle.2⟩, rfl⟩
  have lifts : s ∈ L :=
    (mul_mem_cancel_left (inv_mem weyl)).1 (torus ((hr.map π).inv_mul_mem_torus hs))
  exact mul_mem (mul_mem (radical hu) lifts) (radical hu')

end ChevalleyLattice
