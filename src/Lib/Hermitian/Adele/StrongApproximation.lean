import Lib.LinearAlgebra.Spectrum.Semisimple
import Lib.Chevalley.Building.PadicGroup
import Lib.Hermitian.ArithmeticGroup.BorelDensity
import Lib.Hermitian.ArithmeticGroup.Representative
import Lib.Hermitian.Slice.Denominator
import Lib.Lie.Subalgebra.Simple
import Lib.Lie.Padic.NearIdentity
import Lib.Hermitian.Adele.Away
import Lib.Hermitian.Adele.ClassNumber
import Lib.Lie.Automorphism.InnerGroup
import Lib.Lie.Norm.Basic
import Lib.Lie.Padic.Group

/-!
# Strong approximation for the automorphisms of a hermitian domain

This file proves that products of unipotent automorphisms at one prime `l` are adelic limits of
rational automorphisms, if there is no compact rational factor. This form of strong approximation
says nothing at a prime `l` where `𝔤 ⊗ ℚ_l` has no nonzero nilpotent element.
Here `D` is a Lie algebra `𝔤` over `ℤ` with a hermitian symmetric domain,
and `U` is the direction of a weakly special subdomain (a slice); for the whole domain it is the sum
of the noncompact `ℚ`-simple factors of `𝔤`.

An adelic matrix whose component at `l` is a product of exponentials `exp (ad Z)`, with
`Z ∈ U ⊗ ℚ_l` nilpotent, and whose other components are `1`, lies in the closure of the rational
automorphisms that map the slice onto itself (`IsSliceDirection.strong_approximation`). By Borel
density this closure holds elements whose component at `l` is a small dilation `exp (ad x)` of `Z`,
where `[x, Z] = c Z`. The conjugate of such a dilation by a large multiple `exp (t ad Z)` is
`exp (ad Z)` times the dilation, and by the finiteness of the class number this conjugation is
rational up to a bounded denominator.
For the whole domain, if there is no compact rational factor, products give the result for several
primes (`IsFaithful.exists_mem_adelicClosure_localPart_eq`).

Reference: Milne, Introduction to Shimura varieties, 2017, Thm 4.16 and Lemma 5.12; Platonov,
Rapinchuk, Algebraic Groups and Number Theory, 1994, Thm 7.12.
-/

open Matrix NormedSpace Topology FiniteAdele Padic Filter
open scoped Matrix.Norms.Elementwise Pointwise

noncomputable section

/-- Let `α` and `A` be rational matrices. If the entries of `α A α⁻¹` have `l`-adic norm at most
`1 / |N|` for each prime `l`, then its denominator divides `N`. -/
theorem Matrix.den_conj_dvd {n N : ℕ} {α : GL (Fin n) ℚ} {A : Matrix (Fin n) (Fin n) ℚ}
    (le : ∀ (l : ℕ) [Fact l.Prime], (padicAbs l).matrixNorm
      (ConjAct.toConjAct (localPart l α.toAdelic) • A.map (↑)) ≤ ‖(N : ℚ_[l])‖⁻¹) :
    (α.1 * A * α⁻¹.1).den ∣ N := by
  refine den_dvd_iff_forall_padic_norm_le_one.2 fun l _ i j ↦ ?_
  -- The component of `α` at `l` is `α` itself, and each entry is at most the matrix norm.
  have bound : (padicAbs l).matrixNorm ((α.1 * A * α⁻¹.1).map (↑)) ≤ ‖(N : ℚ_[l])‖⁻¹ := by
    simpa only [map_mul_ratCast, localPart_toAdelic] using! le l
  have entry : ‖((α.1 * A * α⁻¹.1) i j : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖⁻¹ :=
    (matrixNorm_padicAbs_le_iff (by positivity)).1 bound i j
  grw [norm_mul, entry, mul_inv_le_one]

/-- **A translation is a commutator with a dilation.** Let `a` be an adelic automorphism whose
component at `l` multiplies the nilpotent `Z` by `c`, and let `τ = exp (t ad Z)` with
`t c = t + 1`. Then `τ⁻¹ a τ = exp (ad Z) a`, with the exponentials extended by `1` at the other
primes. -/
theorem LieLattice.placeAt_inv_mul_mul_placeAt {n l : ℕ} [Fact l.Prime] {L : LieLattice n}
    {Z : Fin n → ℚ_[l]} (nilpotent : IsNilpotent (L.ad ℚ_[l] Z)) {a} {c t : ℚ_[l]}
    (sum : t * c = t + 1) (aut : a ∈ L.autGroup FiniteAdele)
    (scales : (localPart l a).1 *ᵥ Z = c • Z) :
    (placeAt l (L.expAdUnit (t • Z)))⁻¹ * a * placeAt l (L.expAdUnit (t • Z)) =
      placeAt l (L.expAdUnit Z) * a := by
  have conj : localPart l a * L.expAdUnit (t • Z) * (localPart l a)⁻¹ =
      L.expAdUnit (t • Z) * L.expAdUnit Z := by
    rw [L.conj_expAdUnit (aut.map _), mulVec_smul, scales, smul_smul, sum,
      expAdUnit_add_smul (.natCast_factorial_of_algebra ℚ _) (ad_pow_eq_zero nilpotent), one_smul]
  have adelic : a * placeAt l (L.expAdUnit (t • Z)) =
      placeAt l (L.expAdUnit (t • Z) * L.expAdUnit Z) * a :=
    Units.ext (semiconjBy_placeAt congr(($(mul_inv_eq_iff_eq_mul.1 conj)).1))
  simp [mul_assoc, adelic]

namespace HermitianDatum

open GeneralLinearGroup (toAdelic)

variable {n l M : ℕ} [Fact l.Prime] {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)}
  {y : Fin n → ℝ}

/-- The adelic closure of a group of rational automorphisms lies in that of all of them. -/
theorem topologicalClosure_map_le {H} :
    ((D.rationalGroup ⊓ H).map toAdelic).topologicalClosure ≤ D.adelicClosure :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono inf_le_left)

namespace IsSliceDirection

variable (hU : D.IsSliceDirection U y)
include hU

local notation "𝒜" =>
  Subgroup.topologicalClosure
    (Subgroup.map toAdelic (rationalGroup D ⊓ MulAction.stabilizer _ (slice D U y)))
local notation "V" => Submodule.piBaseChange ℚ_[l] U
local notation "level" => FiniteAdele.congruenceSubgroup (Fin n)

/-! ### Congruence groups at a prime -/

/-- Let `𝒜` be the closure in the finite adeles of the group of rational automorphisms that keep the
subdomain `X ∩ (y + U_ℝ)`, and `G` the group of the components at `l` of its elements of level `M`.
Then `V = U ⊗ ℚ_l` lies in the `l`-adic Lie algebra of `G`, the span of the `l`-adic logarithms. -/
theorem le_padicLie (pos : 0 < M) :
    V ≤ ((𝒜 ⊓ level M).map (localPart l)).padicLie (D.ad _) := by
  -- Let `𝔪` be this Lie algebra. It suffices to show `[V, w] ⊆ 𝔪` for each `w` that normalises `𝔪`.
  -- For then `V` itself normalises `𝔪`, and `V = [V, V]`.
  set G := (𝒜 ⊓ level M).map (localPart l)
  have aut : G ≤ D.autGroup ℚ_[l] := Subgroup.map_le_iff_le_comap.2 fun h hh ↦
    localPart_mem_autGroup (topologicalClosure_map_le hh.1)
  let 𝔪 := G.padicLie (D.ad _)
  have subalgebra : 𝔪.IsSubalgebra := D.isSubalgebra_padicLie aut
  suffices bracket : ∀ v ∈ V, ∀ w ∈ 𝔪.normalizer, ⁅v, w⁆ ∈ 𝔪 from
    hU.isSemisimpleSubalgebra.piBaseChange.perfect.ge.trans <| Submodule.lie_le_iff.2
      fun v hv w hw ↦ bracket v hv w fun a ha ↦ bracket w hw a (subalgebra.le_normalizer ha)
  -- By Borel density it suffices to show `δ w - w ∈ 𝔪` for the `δ` of the levels `M` and `l²`.
  intro v hv w hw
  have := NeZero.of_pos pos
  refine borel_density (Λ := D.congruenceSubgroup M ⊓ D.congruenceSubgroup (l ^ 2)) hU hv
    fun δ ⟨deep, near⟩ keeps ↦ ?_
  let g := δ.1.toRat.toPadic l
  have limit : δ.1.toRat.toAdelic ∈ 𝒜 := Subgroup.le_topologicalClosure _
    ⟨_, ⟨(autToRational δ).2, (toRat_smul_set ..).trans keeps⟩, rfl⟩
  have hg : g ∈ G := ⟨_, ⟨limit, toRat_toAdelic_mem_congruenceSubgroup_iff.2 deep⟩, rfl⟩
  -- As `δ ≡ 1` modulo `l²`, it lies in the disc of convergence of the logarithm.
  have small : ‖g.1 - 1‖ < 1 / l :=
    norm_sub_one_lt_one_div <| mem_congruenceSubgroup_iff_localPart.1
      (toRat_toAdelic_mem_congruenceSubgroup_iff.2 near) l
  -- The logarithm is a derivation, so it is `ad z` with `z ∈ 𝔪`.
  obtain ⟨z, hasLog, exp_eq⟩ := D.isKilling.exists_exp_ad_eq (aut hg) small
  have mem : z ∈ 𝔪 := G.mem_padicLie hg hasLog
  -- All terms of the exponential series but the first send `w` into `𝔪`.
  have unit : IsUnit (exp (D.ad ℚ_[l] z)) := exp_eq ▸ g.isUnit
  rw [← exp_eq.trans (map_intCast_map_ratCast _)]
  exact exp_mulVec_sub_self_mem_of_mulVec_mem unit (subalgebra z mem)
    (Submodule.mem_transporter.1 hw z mem)

/-! ### Strong approximation -/

/-- **The stabiliser of a slice is large at `l`.** Let `𝒜` be the closure in the finite adeles of
the group of rational automorphisms that keep the subdomain `X ∩ (y + U_ℝ)`. For small `x` in
`V = U ⊗ ℚ_l`, `exp (ad x)` is the component at `l` of an element of `𝒜` that is `1` modulo `M`. -/
theorem eventually_exists_localPart_eq_exp (pos : 0 < M) : ∀ᶠ x in 𝓝 0, x ∈ V →
    ∃ h ∈ 𝒜 ⊓ level M, (localPart l h).1 = exp (D.ad ℚ_[l] x) := by
  -- The components at `l` of these limits form a compact group. Its Lie algebra contains `V`.
  let G := (𝒜 ⊓ level M).map (localPart l)
  have closed : IsClosed (Units.val '' (G : Set (GL (Fin n) ℚ_[l]))) := by
    rw [Subgroup.coe_map, Set.image_image]
    exact (((isCompact_congruenceSubgroup pos).inter_left
      (Subgroup.isClosed_topologicalClosure _)).image continuous_localPart).isClosed
  -- A closed group contains the exponentials of the small elements of its Lie algebra.
  filter_upwards [eventually_exp_mem_closure G (D.ad _)] with x exp_mem hx
  obtain ⟨_, ⟨h, mem, rfl⟩, eq : (localPart l h).1 = exp (D.ad ℚ_[l] x)⟩ :=
    closed.closure_subset (exp_mem (hU.le_padicLie pos hx)).2
  exact ⟨h, mem, eq⟩

/-- **The class number of the stabiliser of a slice is finite**, in this form. Let `V = U ⊗ ℚ_l`.
There is `d > 0` such that for each product `g` of exponentials of nilpotent elements of `V`,
extended by `1` at the other primes, some rational automorphism `β` that maps the subdomain
`X ∩ (y + U_ℝ)` onto itself makes `d g β` and `d (g β)⁻¹` integral at every prime. -/
theorem exists_uniform_denominator : ∃ d > 0, ∀ g ∈ D.elementaryGroup V,
    ∃ β ∈ D.rationalGroup ⊓ MulAction.stabilizer _ (D.slice U y),
    HasDenominator d (placeAt l g * β.toAdelic) := by
  -- Such a `g` commutes with the marks of the slice, as these commute with `ad V`.
  obtain ⟨M, _, hM⟩ := hU.1.exists_isMarkedSlice
  obtain ⟨d, pos, classes⟩ := hM.exists_uniform_denominator
  refine ⟨d, pos, fun g hg ↦ ?_⟩
  have commute (j) : Commute g.1 ((M j).map (↑)) := D.commute_of_forall_commute_ad hg fun z hz ↦
    D.mem_piBaseChange_commutant.1 (Submodule.piBaseChange_mono (hM.le_commutant j) hz)
  have aut : placeAt l g ∈ D.autGroup FiniteAdele :=
    placeAt_mem_autGroup (D.elementaryGroup_le_autGroup hg)
  exact classes _ aut fun j ↦ semiconjBy_placeAt (commute j).symm

/-- **The conjugates of the stabiliser of a slice are large at `l`, uniformly.** Let `𝒜` be the
closure in the finite adeles of the group of rational automorphisms that keep the subdomain
`X ∩ (y + U_ℝ)`. There is one neighbourhood of `0` whose points `x` in `V = U ⊗ ℚ_l` have this
property: for each product `τ` of exponentials of nilpotent elements of `V`, extended by `1` at the
other primes, `exp (ad x)` is the component at `l` of an element of `τ 𝒜 τ⁻¹` that is `1` modulo
`M`. Strong approximation chooses `x` first and `τ` in terms of it. -/
theorem eventually_exists_localPart_eq_exp_conj_mem (pos : 0 < M) : ∀ᶠ x in 𝓝 0, x ∈ V →
    ∀ τ ∈ D.elementaryGroup V, ∃ a ∈ D.autGroup FiniteAdele ⊓ level M,
      (localPart l a).1 = exp (D.ad ℚ_[l] x) ∧ (placeAt l τ)⁻¹ * a * placeAt l τ ∈ 𝒜 := by
  -- Let `d` be the denominator from the class number. Each `exp (ad w)` with `‖w‖ < ε` comes from
  -- an element of `𝒜` of level `d² M`. Let `‖x‖ < ‖d‖ ε`.
  obtain ⟨d, d_pos, classes⟩ := hU.exists_uniform_denominator (l := l)
  obtain ⟨ε, ε_pos, lifts⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1
    (hU.eventually_exists_localPart_eq_exp (l := l) (M := d ^ 2 * M) (by positivity))
  filter_upwards [(tendsto_norm_zero.const_mul ‖(d : ℚ_[l])‖⁻¹).eventually_lt_const
    (by simpa using ε_pos)] with x small hx τ hτ
  -- For some rational `β`, `g = τ β` has denominator `d`.
  obtain ⟨β, hβ, den⟩ := classes τ hτ
  have β_mem : β.toAdelic ∈ 𝒜 := Subgroup.le_topologicalClosure _ ⟨β, hβ, rfl⟩
  set g := placeAt l τ * β.toAdelic
  have aut : 𝒜 ≤ D.autGroup FiniteAdele := topologicalClosure_map_le.trans adelicClosure_le_autGroup
  have g_aut : g ∈ D.autGroup FiniteAdele :=
    mul_mem (placeAt_mem_autGroup (D.elementaryGroup_le_autGroup hτ)) (aut β_mem)
  -- The vector `w = G⁻¹ x` is allowed, where `G` is the component of `g` at `l`.
  let G := localPart l g
  have w_lt : ‖G⁻¹.1 *ᵥ x‖ < ε := by
    grw [← small, ← (den l).inv_le, matrixNorm_padicAbs, norm_mulVec_le_mul]
  have w_mem : G⁻¹.1 *ᵥ x ∈ V := by
    have keeps : U ≤ U.comap β⁻¹.1.mulVecLin := by
      simpa only [hU.rationalDirection_eq] using!
        rationalDirection_le_comap (Set.mapsTo_iff_image_subset.2 (inv_mem hβ).2.le)
    simpa [G, g, -coe_units_inv] using! Submodule.map_mulVec_mem_piBaseChange keeps
      (D.mulVec_mem_of_mem_elementaryGroup hU.isSemisimpleSubalgebra.piBaseChange.ad_mem
        (inv_mem hτ) x hx)
  obtain ⟨h, ⟨h_mem : h ∈ 𝒜, deep : h ∈ level (d ^ 2 * M)⟩, h_eq⟩ := lifts w_lt w_mem
  -- Take `a = g h g⁻¹`.
  have a_aut : g * h * g⁻¹ ∈ D.autGroup FiniteAdele :=
    mul_mem (mul_mem g_aut (aut h_mem)) (inv_mem g_aut)
  refine ⟨g * h * g⁻¹, ⟨a_aut, den.conj_mem_congruenceSubgroup_of_sq_mul deep⟩, ?_, ?_⟩
  · -- `G exp (ad w) G⁻¹ = exp (ad (G w))`
    have G_aut : D.IsEndomorphism G.1 := g_aut.map _
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, h_eq, ← exp_units_conj_of_t2Space,
      ← G_aut.ad_mulVec_eq_conj _ G.mul_inv, G.mulVec_inv_mulVec]
  · -- `τ⁻¹ a τ = β h β⁻¹`
    simpa [g, mul_assoc] using mul_mem (mul_mem β_mem h_mem) (inv_mem β_mem)

/-- **Strong approximation on a slice.** Let `g` be a product of exponentials of nilpotent elements
of `V = U ⊗ ℚ_l`. The adelic matrix with the component `g` at `l` and `1` elsewhere lies in `𝒜`: it
is a limit of rational automorphisms that map the subdomain `X ∩ (y + U_ℝ)` onto itself. -/
theorem strong_approximation {g} (hg : g ∈ D.elementaryGroup V) : placeAt l g ∈ 𝒜 := by
  -- It suffices to find, for a generator `exp (ad Z)` and each `M`, some `a` of level `M` with
  -- `exp (ad Z) a ∈ 𝒜`. This `a` will multiply `Z` by a number `c ≠ 1`.
  refine D.elementaryGroup_le_of_expAdUnit_mem (H := Subgroup.comap (placeAt l) 𝒜)
    (fun Z hZ nilpotent ↦ ?_) hg
  refine (Subgroup.isClosed_topologicalClosure _).closure_subset
    (FiniteAdele.mem_closure_iff.2 fun M pos ↦ ?_)
  obtain ⟨x, hx, eigen : ⁅x, Z⁆ = Z⟩ :=
    hU.isSemisimpleSubalgebra.piBaseChange.exists_lie_eq_self D.isKilling hZ nilpotent
  -- Choose a small `t ≠ 0`. The logarithm of `c = exp t` is `t`, so `c ≠ 1`.
  have shrinks : Tendsto (fun t : ℚ_[l] ↦ t • x) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id.zero_smul_const x).mono_left nhdsWithin_le_nhds
  have large := shrinks.eventually (hU.eventually_exists_localPart_eq_exp_conj_mem pos)
  have converges : ∀ᶠ t : ℚ_[l] in 𝓝[≠] 0, ‖t‖ < 1 / l :=
    nhdsWithin_le_nhds (tendsto_norm_zero.eventually_lt_const one_div_prime_pos)
  obtain ⟨t, ⟨lifts, ht⟩, ne : t ≠ 0⟩ := ((large.and converges).and self_mem_nhdsWithin).exists
  have moves : exp t ≠ 1 := fun eq ↦ ne ((hasPadicLog_exp ht).unique (eq ▸ .one))
  -- Let `τ = exp (ad Z / (c - 1))`, and lift `exp (t ad x)` to `a ∈ τ 𝒜 τ⁻¹`.
  obtain ⟨a, ⟨aut, deep⟩, a_eq, mem⟩ := lifts (Submodule.smul_mem _ t hx) _
    (D.expAdUnit_mem_elementaryGroup (Submodule.smul_mem _ (exp t - 1)⁻¹ hZ))
  have scaled : D.ad _ (t • x) *ᵥ Z = t • Z := by rw [D.ad_mulVec, smul_lie, eigen]
  have scales : (localPart l a).1 *ᵥ Z = exp t • Z := by
    rw [a_eq, exp_mulVec_eq_smul_of_isUnit (a_eq ▸ Units.isUnit _)
      (isUnit_exp_of_mem_ball (mem_eball_expSeries ht)) scaled]
  -- So `a` multiplies `Z` by `c`, and `τ⁻¹ a τ = exp (ad Z) a`.
  rw [D.placeAt_inv_mul_mul_placeAt nilpotent (by grind) aut scales] at mem
  exact ⟨_, mem, by simpa using deep⟩

end IsSliceDirection

/-- **Strong approximation.** If there is no compact rational factor, a product of exponentials of
nilpotent elements of `𝔤 ⊗ ℚ_l`, placed at `l`, is a limit of rational automorphisms of the
domain. -/
theorem IsFaithful.strong_approximation (faithful : D.IsFaithful) {g}
    (hg : g ∈ D.elementaryGroup ⊤) : placeAt l g ∈ D.adelicClosure :=
  topologicalClosure_map_le <|
    (faithful.isSliceDirection_top base_mem_domain).strong_approximation (by simpa)

/-- **Strong approximation** at finitely many primes. Let `D` have no compact rational factor. For
each prime `l` let `g l` be a product of exponentials of nilpotent elements of `𝔤 ⊗ ℚ_l`, which is
`1` for `l` outside a finite set `S`. The adelic closure has an element with the components
`g l`. -/
theorem IsFaithful.exists_mem_adelicClosure_localPart_eq (faithful : D.IsFaithful) (S : Finset ℕ)
    {g : ∀ (l : ℕ) [Fact l.Prime], GL (Fin n) ℚ_[l]}
    (elementary : ∀ (l : ℕ) [Fact l.Prime], g l ∈ D.elementaryGroup ⊤)
    (trivial : ∀ (l : ℕ) [Fact l.Prime], l ∉ S → g l = 1) :
    ∃ a ∈ D.adelicClosure, ∀ (l : ℕ) [Fact l.Prime], localPart l a = g l := by
  -- The families of components form a group `H`. By the last theorem it contains each `g l`,
  -- extended by `1`, and so it contains their product.
  let H := D.adelicClosure.map (MonoidHom.pi fun l : Nat.Primes ↦ localPart l)
  have single (l : Nat.Primes) : Pi.mulSingle l (g l) ∈ H :=
    ⟨_, faithful.strong_approximation (elementary l), Function.eq_update_iff.2
      ⟨localPart_placeAt, fun q ne ↦ localPart_placeAt_of_ne q (Subtype.coe_ne_coe.2 ne)⟩⟩
  obtain ⟨a, ha, eq⟩ : (fun l : Nat.Primes ↦ g l) ∈ H :=
    Submonoid.pi_mem_of_mulSingle_mem_aux (S.subtype _) _
      (fun (l : Nat.Primes) hl ↦ trivial l (mt Finset.mem_subtype.2 hl)) fun l _ ↦ single l
  exact ⟨a, ha, fun l prime ↦ congrFun eq ⟨l, prime.out⟩⟩

end HermitianDatum

