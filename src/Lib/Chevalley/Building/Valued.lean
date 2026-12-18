import Lib.Chevalley.Building.Apartment
import Lib.Chevalley.RootSystem.Coroot
import Lib.Padic.Ring.Basic

/-!
# The Iwasawa decomposition and types of vertices

This file studies a split group over a valued field and its integral points. Let `H` be a Chevalley
lattice (a split semisimple Lie algebra over `ℤ` with a Chevalley basis), `G` its adjoint Chevalley
group and `T` the torus. Let `O` be a valuation ring of a field `F`, of large characteristic (the
positive integers up to `H.characteristicBound` are units), and let `K = G(O)` (`integralGroup`). A
*vertex* is a coset `g K`. For a cocharacter `ν`, the *degree* of a basis vector is the pairing of
its weight with `ν`. From `ν` to `μ`, the matrix entry `(i, j)` *lowers the degree* by the degree of
`j` for `ν` minus that of `i` for `μ`.

The Iwasawa decomposition is `G(F) = U T K`, where `U` is the unipotent radical of a Borel subgroup
that contains `T` (`IsLargeCharacteristic.iwasawa_decomposition`, in
`Lib.Chevalley.Building.Apartment`). This file deduces that `G(F) = K P(F)` for a parabolic `P`
(`IsLargeCharacteristic.exists_inv_mul_mem_parabolic`), and that far in a regular direction from any
vertex one meets the standard apartment of the `t K`, `t ∈ T`
(`IsLargeCharacteristic.exists_cocharacter_mul_mem_integralGroup`). If a prime `p` is a uniformiser,
a vertex `k ν(p) K` with `k ∈ K` determines `ν`, its *type*, up to the Weyl group
(`IsLargeCharacteristic.exists_weylGroup_apply_eq`): an element of `K` that maps `ν(p) K` to
`μ(p) K` has entries divisible by powers of `p`, so its reduction maps one filtration to the other.
The later files of `Lib.Chevalley.Building` rest on these results.

Reference: Bruhat–Tits, Groupes réductifs sur un corps local I, 1972, Prop. 4.4.3, Prop. 7.3.1;
Iwahori–Matsumoto 1965, Cor. 2.35(ii); Kisin 2017, 1.2.1–1.2.2; cf. Chen–Kisin–Viehmann 2013, Lemma
2.1.10.
-/

open Matrix IsLocalRing

/-! ### Uniformisers -/

namespace ValuationSubring

variable {F : Type} [Field F] {O : ValuationSubring F} {ϖ : O}

/-- An irreducible element of `O` has valuation less than one. -/
theorem valuation_lt_one_of_irreducible (hϖ : Irreducible ϖ) : O.valuation ϖ < 1 :=
  (O.valuation_lt_one_iff _).1 hϖ.not_isUnit

/-- For a discrete valuation ring with uniformiser `ϖ`, every nonzero element of `F` has the
valuation of an integer power of `ϖ`. -/
theorem exists_valuation_eq_zpow [IsDiscreteValuationRing O] (hϖ : Irreducible ϖ) {a : F}
    (ha : a ≠ 0) : ∃ r : ℤ, O.valuation a = O.valuation ϖ ^ r := by
  obtain ⟨r, ε, rfl⟩ : ∃ (r : ℤ) (ε : Oˣ), a = (ε : O) * (ϖ : F) ^ r :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ ha
  exact ⟨r, by simp⟩

end ValuationSubring

/-! ### Values at a prime -/

section Prime

variable {n p : ℕ} [Fact p.Prime] {F E : Type} [CommRing F] [Algebra ℚ F] [CommRing E]
  [Algebra ℚ E]

namespace ChevalleyLattice

variable {H : ChevalleyLattice n} {ν : Fin H.rank → ℤ}

variable (H p ν) in
/-- The value `ν(p)` of a cocharacter at the prime `p`, often written `p ^ ν`, as a diagonal matrix
over a `ℚ`-algebra. -/
noncomputable abbrev cocharacterAtPrime : GL (Fin n) F :=
  H.cocharacter ν (IsUnit.natCast p).unit

/-- A homomorphism of `ℚ`-algebras maps `ν(p)` to `ν(p)`. -/
@[simp] theorem map_cocharacterAtPrime (f : F →+* E) :
    (H.cocharacterAtPrime p ν).map f = H.cocharacterAtPrime p ν :=
  (map_cocharacter ..).trans (congrArg _ (Units.ext (by simp)))

end ChevalleyLattice

end Prime

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {ν μ ρ τ : Fin H.rank → ℤ}

/-! ### Conjugation by a cocharacter -/

section Ring

variable {R : Type} [CommRing R] {g : GL (Fin n) R}

/-- The zero cocharacter takes the value `1`. -/
theorem cocharacter_zero (u : Rˣ) : H.cocharacter 0 u = 1 :=
  Units.ext (by simp [val_cocharacter, degree])

/-- The values of a cocharacter lie in every class stabiliser, such as the identity component. -/
theorem cocharacter_mem_classStabilizer {Λ} {u : Rˣ} : H.cocharacter ν u ∈ H.classStabilizer R Λ :=
  gradedAut_le_classStabilizer cocharacter_mem_gradedAut

/-- The entry `(i, j)` of `μ(u) g ν(u)⁻¹` is that of `g` divided by `u ^ d`, where `d` is the amount
by which the entry lowers the degree. -/
theorem cocharacter_mul_mul_inv_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (H.cocharacter μ u * g * (H.cocharacter ν u)⁻¹).1 i j =
      ↑(u ^ (H.degree μ i - H.degree ν j)) * g.1 i j := by
  rw [← map_inv, mul_cocharacter_apply, cocharacter_mul_apply, mul_right_comm, ← Units.val_mul,
    _root_.inv_zpow, _root_.zpow_sub]

variable {S : Type} [CommRing S] {f : R →+* S} {a : R} {c : Sˣ}

/-- Let `f` embed `R` in `S` and map `a` to a unit `c`, and let `g` be a matrix over `R`. Then
`μ(c) g ν(c)⁻¹` has entries in `R` if and only if `a ^ d` divides the entries of `g` that lower the
degree by `d > 0`. -/
theorem cocharacter_conj_mem_range_iff_pow_dvd (injective : Function.Injective f) (eq : f a = c) :
    (∀ i j, (H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹).1 i j ∈ f.range) ↔ ∀ i j,
      H.degree μ i < H.degree ν j → a ^ (H.degree ν j - H.degree μ i).toNat ∣ g.1 i j := by
  refine forall₂_congr fun i j ↦ ?_
  rw [cocharacter_mul_mul_inv_apply]
  obtain lt | le := lt_or_ge (H.degree μ i) (H.degree ν j)
  · -- An entry that lowers the degree by `r` is divided by `a ^ r`.
    obtain ⟨r, d_eq⟩ := Int.le.dest lt.le
    have clear (b) : f b = (c ^ r)⁻¹.1 * f (g.1 i j) ↔ g.1 i j = a ^ r * b := by
      rw [Units.eq_inv_mul_iff_mul_eq, ← injective.eq_iff]
      simp [eq, eq_comm]
    have divisible : (c ^ r)⁻¹.1 * f (g.1 i j) ∈ f.range ↔ a ^ r ∣ g.1 i j := exists_congr clear
    rw [imp_iff_right lt]
    simpa [← d_eq] using divisible
  · -- An entry that raises it by `r ≥ 0` is multiplied by `a ^ r`, and both sides hold.
    obtain ⟨r, d_eq⟩ := Int.le.dest le
    exact iff_of_true ⟨a ^ r * g.1 i j, by simp [eq, ← d_eq]⟩ (by omega)

/-- Let `f` embed `R` in `S` and map `a` to a unit `c`. If `μ(c) g ν(c)⁻¹` has entries in `R`, then
`g` maps the filtration of `ν` into that of `μ` modulo `a`. -/
theorem MapsFiltration.of_conj_mem_range (injective : Function.Injective f) (eq : f a = c)
    (mem : ∀ i j, (H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹).1 i j ∈ f.range) :
    H.MapsFiltration ν μ g (.span {a}) := fun i j lt ↦
  Ideal.mem_span_singleton.2 <| (dvd_pow_self _ (by omega)).trans
    ((cocharacter_conj_mem_range_iff_pow_dvd injective eq).1 mem i j lt)

/-- The grading modulo all weights has one piece, so every automorphism keeps it. -/
theorem classStabilizer_top : H.classStabilizer R ⊤ = H.autGroup R :=
  le_antisymm (fun _ ↦ And.left) fun _ hg ↦ gradedAut_le_classStabilizer (mem_gradedAut_top hg)

/-- Let `f` embed `R` in `S` and map `a` to a unit `c`. Let `ν` and `μ` be minuscule, let `R` have
large characteristic, and let `g` be an automorphism over `R` that keeps the grading modulo `Λ` up
to conjugacy. Then `μ(c) g ν(c)⁻¹` comes from such an automorphism over `R` if and only if `g` maps
the filtration of `ν` into that of `μ` modulo `a`. -/
theorem IsLargeCharacteristic.cocharacter_conj_mem_map_iff {Λ} (hR : H.IsLargeCharacteristic R)
    (hν : ν ∈ H.minuscule) (hμ : μ ∈ H.minuscule) (hg : g ∈ H.classStabilizer R Λ)
    (injective : Function.Injective f) (eq : f a = c) :
    H.cocharacter μ c * g.map f * (H.cocharacter ν c)⁻¹ ∈
        (H.classStabilizer R Λ).map (GeneralLinearGroup.map f) ↔
      H.MapsFiltration ν μ g (.span {a}) := by
  -- The product lies in the group over `S`, so it is enough that its entries lie in `R`.
  have torus (τ) : H.cocharacter τ c ∈ H.classStabilizer S Λ := cocharacter_mem_classStabilizer
  rw [hR.mem_map_classStabilizer_iff injective
    (mul_mem (mul_mem (torus μ) (map_mem_classStabilizer f hg)) (inv_mem (torus ν)))]
  refine ⟨.of_conj_mem_range injective eq, fun maps ↦ ?_⟩
  -- As `ν` and `μ` are minuscule, `a ^ d` divides the entries of `g` that lower the degree by `d`.
  rw [cocharacter_conj_mem_range_iff_pow_dvd injective eq]
  exact fun i j _ ↦ hR.pow_dvd_of_minuscule hν hμ hg.1 maps i j

end Ring

variable {F : Type} [Field F] {O : ValuationSubring F} {g t : GL (Fin n) F} {ϖ : Fˣ}

/-! ### Integral points -/

variable (H O) in
/-- The integral points `K = G(O)`: the elements of `G(F)` that are invertible matrices over the
valuation ring `O`. It is the stabiliser of the base vertex. -/
noncomputable abbrev integralGroup : Subgroup (GL (Fin n) F) :=
  H.identityComponent F ⊓ O.toSubring.generalLinear (Fin n)

variable (H O) in
/-- The matrix `g` is *in position* `ν` for the uniformiser `ϖ` if it lies in `K ν(ϖ)`. For a point
of the torus, `ν` is its *valuation*: its eigenvalues have the valuations of those of `ν(ϖ)`. For
the matrix of a Frobenius-linear map, the standard lattice and its image have the relative position
`ν`. -/
abbrev IsInPosition (ϖ : Fˣ) (g : GL (Fin n) F) (ν : Fin H.rank → ℤ) : Prop :=
  g * (H.cocharacter ν ϖ)⁻¹ ∈ H.integralGroup O

/-- The coset `K ν(ϖ)` lies in the identity component. -/
theorem IsInPosition.mem_identityComponent (position : H.IsInPosition O ϖ g ν) :
    g ∈ H.identityComponent F :=
  (mul_mem_cancel_right (inv_mem cocharacter_mem_classStabilizer)).1 position.1

/-- An element of the identity component over the ring `O` lies in `K`. -/
theorem map_subtype_mem_integralGroup {g : GL (Fin n) O} (hg : g ∈ H.identityComponent O) :
    g.map O.subtype ∈ H.integralGroup O :=
  ⟨map_mem_identityComponent _ hg, O.toSubring.map_subtype_mem_generalLinear g⟩

/-- The group `K` is the image in `GL_n(F)` of the identity component over the ring `O`. -/
theorem IsLargeCharacteristic.integralGroup_eq_map (hO : H.IsLargeCharacteristic O) :
    H.integralGroup O = (H.identityComponent O).map (GeneralLinearGroup.map O.subtype) := by
  refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 fun _ ↦ map_subtype_mem_integralGroup)
  rintro g ⟨hg, entries, -⟩
  exact (hO.mem_map_classStabilizer_iff O.subtype_injective hg).2 fun i j ↦ ⟨⟨_, entries i j⟩, rfl⟩

/-- Every element of the Weyl group is the action on the cocharacters of an element of `K` that
normalises the torus. -/
theorem IsLargeCharacteristic.exists_mem_integralGroup_induces (hO : H.IsLargeCharacteristic O)
    (w : H.weylGroup) : ∃ s ∈ H.integralGroup O, H.Induces s w := by
  obtain ⟨s, hs, induces⟩ := hO.exists_induces_weylGroup w
  exact ⟨_, map_subtype_mem_integralGroup (H.elementaryGroup_le_identityComponent hs),
    induces.map _⟩

/-- **Vertices of the apartment.** Let `h = ρ^∨` be the sum of the fundamental coweights. If
`g ∈ G(F)` maps `h` to a vector with coordinates in `O`, then `g t ∈ K` for some `t` in the torus;
that is, the vertex `g⁻¹ K` is `t K`. -/
theorem IsLargeCharacteristic.exists_mul_mem_integralGroup (hO : H.IsLargeCharacteristic O)
    (hg : g ∈ H.identityComponent F)
    (mem : ∀ i, (g.1 *ᵥ H.coweight F 1) i ∈ O) :
    ∃ t ∈ H.torus F, g * t ∈ H.integralGroup O := by
  -- The preimage of the standard lattice under `g` is self-dual and contains `h`.
  obtain ⟨t, ht, integral⟩ := hO.exists_mem_torus_mul_mem (hO.hasSelfDualLattice hg.1) mem
  exact ⟨t, ht, mul_mem hg (torus_le_identityComponent ht), integral⟩

/-! ### Points of the torus and vertices of an apartment -/

/-- Two points `g` and `t` of the torus define the same vertex, that is `g t⁻¹ ∈ K`, if and only if
their diagonal entries have the same valuations. -/
theorem IsLargeCharacteristic.mul_inv_mem_integralGroup_iff
    (hO : H.IsLargeCharacteristic O) (hg : g ∈ H.torus F) (ht : t ∈ H.torus F) :
    g * t⁻¹ ∈ H.integralGroup O ↔ ∀ i, O.valuation (g.1 i i) = O.valuation (t.1 i i) := by
  -- The matrix `g t⁻¹` and its inverse `t g⁻¹` are diagonal, with the quotients as entries.
  have entries {g t} (hg : g ∈ H.torus F) (ht : t ∈ H.torus F) :
      (g * t⁻¹).1 ∈ Set.matrix O ↔ ∀ i, O.valuation (g.1 i i) ≤ O.valuation (t.1 i i) := by
    -- A quotient lies in `O` if and only if its valuation is at most one.
    obtain ⟨u, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 hg
    obtain ⟨w, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 ht
    simp [← map_inv, val_torusPoint, ← O.valuation_le_one_iff, mul_inv_le_iff₀, pos_iff_ne_zero,
      diagonal_mem_matrix_iff, -Units.coe_prod]
  simp only [le_antisymm_iff, forall_and, ← entries hg ht, ← entries ht hg]
  exact and_iff_right (torus_le_identityComponent (mul_mem hg (inv_mem ht)))

/-- If each diagonal entry of a point `t` of the torus has the valuation of a power of `ϖ`, then `t`
lies in `ν(ϖ) K` for some cocharacter `ν`. -/
theorem IsLargeCharacteristic.exists_inv_cocharacter_mul_mem (hO : H.IsLargeCharacteristic O)
    (ht : t ∈ H.torus F)
    (discrete : ∀ i, t.1 i i ≠ 0 → ∃ r : ℤ, O.valuation (t.1 i i) = O.valuation ϖ ^ r) :
    ∃ ν, (H.cocharacter ν ϖ)⁻¹ * t ∈ H.integralGroup O := by
  -- Let `ν` list the orders of the simple roots on `t`. The entries of `t` are monomials in these.
  obtain ⟨u, rfl⟩ := (hO.map O.subtype).mem_torus_iff.1 ht
  have simple (a : Fin H.rank) : ∃ r : ℤ, O.valuation (u a) = O.valuation ϖ ^ r := by
    simpa [val_torusPoint, Pi.single_apply, -Units.coe_prod] using discrete (H.simpleRoot a)
  choose ν hν using simple
  -- So `t` and `ν(ϖ)`, which commute, have diagonal entries of the same valuations.
  use ν
  rw [← (commute_cocharacter_of_mem_torus ht ν ϖ).inv_right.eq,
    hO.mul_inv_mem_integralGroup_iff ht (cocharacter_mem_torus ϖ)]
  simp [cocharacter, val_torusPoint, hν]

/-! ### The Iwasawa decomposition -/

/-- The first step of the Iwasawa decomposition. Let the automorphism `g` over `F` preserve weights
modulo `Λ`, and let `h` be the sum of the fundamental coweights. Some vector `g (h + x)` has
coordinates in `O`, where `x` is a sum of root vectors for the positive roots in `Λ`. -/
theorem IsLargeCharacteristic.exists_mulVec_coweight_add_mem {Λ} (hO : H.IsLargeCharacteristic O)
    (hg : g ∈ H.gradedAut F Λ) :
    ∃ x ∈ H.nilradical F 1 Λ, ∀ i, (g.1 *ᵥ (H.coweight F 1 + x)) i ∈ O :=
  hO.exists_coweight_add_mem_preimageLattice (hO.hasSelfDualLattice hg.1) hg.2 isRegular_one 1

/-- **Far in a regular direction, vertices lie in the standard apartment.** Let `O` have large
characteristic. Let `ρ` vanish on no root, let `g` be an automorphism over `F`, and let `c ≠ 0`
in `O` be a common denominator of `g h`, for the sum `h` of the fundamental coweights.
Then `ρ(c) k g t ∈ K = G(O)` for some `k ∈ GL_n(O)` and
some `t` in the torus. So the columns of `a = (k g)⁻¹` span the same lattice as those of `g⁻¹`, and
the vertex `a ρ(c)⁻¹ K` is `t K`. -/
theorem IsLargeCharacteristic.exists_cocharacter_mul_mem_integralGroup
    (hO : H.IsLargeCharacteristic O) (hρ : H.IsRegular ρ) (hg : g ∈ H.autGroup F) {c : Fˣ}
    (hc : ↑c ∈ O) (mem : ∀ i, c * (g.1 *ᵥ H.coweight F 1) i ∈ O) :
    ∃ k ∈ O.toSubring.generalLinear (Fin n), ∃ t ∈ H.torus F,
      H.cocharacter ρ c * (k * g) * t ∈ H.integralGroup O := by
  -- By Iwasawa, `k g = s⁻¹ u⁻¹` with `s` in the torus and `u` in the radical of `ρ`. It is enough
  -- that `ρ(c) k g` maps `h` to an integral vector.
  obtain ⟨u, hu, s, hs, integral⟩ :=
    hO.iwasawa_decomposition (Λ := ⊤) (hO.hasSelfDualLattice hg) (by simp) hρ
  let k := (g * u * s)⁻¹
  have hk : k ∈ O.toSubring.generalLinear (Fin n) := inv_mem integral
  set h := H.coweight F 1
  have cartan : h ∈ H.weightSpace F {0} := coweight_mem_weightSpace_zero _
  let τ := H.cocharacter ρ c * s⁻¹
  have torus : τ ∈ H.torus F := mul_mem (cocharacter_mem_torus c) (inv_mem hs)
  have borel : H.cocharacter ρ c * (k * g) = τ * u⁻¹ := by simp [k, τ, mul_assoc]
  have inner : H.cocharacter ρ c * (k * g) ∈ H.identityComponent F := borel ▸
    mul_mem (torus_le_identityComponent torus) (H.elementaryGroup_le_identityComponent (inv_mem hu))
  refine ⟨k, hk, hO.exists_mul_mem_integralGroup inner fun i ↦ ?_⟩
  obtain le | pos := le_or_gt (H.degree ρ i) 0
  · -- The vector `u⁻¹ h - h` lies in the nilradical, which the torus preserves while it fixes `h`.
    have moved : τ.1 *ᵥ (u⁻¹.1 *ᵥ h - h) ∈ H.nilradical F ρ ⊤ :=
      mulVec_mem_weightSpace_of_apply_eq_zero
        (fun _ _ hi hj ↦ apply_eq_zero_of_mem_torus torus (ne_of_mem_of_not_mem hj hi).symm)
        (mulVec_sub_mem_nilradical (inv_mem hu) cartan)
    rw [mulVec_sub, (hO.map O.subtype).mulVec_eq_self_of_mem_torus torus cartan] at moved
    rw [borel, Units.val_mul, ← mulVec_mulVec, sub_eq_zero.1 (moved i (by simpa [degree] using le))]
    exact coweight_apply_mem O _ i
  -- A coordinate of positive degree of `k g h` is multiplied by a positive power of `c`.
  obtain ⟨d, eq⟩ : ∃ d : ℕ, H.degree ρ i = d + 1 := Int.eq_succ_of_zero_lt pos
  have entry : ((H.cocharacter ρ c * (k * g)).1 *ᵥ h) i = c ^ d * (k.1 *ᵥ c.1 • g.1 *ᵥ h) i := by
    simp [← mulVec_mulVec, val_cocharacter, mulVec_diagonal, eq, mulVec_smul, zpow_add_one₀,
      mul_assoc]
  exact entry ▸ mul_mem (pow_mem hc d) (mulVec_apply_mem hk.1 mem i)

/-- **Iwasawa decomposition** `G(F) = G(O) P(F)`, for the parabolic subgroup `P` of a cocharacter
`ν`: every flag of type `ν` has an integral frame. If `g` preserves weights modulo `Λ`, so does its
integral factor. -/
theorem IsLargeCharacteristic.exists_inv_mul_mem_parabolic {Λ} (hO : H.IsLargeCharacteristic O) (ν)
    (hg : g ∈ H.identityComponent F ⊓ H.gradedAut F Λ) :
    ∃ k ∈ H.identityComponent O ⊓ H.gradedAut O Λ, (k.map O.subtype)⁻¹ * g ∈ H.parabolic F ν := by
  -- Some `g q` with `q ∈ P(F)` is integral.
  obtain ⟨q, parabolic, hq, integral : g * q ∈ O.generalLinear _⟩ :=
    hO.exists_mem_parabolic_mul_mem (hO.hasSelfDualLattice hg.1.1) hg.2.2 ν
  obtain ⟨inner, graded⟩ := mul_mem hg hq
  obtain ⟨k, hk, eq : k.map O.subtype = g * q⟩ := hO.integralGroup_eq_map.le ⟨inner, integral⟩
  refine ⟨k, ⟨hk, ?_⟩, by simpa [eq] using parabolic⟩
  exact (map_mem_gradedAut_iff O.subtype_injective).1 (eq.symm.subst graded)

/-! ### Types of vertices -/

/-- An endomorphism of the field that maps `O` into `O` maps `K` into `K`. -/
theorem map_mem_integralGroup_of_forall {σ : F →+* F} (integral : ∀ a ∈ O, σ a ∈ O)
    (hg : g ∈ H.integralGroup O) : g.map σ ∈ H.integralGroup O :=
  ⟨map_mem_identityComponent σ hg.1, Subring.map_mem_generalLinear hg.2 σ integral⟩

variable [Algebra ℚ F] {p : ℕ} [Fact p.Prime]

/-- If `k ∈ G(O)` preserves the filtration of `ν`, then `ν(p) k ν(p)⁻¹` lies in `K`: the element `k`
fixes the vertex `ν(p)⁻¹ K`. -/
theorem IsLargeCharacteristic.conj_mem_integralGroup (hO : H.IsLargeCharacteristic O) {k}
    (hk : k ∈ H.identityComponent O) (keeps : H.MapsFiltration ν ν k) :
    H.cocharacterAtPrime p ν * k.map O.subtype * (H.cocharacterAtPrime p ν)⁻¹ ∈
      H.integralGroup O := by
  -- An element of `G(F)` with entries in `O` comes from `G(O)`.
  rw [hO.integralGroup_eq_map, hO.mem_map_classStabilizer_iff O.subtype_injective]
  · -- The entries of `k` that lower the degree vanish.
    exact (cocharacter_conj_mem_range_iff_pow_dvd (a := (p : O)) O.subtype_injective rfl).2
      fun i j lt ↦ by simp [show k.1 i j = 0 from keeps i j lt]
  · apply_rules [mul_mem, inv_mem, cocharacter_mem_classStabilizer, map_mem_identityComponent]

/-- Let `p` be irreducible in `O`. The vertex `ν(p) K` is a neighbour of the origin, that is
`p ν(p)` is integral, if and only if `ν` is minuscule. -/
theorem smul_cocharacter_mem_iff (hp : Irreducible (p : O)) :
    (p : F) • (H.cocharacterAtPrime p ν).1 ∈ O.matrix ↔ ν ∈ H.minuscule := by
  -- The matrix is diagonal, with the entries `p ^ (1 + d)` for the degrees `d`. They are integral
  -- if and only if all degrees are at least `-1`.
  have pos : 0 < O.valuation p := O.valuation.pos_iff.2 (IsUnit.natCast p).ne_zero
  have powers :
      (p : F) • (H.cocharacterAtPrime p ν).1 ∈ (O : Set F).matrix ↔ ∀ i, 0 ≤ 1 + H.degree ν i := by
    simp [val_cocharacter, ← diagonal_smul, diagonal_mem_matrix_iff, ← O.valuation_le_one_iff,
      ← zpow_one_add₀ pos.ne',
      zpow_le_one_iff_right_of_lt_one₀ pos (O.valuation_lt_one_of_irreducible hp)]
  refine powers.trans ⟨fun lower ↦ ?_, fun minuscule i ↦ by grind [minuscule i]⟩
  -- For the opposite root the lower bound `-1` becomes the upper bound `1`.
  have upper (i) : H.degree ν i ≤ 1 := by simpa using lower (H.oppositeRoot i)
  exact mem_minuscule_of_degree_le_one upper

variable [IsDiscreteValuationRing O] (hO : H.IsLargeCharacteristic O) (hp : Irreducible (p : O))
include hO hp

/-- **Uniqueness in the Cartan decomposition.** Let `p` be a uniformiser. If an element of `K`
carries the vertex `ν(p) K` to `μ(p) K`, then an element of the Weyl group carries `ν` to `μ`. -/
theorem IsLargeCharacteristic.exists_weylGroup_apply_eq (hg : g ∈ H.integralGroup O)
    (moves : (H.cocharacterAtPrime p μ)⁻¹ * g * H.cocharacterAtPrime p ν ∈
      O.generalLinear (Fin n)) :
    ∃ w : H.weylGroup, w ν = μ := by
  -- It maps the filtration of `-ν` into that of `-μ` modulo `p`, so its reduction does so exactly.
  obtain ⟨c, hc, rfl⟩ := hO.integralGroup_eq_map.le hg
  have modulo : H.MapsFiltration (-ν) (-μ) c (.span {↑p}) :=
    .of_conj_mem_range O.subtype_injective rfl <| by
      simpa [cocharacter_neg, -Units.val_mul] using moves.1
  have maps : H.MapsFiltration (-ν) (-μ) (c.map (residue O)) :=
    (mapsFiltration_map_iff (ker_residue.trans hp.maximalIdeal_eq)).2 modulo
  simpa using maps.exists_mem_weylGroup (hO.map (residue O)) (map_mem_identityComponent _ hc)

/-- Let `p` be a uniformiser and `μ` minuscule, and let `ν` and `τ` lie in one closed chamber. For
`g ∈ K` the vertex `g μ(p) K` is `u (w μ)(p) K`, for some `w` in the Weyl group and some `u ∈ G(O)`
that preserves the filtrations of `ν` and `τ`. -/
theorem IsLargeCharacteristic.exists_iwasawa_of_minuscule (hμ : μ ∈ H.minuscule)
    (side : H.SameSide ν τ) (hg : g ∈ H.integralGroup O) :
    ∃ u ∈ H.identityComponent O ⊓ (H.parabolic O ν ⊓ H.parabolic O τ), ∃ w : H.weylGroup,
      (u.map O.subtype * H.cocharacterAtPrime p (w μ))⁻¹ * (g * H.cocharacterAtPrime p μ) ∈
        H.integralGroup O := by
  -- Write `g = u c`, where `u` lies in the radical of the chamber and the reduction of `c` maps the
  -- filtration of `-μ` into that of a conjugate.
  obtain ⟨ρ, hρ, hν, hτ⟩ := side.exists_isRegular
  obtain ⟨k, hk, rfl⟩ := hO.integralGroup_eq_map.le hg
  obtain ⟨u, hu, c, η, rfl, maps⟩ :=
    hO.exists_mapsFiltration residue_surjective hρ (-μ) (mem_gradedAut_top hk.1)
  have inner := H.elementaryGroup_le_identityComponent hu
  have hc : c ∈ H.identityComponent O := (mul_mem_cancel_left inner).1 hk
  obtain ⟨w, rfl⟩ : ∃ w : H.weylGroup, w (-μ) = η :=
    maps.exists_mem_weylGroup (hO.map (residue O)) (map_mem_identityComponent _ hc)
  -- So `c` maps one filtration into the other modulo `p`, and carries the vertex `μ(p)` to
  -- `(w μ)(p)`.
  have minuscule : -μ ∈ H.minuscule := neg_mem_minuscule hμ
  have modulo : H.MapsFiltration (-μ) (w (-μ)) c (.span {↑p}) :=
    (mapsFiltration_map_iff (ker_residue.trans hp.maximalIdeal_eq)).1 maps
  have carries : H.cocharacterAtPrime p (w (-μ)) * c.map O.subtype *
      (H.cocharacterAtPrime p (-μ))⁻¹ ∈ H.integralGroup O := by
    rwa [hO.integralGroup_eq_map, hO.cocharacter_conj_mem_map_iff minuscule
      (apply_mem_minuscule w minuscule) hc O.subtype_injective (a := (p : O)) rfl]
  refine ⟨u, ⟨inner, unipotentRadical_le_parabolic hν hu, unipotentRadical_le_parabolic hτ hu⟩,
    w, ?_⟩
  simpa [cocharacter_neg, mul_assoc] using carries

end ChevalleyLattice
