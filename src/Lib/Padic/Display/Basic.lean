import Lib.Chevalley.Building.Neighbour
import Lib.Padic.Ring.Rationalization

/-!
# Displays with Lie structure

This file defines displays, a group theoretic form of the Frobenius matrix of a `p`-divisible group.
Let `H` be a minuscule Chevalley lattice: a split semisimple Lie algebra over `ℤ`, graded in degrees
`-1`, `0`, `1` by a cocharacter `μ` that defines the Hodge filtration. Let `A` be a `p`-adic ring,
`F = A ⊗ ℚ = A[1 / p]`, and `Aut(A)` the group of automorphisms of `H ⊗ A`. A display is a matrix
`u μ(p)` over `F` with `u` invertible over `A`. This is the strong divisibility of Fontaine and
Laffaille. If `A` is torsion free and the display keeps the bracket, then `u ∈ Aut(A)`
(`IsDisplay.exists_mem_autGroup`); for `A = W(R)` it is then the matrix of a banal `(G, μ)`-display
of Bültel and Pappas. The parahoric subgroup of level `J` consists of the elements of `Aut(A)` that
preserve the Hodge filtration modulo the ideal `J`.

For large `p` and torsion-free `A`, an element `g ∈ Aut(A)` has level `p` if and only if
`μ(p) g μ(p)⁻¹ ∈ Aut(A)` (`mem_parahoric_iff`). So such a factor on the right preserves displays
(`IsDisplay.mul_parahoric`). The other files of `Lib.Padic.Display` build on this.

Reference: Bültel, Pappas, *(G, μ)-displays and Rapoport–Zink spaces*, 2020, §3.1–3.2; Lau, *Higher
frames and G-displays*, 2021, Definition 5.3.2; Bakker et al., *Integral canonical models of
exceptional Shimura varieties*, 2024, Proposition 7.7.
-/

open Matrix ChevalleyLattice

noncomputable section

variable {n d p : ℕ} [Fact p.Prime] {A F B E : Type} [CommRing A] [CommRing F] [Algebra A F]
  [Algebra ℚ F] [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E]
  {b g i k : GL (Fin n) F} {u : GL (Fin n) A} {Z : Fin d → A}
  [IsRationalization A F] [IsRationalization B E]

/-! ### Denominators -/

namespace Matrix.GeneralLinearGroup

omit [Fact p.Prime]

/-- An invertible matrix over `A` and its inverse have no denominators over `A ⊗ ℚ`. -/
theorem isIntegralUpToPow_rationalize : u.rationalize.IsIntegralUpToPow p 0 A :=
  ⟨fun i j ↦ ⟨u.1 i j, by simp⟩, fun i j ↦ ⟨u⁻¹.1 i j, by simp [← map_inv, -coe_units_inv]⟩⟩

end Matrix.GeneralLinearGroup

/-! ### Displays and the parahoric subgroup -/

namespace MinusculeChevalleyLattice

variable (H : MinusculeChevalleyLattice n d) (p A)

/-- The integral automorphisms: the image of `Aut(A)` among the invertible matrices over
`F = A ⊗ ℚ`. They preserve the standard lattice `Aⁿ`. -/
abbrev integralAutGroup : Subgroup (GL (Fin n) F) := (H.autGroup A).mapRat

variable {A} in
/-- The parahoric subgroup of level `J`: the integral automorphisms that preserve the Hodge
filtration modulo the ideal `J`, as matrices over `F = A ⊗ ℚ`. It is the analogue of `Γ₀(J)`; for
`J = (p)` in `ℤ_p` with `p` large, its part in the identity component is a parahoric subgroup in
the usual sense. -/
abbrev parahoric (J : Ideal A) : Subgroup (GL (Fin n) F) := (H.parabolic A H.μ J).mapRat

/-- The matrix `b` over `F = A ⊗ ℚ` is a display: `b = u μ(p)` with `u` invertible over `A`. It
imitates the matrix of Frobenius on the Dieudonné module of a `p`-divisible group, in a basis
adapted to the Hodge filtration. It says that the lattice `Aⁿ` is *strongly divisible*: the vectors
`b e_j / p ^ deg j` are a basis of it, that is, `Aⁿ = ∑ p ^ (-i) b Fⁱ`. -/
def IsDisplay (b : GL (Fin n) F) : Prop :=
  ∃ u : GL (Fin n) A, b = u.rationalize * H.cocharacterAtPrime p H.μ

variable {H p A} {J : Ideal A}

section

theorem parahoric_le : H.parahoric J ≤ H.integralAutGroup A (F := F) :=
  Subgroup.map_mono fun _ ↦ And.left

@[simp] theorem parahoric_top : H.parahoric (⊤ : Ideal A) = H.integralAutGroup A (F := F) :=
  parahoric_le.antisymm (Subgroup.map_mono fun _ hg ↦ ⟨hg, fun _ _ _ ↦ Submodule.mem_top⟩)

/-- An equation `g Z = y` between a tangent vector `Z` and a vector `y` over `A` passes to multiples
over an `A`-algebra. -/
theorem map_mulVec_tangentVector_smul {y : Fin n → A}
    (eq : g.1 *ᵥ algebraMap A F ∘ H.tangentVector Z = algebraMap A F ∘ y) (j : A →+* B) (s : B) :
    (g.map j.rationalize).1 *ᵥ algebraMap B E ∘ H.tangentVector (s • j ∘ Z) =
      algebraMap B E ∘ (s • j ∘ y) := by
  have linear (X : Fin n → A) :
      algebraMap B E ∘ (s • j ∘ X) = s • j.rationalize ∘ algebraMap A F ∘ X :=
    funext fun _ ↦ by simp [Algebra.smul_def]
  rw [map_smul, ← comp_tangentVector, linear, linear, mulVec_smul, ← eq, RingHom.comp_mulVec]
  rfl

/-- A ring map `A → B` that takes `J` into `J'` takes the parahoric subgroup of level `J` into that
of level `J'`. -/
theorem map_mem_parahoric (f : A →+* B) {J' : Ideal B} (le : J ≤ J'.comap f)
    (hg : g ∈ H.parahoric J) : g.map f.rationalize ∈ H.parahoric (F := E) J' :=
  Subgroup.map_mem_rationalize (fun _ hu ↦ map_mem_parabolic f hu J' le) hg

/-- Over a ring of large characteristic and for `Z` of degree `-1`, the automorphism
`exp (ad (a Z))` is integral and preserves the Hodge filtration modulo `a`. -/
theorem translation_smul_mem_parahoric (hA : H.IsLargeCharacteristic A) {a : A} :
    (H.translation (a • Z)).rationalize ∈ H.parahoric (F := F) (.span {a}) :=
  ⟨_, (translation_mem_filtered_iff hA).2 fun _ ↦ Ideal.mem_span_singleton.2 ⟨_, rfl⟩, rfl⟩

/-- Let `A` have large characteristic, and let `a` lie in its Jacobson radical. Let two bases `k`,
`g` of one lattice give filtrations that are congruent modulo `a`: `k⁻¹ g` lies in the parahoric
subgroup of level `a`. Then the filtration of `k` has coordinates divisible by `a` in the big cell
about `g`. -/
theorem Flag.exists_eq_mul_translation_smul (hA : H.IsLargeCharacteristic A) {a : A}
    (small : a ∈ Ring.jacobson A) (near : k⁻¹ * g ∈ H.parahoric (.span {a})) :
    ∃ Z : Fin d → A, (k : H.Flag F) = ↑(g * (H.translation (a • Z)).rationalize) := by
  obtain ⟨i, hi, eq⟩ := near
  have le : Ideal.span {a} ≤ Ring.jacobson A := by simpa
  obtain ⟨Y, hY, cell⟩ := exists_mul_translation_mem_of_mem_filtered hA le hi
  choose Z hZ using fun b ↦ Ideal.mem_span_singleton.1 (hY b)
  obtain rfl : Y = a • Z := funext hZ
  -- The two matrices differ by `k⁻¹ g exp (a Z) = i exp (a Z)`, which is filtered.
  have filtered : k⁻¹ * g * (H.translation (a • Z)).rationalize ∈ H.parabolic F H.μ := by
    simpa [eq] using map_mem_parabolic (algebraMap A F) cell
  exact ⟨Z, eq_of_mem_filtered (by rwa [← mul_assoc])⟩

variable [IsAddTorsionFree A]

/-- Let `S` be a group of matrices over the torsion-free ring `A`. A matrix over `F` comes from an
automorphism in `S` if and only if it is an automorphism and comes from `S`. -/
theorem mem_mapRat_inf_iff {S : Subgroup (GL (Fin n) A)} :
    g ∈ (H.autGroup A ⊓ S).mapRat ↔ g ∈ H.autGroup F ∧ g ∈ S.mapRat := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨H.map_mem_autGroup _ hu.1, u, hu.2, rfl⟩
  · rintro ⟨aut, u, hu, rfl⟩
    exact ⟨u, ⟨.of_map aut (IsRationalization.injective A), hu⟩, rfl⟩

/-- Let `A` be torsion free of large characteristic, and let the automorphism `g` over `F` take the
tangent vector `Z` to a vector `y` with entries in the ideal `J` of `A`. Then `g exp (ad Z) g⁻¹` is
integral and preserves the Hodge filtration modulo `J`. The reason is that it equals
`exp (ad y)`. -/
theorem mul_translation_mul_inv_mem (hA : H.IsLargeCharacteristic A) (hg : g ∈ H.autGroup F)
    {y : Fin n → A} (hy : ∀ i, y i ∈ J)
    (eq : g.1 *ᵥ algebraMap A F ∘ H.tangentVector Z = algebraMap A F ∘ y) :
    g * (H.translation Z).rationalize * g⁻¹ ∈ H.parahoric J := by
  -- With `ad Z` also `ad y` is nilpotent, so `exp (ad y)` is filtered modulo `J` and commutes with
  -- changes of rings.
  rw [comp_tangentVector] at eq
  have nilpotent : H.ad A y ^ n = 0 := map_injective (IsRationalization.injective A (F := F)) <| by
    simpa [Matrix.map_pow, H.map_ad, ← eq, LieLattice.ad_mulVec_pow_eq_zero_iff hg] using
      ad_tangentVector_pow
  refine ⟨_, expAdUnit_mem_filtered hA nilpotent hy, ?_⟩
  calc (H.expAdUnit y).rationalize
      = H.expAdUnit (g.1 *ᵥ H.tangentVector (algebraMap A F ∘ Z)) := by
        rw [H.map_expAdUnit_of_pow_eq_zero hA.isUnit_factorial_two_mul nilpotent, eq]
    _ = g * H.translation (algebraMap A F ∘ Z) * g⁻¹ := (H.conj_expAdUnit hg).symm
    _ = _ := by rw [map_translation hA]

end

/-- Over a torsion-free ring, a display that is an automorphism of the Lie algebra over `F` has the
form `u μ(p)` with `u` an automorphism over `A`. -/
theorem IsDisplay.exists_mem_autGroup [IsAddTorsionFree A] (hb : H.IsDisplay p A b)
    (aut : b ∈ H.autGroup F) :
    ∃ u ∈ H.autGroup A, b = u.rationalize * H.cocharacterAtPrime p H.μ := by
  obtain ⟨u, rfl⟩ := hb
  rw [mul_mem_cancel_right (cocharacter_mem_torus _).1] at aut
  exact ⟨u, .of_map aut (IsRationalization.injective A), rfl⟩

/-- The image of a display under a ring map `A → B` is a display. -/
theorem IsDisplay.map (hb : H.IsDisplay p A b) (f : A →+* B) :
    H.IsDisplay p B (b.map f.rationalize) := by
  obtain ⟨u, rfl⟩ := hb
  exact ⟨u.map f, by simp⟩

/-- Let `f` map a ring of large characteristic to a torsion-free ring. The image of `u μ(p)` lies in
the identity component of the automorphism group if and only if that of `u` does. -/
theorem map_mul_cocharacterAtPrime_mem_identityComponent_iff [IsAddTorsionFree B]
    (hA : H.IsLargeCharacteristic A) {f : A →+* B} :
    (u.rationalize * H.cocharacterAtPrime p H.μ : GL _ F).map f.rationalize ∈
      H.identityComponent E ↔ u.map f ∈ H.identityComponent B := by
  simpa [mul_mem_cancel_right, cocharacter_mem_classStabilizer] using
    (hA.map f).map_mem_identityComponent_iff_of_injective (IsRationalization.injective B)

/-- Let `A` be a torsion-free local ring of large characteristic, and `f` a map from `A ⊗ ℚ` to a
nonzero `ℚ`-algebra. A display over `A` that is an automorphism lies in the identity component of
the automorphism group if and only if its image under `f` does. -/
theorem IsDisplay.map_mem_identityComponent_iff [IsLocalRing A] [IsAddTorsionFree A] [Nontrivial E]
    (hb : H.IsDisplay p A b) (aut : b ∈ H.autGroup F) (hA : H.IsLargeCharacteristic A)
    (f : F →+* E) : b.map f ∈ H.identityComponent E ↔ b ∈ H.identityComponent F := by
  -- Write `b = u μ(p)`. The component of `u` can be read off at any point of the local ring `A`,
  -- the identity component being the class stabiliser of the grading by the weights.
  obtain ⟨u, hu, rfl⟩ := hb.exists_mem_autGroup aut
  refine ⟨fun mem ↦ ?_, map_mem_identityComponent _⟩
  rw [map_mul, map_cocharacterAtPrime, mul_mem_cancel_right cocharacter_mem_classStabilizer] at mem
  have inner : u ∈ H.identityComponent A :=
    (hA.map_mem_classStabilizer_iff (f.comp (algebraMap A F)) hu).1 mem
  exact mul_mem (map_mem_identityComponent _ inner) cocharacter_mem_classStabilizer

/-- If `f` takes `t` to a unit `c`, then `c μ(c)⁻¹` is the image of a diagonal matrix of powers of
`t`. -/
theorem map_diagonal_pow (f : A →+* B) {t : A} {c : Bˣ} (eq : c = f t) :
    (diagonal fun i ↦ t ^ (1 - H.degree H.μ i).toNat).map f = c.1 • (H.cocharacter H.μ c)⁻¹.1 := by
  rw [diagonal_map (map_zero _), ← map_inv, val_cocharacter, ← diagonal_smul]
  refine congrArg diagonal (funext fun i ↦ ?_)
  obtain degree | degree | degree := H.degree_cases i <;> simp [degree, ← eq, sq]

/-- Conjugation by `μ(c)` divides tangent vectors by the unit `c`. -/
theorem cocharacter_mul_translation_smul (c : Aˣ) :
    H.cocharacter H.μ c * H.translation (c.1 • Z) = H.translation Z * H.cocharacter H.μ c := by
  simp [mul_translation_eq_translation_mul (torus_le_parabolic (cocharacter_mem_torus c)),
    tangentBlock_cocharacter, smul_mulVec, smul_smul]

/-- Conjugation by `μ(a)` divides tangent vectors by `a`: if `A` has large characteristic and
`a ∈ A` becomes a unit `c` of `F`, then `exp (ad (a Z)) = μ(c)⁻¹ exp (ad Z) μ(c)` for `Z` of degree
`-1`. -/
theorem translation_smul_eq_conj (hA : H.IsLargeCharacteristic A) {a : A} {c : Fˣ}
    (eq : c = algebraMap A F a) :
    (H.translation (a • Z)).rationalize =
      (H.cocharacter H.μ c)⁻¹ * ((H.translation Z).rationalize * H.cocharacter H.μ c) := by
  -- Over `F` the vector `a Z` is `c Z`, and conjugation by `μ(c)` divides it by `c`.
  have smul : algebraMap A F ∘ (a • Z) = c.1 • algebraMap A F ∘ Z := funext fun _ ↦ by simp [eq]
  rw [map_translation hA, map_translation hA, smul, eq_inv_mul_iff_mul_eq]
  exact cocharacter_mul_translation_smul c

/-- Over a ring of large characteristic and for `Z` of degree `-1`,
`μ(p) exp (ad (p Z)) = exp (ad Z) μ(p)`. -/
theorem cocharacterAtPrime_mul_translation (hA : H.IsLargeCharacteristic A) :
    H.cocharacterAtPrime p H.μ * (H.translation ((p : A) • Z)).rationalize =
    (H.translation Z).rationalize * H.cocharacterAtPrime p H.μ :=
  mul_eq_of_eq_inv_mul (translation_smul_eq_conj hA (by simp))

/-- Let `f` embed `A` in `B` and take `t` to a unit `c`. Conjugation by `ν(c)` divides by `t ^ d`
the entries that lower the degree by `d > 0`. So the conjugate of `u` is invertible over `A` if and
only if these entries are divisible by `t ^ d`. -/
theorem exists_map_eq_cocharacter_conj_iff {ν} {f : A →+* B} (injective : Function.Injective f)
    {t : A} {c : Bˣ} (eq : c = f t) :
    (∃ s : GL (Fin n) A, s.map f = H.cocharacter ν c * u.map f * (H.cocharacter ν c)⁻¹) ↔
      ∀ i j, H.degree ν i < H.degree ν j → t ^ (H.degree ν j - H.degree ν i).toNat ∣ u.1 i j := by
  set m := H.cocharacter ν c
  calc _ ↔ ∀ i j, (m * u.map f * m⁻¹).1 i j ∈ f.range := by
        refine ⟨fun ⟨s, eq⟩ i j ↦ ⟨s.1 i j, by simp [← eq]⟩, fun mem ↦ ?_⟩
        -- An integral conjugate has the determinant of `u`, so it is invertible.
        refine GeneralLinearGroup.exists_map_eq_of_isUnit_det mem fun d det_eq ↦ ?_
        obtain rfl : d = u.1.det := injective <| by
          simp [RingHom.map_det, det_eq, -det_mul, det_units_conj, -coe_units_inv]
        exact isUnits_det_units u
    _ ↔ _ := cocharacter_conj_mem_range_iff_pow_dvd injective eq.symm

/-! ### Isomorphisms of displays -/

variable [IsAddTorsionFree A]

/-- Over a torsion-free ring, the product `b u` of a display `b` and an invertible matrix `u` over
`A` is a display if and only if `p ^ d` divides the entries of `u` that lower the degree by
`d > 0`. -/
theorem IsDisplay.mul_iff (hb : H.IsDisplay p A b) : H.IsDisplay p A (b * u.rationalize) ↔
    ∀ i j, H.degree H.μ i < H.degree H.μ j →
      (p : A) ^ (H.degree H.μ j - H.degree H.μ i).toNat ∣ u.1 i j := by
  -- Both say that `μ(p) u μ(p)⁻¹` is invertible over `A`: if `b = v μ(p)` and `b u = v' μ(p)`, the
  -- conjugate is `v⁻¹ v'`.
  obtain ⟨v, rfl⟩ := hb
  rw [← exists_map_eq_cocharacter_conj_iff (c := (IsUnit.natCast p).unit)
    (IsRationalization.injective A) (by simp)]
  exact ⟨fun ⟨v', eq⟩ ↦ ⟨v⁻¹ * v', by simp [← mul_inv_eq_of_eq_mul eq, mul_assoc]⟩,
    fun ⟨s, eq⟩ ↦ ⟨v * s, by simp [eq, mul_assoc]⟩⟩

/-- **The parahoric subgroup as a stabiliser of two lattices.** Over a torsion-free ring of large
characteristic, `g` lies in the parahoric subgroup of level `p` if and only if both `g` and
`μ(p) g μ(p)⁻¹` are integral automorphisms. -/
theorem mem_parahoric_iff (hA : H.IsLargeCharacteristic A) :
    g ∈ H.parahoric (.span {(p : A)}) ↔ g ∈ H.integralAutGroup A ∧
      H.cocharacterAtPrime p H.μ * g * (H.cocharacterAtPrime p H.μ)⁻¹ ∈ H.integralAutGroup A := by
  -- For an automorphism `u` over `A`, the conjugate is integral if and only if `u` has level `p`.
  set m : GL _ F := H.cocharacterAtPrime p H.μ
  have conj {u} (hu : u ∈ H.autGroup A) :
      m * u.rationalize * m⁻¹ ∈ H.integralAutGroup A ↔ u ∈ H.parabolic A H.μ (.span {↑p}) := by
    rw [integralAutGroup, ← classStabilizer_top] at *
    exact (hA.cocharacter_conj_mem_map_iff H.mem_minuscule H.mem_minuscule hu
      (IsRationalization.injective A) (by simp)).trans (and_iff_right hu.1).symm
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, (conj hu.1).2 hu⟩
  · rintro ⟨⟨u, hu, rfl⟩, mem⟩
    exact ⟨u, (conj hu).1 mem, rfl⟩

/-- Let `A` be torsion free of large characteristic, `u` invertible over `A`, and `i` in the
parahoric subgroup of level `p`. Then `u μ(p) i = u' μ(p)` for some `u'` invertible over `A` such
that, if `p` divides a power of the Hasse invariant of `u`, it divides the same power of that of
`u'`. -/
theorem exists_mul_parahoric_eq (hA : H.IsLargeCharacteristic A)
    (hi : i ∈ H.parahoric (.span {(p : A)})) :
    ∃ u' : GL (Fin n) A, u.rationalize * H.cocharacterAtPrime p H.μ * i =
        u'.rationalize * H.cocharacterAtPrime p H.μ ∧
      ∀ m : ℕ, ↑p ∣ H.hasseInvariant u.1 ^ m → ↑p ∣ H.hasseInvariant u'.1 ^ m := by
  -- Take `u' = u s` with `s = t i t⁻¹`, `t = μ(p)`. Both `s` and `t⁻¹ s t = i` are integral, and
  -- `t⁻¹ = (-μ)(p)`, so `s` preserves the opposite filtration modulo `p`.
  set t : GL _ F := H.cocharacterAtPrime p H.μ
  obtain ⟨integral, conj_integral⟩ := (mem_parahoric_iff hA).1 hi
  have opposite : t * i * t⁻¹ ∈ H.opposite.parahoric (.span {(p : A)}) :=
    (mem_parahoric_iff (H := H.opposite) hA).2 ⟨conj_integral,
      by simpa [t, cocharacterAtPrime, cocharacter_neg, mul_assoc] using! integral⟩
  obtain ⟨s, hs, s_eq⟩ := opposite
  let ρ := Ideal.Quotient.mk (.span {(p : A)})
  have lower : s.map ρ ∈ H.parabolic _ (-H.μ) := map_mem_parabolic ρ hs ⊥ Ideal.mk_ker.ge
  -- So the Hasse invariant is multiplicative modulo `p`.
  have hasse : ρ (H.hasseInvariant (u * s).1) =
      ρ (H.hasseInvariant u.1) * ρ (H.hasseInvariant s.1) := by
    simpa [← map_hasseInvariant] using! hasseInvariant_mul_right lower (u.1.map ρ)
  refine ⟨u * s, by simp [s_eq, mul_assoc], fun m dvd ↦ ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_dvd, map_pow] at dvd ⊢
  rw [hasse, mul_pow, dvd, zero_mul]

/-- Over a torsion-free ring of large characteristic, the product of a display and an element of the
parahoric subgroup of level `p` is a display. -/
theorem IsDisplay.mul_parahoric (hb : H.IsDisplay p A b) (hA : H.IsLargeCharacteristic A)
    (hi : i ∈ H.parahoric (.span {(p : A)})) : H.IsDisplay p A (b * i) := by
  obtain ⟨u, rfl⟩ := hb
  exact (exists_mul_parahoric_eq hA hi).imp fun _ ↦ And.left

end MinusculeChevalleyLattice
