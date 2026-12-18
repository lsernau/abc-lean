import Lib.Chevalley.Group.Unipotent

/-!
# The normaliser of the torus

This file describes the normaliser of the maximal torus of a Chevalley group. The group acts on
`𝔤 = Rⁿ`, with Chevalley basis `H`; the *degree* of a basis vector is the pairing of its weight with
a cocharacter. An automorphism *induces* a linear map `w` of the cocharacters if it maps the part of
each degree for `ν` to that for `w ν` (`Induces`). Then, if `R ≠ 0`, `w` permutes the weights
(`Induces.exists_perm`). Diagram automorphisms are allowed, so `w` need not lie in the Weyl group.

Let `R` have *large characteristic*: the integers from `1` to a bound depending on `H` are units. An
automorphism that acts on the Cartan subalgebra by a small integer matrix respects the degrees
accordingly (`IsLargeCharacteristic.degree_eq_of_mulVec_coweight`). Hence, over a local ring, an
automorphism that maps some element of the Cartan subalgebra to a regular one induces some `w`
(`IsLargeCharacteristic.exists_induces_of_mulVec_eq`), as the Bruhat decomposition needs.

Reference: Steinberg, Lectures on Chevalley Groups, 1967.
-/

open Matrix

/-- For an invertible matrix `g` over a nontrivial ring, there is a permutation `σ` such that none
of the entries `g (σ j) j` is zero. -/
theorem Matrix.GeneralLinearGroup.exists_perm_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Nontrivial R] (g : GL ι R) : ∃ σ : Equiv.Perm ι, ∀ j, g.1 (σ j) j ≠ 0 := by
  -- Some term in the expansion of the determinant is not zero.
  obtain ⟨σ, -, ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero ((det_apply' g.1).symm.trans_ne g.det_ne_zero)
  exact ⟨σ, fun j zero ↦ right_ne_zero_of_mul ne (Finset.prod_eq_zero (Finset.mem_univ j) zero)⟩

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R S : Type} [CommRing R] [CommRing S]
  {ν : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)} {i j : Fin n} {g g' : GL (Fin n) R}
  {w w' : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)}

theorem MapsFiltration.map {μ J} (hg : H.MapsFiltration ν μ g J) (f : R →+* S) (J' : Ideal S := ⊥)
    (le : J ≤ J'.comap f := by exact bot_le) : H.MapsFiltration ν μ (g.map f) J' :=
  fun i j lt ↦ le (hg i j lt)

/-- The image of a matrix under a ring map maps one filtration into another if and only if the
matrix does so modulo the kernel. -/
theorem mapsFiltration_map_iff {μ J} {f : R →+* S} (ker : RingHom.ker f = J) :
    H.MapsFiltration ν μ (g.map f) ↔ H.MapsFiltration ν μ g J :=
  ker ▸ Iff.rfl

/-- A ring map that takes the ideal `J` into `J'` respects the parabolic subgroups modulo these
ideals. By default both are zero. -/
theorem map_mem_parabolic (f : R →+* S) {J} (hg : g ∈ H.parabolic R ν J) (J' : Ideal S := ⊥)
    (le : J ≤ J'.comap f := by exact bot_le) : g.map f ∈ H.parabolic S ν J' :=
  ⟨LieLattice.IsHom.map hg.1 f, hg.2.map f J' le⟩

theorem parabolic_bot_le {J} : H.parabolic R ν ≤ H.parabolic R ν J :=
  fun _ hg ↦ map_mem_parabolic (.id R) hg J

/-- The image of an automorphism under a ring map preserves the filtration of `ν` if and only if the
automorphism preserves it modulo the kernel. -/
theorem map_mem_parabolic_iff {f : R →+* S} {J} (ker : RingHom.ker f = J) (hg : g ∈ H.autGroup R) :
    g.map f ∈ H.parabolic S ν ↔ g ∈ H.parabolic R ν J :=
  and_congr (iff_of_true (hg.map f) hg) (mapsFiltration_map_iff ker)

/-- The parametrisation of the torus by the values of the simple roots commutes with changes of
rings. -/
theorem map_torusPoint (f : R →+* S) (u : Fin H.rank → Rˣ) :
    (H.torusPoint u).map f = H.torusPoint fun a ↦ (u a).map f.toMonoidHom := by
  simp [Units.ext_iff, val_torusPoint, diagonal_map, ← map_zpow]

theorem map_cocharacter (f : R →+* S) (ν : Fin H.rank → ℤ) (u : Rˣ) :
    GeneralLinearGroup.map f (H.cocharacter ν u) = H.cocharacter ν (Units.map f.toMonoidHom u) :=
  (map_torusPoint f _).trans (congrArg _ (funext fun _ ↦ map_zpow ..))

/-! ### Elements that induce a map of the cocharacters -/

variable (H) in
/-- The automorphism `g` normalises the maximal torus and acts on its cocharacters by `w`, so that
`g ν(u) g⁻¹ = (w ν)(u)`. For `PGL_m`, conjugation by a permutation matrix induces the map that
permutes the exponents `a_i` of the cocharacter `diag (u ^ a_i)`. -/
structure Induces (g : GL (Fin n) R) (w : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)) : Prop where
  /-- `g` is an automorphism of the Lie algebra. -/
  mem : g ∈ H.autGroup R
  /-- `g` maps the part of a given degree for `ν` to the part of that degree for `w ν`. -/
  degree_eq_of_apply_ne_zero : ∀ {i j}, g.1 i j ≠ 0 → ∀ ν, H.degree (w ν) i = H.degree ν j

/-- If `g` induces `w`, it maps the filtration of each cocharacter `ν` into that of `w ν`. -/
theorem Induces.mapsFiltration (hg : H.Induces g w) (ν) : H.MapsFiltration ν (w ν) g :=
  fun _ _ lt ↦ by_contra fun ne ↦ lt.ne (hg.degree_eq_of_apply_ne_zero ne ν)

/-- If `g` induces `w`, it conjugates the diagonal matrix given by a function `f` of the degree for
`ν` to the one given by `f` of the degree for `w ν`. -/
theorem Induces.mul_diagonal (hg : H.Induces g w) (ν : Fin H.rank → ℤ) (f : ℤ → R) :
    g.1 * diagonal (fun i => f (H.degree ν i)) =
      diagonal (fun i => f (H.degree (w ν) i)) * g.1 := by
  ext i j
  by_cases zero : g.1 i j = 0
  · simp [zero]
  · simp [hg.degree_eq_of_apply_ne_zero zero, mul_comm]

/-- If `g` induces `w`, it conjugates `ν(u)` to `(w ν)(u)`. -/
theorem Induces.mul_cocharacter (hg : H.Induces g w) (u : Rˣ) :
    g * H.cocharacter ν u = H.cocharacter (w ν) u * g :=
  Units.ext (by simpa [val_cocharacter] using hg.mul_diagonal ν fun d : ℤ ↦ ↑(u ^ d))

theorem Induces.mul (hg : H.Induces g w) (hg' : H.Induces g' w') : H.Induces (g * g') (w * w') where
  mem := mul_mem hg.mem hg'.mem
  degree_eq_of_apply_ne_zero {i j} (ne : ∑ k, g.1 i k * g'.1 k j ≠ 0) ν := by
    obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact (hg.degree_eq_of_apply_ne_zero (left_ne_zero_of_mul ne) _).trans
      (hg'.degree_eq_of_apply_ne_zero (right_ne_zero_of_mul ne) ν)

/-- If `g` induces `w`, then `g⁻¹` induces `w⁻¹`. -/
theorem Induces.inv (hg : H.Induces g w) : H.Induces g⁻¹ w⁻¹ := by
  refine ⟨inv_mem hg.mem, fun {i j} ne ν ↦ ?_⟩
  obtain ⟨μ, rfl⟩ := w.surjective ν
  -- As `g` intertwines the projections to the degree of `j`, so does its inverse.
  have intertwines := SemiconjBy.units_inv_symm_left
    (hg.mul_diagonal μ fun d => if d = H.degree (w μ) j then 1 else 0)
  -- So the entry at `(i, j)`, which is not zero, survives the projection for `μ`.
  have entry : (if H.degree μ i = H.degree (w μ) j then (g⁻¹).1 i j else 0) = (g⁻¹).1 i j := by
    simpa using congr($intertwines.eq i j).symm
  simpa [ne.symm, -coe_units_inv] using entry

theorem Induces.map (hg : H.Induces g w) (f : R →+* S) :
    H.Induces (GeneralLinearGroup.map f g) w where
  mem := LieLattice.IsHom.map hg.mem f
  degree_eq_of_apply_ne_zero ne := hg.degree_eq_of_apply_ne_zero (ne_zero_of_map (f := f) ne)

/-- The elements that induce the identity form the torus. -/
theorem induces_one_iff : H.Induces g 1 ↔ g ∈ H.torus R := by
  -- Two weights are equal if and only if they have the same degree for every cocharacter.
  constructor
  · exact fun hg ↦ ⟨hg.mem, fun i j ↦ not_imp_comm.1 fun ne ↦
      sub_eq_zero.2 (dotProduct_eq _ _ (hg.degree_eq_of_apply_ne_zero ne))⟩
  · exact fun hg ↦ ⟨hg.1, fun ne ν ↦
      congrArg (· ⬝ᵥ ν) (not_imp_comm.1 (apply_eq_zero_of_mem_torus hg) ne)⟩

/-- Two automorphisms that induce the same map differ by an element of the torus. -/
theorem Induces.inv_mul_mem_torus (hg : H.Induces g w) (hg' : H.Induces g' w) :
    g⁻¹ * g' ∈ H.torus R :=
  induces_one_iff.1 (inv_mul_cancel w ▸ hg.inv.mul hg')

theorem commute_cocharacter_of_mem_torus {t : GL (Fin n) R}
    (ht : t ∈ H.torus R) (ν : Fin H.rank → ℤ) (u : Rˣ) : Commute t (H.cocharacter ν u) :=
  (induces_one_iff.2 ht).mul_cocharacter u

/-- Let `g` induce `w` and preserve weights modulo `Λ`, over a nontrivial ring. Then `w` permutes
the weights, and preserves their classes modulo `Λ`. -/
theorem Induces.exists_perm [Nontrivial R] (hg : H.Induces g w) (graded : g ∈ H.gradedAut R Λ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i, H.wt i - H.wt (σ i) ∈ Λ ∧ ∀ ν, H.degree (w ν) i = H.degree ν (σ i) := by
  obtain ⟨σ, ne⟩ := g.exists_perm_ne_zero
  have row (i) : g.1 i (σ⁻¹ i) ≠ 0 := by simpa using ne (σ⁻¹ i)
  exact ⟨σ⁻¹, fun i ↦
    ⟨not_imp_comm.1 (graded.2 i _) (row i), hg.degree_eq_of_apply_ne_zero (row i)⟩⟩

/-- Over a nontrivial ring, an automorphism induces at most one map of the cocharacters. -/
theorem Induces.unique [Nontrivial R] (hg : H.Induces g w) (hg' : H.Induces g w') : w = w' := by
  -- The identity matrix induces `w⁻¹ w'`, and its diagonal entries are not zero.
  have one : H.Induces (1 : GL (Fin n) R) (w⁻¹ * w') := inv_mul_cancel g ▸ hg.inv.mul hg'
  exact inv_mul_eq_one.1 <| LinearEquiv.ext fun ν ↦ H.degree_injective <|
    funext fun i ↦ one.degree_eq_of_apply_ne_zero (by simp) ν

/-! ### An automorphism that maps a Cartan element to a regular one induces a map -/

/-- In large characteristic, let the automorphism `g` act on the Cartan subalgebra by a linear map
`f` of the cocharacters, whose entries are at most `2 n²` in absolute value (this covers the
reflections). Then `g` maps the part of a given degree for `ν` to the part of that degree for
`f ν`. -/
theorem IsLargeCharacteristic.degree_eq_of_mulVec_coweight (hR : H.IsLargeCharacteristic R)
    (hg : g ∈ H.autGroup R) (f : (Fin H.rank → ℤ) →ₗ[ℤ] (Fin H.rank → ℤ))
    (maps : ∀ ν, g.1 *ᵥ H.coweight R ν = H.coweight R (f ν))
    (small : ∀ b a, (f (Pi.single b 1) a).natAbs ≤ 2 * n ^ 2) (ne : g.1 i j ≠ 0) (ν) :
    H.degree (f ν) i = H.degree ν j := by
  -- By linearity let `ν` be a fundamental coweight. The difference of the two degrees is small and
  -- annihilates the entry, so it is no unit, hence zero.
  suffices .proj i ∘ₗ H.degree ∘ₗ f = .proj j ∘ₗ H.degree from congr($this ν)
  refine LinearMap.pi_ext' fun b ↦ LinearMap.ext_ring ?_
  change H.degree (f (Pi.single b 1)) i = H.degree (Pi.single b 1) j
  have near : (H.degree (f (Pi.single b 1)) i - H.degree (Pi.single b 1) j).natAbs ≤
      H.characteristicBound := by
    grw [Int.natAbs_sub_le, H.natAbs_degree_le (small b)]
    grind [characteristicBound, degree_eq, dotProduct_single, H.abs_wt_lt_dim j b]
  contrapose! ne
  rw [← (hR.isUnit_intCast (sub_ne_zero.2 ne) near).mul_right_eq_zero, Int.cast_sub, sub_mul,
    (hR.mulVec_coweight_eq_iff hg).1 (maps _), sub_self]

/-- **The normaliser of the torus.** Over a local ring of large characteristic, let `z` lie in the
Cartan subalgebra, and let `h` be regular: the Cartan subalgebra contains its centraliser. An
automorphism that maps `z` to `h` normalises the torus: it permutes the weight spaces according to a
linear automorphism `w` of the cocharacters. -/
theorem IsLargeCharacteristic.exists_induces_of_mulVec_eq [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (hg : g ∈ H.autGroup R) {z h : Fin n → R}
    (hz : z ∈ H.weightSpace R {0}) (regular : ∀ x, ⁅h, x⁆ = 0 → x ∈ H.weightSpace R {0})
    (eq : g.1 *ᵥ z = h) : ∃ w, H.Induces g w := by
  -- The images of the coweights commute with `h`, so they lie in the Cartan subalgebra.
  have toral (ν) : g.1 *ᵥ H.coweight R ν ∈ H.weightSpace R {0} := regular _ <| by
    simp [← eq, ← hg.mulVec_lie, lie_eq_zero_of_mem_cartan hz, coweight_mem_weightSpace_zero]
  -- Each column `j` of `g` has a unit, an entry of nonzero residue, in some row `σ j`. Cancel it in
  -- `ad (g ν) g = g ad ν`: the root `σ j` takes on `g ν` the value of the root `j` on `ν`.
  obtain ⟨σ, unit⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ j, IsUnit (g.1 (σ j) j) := by
    simpa using (g.map (IsLocalRing.residue R)).exists_perm_ne_zero
  have value (ν j) : H.ad R (g.1 *ᵥ H.coweight R ν) (σ j) (σ j) = H.degree ν j := by
    have entry : H.ad R (g.1 *ᵥ H.coweight R ν) (σ j) (σ j) * g.1 (σ j) j =
        H.ad R (H.coweight R ν) j j * g.1 (σ j) j :=
      (hR.mulVec_eq_iff_of_mem_cartan hg (coweight_mem_weightSpace_zero ν) (toral ν)).1 rfl ..
    rw [(unit j).mul_right_cancel entry, ad_coweight, diagonal_apply_eq]
  -- Let `f τ ν` be the cocharacter on which the simple root `a` takes the value of the root `τ a`
  -- on `ν`. For the simple roots `σ j` this says that `g ν` is the coweight `f σ⁻¹ ν`.
  let f (τ : Equiv.Perm (Fin n)) := LinearMap.funLeft ℤ ℤ (τ ∘ H.simpleRoot) ∘ₗ H.degree
  have maps (ν) : g.1 *ᵥ H.coweight R ν = H.coweight R (f σ⁻¹ ν) :=
    eq_of_apply_ω_eq (toral ν) (coweight_mem_weightSpace_zero _) fun a ↦ by
      simp [f, ← value, ad_eq_diagonal (toral ν), dotProduct, Pi.single_apply]
  -- The entries of `f σ⁻¹` are coordinates of roots, less than `n` in size. So `g` respects the
  -- degrees as integers, not only in `R`.
  have small (b a) : (f σ⁻¹ (Pi.single b 1) a).natAbs ≤ 2 * n ^ 2 := by
    have entry : f σ⁻¹ (Pi.single b 1) a = H.wt (σ⁻¹ (H.simpleRoot a)) b := by simp [f, degree_eq]
    grind [H.abs_wt_lt_dim (σ⁻¹ (H.simpleRoot a)) b, Nat.le_self_pow two_ne_zero n]
  have same {i j} : g.1 i j ≠ 0 → ∀ ν, H.degree (f σ⁻¹ ν) i = H.degree ν j :=
    hR.degree_eq_of_mulVec_coweight hg (f σ⁻¹) maps small
  -- At the units in the columns of the simple roots, this shows that `f σ` is its inverse.
  have inverse : f σ * f σ⁻¹ = 1 := LinearMap.ext fun ν ↦ funext fun a ↦
    calc f σ (f σ⁻¹ ν) a = H.degree (f σ⁻¹ ν) (σ (H.simpleRoot a)) := rfl
      _ = H.degree ν (H.simpleRoot a) := same (unit _).ne_zero ν
      _ = ν a := degree_simpleRoot a
  exact ⟨.ofLinearMap _ _ (mul_eq_one_comm.1 inverse) inverse, hg, same⟩

end ChevalleyLattice
