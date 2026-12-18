import Lib.Chevalley.Group.Component
import Lib.Lie.Lattice.StructureConstants
import Lib.LinearAlgebra.Spectrum.Diagonalizable

/-!
# Self-dual lattices, the standard apartment and the Iwasawa decomposition

This file proves the Iwasawa decomposition, in terms of lattices. Let `H` be a Chevalley lattice (a
split semisimple Lie algebra over `ℤ`), `Ω` a field and `V ⊆ Ω` a valuation ring in which the
integers up to `H.characteristicBound` are units. Call a `V`-lattice in `H ⊗ Ω` self-dual if it is
closed under the bracket and self-dual for the Killing form (`HasSelfDualLattice`); such lattices
play the part of hyperspecial vertices of the building. By duality
(`HasSelfDualLattice.exists_sub_mem`), a self-dual lattice meets `ν + 𝔲` for each coweight `ν`,
where `𝔲` is the nilradical of a Borel subalgebra. If it contains the sum `h = ρ^∨` of the
fundamental coweights, it therefore contains all coweights and is stable under the projections onto
the root spaces, so it is a translate of `H ⊗ V` by the torus: it lies in the standard apartment
(`IsLargeCharacteristic.exists_mem_torus_mul_mem`). In general it contains a conjugate of `h`
under the unipotent radical, so it is a translate of `H ⊗ V` by the Borel subgroup
(`IsLargeCharacteristic.iwasawa_decomposition`). `Lib.Chevalley.Building.Valued` deduces
`G(Ω) = B(Ω) G(V)` for the group `G` of `H` and a Borel subgroup `B`.

Reference: Bruhat–Tits, *Groupes réductifs sur un corps local I*, 1972; Tits, *Reductive groups over
local fields*, 1979, §1.10.2; Iwahori–Matsumoto, *On some Bruhat decomposition…*, 1965.
-/

open Matrix IsLocalRing Polynomial

/-! ### Self-dual lattices -/

/-- If a matrix and a vector have their entries in a subring, so does their product. -/
theorem Matrix.mulVec_apply_mem {ι R S : Type*} [Fintype ι] [Ring R] [SetLike S R]
    [SubringClass S R] {A : S} {M : Matrix ι ι R} {x : ι → R} (hM : ∀ i j, M i j ∈ A)
    (hx : ∀ j, x j ∈ A) (i : ι) : (M *ᵥ x) i ∈ A :=
  sum_mem fun j _ ↦ mul_mem (hM i j) (hx j)

variable {n : ℕ} {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {g a : GL (Fin n) Ω}

variable (V) in
/-- The vectors `y` such that `φ y` has its coordinates in `V`. For an invertible matrix `φ` this is
the lattice spanned over `V` by the columns of `φ⁻¹`. -/
def ValuationSubring.preimageLattice {ι : Type} (φ : Matrix ι (Fin n) Ω) :
    Submodule V (Fin n → Ω) where
  carrier := {y | ∀ i, (φ *ᵥ y) i ∈ V}
  add_mem' hx hy i := by simpa [mulVec_add] using V.add_mem _ _ (hx i) (hy i)
  zero_mem' := by simp
  smul_mem' c _ hx i := by simpa [mulVec_smul] using! V.mul_mem _ _ c.2 (hx i)

namespace LieLattice

variable {L : LieLattice n} {x y : Fin n → Ω}

variable (L V g) in
/-- The lattice of the `y` with `g y ∈ Vⁿ` is self-dual: closed under the bracket and self-dual for
the Killing form. Explicitly, `g` is an isomorphism from `L ⊗ Ω` to a bracket `c` whose structure
constants lie in `V` and whose Killing form is an invertible matrix over `V`. The basic example is
`g = 1`, when the Killing form of `L` is invertible over `V`. -/
def HasSelfDualLattice : Prop :=
  ∃ c : StructureConstants n V, IsUnit c.killing ∧ g • L.table Ω = c.map V.subtype

namespace HasSelfDualLattice

variable (perfect : L.HasSelfDualLattice V g)
include perfect

/-- An automorphism carries self-dual lattices to self-dual lattices. -/
theorem mul (ha : a ∈ L.autGroup Ω) : L.HasSelfDualLattice V (g * a) := by
  rwa [HasSelfDualLattice, mul_smul, smul_table_eq_iff.2 ha]

/-- For a vector `x` of the lattice, the matrix of `ad x` in the coordinates `g` has entries in
`V`. -/
theorem exists_mul_ad_eq (hx : x ∈ V.preimageLattice g.1) :
    ∃ A : Matrix (Fin n) (Fin n) V, g.1 * L.ad Ω x = A.map V.subtype * g.1 := by
  obtain ⟨c, -, lie⟩ := perfect
  refine ⟨c.adjoint fun i ↦ ⟨_, hx i⟩, ?_⟩
  rw [c.map_adjoint]
  exact (L.table Ω).mul_adjoint x lie

/-- The lattice is closed under the bracket. -/
theorem lie_mem (x) (hx : x ∈ V.preimageLattice g.1) (y) (hy : y ∈ V.preimageLattice g.1) :
    ⁅x, y⁆ ∈ V.preimageLattice g.1 := by
  obtain ⟨A, eq⟩ := perfect.exists_mul_ad_eq hx
  intro i
  rw [← ad_mulVec, mulVec_mulVec, eq, ← mulVec_mulVec]
  exact mulVec_apply_mem (fun i j ↦ (A i j).2) hy i

/-- For a vector `y` of a self-dual lattice over `V`, the eigenvalues of `ad y` in `Ω` lie in
`V`. -/
theorem mem_of_isRoot_charpoly (hy : y ∈ V.preimageLattice g.1) {a : Ω}
    (root : (L.ad Ω y).charpoly.IsRoot a) : a ∈ V := by
  -- The matrix `ad y` is conjugate to a matrix `A` over `V`, which is integrally closed.
  obtain ⟨A, conj⟩ := perfect.exists_mul_ad_eq hy
  have eq : A.charpoly.map V.subtype = (L.ad Ω y).charpoly := by
    rw [← charpoly_map, g.eq_inv_mul_iff_mul_eq.2 conj, charpoly_mul_comm,
      Units.mul_inv_cancel_right]
  have integral : IsIntegral V a := ⟨_, A.charpoly_monic, by rwa [← eq, IsRoot, eval_map] at root⟩
  exact V.isIntegral_iff_mem.1 integral

/-- **Duality.** Let `M` be a self-dual lattice over a valuation ring `V` and `U` a subspace. A
vector `h` lies in `M + U` if its Killing pairings with the vectors of `M` that are orthogonal to
`U` lie in `V`. -/
theorem exists_sub_mem (U : Submodule Ω (Fin n → Ω)) {h}
    (integral : ∀ y ∈ V.preimageLattice g.1, y ∈ L.killingPerp U → h ⬝ᵥ L.killing Ω *ᵥ y ∈ V) :
    ∃ y ∈ V.preimageLattice g.1, y - h ∈ U := by
  -- Project `g h` along `g U` by an integral projection `Q`, so that `g (h - u) = Q g h`.
  obtain ⟨c, unit, lie⟩ := perfect
  obtain ⟨Q, entries, along, kills⟩ := V.exists_integral_projection_along (U.map g.1.mulVecLin)
  obtain ⟨u, hu, eq : g.1 *ᵥ u = g.1 *ᵥ h - Q *ᵥ g.1 *ᵥ h⟩ := along (g.1 *ᵥ h)
  refine ⟨h - u, fun j ↦ ?_, by simpa⟩
  rw [mulVec_sub, eq, sub_sub_cancel]
  -- As the Killing form of `c` is invertible over `V`, the coordinate `j` of the projection is the
  -- pairing with a vector `y` of `M`. This vector is orthogonal to `U`.
  obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 unit fun i ↦ ⟨Q j i, entries j i⟩
  obtain ⟨y, hy : g.1 *ᵥ y = V.subtype ∘ z⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit _
  have gram : L.killing Ω = g.1ᵀ * c.killing.map V.subtype * g.1 := by
    rw [← c.killing_map, ← lie, (L.table Ω).transpose_mul_killing_smul_mul, killing_table]
  have coordinate (w) : w ⬝ᵥ L.killing Ω *ᵥ y = (Q *ᵥ g.1 *ᵥ w) j := by
    rw [gram, dotProduct_transpose_mul_mul_mulVec, hy, ← V.subtype.comp_mulVec, hz]
    exact dotProduct_comm ..
  have mem : y ∈ V.preimageLattice g.1 := fun i ↦ by simp [hy]
  rw [← coordinate]
  refine integral y mem (L.mem_killingPerp.2 fun w hw ↦ ?_)
  rw [coordinate, kills (g.1 *ᵥ w) ⟨w, hw, rfl⟩, Pi.zero_apply]

/-- Let the Killing form of `L` be invertible over `V`. A self-dual lattice that contains the image
of the standard one under an automorphism `a` is equal to it: the matrix `g a` lies in `GL_n(V)`. -/
theorem mul_mem_generalLinear (unit : IsUnit (L.killing V)) (ha : a ∈ L.autGroup Ω)
    (mem : ∀ j, a.1.col j ∈ V.preimageLattice g.1) : g * a ∈ V.generalLinear (Fin n) := by
  -- The matrix `g a` carries the structure constants of `L` to the constants `c` of the lattice,
  -- and has entries in `V`. It is invertible over `V` because the Killing form of `L` is.
  obtain ⟨c, -, lie⟩ : L.HasSelfDualLattice V (g * a) := perfect.mul ha
  have iso : (g * a) • (L.table V).map V.subtype = c.map V.subtype := by rwa [map_table]
  have entries : (g * a).1 ∈ V.subtype.range.matrix := fun i j ↦ ⟨⟨_, mem j i⟩, rfl⟩
  exact Subring.mem_generalLinear_iff_exists_map.2 <|
    (L.table V).exists_map_eq V.subtype_injective iso (by rwa [killing_table]) entries

end HasSelfDualLattice

end LieLattice

/-! ### The standard apartment -/

namespace ChevalleyLattice

variable {H : ChevalleyLattice n} {ρ : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)}

/-- **Opposite root vectors, by duality.** Let `V` be a valuation ring in which small integers are
units, and let `M` be the lattice of the `y` with integral `φ y`, stable under the bracket with all
coweights. Let `M` contain its dual for a form `β` that pairs only opposite weights, as the Killing
form does. If `e`, `e'` are opposite root vectors with `φ e ≠ 0` and `β(e', e) ∈ V`, then `M`
contains some `u e` and `u⁻¹ e'`. -/
theorem IsLargeCharacteristic.exists_single_mem (hV : H.IsLargeCharacteristic V) {m}
    {φ : Matrix (Fin m) (Fin n) Ω} {β : Matrix (Fin n) (Fin n) Ω}
    (stable : ∀ ν, ∀ y ∈ V.preimageLattice φ, ⁅H.coweight Ω ν, y⁆ ∈ V.preimageLattice φ)
    (dual : ∀ x, (∀ y ∈ V.preimageLattice φ, x ⬝ᵥ β *ᵥ y ∈ V) → x ∈ V.preimageLattice φ)
    (orthogonal : ∀ i j, H.wt i + H.wt j ≠ 0 → β i j = 0) {i} (root : H.wt i ≠ 0)
    (ne_zero : φ.col i ≠ 0) (integral : β (H.oppositeRoot i) i ∈ V) :
    ∃ u : Ωˣ, Pi.single i u.1 ∈ V.preimageLattice φ ∧
      Pi.single (H.oppositeRoot i) u.1⁻¹ ∈ V.preimageLattice φ := by
  -- Let `u⁻¹ = φ b i` be the largest coordinate of `φ e`, so that `u e` lies in `M`. Pair `u⁻¹ e'`
  -- with a vector `y` of `M`.
  obtain ⟨b, ne : φ b i ≠ 0, largest : ∀ a, V.valuation (φ a i) ≤ V.valuation (φ b i)⟩ :=
    exists_ne_zero_forall_map_le V.valuation ne_zero
  refine ⟨.mk0 _ (inv_ne_zero ne), fun a ↦ ?_, dual _ fun y hy ↦ ?_⟩
  · simpa [← V.valuation_le_one_iff, mul_inv_le_iff₀, V.valuation.pos_iff, ne] using largest a
  -- As the coweights separate the weights, `M` holds the component at `e` of `y`. The coordinate
  -- `b` of its image under `φ` is `u⁻¹ y i`.
  have line : {j | H.wt j = H.wt i} = {i} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun j eq ↦ (H.eq_of_wt_eq i j eq.symm root).symm⟩
  have component : Pi.single i (y i) ∈ V.preimageLattice φ := by
    rw [← Set.indicator_singleton, ← line]
    refine indicator_mem .univ _ (fun ν _ ↦ stable ν) (fun j ne ↦ ?_) hy
    simpa using! hV.exists_isUnit_degree_sub ne
  have coordinate : φ b i * y i ∈ V := by simpa using component b
  -- The form pairs `e'` with `e` alone.
  set k := H.oppositeRoot i
  have other (j) (ne : j ≠ i) : β k j = 0 :=
    orthogonal k j fun eq ↦ ne (line.le (by simpa [k, neg_add_eq_zero, eq_comm] using eq))
  have pairing : (β *ᵥ y) k = β k i * y i :=
    Fintype.sum_eq_single i fun j ne ↦ mul_eq_zero_of_left (other j ne) _
  simpa [pairing, mul_left_comm] using mul_mem integral coordinate

/-- Let `V ⊆ Ω` have large characteristic, and let `M` be a `V`-submodule of `H ⊗ Ω` closed under
the bracket. Suppose that for each root `α` there is `u ∈ Ωˣ` with `u e_α` and `u⁻¹ e_(-α)` in `M`,
for the basis vectors `e_α`, `e_(-α)`. Then some `t` in the torus has all its columns in `M`: it
carries the standard lattice `Vⁿ` into `M`. -/
theorem IsLargeCharacteristic.exists_mem_torus_col_mem (hV : H.IsLargeCharacteristic V)
    {M : Submodule V (Fin n → Ω)} (bracket : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ M)
    (pair : ∀ i, H.wt i ≠ 0 →
      ∃ u : Ωˣ, Pi.single i u.1 ∈ M ∧ Pi.single (H.oppositeRoot i) u.1⁻¹ ∈ M) :
    ∃ t ∈ H.torus Ω, ∀ i, t.1.col i ∈ M := by
  -- Let the simple roots take the values `u` on `t`. Then `t⁻¹ M` holds the generators, so the
  -- basis.
  choose u simple using fun a ↦ pair (H.simpleRoot a) (by simp)
  let t := H.torusPoint u
  -- The map `f` sends `z ∈ Vⁿ` to `t z`.
  let f := Fintype.linearCombination V t.1.col
  have apply_f (z) : f z = t.1 *ᵥ V.subtype ∘ z := by
    simp only [mulVec_eq_sum, op_smul_eq_smul]
    rfl
  have top : M.comap f = ⊤ := by
    refine hV.eq_top_of_simple_mem (fun x hx z hz ↦ ?_) fun a ↦ ?_
    · rw [Submodule.mem_comap, apply_f] at hx hz ⊢
      rw [H.comp_lie, torusPoint_mem.1.mulVec_lie]
      exact bracket _ hx _ hz
    · -- The columns of `t` at a simple root and at its opposite are `u e` and `u⁻¹ e'`.
      simpa [f, t, val_torusPoint, Pi.single_apply, -Units.coe_prod] using simple a
  exact ⟨t, torusPoint_mem, fun i ↦
    by simpa [f] using (top.ge trivial : Pi.single i 1 ∈ M.comap f)⟩

/-- In large characteristic the preimage of the standard lattice under an automorphism is
self-dual. -/
theorem IsLargeCharacteristic.hasSelfDualLattice (hV : H.IsLargeCharacteristic V)
    (hg : g ∈ H.autGroup Ω) : H.HasSelfDualLattice V g :=
  ⟨H.table V, by simpa using hV.isUnit_killing, by simpa [LieLattice.smul_table_eq_iff]⟩

variable (hV : H.IsLargeCharacteristic V) (perfect : H.HasSelfDualLattice V g)
  (graded : ∀ i j, H.wt i - H.wt j ∉ Λ → g.1 i j = 0) (regular : H.IsRegular ρ)
include hV perfect graded regular

/-- **A self-dual lattice meets `ν + 𝔲`**, the first step of the Iwasawa decomposition. Let `V` be a
valuation ring in which small integers are units. Let the lattice of the `y` with `g y ∈ Vⁿ` be
self-dual, and let `g` preserve weights modulo the subgroup `Λ` of the root lattice. Let the
cocharacter `ρ` vanish on no root, and let `𝔲` be spanned by the root vectors for the roots in `Λ`
that are positive for `ρ`. Then for each coweight `ν` the lattice meets `ν + 𝔲`. -/
theorem IsLargeCharacteristic.exists_coweight_add_mem_preimageLattice (ν) :
    ∃ x ∈ H.nilradical Ω ρ Λ, H.coweight Ω ν + x ∈ V.preimageLattice g.1 := by
  -- By duality the lattice meets `ν + 𝔲` for `Λ = ⊤`. Indeed, if a vector `y` of the lattice is
  -- orthogonal to `𝔲`, its Killing product with `ν` is a sum of eigenvalues of `ad y`, which are
  -- integral.
  obtain ⟨z, hz, meets⟩ :
      ∃ z ∈ V.preimageLattice g.1, z - H.coweight Ω ν ∈ H.nilradical Ω ρ ⊤ := by
    refine perfect.exists_sub_mem _ fun y hy perp ↦ ?_
    exact (hV.map V.subtype).killing_coweight_mem regular perp (I := V.toAddSubgroup)
      fun _ ↦ perfect.mem_of_isRoot_charpoly hy
  -- As `g` is graded, the projection onto the weights in `Λ` keeps the lattice.
  refine ⟨_, indicator_sub_mem_nilradical meets, fun i ↦ ?_⟩
  rw [add_sub_cancel, mulVec_indicator_of_graded graded]
  by_cases mem : H.wt i ∈ Λ <;> simp [mem, hz i]

omit graded regular in
/-- **Lattices in the standard apartment.** Let `V` be a valuation ring of large characteristic. If
the lattice of the `y` with `g y ∈ Vⁿ` is self-dual and contains the sum of the fundamental
coweights, then `g t ∈ GL_n(V)` for some `t` in the torus; that is, `t` carries the standard lattice
to this one. -/
theorem IsLargeCharacteristic.exists_mem_torus_mul_mem
    (contains : H.coweight Ω 1 ∈ V.preimageLattice g.1) :
    ∃ t ∈ H.torus Ω, g * t ∈ V.generalLinear (Fin n) := by
  -- For each coweight `ν` the lattice `M` contains some `ν + x` with `x ∈ 𝔲`. As it contains the
  -- coweight `1`, on which the roots are units, it contains the component `ν` of weight zero.
  set M := V.preimageLattice g.1
  have coweight_mem (ν) : H.coweight Ω ν ∈ M := by
    obtain ⟨x, hx, mem : H.coweight Ω ν + x ∈ M⟩ :=
      hV.exists_coweight_add_mem_preimageLattice (Λ := ⊤) perfect (by simp) isRegular_one ν
    have component : {i | H.wt i = 0}.indicator (H.coweight Ω ν + x) = H.coweight Ω ν :=
      eq_of_apply_ω_eq (fun i (root : _ ≠ _) ↦ by simp [root]) (coweight_mem_weightSpace_zero ν)
        fun a ↦ by simpa using hx (H.ω a)
    rw [← component]
    exact indicator_mem {1} 0 (by simpa using perfect.lie_mem _ contains)
      (by simpa using fun _ ↦ hV.isUnit_degree_one) mem
  -- By duality for the Killing form `M` contains multiples `u e`, `u⁻¹ e'` of opposite root
  -- vectors.
  have dual (x) (integral : ∀ y ∈ M, x ⬝ᵥ H.killing Ω *ᵥ y ∈ V) : x ∈ M := by
    simpa [sub_eq_zero] using perfect.exists_sub_mem ⊥ fun y hy _ ↦ integral y hy
  have integral (i j) : H.killing Ω i j ∈ V := by
    rw [← H.map_killing V.subtype]
    exact (H.killing V i j).2
  obtain ⟨t, ht, col_mem⟩ := hV.exists_mem_torus_col_mem perfect.lie_mem fun i root ↦
    hV.exists_single_mem (fun ν ↦ perfect.lie_mem _ (coweight_mem ν)) dual
      (fun _ _ ↦ killing_eq_zero) root
      ((linearIndependent_col_iff_isUnit.2 g.isUnit).ne_zero i) (integral ..)
  exact ⟨t, ht, perfect.mul_mem_generalLinear hV.isUnit_killing ht.1 col_mem⟩

/-- **Iwasawa decomposition.** Let `V` be a valuation ring of large characteristic. Let the lattice
of the `y` with `g y ∈ Vⁿ` be self-dual, let `g` preserve weights modulo `Λ`, and let `ρ` vanish on
no root. Then `g u t ∈ GL_n(V)` for some `u` in the unipotent group of the roots in `Λ` that are
positive for `ρ` and some `t` in the torus. -/
theorem IsLargeCharacteristic.iwasawa_decomposition : ∃ u ∈ H.unipotentRadical Ω ρ Λ,
    ∃ t ∈ H.torus Ω, g * u * t ∈ V.generalLinear (Fin n) := by
  -- A point `h + x` of the lattice is conjugate to `h` under the unipotent radical, and a self-dual
  -- lattice that contains `h` is a translate of the standard one by the torus.
  let h := H.coweight Ω 1
  obtain ⟨x, hx, meets : h + x ∈ V.preimageLattice g.1⟩ :=
    hV.exists_coweight_add_mem_preimageLattice perfect graded regular 1
  obtain ⟨u, hu, moves : u.1 *ᵥ h = h + x⟩ :=
    (hV.map V.subtype).exists_mulVec_coweight_one_eq hx
  have contains : h ∈ V.preimageLattice (g * u).1 := fun i ↦ by
    simpa only [Units.val_mul, ← mulVec_mulVec, moves] using meets i
  exact ⟨u, hu, hV.exists_mem_torus_mul_mem
    (perfect.mul (unipotentRadical_le_gradedAut hu).1) contains⟩

omit regular in
/-- **Iwasawa decomposition** for the parabolic subgroup of any cocharacter `ν`. If the lattice of
the `y` with `g y ∈ Vⁿ` is self-dual, then `g q ∈ GL_n(V)` for some `q` in this subgroup and in the
identity component. If `g` preserves weights modulo `Λ`, so does `q`. -/
theorem IsLargeCharacteristic.exists_mem_parabolic_mul_mem (ν) : ∃ q ∈ H.parabolic Ω ν,
    q ∈ H.identityComponent Ω ⊓ H.gradedAut Ω Λ ∧ g * q ∈ V.generalLinear (Fin n) := by
  -- The parabolic subgroup contains the Borel subgroup of some regular `ρ`.
  obtain ⟨ρ, regular, side : H.SameSide ρ ν⟩ := H.exists_isRegular_sameSide ν
  obtain ⟨u, hu, t, ht, integral⟩ := hV.iwasawa_decomposition perfect graded regular
  exact ⟨u * t, mul_mem (unipotentRadical_le_parabolic side hu) (torus_le_parabolic ht),
    mul_mem (unipotentRadical_le_inf hu) (torus_le_inf ht), by rwa [← mul_assoc]⟩

end ChevalleyLattice
