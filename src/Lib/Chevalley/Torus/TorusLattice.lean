import Lib.Chevalley.Torus.StableLattice

/-!
# Lattices adapted to a torus over `ℚ_p`

This file gives the local step in lifting a point of a Shimura variety modulo `p`, up to isogeny, to
a point that a rational torus fixes. Let `G` be the split group of the Chevalley lattice `H` with
its torus `T`, let `p` be large, let `W` be the Witt vectors of the place `v` of `ℂ`, and `σ` their
Frobenius. Let `ϱ T ϱ⁻¹` be a maximal torus over `ℚ_p`, and `b` a `ℚ_p`-point of it in `G(W) μ(p)`,
with `μ` minuscule and nonzero on each simple factor.

Let `K = W[1/p]`. There is an automorphism `h` of the Lie algebra over `K` with
`h⁻¹ b σ(h) ∈ G(W) μ(p)` that is adapted to the torus:
the `K`-points of the torus congruent to `1` modulo `p ^ 2` fix the lattice spanned by the columns
of `h`, and its Hodge filtration is congruent, modulo a `(p - 2)`-th root of `p`, to one that these
points fix. The denominators of `h` are at most `p` times those of `ϱ`
(`IsTorusFrame.exists_adapted_isHodgeFrame`). For the proof, the isometries of `ℂ` act on the
cocharacters through the Weyl group, inertia through a tame quotient, and they fix the barycentre of
an orbit in the apartment of the torus. `Lib.Chevalley.Torus.StableLattice` gives such a lattice
next to this fixed point. The result is used in `New.Period.ToralLift`.

Reference: Kisin, *Mod p points on Shimura varieties of abelian type*, JAMS 30, 2017, Lemma 2.2.2,
Prop. 1.1.19, Cor. 2.2.5.
-/

open Matrix

noncomputable section

namespace ChevalleyLattice

variable {n d p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n d} {v : PadicPlace p}
  {b : GL (Fin n) v.WittField} {ϱ : GL (Fin n) ℂ}

/-- **Convexity of the distance between two apartments.** Let the points `r` and `r'` of the torus
be geometric means of finite families of points `u a` and `u' a`. If `B` bounds the entries of all
the matrices `(u a)⁻¹ g (u' a)` and of their inverses, it does so for `r⁻¹ g r'` and its inverse.
The least such `B` measures the distance between two vertices. -/
theorem isBoundedWithInverse_of_pow_eq_prod {ι : Type} [Fintype ι] [Nonempty ι]
    {u u' : ι → Fin H.rank → ℂˣ} {r r' g B} (mean : r ^ Fintype.card ι = ∏ a, u a)
    (mean' : r' ^ Fintype.card ι = ∏ a, u' a) (within : ∀ a,
      v.abs.IsBoundedWithInverse B ((H.torusPoint (u a))⁻¹ * g * H.torusPoint (u' a))) :
    v.abs.IsBoundedWithInverse B ((H.torusPoint r)⁻¹ * g * H.torusPoint r') := by
  -- The entries are those of `g` times quotients of characters `χ i`, so they are geometric means.
  let τ := H.torusPoint (R := ℂ)
  let χ (i) : (Fin H.rank → ℂˣ) →* ℂ := (Units.coeHom ℂ).comp (∏ a, Pi.evalMonoidHom _ a ^ H.wt i a)
  have entry (g s s' i j) : ((τ s)⁻¹ * g * τ s').1 i j = g.1 i j * χ j s' / χ i s := by
    rw [← map_inv]
    simp [τ, χ, val_torusPoint, field, -map_inv]
  have nonneg : 0 ≤ B := v.abs.matrixNorm_nonneg.trans (within (Classical.arbitrary ι)).le
  have le {u u' : ι → _} {r r' g i j} (mean : r ^ Fintype.card ι = ∏ a, u a)
      (mean' : r' ^ Fintype.card ι = ∏ a, u' a)
      (each : ∀ a, v.abs (((τ (u a))⁻¹ * g * τ (u' a)).1 i j) ≤ B) :
      v.abs (((τ r)⁻¹ * g * τ r').1 i j) ≤ B := by
    have power : ((τ r)⁻¹ * g * τ r').1 i j ^ Fintype.card ι =
        ∏ a, ((τ (u a))⁻¹ * g * τ (u' a)).1 i j := by
      simp only [entry, div_pow, mul_pow, ← map_pow, mean, mean']
      simp [Finset.prod_mul_distrib]
    refine le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) nonneg ?_
    grw [← map_pow, power, map_prod, each, Finset.prod_const, Finset.card_univ]
  -- The inverse matrix has the same form, with `g⁻¹` and the two sides exchanged.
  simp only [v.abs.isBoundedWithInverse_iff nonneg, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
    at within ⊢
  exact fun i j ↦ ⟨le mean mean' fun a ↦ (within a i j).1, le mean' mean fun a ↦ (within a i j).2⟩

/-! ### Points of the torus in a frame next to the origin -/

section Next

variable (lt : H.characteristicBound < p) {m t : GL (Fin n) ℂ} (hm : m ∈ H.parabolic ℂ H.μ)
  (near : v.abs.IsBoundedWithInverse p m) (ht : t ∈ H.torus ℂ)
include lt hm near ht

/-- **What is congruent to `1` modulo `p ^ 2` fixes the neighbouring lattices.** Let `p` be large,
let `m` be filtered with `p m` and `p m⁻¹` integral, and let the diagonal entries of the point `t`
of the torus be congruent to `1` modulo `p ^ 2`. Then `m t m⁻¹` is integral and filtered. -/
theorem conj_mem_mapRat_filtered (close : ∀ i, v.abs (t.1 i i - 1) ≤ v.abs p ^ 2) :
    m * t * m⁻¹ ∈ (H.parabolic v.ring H.μ).mapRat := by
  have filtered : m * t * m⁻¹ ∈ H.parabolic ℂ H.μ :=
    mul_mem (mul_mem hm (torus_le_parabolic ht)) (inv_mem hm)
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus ht
  have small : v.abs.matrixNorm (t.1 - 1) ≤ v.abs p ^ 2 :=
    (v.abs.matrixNorm_le_iff (sq_nonneg _)).2 fun i j ↦ by
      obtain rfl | ne := eq_or_ne i j
      · simpa using close i
      · simp [eq, ne]
  -- It is `1 + m (t - 1) m⁻¹`.
  have integral : m.1 * t.1 * m⁻¹.1 ∈ v.ring.matrix := by
    grw [← v.matrixNorm_le_one_iff, v.matrixNorm_mul_mul_le, near.le, near.inv_le, small] <;>
      simp [v.isPadic_abs.apply_prime, ← sq, v.abs.matrixNorm_one_le, v.abs.matrixNorm_nonneg]
  obtain ⟨q, hq, q_eq⟩ := (isLargeCharacteristic_of_lt v.ring lt).exists_mem_autGroup_map_eq
    v.ring.subtype_injective filtered.1 fun i j ↦ ⟨⟨_, integral i j⟩, rfl⟩
  rw [← q_eq] at filtered ⊢
  exact ⟨q, (map_mem_parabolic_iff (FaithfulSMul.ker_algebraMap_eq_bot _ ℂ) hq).1 filtered, rfl⟩

/-- Let the point `t` of the torus lie in `G(O) β(ϖ)`, and let `m` centralise the cocharacter `β`.
As before, `m` lies in the parabolic subgroup `P` of `μ` (it is *filtered*), and `p m`, `p m⁻¹` are
integral. Then `(m t m⁻¹) ^ k!` lies in `P(O) M(ℂ)` for large `k`, where `M` is the Levi subgroup of
`μ`. -/
theorem eventually_conj_pow_mul_levi_mem {β ϖ} (central : m ∈ H.levi ℂ β)
    (order : H.IsInPosition v.ring ϖ t β) :
    ∀ᶠ k : ℕ in .atTop, ∃ r ∈ H.levi ℂ H.μ,
      (m * t * m⁻¹) ^ k.factorial * r ∈ (H.parabolic v.ring H.μ).mapRat := by
  -- The point `a = β(ϖ)⁻¹` commutes with `t` and `m`.
  set a := (H.cocharacter β ϖ)⁻¹
  have ha : a ∈ H.torus ℂ := inv_mem (cocharacter_mem_torus _)
  have power (f : ℕ) : (m * t * m⁻¹) ^ f * a ^ f = m * (t * a) ^ f * m⁻¹ := by
    rw [conj_pow, (H.isLargeCharacteristic_of_charZero.commute_of_mem_torus ht ha).mul_pow,
      mul_assoc, ← ((commute_cocharacter_of_mem_gradedAut central ϖ).inv_inv.pow_left _).eq]
    simp only [a, mul_assoc]
  -- The diagonal entries of `t a` are units, so its powers tend to `1`.
  have torus := mul_mem ht ha
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus torus
  have unit (i) : v.abs (d i) = 1 := by
    simpa [eq] using (mem_integralGroup_iff_abs lt torus).1 order i
  filter_upwards [Filter.eventually_all.2 fun i ↦
    v.eventually_abs_pow_factorial_sub_one_le (unit i)] with k close
  refine ⟨a ^ k.factorial, gradedAut_mono bot_le (pow_mem ha _), ?_⟩
  rw [power]
  exact conj_mem_mapRat_filtered lt hm near (pow_mem torus _)
    (by simpa [eq, diagonal_pow, -Units.val_mul] using close)

end Next

/-! ### The action of Galois on the apartment -/

/-- Let `ϱ⁻¹ γ(ϱ)` lift `w γ` for a homomorphism `w` to the Weyl group, and let `O` be the valuation
ring of `v`. For each value `q` of `w` there is a point `u` of `T(ℂ)` with `γ(ϱ) ∈ ϱ u G(O)`
whenever `w γ = q`. So the Galois orbit of `ϱ G(O)` is finite. -/
theorem exists_inv_mul_cocycle_mem (lt : H.characteristicBound < p)
    {w : v.decompositionGroup →* H.weylGroup}
    (induces : ∀ γ : v.decompositionGroup, H.Induces (ϱ.cocycle γ) (w γ)) (q : w.range) :
    ∃ u, ∀ γ, w γ = q → (H.torusPoint u)⁻¹ * ϱ.cocycle γ ∈ H.integralGroup v.ring := by
  -- Write the cocycle at one such isometry `c` as `u s`, with an integral lift `s` of `q`.
  obtain ⟨_, c, rfl⟩ := q
  obtain ⟨s, hs, lifts⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_mem_integralGroup_induces (w c)
  obtain ⟨u, u_eq : ϱ.cocycle c * s⁻¹ = H.torusPoint u⟩ :=
    H.isLargeCharacteristic_of_charZero.mem_torus_iff.1
      (induces_one_iff.1 (by simpa using (induces c).mul lifts.inv))
  refine ⟨u, fun γ (eq : w γ = w c) ↦ ?_⟩
  -- For any other isometry `γ`, the frames `c(ϱ)` and `γ(ϱ)` differ by a point of the torus, and
  -- their entries have the same absolute values. So they span the same lattice.
  have torus : (ϱ.cocycle c)⁻¹ * ϱ.cocycle γ ∈ H.torus ℂ :=
    (induces c).inv_mul_mem_torus (eq ▸ induces γ)
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at torus
  have same : (ϱ.map c.1.toRingHom)⁻¹ * ϱ.map γ.1.toRingHom ∈ H.integralGroup v.ring :=
    inv_mul_mem_integralGroup_of_abs_eq lt torus fun _ _ ↦ (γ.2 _).trans (c.2 _).symm
  simpa [← u_eq, mul_assoc] using mul_mem hs same

namespace IsTorusFrame

variable (hϱ : H.IsTorusFrame v ϱ)
include hϱ

/-- The decomposition group, the group of isometries of `ℂ`, acts on the cocharacters of the torus
through a homomorphism `w` to the Weyl group: `ϱ⁻¹ γ(ϱ)` is a lift of `w γ`. -/
theorem exists_monoidHom_induces_cocycle : ∃ w : v.decompositionGroup →* H.weylGroup,
    ∀ γ : v.decompositionGroup, H.Induces (ϱ.cocycle γ) (w γ) := by
  choose w induces using fun γ : v.decompositionGroup ↦ hϱ.exists_induces γ γ.2
  have mem (γ) : w γ ∈ H.weylGroup := (induces γ).mem_weylGroup
    H.isLargeCharacteristic_of_charZero (cocycle_mem_identityComponent hϱ.mem γ)
  have map_mul' (γ γ') : w (γ * γ') = w γ * w γ' := (induces _).unique <| by
    rw [Subgroup.coe_mul, ϱ.cocycle_apply_mul]
    exact (induces γ).mul ((induces γ').map _)
  exact ⟨(MonoidHom.mk' w map_mul').codRestrict _ mem, induces⟩

/-- **A fixed point in the apartment.** Let `p` be large, and let `B` bound the entries of `ϱ` and
of its inverse. For some point `t` of the torus the same holds for `θ = ϱ t`, and all isometries `γ`
of `ℂ` preserve the lattice of `θ`: the cocycle `θ⁻¹ γ(θ)` lies in `GLₙ(O)`. -/
theorem exists_cocycle_mem_generalLinear (lt : H.characteristicBound < p) {B}
    (near : v.abs.IsBoundedWithInverse B ϱ) : ∃ t ∈ H.torus ℂ,
    (∀ γ ∈ v.decompositionGroup, (ϱ * t).cocycle γ ∈ v.ring.generalLinear (Fin n)) ∧
      v.abs.IsBoundedWithInverse B (ϱ * t) := by
  -- Take the barycentre of the orbit of `ϱ`: the geometric mean `r` of its points `u q`.
  obtain ⟨w, induces⟩ := hϱ.exists_monoidHom_induces_cocycle
  have := Fintype.ofFinite w.range
  choose u orbit using exists_inv_mul_cocycle_mem lt induces
  obtain ⟨r, mean⟩ : ∃ r, r ^ Fintype.card w.range = ∏ q, u q := by
    choose r eq using fun a ↦
      IsAlgClosed.exists_units_pow_eq ((∏ q, u q) a) (Fintype.card_pos (α := w.range))
    exact ⟨r, funext eq⟩
  let τ := H.torusPoint (R := ℂ)
  refine ⟨τ r, torusPoint_mem, fun γ hγ ↦ ?fixed, ?near⟩
  case fixed =>
    -- The isometry `γ` takes the point of `q` to that of `w γ * q`.
    lift γ to v.decompositionGroup using hγ
    let next := Equiv.mulLeft (w.rangeRestrict γ)
    let image := (Units.map γ.1.toMonoidHom).compLeft (Fin H.rank)
    have map_eq (x) : (τ x).map γ.1.toRingHom = τ (image x) := map_torusPoint ..
    have moves (q) :
        (τ (u (next q)))⁻¹ * ϱ.cocycle γ * τ (image (u q)) ∈ H.integralGroup v.ring := by
      obtain ⟨c, eq⟩ := q.2
      have product : (τ (u (next q)))⁻¹ * ϱ.cocycle (γ * c) ∈ H.integralGroup v.ring :=
        orbit (next q) (γ * c) (by simp [next, eq])
      have moved : ((τ (u q))⁻¹ * ϱ.cocycle c).map γ.1.toRingHom ∈ H.integralGroup v.ring :=
        map_mem_integralGroup γ.2 (orbit q c eq)
      -- By the cocycle relation, the matrix in question is the quotient of these two.
      rw [ϱ.cocycle_apply_mul] at product
      simpa [← map_eq, mul_assoc] using mul_mem product (inv_mem moved)
    -- As `γ` permutes the points of the orbit, it fixes their mean.
    rw [ϱ.cocycle_mul, map_eq, ← v.isBoundedWithInverse_one_iff]
    exact isBoundedWithInverse_of_pow_eq_prod (mean.trans (Equiv.prod_comp next u).symm)
      (by rw [← map_pow, mean, map_prod]) fun q ↦ v.isBoundedWithInverse_one_iff.2 (moves q).2
  case near =>
    -- An isometry keeps the distance to the standard lattice. So every point of the orbit is within
    -- `B` of it, and then so is the mean.
    have each (q) : v.abs.IsBoundedWithInverse B ((τ 1)⁻¹ * ϱ * τ (u q)) := by
      obtain ⟨c, eq⟩ := q.2
      have isometry (g : GL (Fin n) ℂ) :
          v.abs.matrixNorm (g.map c.1.toRingHom).1 = v.abs.matrixNorm g.1 :=
        iSup_congr fun _ ↦ c.2 _
      have image : v.abs.IsBoundedWithInverse B (ϱ.map c.1.toRingHom) :=
        ⟨(isometry ϱ).trans_le near.le, (isometry ϱ⁻¹).trans_le near.inv_le⟩
      simpa [mul_assoc] using image.mul_of_mem (inv_mem (orbit q c eq).2)
    simpa using isBoundedWithInverse_of_pow_eq_prod (r := 1) (by simp) mean each

/-! ### The adapted lattice -/

/-- **Kisin's lattice.** Let `p` be large, and `μ` minuscule and nonzero on each simple factor, with
the parabolic subgroup `P` and the Levi subgroup `M`. Let `b ∈ G(W) μ(p)` be a `ℚ_p`-point of the
torus `ϱ T ϱ⁻¹`, and let `B` bound the entries of `ϱ` and `ϱ⁻¹`. Then there is a frame `h` over `K`
like a basis of the Dieudonné module of the reduction of an abelian variety with complex
multiplication by this torus, and a second basis `f` of its lattice, over `O`:
* `h⁻¹ b σ(h) ∈ G(W) μ(p)`, and `B p` bounds the entries of `h` and `h⁻¹`;
* `f⁻¹ h` is integral and lies in `P` modulo a `(p - 2)`-th root of `p`;
* in the basis `f`, the `K`-points of the torus congruent to `1` modulo `p ^ 2` lie in `P(O)`;
* in the basis `f`, the powers `b ^ k!` lie in `P(O) M(ℂ)` for large `k`. -/
theorem exists_adapted_isHodgeFrame (lt : H.characteristicBound < p)
    (noncompact : H.compactPart ℂ H.μ = ⊥)
    (hb : v.inFrame ϱ b ∈ H.torus ℂ) (fixed : v.frobeniusGL b = b)
    (position : H.IsInPosition v.wittIntegers (IsUnit.natCast p).unit b H.μ) {B}
    (near : v.abs.IsBoundedWithInverse B ϱ) :
    ∃ h, H.IsHodgeFrame v b h ∧ v.abs.IsBoundedWithInverse (B * p) (v.toComplexGL h) ∧
      ∃ f, f⁻¹ * v.toComplexGL h ∈ H.parahoric v.dividedPowerIdeal ∧
        (∀ j, v.inFrame ϱ j ∈ H.torus ℂ → v.abs.matrixNorm ((v.toComplexGL j).1 - 1) ≤ v.abs p ^ 2 →
          v.inFrame f j ∈ (H.parabolic v.ring H.μ).mapRat) ∧
        ∀ᶠ k : ℕ in .atTop, ∃ r ∈ H.levi ℂ H.μ,
          v.inFrame f (b ^ k.factorial) * r ∈ (H.parabolic v.ring H.μ).mapRat := by
  -- The torus splits over `K(ϖ)`, inertia acts through `w₁`, and the valuation of `b` is the orbit
  -- sum of `w₀ μ`.
  obtain ⟨ϖ, root : (ϖ : ℂ) ^ Nat.card H.weylGroup = p⟩ :=
    PadicPlace.exists_pow_eq_prime p (Nat.card_pos (α := H.weylGroup)).ne'
  let J := MulAction.stabilizer v.inertia ϖ.1
  have finite : J.FiniteIndex := v.finiteIndex_stabilizer_of_pow_eq_prime root
  have := J.fintypeQuotientOfFiniteIndex
  obtain ⟨w, induces₀⟩ := hϱ.exists_monoidHom_induces_cocycle
  let w₁ : v.inertia →* _ := w.comp (Subgroup.inclusion fun _ hγ ↦ hγ.abs_map)
  have induces₁ (γ : v.inertia) : H.Induces (ϱ.cocycle γ) (w₁ γ) := induces₀ ⟨γ, γ.2.abs_map⟩
  obtain ⟨w₀, order₁ : H.IsInPosition v.ring ϖ (v.inFrame ϱ b) (orbitSum ϖ w₁ (w₀ H.μ))⟩ :=
    exists_isInPosition_orbitSum lt position hb fixed root hϱ.mem induces₁
  -- Galois fixes the lattice of some `ϱ t`. It is that of `θ = ϱ t s`, for an integral lift `s` of
  -- `w₀`. The frame `θ` has the same torus as `ϱ`.
  obtain ⟨t, ht, stable₁, within : v.abs.IsBoundedWithInverse B (ϱ * t)⟩ :=
    hϱ.exists_cocycle_mem_generalLinear lt near
  obtain ⟨s, hs, lifts : H.Induces s w₀⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_mem_integralGroup_induces w₀
  let θ := ϱ * t * s
  have hθ : θ ∈ H.identityComponent ℂ :=
    mul_mem (mul_mem hϱ.mem (torus_le_identityComponent ht)) hs.1
  have stable (γ) (hγ : γ ∈ v.decompositionGroup) : θ.cocycle γ ∈ v.ring.generalLinear (Fin n) := by
    rw [(ϱ * t).cocycle_mul]
    exact mul_mem (mul_mem (inv_mem hs).2 (stable₁ γ hγ)) (map_mem_integralGroup hγ hs).2
  have change : H.Induces (t * s) w₀ := (induces_one_iff.2 ht).mul lifts
  have toral {j} (hj : v.inFrame ϱ j ∈ H.torus ℂ) : v.inFrame θ j ∈ H.torus ℂ := by
    simpa [θ, mul_assoc] using change.inv_mul_mem_torus ((induces_one_iff.2 hj).mul change)
  -- In the frame `θ` inertia acts through `w' = w₀⁻¹ w₁ w₀`, and the valuation is the orbit sum `β`
  -- of `μ`.
  let w' := (MulAut.conj w₀).symm.toMonoidHom.comp w₁
  let β := orbitSum ϖ w' H.μ
  have induces (γ : v.inertia) : H.Induces (θ.cocycle γ) (w' γ) := by
    simp only [θ, mul_assoc ϱ, ϱ.cocycle_mul]
    exact (change.inv.mul (induces₁ γ)).mul (change.map _)
  have order : H.IsInPosition v.ring ϖ (v.inFrame θ b) β := by
    have commute : Commute t (v.inFrame ϱ b) :=
      H.isLargeCharacteristic_of_charZero.commute_of_mem_torus ht hb
    have matrix : v.inFrame θ b = s⁻¹ * v.inFrame ϱ b * s := by
      rw [← commute.inv_mul_cancel]
      simp [θ, mul_assoc]
    have sum : orbitSum ϖ w₁ (w₀ H.μ) = w₀ β := by simp [β, w']
    rw [sum, IsInPosition, ← mul_inv_eq_iff_eq_mul.2 (lifts.mul_cocharacter ϖ)] at order₁
    simpa [IsInPosition, matrix, mul_assoc] using mul_mem (mul_mem (inv_mem hs) order₁) hs
  -- So `f⁻¹ h` is integral for some Hodge frame `h`, where `f = θ m⁻¹` and `m` is filtered and
  -- next to `1`.
  obtain ⟨h, hodge, m, hm : m ∈ H.parabolic ℂ H.μ ⊓ H.levi ℂ β,
      next : v.abs.IsBoundedWithInverse p m,
      adapted : m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric v.dividedPowerIdeal⟩ :=
    exists_isHodgeFrame_of_orbitSum_eq lt position (toral hb) fixed root order hθ induces noncompact
      rfl stable
  let f := θ * m⁻¹
  have second : f⁻¹ * v.toComplexGL h ∈ H.parahoric v.dividedPowerIdeal := by
    simpa [f, mul_assoc] using adapted
  have matrix (j) : v.inFrame f j = m * v.inFrame θ j * m⁻¹ := by simp [f, mul_assoc]
  refine ⟨h, hodge, ?bounded, f, second, fun j hj close ↦ ?fixes, ?powers⟩
  case bounded =>
    have frame : v.abs.IsBoundedWithInverse (B * p) f := (within.mul_of_mem hs.2).mul next.inv
    simpa using frame.mul_of_mem (v.mapRat_le_generalLinear second)
  case fixes =>
    rw [matrix]
    exact conj_mem_mapRat_filtered lt hm.1 next (toral hj) fun i ↦
      (abs_inFrame_sub_one_le (toral hj) i).trans close
  case powers =>
    simpa only [matrix, map_pow, conj_pow] using
      eventually_conj_pow_mul_levi_mem lt hm.1 next (toral hb) hm.2 order

end IsTorusFrame

end ChevalleyLattice
