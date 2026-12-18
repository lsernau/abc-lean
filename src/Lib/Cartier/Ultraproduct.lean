import Lib.Field.PointSpecialization
import Lib.Field.Ultraproduct

/-!
# Ultraproducts of fields indexed by the primes

This file provides the language in which a field of characteristic zero is reduced modulo almost all
primes at once. "Almost all" refers to a fixed nonprincipal ultrafilter on the primes
(`primeUltrafilter`), chosen by Dirichlet's theorem so that, for each `m > 0`, almost all primes are
congruent to `1` modulo `m`. Given a field `Λ p` of characteristic `p` for each prime, the
ultraproduct has characteristic zero, and it is algebraically closed if the `Λ p` are separably
closed. It has a Frobenius map, which raises each term to its `p`-th power (`frob`).

An *almost homomorphism* (`IsAlmostAlgHom`) is a family of maps, one for each prime, that respect
any given sum or product for almost all `p`; it represents a homomorphism of algebras into the
ultraproduct. A homomorphism from a field to an ultraproduct extends to an almost homomorphism on
any field extension, with prescribed algebraically independent values on a transcendence basis
(`exists_isAlmostAlgHom_apply_eq`): embed the extension in an algebraically closed ultraproduct and
choose representatives (`exists_isAlmostAlgHom`). This is used in `Lib.Cartier.Reduction`.

Reference: Schoutens, The Use of Ultraproducts in Commutative Algebra, 2010.
-/

open Filter Ultrafilter.Ultraproduct

namespace Cartier

/-! ### Almost all primes -/

instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- There is an ultrafilter on the primes for which, for each `m > 0`, almost all primes are
congruent to `1` modulo `m`. -/
theorem exists_primeUltrafilter :
    ∃ 𝒰 : Ultrafilter Nat.Primes, ∀ m > 0, ∀ᶠ p : Nat.Primes in 𝒰, p ≡ 1 [MOD m] := by
  -- Choose primes `q n` congruent to `1` modulo `n!`, and push forward an ultrafilter on `ℕ`.
  choose q prime _ one using fun n : ℕ ↦ Nat.exists_prime_gt_modEq_one n n.factorial_ne_zero
  exact ⟨(hyperfilter ℕ).map fun n ↦ ⟨q n, prime n⟩, fun m hm ↦ Nat.hyperfilter_le_atTop <|
    (eventually_ge_atTop m).mono fun n le ↦ (one n).of_dvd (Nat.dvd_factorial hm le)⟩

/-- A fixed nonprincipal ultrafilter on the primes that contains, for each `m > 0`, the set of
primes congruent to `1` modulo `m`. "For almost all primes" means on a set of this ultrafilter. -/
noncomputable def primeUltrafilter : Ultrafilter Nat.Primes := exists_primeUltrafilter.choose

/-- If `m > 0`, then almost all primes `p` have the form `m * q + 1`, where `q = (p - 1) / m`. -/
theorem eventually_eq_mul_div_add_one {m : ℕ} (hm : 0 < m) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, p = m * ((p - 1) / m) + 1 := by
  filter_upwards [exists_primeUltrafilter.choose_spec m hm] with p one
  rw [Nat.mul_div_cancel' one.symm.dvd', Nat.sub_add_cancel p.2.one_le]

/-- Almost all primes exceed any given bound. -/
theorem tendsto_coe_primeUltrafilter_atTop :
    Tendsto (fun p : Nat.Primes => (p : ℕ)) primeUltrafilter atTop := by
  -- If `p ≡ 1` modulo `m + 1`, then `m + 1` divides the positive number `p - 1`.
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [exists_primeUltrafilter.choose_spec _ m.succ_pos] with p one
  have le : m + 1 ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt p.2.one_lt) one.symm.dvd'
  omega

/-! ### The ultraproduct -/

variable {Λ : Nat.Primes → Type} [∀ p, Field (Λ p)]

/-- If `Λ p` has characteristic `p` for each prime `p`, the ultraproduct has characteristic zero. -/
instance charZero_ultraproduct [∀ p : Nat.Primes, CharP (Λ p) p] :
    CharZero (primeUltrafilter.Product Λ) := by
  -- If `n = 0` in the ultraproduct, then some prime `p > n` divides `n`.
  refine charZero_of_inj_zero fun n hn => ?_
  have vanishes : ∀ᶠ p in primeUltrafilter, (n : Λ p) = 0 :=
    (classOf_eq_zero_iff (a := (n : ∀ p, Λ p))).1 (by simpa using hn)
  obtain ⟨p, eq_zero, lt⟩ :=
    (vanishes.and (tendsto_coe_primeUltrafilter_atTop.eventually_gt_atTop n)).exists
  exact Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff (Λ p) p n).1 eq_zero) lt

/-- If `Λ p` is separably closed of characteristic `p` for each prime `p`, the ultraproduct is
algebraically closed. -/
theorem isAlgClosed_ultraproduct [∀ p : Nat.Primes, CharP (Λ p) p] [∀ p, IsSepClosed (Λ p)] :
    IsAlgClosed (primeUltrafilter.Product Λ) := by
  -- Irreducible polynomials of degree less than `p` are separable.
  refine isAlgClosed_of_eventually_exists_isRoot _ fun d ne ↦
    (tendsto_coe_primeUltrafilter_atTop.eventually_gt_atTop d).mono fun p lt q eq ↦ ?_
  obtain ⟨f, hf, dvd⟩ := q.exists_irreducible_of_natDegree_ne_zero (eq.trans_ne ne)
  obtain separable | ⟨-, g, hg, rfl⟩ := Polynomial.separable_or p hf
  · exact (IsSepClosed.exists_root f hf.degree_pos.ne' separable).imp fun _ root ↦ root.dvd dvd
  · have le := Polynomial.natDegree_le_of_dvd dvd (by rintro rfl; exact ne eq.symm)
    nlinarith [g.natDegree_expand p, hg.natDegree_pos]

/-- The Frobenius map along a homomorphism `φ` to an ultraproduct of fields `Λ p` of characteristic
`p`: if `φ a` is the class of a family, then `a` goes to the class of its `p`-th powers. -/
noncomputable def frob {A : Type} [CommRing A] [∀ p : Nat.Primes, CharP (Λ p) p]
    (φ : A →+* primeUltrafilter.Product Λ) : A →+* primeUltrafilter.Product Λ :=
  (map primeUltrafilter fun p : Nat.Primes ↦ frobenius (Λ p) p).comp φ

/-! ### Almost homomorphisms -/

variable {k L A ι : Type} [CommRing k] [Field L] [CommRing A] [Algebra k L] [Algebra k A]
  {κ B : Nat.Primes → Type} [∀ p, CommRing (κ p)] [∀ p, CommRing (B p)] [∀ p, Algebra (κ p) (B p)]
  {ρ : k → primeUltrafilter.Product κ}

variable (ρ) in
/-- Let `A` be an algebra over `k` and the `B p` algebras over rings `κ p`, and let `ρ` map `k` to
the ultraproduct of the `κ p`. The maps `r p : A → B p` form an *almost homomorphism* over `ρ` if
they respect `1` and any given product or sum for almost all `p`, and represent `ρ` on the scalars.
So they represent a homomorphism from `A` into the ultraproduct of the `B p` (`toUltraproduct`). An
example is the reduction of rational numbers modulo `p`, with any value where `p` divides the
denominator. -/
structure IsAlmostAlgHom (r : ∀ p, A → B p) : Prop where
  map_one : ∀ᶠ p in primeUltrafilter, r p 1 = 1
  map_mul (a b : A) : ∀ᶠ p in primeUltrafilter, r p (a * b) = r p a * r p b
  map_add (a b : A) : ∀ᶠ p in primeUltrafilter, r p (a + b) = r p a + r p b
  /-- The class of the values at a scalar `a` is the scalar `ρ a` of the ultraproduct. -/
  commutes (a : k) : primeUltrafilter.classOf (r · (algebraMap k A a)) = algebraMap _ _ (ρ a)

namespace IsAlmostAlgHom

section Ring

variable {r : ∀ p, A → B p} (h : IsAlmostAlgHom ρ r)

/-- The ring homomorphism into the ultraproduct that an almost homomorphism represents: it sends `a`
to the class of the family `p ↦ r p a`. -/
noncomputable def toUltraproduct : A →+* primeUltrafilter.Product B :=
  .mk' { toFun a := primeUltrafilter.classOf (r · a)
         map_one' := classOf_eq_iff.2 h.map_one
         map_mul' a b := classOf_eq_iff.2 (h.map_mul a b) }
    fun a b ↦ classOf_eq_iff.2 (h.map_add a b)

theorem classOf_eq_toUltraproduct (a : A) :
    primeUltrafilter.classOf (r · a) = h.toUltraproduct a := (rfl)

/-- The `r p a` agree with a family `y` for almost all primes if and only if `y` represents the
image of `a` in the ultraproduct. -/
theorem eventually_eq_iff {a : A} {y : ∀ p, B p} : (∀ᶠ p in primeUltrafilter, r p a = y p) ↔
    h.toUltraproduct a = primeUltrafilter.classOf y := by
  rw [← h.classOf_eq_toUltraproduct, classOf_eq_iff]

/-- A ring homomorphism into the ultraproduct that is `ρ` on the scalars is represented by an almost
homomorphism. -/
theorem _root_.Cartier.exists_isAlmostAlgHom (f : A →+* primeUltrafilter.Product B)
    (commutes : ∀ a, f (algebraMap k A a) = algebraMap _ _ (ρ a)) :
    ∃ (r : ∀ p, A → B p) (h : IsAlmostAlgHom ρ r), h.toUltraproduct = f := by
  choose y hy using fun a ↦ classOf_surjective _ (f a)
  have h : IsAlmostAlgHom ρ fun p a ↦ y a p :=
    { map_one := (classOf_eq_iff (b := 1)).1 (by simp [hy])
      map_mul a b := (classOf_eq_iff (b := y a * y b)).1 (by simp [hy])
      map_add a b := (classOf_eq_iff (b := y a + y b)).1 (by simp [hy])
      commutes a := (hy _).trans (commutes a) }
  exact ⟨_, h, RingHom.ext hy⟩

include h

/-- For almost all `p`, a given scalar reduces to a scalar. -/
theorem map_algebraMap (a : k) :
    ∀ᶠ p in primeUltrafilter, ∃ t, r p (algebraMap k A a) = algebraMap (κ p) (B p) t := by
  obtain ⟨t, ht⟩ := classOf_surjective _ (ρ a)
  have same := h.commutes a
  rw [← ht, algebraMap_classOf, classOf_eq_iff] at same
  exact same.mono fun p eq ↦ ⟨t p, eq⟩

theorem map_zero : ∀ᶠ p in primeUltrafilter, r p 0 = 0 :=
  classOf_eq_zero_iff.1 h.toUltraproduct.map_zero

theorem map_pow (a : A) (n : ℕ) : ∀ᶠ p in primeUltrafilter, r p (a ^ n) = r p a ^ n :=
  (classOf_eq_iff (b := (r · a) ^ n)).1 (by simp [h.classOf_eq_toUltraproduct])

theorem map_prod (s : Finset ι) (a : ι → A) :
    ∀ᶠ p in primeUltrafilter, r p (∏ i ∈ s, a i) = ∏ i ∈ s, r p (a i) :=
  classOf_eq_iff.1 (by simp [← Finset.prod_fn, h.classOf_eq_toUltraproduct])

/-- An almost homomorphism respects a given integer polynomial at a given point. -/
theorem map_aeval (x : ι → A) (P : MvPolynomial ι ℤ) :
    ∀ᶠ p in primeUltrafilter, r p (P.aeval x) = P.aeval (r p ∘ x) := by
  -- In the ultraproduct both sides respect constants, sums and products.
  rw [h.eventually_eq_iff]
  induction P using MvPolynomial.induction_on <;>
    simp_all [← Pi.intCast_def, ← Pi.add_def, ← Pi.mul_def, h.classOf_eq_toUltraproduct]

/-- An almost homomorphism composed on the right with an algebra homomorphism is one again. -/
theorem comp_algHom {A' : Type} [CommRing A'] [Algebra k A'] (f : A' →ₐ[k] A) :
    IsAlmostAlgHom ρ fun p a => r p (f a) where
  map_one := by simpa using h.map_one
  map_mul a b := by simpa using h.map_mul (f a) (f b)
  map_add a b := by simpa using h.map_add (f a) (f b)
  commutes a := by simpa using h.commutes a

end Ring

variable [∀ p, Algebra (κ p) (Λ p)] {r : ∀ p, L → Λ p} (h : IsAlmostAlgHom ρ r)
include h

/-- An almost homomorphism between fields sends a given nonzero element to a nonzero element for
almost all primes. -/
theorem map_ne_zero {a : L} (ha : a ≠ 0) : ∀ᶠ p in primeUltrafilter, r p a ≠ 0 :=
  classOf_ne_zero_iff.1 ((_root_.map_ne_zero h.toUltraproduct).2 ha)

/-- For almost all `p`, the reduction of a given element is zero if and only if the element is
zero. -/
theorem eventually_eq_zero_iff (a : L) : ∀ᶠ p in primeUltrafilter, a = 0 ↔ r p a = 0 := by
  obtain rfl | ne := eq_or_ne a 0
  · simpa using h.map_zero
  · simpa [ne] using h.map_ne_zero ne

theorem map_zpow (a : L) (n : ℤ) : ∀ᶠ p in primeUltrafilter, r p (a ^ n) = r p a ^ n :=
  (classOf_eq_iff (b := (r · a) ^ n)).1 <| by
    rw [map_zpow' _ classOf_inv]
    simp [h.classOf_eq_toUltraproduct]

end IsAlmostAlgHom

/-- **Extension to almost homomorphisms.** Let `φ` embed `L` in the ultraproduct of fields `Λ p`,
and let `z` be a transcendence basis of `E / L`. Let the `Ω p` be extensions of the `Λ p` with
algebraically closed ultraproduct, and let the `x i p ∈ Ω p` be algebraically independent over `Λ p`
for each `p`. Then some almost homomorphism from `E` to the `Ω p` represents `φ` on `L`, and sends
each `z i` to `x i p` for almost all `p`. -/
theorem exists_isAlmostAlgHom_apply_eq (φ : L →+* primeUltrafilter.Product Λ) {E : Type} [Field E]
    [Algebra L E] {Ω : Nat.Primes → Type} [∀ p, Field (Ω p)] [∀ p, Algebra (Λ p) (Ω p)]
    [IsAlgClosed (primeUltrafilter.Product Ω)] {z : ι → E} (hz : IsTranscendenceBasis L z)
    {x : ι → ∀ p, Ω p} (hx : ∀ p, AlgebraicIndependent (Λ p) (x · p)) :
    ∃ r : ∀ p, E → Ω p, IsAlmostAlgHom φ r ∧ ∀ i, ∀ᶠ p in primeUltrafilter, r p (z i) = x i p := by
  -- Through `φ` the ultraproduct of the `Ω p` is an algebraically closed extension of `L`, in which
  -- the classes of the `x i` are independent. So `E` embeds in it; choose representatives.
  algebraize [φ, (algebraMap _ (primeUltrafilter.Product Ω)).comp φ]
  have independent : AlgebraicIndependent L fun i => primeUltrafilter.classOf (x i) :=
    (algebraicIndependent_classOf (.of_forall hx)).restrictScalars φ.injective
  obtain ⟨j, hj⟩ : ∃ j : E →ₐ[L] primeUltrafilter.Product Ω,
      j ∘ z = fun i => primeUltrafilter.classOf (x i) := hz.exists_algHom_comp_eq independent
  obtain ⟨r, hr, represents⟩ := exists_isAlmostAlgHom (ρ := φ) j.toRingHom j.commutes
  refine ⟨r, hr, fun i ↦ ?_⟩
  rw [hr.eventually_eq_iff, represents]
  exact congrFun hj i

end Cartier
