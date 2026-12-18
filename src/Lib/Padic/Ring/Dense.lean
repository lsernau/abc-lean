import Lib.Padic.Period.Ring
import Lib.Padic.Ring.Fraction
import Lib.Valuation.Inertia.Basic

/-!
# Dense maps of rings, and the `p`-adic completion

A ring map `x` to a `J`-adically complete ring extends along a map `f` with `I`-adically dense
image, if `f a ∈ I ^ r` implies `x a ∈ J ^ r` for each `r`, a strong form of continuity
(`RingHom.exists_extension_of_dense`). A map `f : A → B` is *dense away from* `g ∈ A`
(`RingHom.IsDenseAway`) if it is injective modulo `p`, `f g` is a unit modulo `p`, and each element
of `B` is a `p`-adic limit of fractions `a / g ^ k`. A *point* of a ring is a homomorphism from it
to another ring.

The main result concerns such a map `f`, a lift of Frobenius `β : A → B` and finitely many points of
`B` in a valuation ring of rank one with `p` in its maximal ideal and an isometric Frobenius
automorphism `σ`. If the conjugate under `σ` of each point is the image under `β` of one of the
points, then it is the image of that same point (`RingHom.IsDenseAway.map_apply_eq_of_finite`),
because `p`-th powers improve congruences. This identifies canonical lifts in
`New.Period.IntegralModel.Frobenius.Rigidity`. The file also builds the `p`-adic completion
(`PadicCompletion p A`), to which the points of `A` in *`p`-adic rings*, those that are `p`-torsion
free and `p`-adically complete, extend uniquely (`RingHom.extendToCompletion`).
-/

noncomputable section

variable {p m : ℕ} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing R']
  {K ι G : Type} [Field K] [Group G] [MulSemiringAction G K] {O : ValuationSubring K} {σ : G}

open IsLocalRing in
/-- **Frobenius contracts.** Let `O` be a valuation ring with `p` in its maximal ideal,
and `σ` an isometry with `σ a ≡ a ^ p` modulo the maximal ideal for `a ∈ O`. Let `x i` and `c i`
be finitely many elements of `O`, and let `s` be a self-map of the index set with
`σ (x i) = x (s i) ^ p + p * c i`. If `c (s i) ≡ c i` modulo `p ^ m` for all `i`, then
`x (s i) ≡ x i` modulo `p ^ (m + 1)` for all `i`. -/
theorem ValuationSubring.IsFrobenius.pow_succ_dvd_sub [Finite ι]
    (hσ : O.IsFrobenius p σ) (isometry : ∀ x : K, O.valuation (σ • x) = O.valuation x)
    (small : O.valuation p < 1) {s : ι → ι} {x c : ι → O}
    (image : ∀ i, σ • (x i : K) = x (s i) ^ p + p * c i) (hc : ∀ i, (p : O) ^ m ∣ c (s i) - c i)
    (i) : (p : O) ^ (m + 1) ∣ x (s i) - x i := by
  -- The differences `x (s i) - x i` span an ideal `J`. Their images under the isometry `σ` are
  -- differences of the elements `y i = σ (x i)` of `O`, and divide them.
  let J := Ideal.span (Set.range fun i ↦ x (s i) - x i)
  let y (i) := x (s i) ^ p + p * c i
  have image (i) : σ • (x i : K) = y i := by simpa [y] using image i
  have divides (i) : y (s i) - y i ∣ x (s i) - x i := by
    simp [O.dvd_iff_valuation_le, ← image, ← smul_sub, isometry]
  have span_le {I : Ideal O} (mem : ∀ i, y (s i) - y i ∈ I) : J ≤ I :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ I.mem_of_dvd (divides i) (mem i))
  have prime_mem : (p : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff _).2 small
  -- As `σ` is the `p`-th power on residues, `J` lies in the maximal ideal `𝔪`.
  have le : J ≤ maximalIdeal O := span_le fun i ↦ by
    have residue : y (s i) - x (s i) ^ p ∈ maximalIdeal O :=
      (O.valuation_lt_one_iff _).2 (by simpa [image] using hσ _ (x (s i)).2)
    simpa [y, sub_sub] using sub_mem residue (Ideal.mul_mem_right (c i) _ prime_mem)
  -- As `p`-th powers improve congruences, `J ≤ (p ^ (m + 1)) + 𝔪 J`.
  have contracts : J ≤ .span {(p : O) ^ (m + 1)} ⊔ maximalIdeal O * J := span_le fun i ↦ by
    have power : x (s (s i)) ^ p ≡ x (s i) ^ p [SMOD J * maximalIdeal O] :=
      .pow_mul_of_le prime_mem (SModEq.sub_mem.2 (Ideal.subset_span ⟨s i, rfl⟩)) le
    have split : y (s i) - y i = p * (c (s i) - c i) + (x (s (s i)) ^ p - x (s i) ^ p) := by ring
    refine split ▸ Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mem_span_singleton.2 (pow_succ' (p : O) m ▸ mul_dvd_mul_left _ (hc i))
    · rwa [mul_comm, ← SModEq.sub_mem]
  -- Apply Nakayama's lemma.
  exact Ideal.mem_span_singleton.1 <| Submodule.le_of_le_smul_of_le_jacobson
    (Submodule.fg_span (Set.finite_range _)) (ringJacobson_eq_maximalIdeal O).ge contracts
    (Ideal.subset_span ⟨i, rfl⟩)

namespace RingHom

/-- **Extension by continuity.** Let the image of `f : A → B` be dense for the `I`-adic topology.
Let `x` map `A` to a `J`-adically complete ring, with `x a ∈ J ^ r` whenever `f a ∈ I ^ r`. Then `x`
extends to `B`. -/
theorem exists_extension_of_dense {I : Ideal B} {J : Ideal R} [IsAdicComplete J R] (f : A →+* B)
    (x : A →+* R) (dense : ∀ (r : ℕ) b, ∃ a, b - f a ∈ I ^ r)
    (small : ∀ (r : ℕ) a, f a ∈ I ^ r → x a ∈ J ^ r) : ∃ y : B →+* R, y.comp f = x := by
  -- Give `B` and `R` the adic topologies and `A` the induced one. Then `x` is uniformly continuous.
  let : WithIdeal B := ⟨I⟩
  let : WithIdeal R := ⟨J⟩
  let : UniformSpace A := .comap f inferInstance
  have : IsUniformAddGroup A := .comap f
  obtain ⟨_, _⟩ : CompleteSpace R ∧ T2Space R := (IsAdic.isAdicComplete_iff (I := J) rfl).1 ‹_›
  have range : DenseRange f := fun b ↦ (mem_closure_iff_nhds_basis (I.hasBasis_nhds_adic b)).2
    fun r _ ↦ by simpa [neg_add_eq_sub, sub_mem_comm_iff (b := b)] using dense r b
  have continuous : UniformContinuous x := uniformContinuous_of_tendsto_zero <| by
    rw [nhds_induced, map_zero]
    exact ((I.hasBasis_nhds_zero_adic.comap f).tendsto_iff J.hasBasis_nhds_zero_adic).2
      fun r _ ↦ ⟨r, trivial, small r⟩
  exact ⟨IsDenseInducing.extendRingHom ⟨rfl⟩ range continuous,
    ext (uniformly_extend_of_ind ⟨rfl⟩ range continuous)⟩

variable {f : A →+* B} {g : A}

variable (p f g) in
/-- The map `f : A → B` is *dense away from `g`*: the ring `A / p` embeds in `B / p`, and modulo
each power of `p` the ring `B` consists of the fractions `a / g ^ k`. Examples are `A[1 / g]` and
its `p`-adic completion, if `A` has no `p`-torsion and `g` is not a zero divisor modulo `p`. -/
structure IsDenseAway : Prop where
  /-- The map `f` is injective modulo `p`. -/
  isInjectiveMod : f.IsInjectiveMod p
  /-- Modulo `p` the element `g` is a unit of `B`. -/
  isCoprime : IsCoprime (p : B) (f g)
  /-- Modulo `p ^ m` each element of `B` is a fraction `a / g ^ k`. -/
  exists_pow_dvd (m : ℕ) (b : B) : ∃ (k : ℕ) (a : A), (p : B) ^ m ∣ f g ^ k * b - f a

namespace IsDenseAway

variable (h : f.IsDenseAway p g)
include h

/-- Two points of `B` that are congruent modulo `p ^ m` on `A` are congruent on `B`. -/
theorem pow_dvd_sub {u v : B →+* R} (close : ∀ a, (p : R) ^ m ∣ u (f a) - v (f a)) (b) :
    (p : R) ^ m ∣ u b - v b := by
  -- Modulo `p ^ m` the element `b` is a fraction `a / e`, with a denominator prime to `p`.
  obtain ⟨k, a, near⟩ := h.exists_pow_dvd m b
  let e := f (g ^ k)
  have fraction (y : B →+* R) : (p : R) ^ m ∣ y e * y b - y (f a) := by
    simpa [e] using map_dvd y near
  have coprime : IsCoprime ((p : R) ^ m) (u e) := by
    simpa [e] using (h.isCoprime.pow (m := m) (n := k)).map u
  -- The congruence holds for `a` and for `e`, and `e` cancels.
  refine coprime.dvd_of_dvd_mul_left ?_
  simp only [mul_sub, ← Ideal.mem_span_singleton, ← SModEq.sub_mem] at fraction close ⊢
  set I := Ideal.span {(p : R) ^ m}
  calc u e * u b ≡ u (f a) [SMOD I] := fraction u
    _ ≡ v (f a) [SMOD I] := close a
    _ ≡ v e * v b [SMOD I] := (fraction v).symm
    _ ≡ u e * v b [SMOD I] := (close _).symm.mul .rfl

/-- Let `y` be a point of `B` in a `p`-adic ring `R`, and let only units become units under
`t : R' → R`. If modulo `p ^ (m + 1)` the values of `y` on `A` lie in the image of `t`, then all its
values do. -/
theorem map_mem_rangeMod [IsPadicRing p R] {y : B →+* R} {t : R' →+* R} [IsLocalHom t]
    (near : ∀ a, y (f a) ∈ t.rangeMod p (m + 1)) (b) : y b ∈ t.rangeMod p (m + 1) := by
  -- Let `b ≡ a / e`. The value at `e` is a unit, and congruent to some `t u`. So `u` is a unit.
  obtain ⟨k, a, fraction⟩ := h.exists_pow_dvd (m + 1) b
  let e := f (g ^ k)
  obtain ⟨u, close : _ ∣ y e - t u⟩ := mem_rangeMod.1 (near (g ^ k))
  have value : IsUnit (y e) :=
    IsAdicComplete.isUnit_of_isCoprime (by simpa [e] using h.isCoprime.pow_right.map y)
  have image : IsUnit (t u) := IsAdicComplete.isUnit_of_dvd_sub value
    (dvd_sub_comm.1 ((dvd_pow_self _ m.succ_ne_zero).trans close))
  lift u to R'ˣ using isUnit_of_map_unit t u image
  -- Now `t u * y b ≡ y a` lies in the image. Divide by `t u`.
  replace fraction : (p : R) ^ (m + 1) ∣ y e * y b - y (f a) := by
    simpa [e] using map_dvd y fraction
  have product : t u * y b ∈ t.rangeMod p (m + 1) := mem_rangeMod_of_dvd_sub (near a) <| by
    simpa [sub_mul] using fraction.sub (close.mul_right (y b))
  simpa [← mul_assoc, ← map_mul] using mul_mem (apply_mem_rangeMod ↑u⁻¹) product

/-- **A lift of Frobenius acts as `σ` on a finite stable set of points.** Let `f` be dense away from
`g`, and let `β : A → B` satisfy `β a ≡ f a ^ p` modulo `p`. Let `O` be a valuation ring of rank one
with `p` in its maximal ideal, and `σ` an isometry with `σ a ≡ a ^ p` modulo the maximal ideal
for `a ∈ O`. Take finitely many points `y i : B → O`. If each `σ ∘ y i ∘ f` equals some `y j ∘ β`,
then `σ ∘ y i ∘ f = y i ∘ β` for all `i`. This is how Teichmüller points and canonical lifts are
recognised. -/
theorem map_apply_eq_of_finite [_root_.Finite ι] [MulArchimedean O.ValueGroup]
    {β : A →+* B} (power : ∀ a, ↑p ∣ β a - f a ^ p) (small : O.valuation p < 1)
    (hσ : O.IsFrobenius p σ) (isometry : ∀ x : K, O.valuation (σ • x) = O.valuation x)
    {y : ι → B →+* O} (back : ∀ i, ∃ j, ∀ a, σ • (y i (f a) : K) = y j (β a)) (i a) :
    σ • (y i (f a) : K) = y i (β a) := by
  -- Write `s i` for the index `j`. We show that `y (s i)` and `y i` agree modulo all powers of `p`.
  choose s back using back
  suffices ∀ (m : ℕ) i b, (p : O) ^ m ∣ y (s i) b - y i b by
    by_contra ne
    obtain ⟨m, lt⟩ := exists_pow_lt₀ small (.mk0 _ (O.valuation.ne_zero_iff.2 (sub_ne_zero.2 ne)))
    exact lt.not_ge (by simpa [back, O.dvd_iff_valuation_le] using this m i (β a))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    -- On `A` we gain a power of `p`, as Frobenius contracts. By density the same holds on `B`.
    refine fun i ↦ h.pow_dvd_sub fun a ↦ ?_
    obtain ⟨c, eq⟩ := power a
    have image (i) : σ • (y i (f a) : K) = y (s i) (f a) ^ p + p * y (s i) c := by
      simp [back, sub_eq_iff_eq_add'.1 eq]
    exact hσ.pow_succ_dvd_sub isometry small image (fun j ↦ ih (s j) c) i

end RingHom.IsDenseAway

/-! ### The completion -/

open FractionSeries

variable (p A) in
/-- The `p`-adic completion of a ring `A` without `p`-torsion, as the ring `A⟦T⟧ / (T - p)` of the
power series in `p`. -/
abbrev PadicCompletion : Type := FractionSeries 1 (p : A)

theorem PadicCompletion.root_eq : root 1 (p : A) = p := root_one.trans (map_natCast ..)

/-- Every element of the completion is congruent modulo `p` to an element of `A`. -/
theorem PadicCompletion.exists_add_mul_eq (b : PadicCompletion p A) :
    ∃ a c, algebraMap A _ a + p * c = b := root_eq (p := p) (A := A) ▸ exists_add_eq b

variable (p A) in
/-- The map from a ring to its `p`-adic completion is injective modulo `p`. -/
theorem PadicCompletion.isInjectiveMod :
    (algebraMap A (PadicCompletion p A)).IsInjectiveMod p := fun a dvd ↦ by
  -- The map `A → A / p` extends to the completion, by `T ↦ 0`.
  let π := Ideal.Quotient.mk (.span {(p : A)})
  let F : PadicCompletion p A →+* _ := lift 0 π (by simp [π, -map_natCast])
  have image : π p ∣ π a := by simpa [F, lift_algebraMap] using map_dvd F dvd
  simpa [π, Ideal.Quotient.eq_zero_iff_dvd, -map_natCast] using image

/-- The `p`-adic completion of a torsion-free ring is torsion free and `p`-adically complete. -/
instance [Fact p.Prime] [IsAddTorsionFree A] : IsPadicRing p (PadicCompletion p A) :=
  (PadicCompletion.root_eq (A := A) ▸ isRegular_root (.natCast p)).elim .of_isRegular

section

variable [IsPadicRing p R]

/-- A homomorphism from the completion of `A` to a `p`-adic ring is determined by its values on
`A`. -/
theorem PadicCompletion.ringHom_ext {y y' : PadicCompletion p A →+* R}
    (eq : y.comp (algebraMap A _) = y'.comp (algebraMap A _)) : y = y' :=
  FractionSeries.ringHom_ext (p : R) (by simp [root_eq]) (by simp [isRegular_one])
    (RingHom.congr_fun eq)

variable (p) in
/-- The unique extension to the `p`-adic completion of `A` of a homomorphism from `A` to a `p`-adic
ring. -/
def RingHom.extendToCompletion (x : A →+* R) : PadicCompletion p A →+* R := lift (p : R) x (by simp)

@[simp] theorem RingHom.extendToCompletion_algebraMap (x : A →+* R) (a) :
    x.extendToCompletion p (algebraMap _ _ a) = x a := lift_algebraMap ..

@[simp] theorem RingHom.extendToCompletion_comp_algebraMap (x : A →+* R) :
    (x.extendToCompletion p).comp (algebraMap _ _) = x :=
  ext x.extendToCompletion_algebraMap

/-- Extension to the completion commutes with maps between the `p`-adic rings of values. -/
theorem RingHom.comp_extendToCompletion [IsPadicRing p R'] (j : R →+* R') (x : A →+* R) :
    j.comp (x.extendToCompletion p) = (j.comp x).extendToCompletion p :=
  PadicCompletion.ringHom_ext (by simp [comp_assoc])

end

/-! ### The generic point modulo `p` -/

open Ideal

/-- The prime `p` stays prime in the power series over the Witt vectors of a perfect domain. -/
instance [Fact p.Prime] [IsDomain R] [CharP R p] [PerfectRing R p] {σ : Type} :
    (span {(p : MvPowerSeries σ (WittVector p R))}).IsPrime := by
  rw [← MvPowerSeries.ker_map_eq_span WittVector.ker_constantCoeff]
  exact RingHom.ker_isPrime _

variable (p A) in
/-- **The generic point modulo `p`.** Let `p` be prime in a torsion-free domain `A`. Then `(p)` is
the centre of a valuation ring `O` of an algebraically closed field of characteristic zero, and `A`
maps to the completion of `O` injectively modulo `p`. -/
theorem exists_valuationSubring_comap_eq [IsDomain A] [IsAddTorsionFree A]
    [(span {(p : A)}).IsPrime] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (O : ValuationSubring Ω)
      (j : A →+* O), (IsLocalRing.maximalIdeal O).comap j = span {(p : A)} ∧
        ((algebraMap O (PadicCompletion p O)).comp j).IsInjectiveMod p := by
  -- Take an algebraic closure `Ω` of `A`.
  have : HasUniqueDiv A := IsAddTorsionFree.hasUniqueDiv
  have := CharZero.of_hasUniqueDiv A A
  let Ω := AlgebraicClosure (FractionRing A)
  obtain ⟨O, centre⟩ := (span {(p : A)}).exists_valuationSubring_lt_one_iff (algebraMap A Ω)
    (by simp +contextual [IsConcreteLE.le_iff])
  let j := (algebraMap A Ω).codRestrict O fun a ↦ (centre a).1
  have comap : (IsLocalRing.maximalIdeal O).comap j = span {(p : A)} :=
    Ideal.ext fun a ↦ (O.valuation_lt_one_iff _).trans (centre a).2
  -- If `p` divides `j a` in the completion, it does so in `O`, and `j a` lies in the maximal ideal.
  refine ⟨Ω, _, inferInstance, inferInstance, O, j, comap, fun a dvd ↦ ?_⟩
  have mem : (p : O) ∈ IsLocalRing.maximalIdeal O := by
    simpa using comap.ge (mem_span_singleton_self _)
  rw [← mem_span_singleton, ← comap, mem_comap]
  exact mem_of_dvd _ (PadicCompletion.isInjectiveMod p O _ dvd) mem
