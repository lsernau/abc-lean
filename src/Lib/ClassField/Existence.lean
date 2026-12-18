import Lib.ClassField.Reciprocity
import Lib.NumberField.Ideal.Kummer

/-!
# The existence theorem of class field theory

This file shows that Kummer extensions by `S`-units contain the ray class fields of exponent `n`, in
the form of a statement on split primes. Let `F` be a totally complex number field with a primitive
`n`-th root of unity, `N` a multiple of `n`, and `S` the set of primes dividing `N`, which is
assumed to generate the class group. Divisors are fractional ideals, written additively,
and the ray group `ray S c` consists of the divisors of the elements that are units and congruent
to one modulo `c` at `S`.

If a prime splits in a field that holds the `n`-th roots of all `S`-units, its ray class modulo `N`
is an `n`-th power (`single_mem_rayPowers`). Let `q` be the number of `S`-units modulo `n`-th
powers. By Artin's reciprocity law their power residue symbols are `q` characters of the ray classes
modulo `n`-th powers, trivial at the prime. They also show that an `S`-unit close to an `n`-th power
is such a power. So a count of ranks and roots of unity leaves at most `q` ray classes modulo `n`-th
powers. The norm to a subfield whose ray classes are killed by `n` gives generators of split primes
(`single_mem_ray_of_split`), which are used in `Lib.ClassField.Generator`.

Reference: Milne, Class Field Theory (notes v4.03, 2020), V Thm 3.6; VII §6, Prop. 9.2, Lemma 9.3.
-/

open IsDedekindDomain Module AddSubgroup

namespace NumberField

open Divisor

variable {F : Type} [Field F] [NumberField F] {n N : ℕ} {ζ : F} (S : Set (HeightOneSpectrum (𝓞 F)))

/-! ### Classes modulo `n`-th powers -/

variable (n) in
/-- The elements of `Fˣ` that are `n`-th powers modulo `c` at the primes of `S`: the products of an
`n`-th power and an element congruent to one. -/
noncomputable abbrev powerResidues (c : ℕ) : AddSubgroup (Additive Fˣ) :=
  congruentOne S c ⊔ (nsmulAddMonoidHom n).range

variable [Fintype S] [NeZero n] (hζ : IsPrimitiveRoot ζ n)
include hζ

/-- If `F` contains a primitive `n`-th root of unity and has `r` infinite places, then the `S`-units
have `n ^ (|S| + r)` classes modulo `n`-th powers. -/
theorem relIndex_unit : (nsmulAddMonoidHom n).range.relIndex (S.unit F).toAddSubgroup =
    n ^ (Fintype.card S + Fintype.card (InfinitePlace F)) := by
  -- A root of an `S`-unit is an `S`-unit. The kernel of the `n`-th power map has `n` elements.
  obtain ⟨_, rank⟩ := finite_and_finrank_unit S
  have saturated := comap_nsmul_unit S n
  have roots : Nat.card (nsmulAddMonoidHom (α := Additive Fˣ) n).ker = n := hζ.card_rootsOfUnity
  rw [relIndex_range_nsmul_of_comap_eq saturated, index_range_nsmul_eq_mul _ (NeZero.ne n),
    card_ker_nsmul_of_comap_eq saturated, roots, ← pow_succ, rank]

/-- Let `F` contain a primitive `n`-th root of unity. The elements `x` with `x ^ n ≡ 1` modulo
`c * n` at the primes of `S` form finitely many classes modulo `c` there, at most `n ^ |S|`. This
counts the approximate `n`-th roots of unity, and through them the classes modulo `n`-th powers. -/
theorem relIndex_congruentOne_comap_mem_Icc (c : ℕ) : (congruentOne S c).relIndex
    ((congruentOne S (c * n)).comap (nsmulAddMonoidHom n)) ∈ Set.Icc 1 (n ^ Fintype.card S) := by
  -- The roots of unity that are nearest to `x` at the primes of `S` determine its class.
  set T := (congruentOne S (c * n)).comap (nsmulAddMonoidHom n)
  have unit (x : T) (v : S) : v.1.valuation F x.1.toMul = 1 := by
    simpa [NeZero.ne n] using (x.2 v v.2).1
  have nearest (x : T) (v : S) :
      ∃ i : Fin n, v.1.valuation F (x.1.toMul - ζ ^ i.1) ≤ v.1.valuation F c :=
    (v.1.valuation F).exists_map_sub_pow_le_of_isPrimitiveRoot hζ (unit x v)
      (by simpa using (x.2 v v.2).2)
  choose i close using nearest
  have congruent (x y : T) (same : i x = i y) (v : S) :
      v.1.valuation F (x.1.toMul - y.1.toMul) ≤ v.1.valuation F c := by
    simpa [same] using (v.1.valuation F).map_sub_le (close x v) (close y v)
  simpa [Nat.card_fun] using relIndex_congruentOne_mem_Icc_card S unit i congruent

/-- For a multiple `c ≠ 0` of `n`, the `n`-th powers modulo `c` at `S` have finite index in `Fˣ`, at
most `n ^ ([F : ℚ] + 2 |S|)`. -/
theorem index_powerResidues_mem_Icc {c : ℕ} (hc : c ≠ 0) (dvd : n ∣ c) :
    (powerResidues n S c).index ∈ Set.Icc 1 (n ^ (finrank ℚ F + 2 * Fintype.card S)) := by
  -- The orders at `S` map `Fˣ / B` to `ℤ ^ S`, with a finite kernel. So this group is finitely
  -- generated, of rank at most `|S|`. It remains to count the solutions of `x ^ n ≡ 1`.
  obtain ⟨c, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  set B := congruentOne S (c * n)
  let f : Additive Fˣ →+ S → ℤ := .pi fun v => (Finsupp.applyAddHom v.1).comp (principal F)
  have ker_eq : f.ker = (Sᶜ.unit F).toAddSubgroup :=
    .trans (AddSubgroup.ext (by simp [f, mem_supportedOn, funext_iff])) comap_principal_supportedOn
  let g := QuotientAddGroup.lift B f (congruentOne_le_unit.trans ker_eq.ge)
  have card_ker : Nat.card g.ker = B.relIndex (Sᶜ.unit F).toAddSubgroup := by
    rw [QuotientAddGroup.ker_lift, ← relIndex_ker, QuotientAddGroup.ker_mk', ker_eq]
  have : Finite g.toIntLinearMap.ker := Nat.finite_of_card_ne_zero <| card_ker.trans_ne <|
    Nat.one_le_iff_ne_zero.1 (relIndex_congruentOne_unit_mem_Icc hc).1
  obtain ⟨_, rank⟩ := g.toIntLinearMap.finite_and_finrank_le_of_finite_ker
  rw [finrank_fintype_fun_eq_card] at rank
  obtain ⟨pos, solutions⟩ : B.relIndex (B.comap (nsmulAddMonoidHom n)) ∈
      Set.Icc 1 (n ^ finrank ℚ F * n ^ Fintype.card S) :=
    relIndex_mem_Icc_trans (relIndex_congruentOne_mul_mem_Icc_pow_finrank S c (NeZero.ne n))
      (relIndex_congruentOne_comap_mem_Icc S hζ c)
  rw [index_sup_range_nsmul_eq_mul B (NeZero.ne n)]
  exact ⟨one_le_mul NeZero.one_le pos,
    (mul_le_mul' (Nat.pow_le_pow_right (NeZero.pos n) rank) solutions).trans_eq (by ring)⟩

variable (n) in
/-- The divisors whose ray class modulo `c` is an `n`-th power. The primes of `S` are ignored. -/
noncomputable abbrev rayPowers (c : ℕ) : AddSubgroup (Divisor F) :=
  supportedOn S ⊔ (nsmulAddMonoidHom n).range ⊔ ray S c

variable {S} [IsTotallyComplex F]

/-- The index computation behind the existence theorem. Let `S` generate the class group, let
`c ≠ 0` be a multiple of `n`, and let each `S`-unit that is an `n`-th power modulo `c` be an `n`-th
power. Then the ray class group modulo `c`, divided by its `n`-th powers, is finite, and its order
is at most the number of classes of `S`-units modulo `n`-th powers. -/
theorem index_rayPowers_mem_Icc (generates : supportedOn S ⊔ (principal F).range = ⊤)
    {c : ℕ} (hc : c ≠ 0) (dvd : n ∣ c)
    (powers : powerResidues n S c ⊓ (S.unit F).toAddSubgroup ≤ (nsmulAddMonoidHom n).range) :
    (rayPowers n S c).index ∈
    Set.Icc 1 ((nsmulAddMonoidHom n).range.relIndex (S.unit F).toAddSubgroup) := by
  -- Let `B` be the group of the elements close to one at `S`. Modulo `n`-th powers the sequence
  --   `0 → S-units → Fˣ / B → ray classes → 0`
  -- is exact. The first group has the order `q`, and the second one at most `q ^ 2`.
  set H := rayPowers n S c
  set P := (nsmulAddMonoidHom (α := Additive Fˣ) n).range
  let W := powerResidues n S c
  set U := (S.unit F).toAddSubgroup
  set q := P.relIndex U
  have onto : H.index ∣ (W ⊔ U).index := by
    have le : supportedOn S ≤ H := le_sup_left.trans le_sup_left
    have sup_eq : H ⊔ (principal F).range = ⊤ := eq_top_mono (sup_le_sup_right le _) generates
    rw [← relIndex_top_right, ← sup_eq, relIndex_sup_left, ← index_comap]
    refine index_dvd_of_le (sup_le (sup_le (fun b hb => ?_) ?_)
      (comap_principal_supportedOn.ge.trans (comap_mono le)))
    · exact mem_sup_right ⟨b, hb, rfl⟩
    · rintro _ ⟨y, rfl⟩
      exact mem_sup_left (mem_sup_right ⟨principal F y, by simp⟩)
  have injective := calc q
    _ ∣ (W ⊓ U).relIndex U := relIndex_dvd_of_le_left _ powers
    _ = W.relIndex (W ⊔ U) := by rw [inf_relIndex_right, relIndex_sup_left]
  have product : q * H.index ∣ W.index :=
    (mul_dvd_mul injective onto).trans (relIndex_mul_index le_sup_left).dvd
  obtain ⟨pos, local_le⟩ := index_powerResidues_mem_Icc S hζ hc dvd
  obtain ⟨q_pos, H_pos⟩ := CanonicallyOrderedAdd.mul_pos.1 (Nat.pos_of_dvd_of_pos product pos)
  refine ⟨H_pos, Nat.le_of_mul_le_mul_left ?_ q_pos⟩
  calc q * H.index ≤ W.index := Nat.le_of_dvd pos product
    _ ≤ n ^ (finrank ℚ F + 2 * Fintype.card S) := local_le
    _ = q * q := by
      simp only [q, P, U, relIndex_unit S hζ, IsTotallyComplex.nrRealPlaces_eq_zero,
        InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.finrank F]
      ring

/-! ### Power residue symbols -/

variable {M : Type} [Field M] [NumberField M] [Algebra F M]

omit [IsTotallyComplex F] in
/-- Let `F` contain a primitive `n`-th root of unity.
Let `t ^ n = u`, and let `u` be an `n`-th power `x ^ n` modulo `N n²` at the primes dividing
`N`. Then these primes split in `F(t)`: each `τ` in the decomposition group of a prime `P` above
them fixes `t`. -/
theorem apply_root_eq_of_congruent_pow {u : Fˣ} {t : M} (root : t ^ n = algebraMap F M u)
    {τ : Gal(M/F)} {P : HeightOneSpectrum (𝓞 M)} (stable : τ • P = P)
    (mem : P.under (𝓞 F) ∈ primesDividing F N)
    (power : .ofMul u ∈ powerResidues n (primesDividing F N) (N * n ^ 2)) : τ t = t := by
  -- This is Krasner's argument. Write `u = b x ^ n` with `b` close to one. Then `s = t / x` is a
  -- root of `b`, so it is close to a root of unity `ζ ^ i`.
  obtain ⟨b, hb, _, ⟨x, rfl⟩, rfl : b.toMul * x.toMul ^ n = u⟩ := AddSubgroup.mem_sup.1 power
  let w := P.valuation M
  let s := t / algebraMap F M x.toMul
  have s_pow : s ^ n = algebraMap F M b.toMul := by simp [s, div_pow, root]
  obtain ⟨unit, near⟩ : w s = 1 ∧ w (s ^ n - 1) ≤ w N * w n * w n := by
    rw [← pow_eq_one_iff_left (NeZero.ne n), ← map_pow, s_pow]
    simpa [Valuation.higherUnits, sq, mul_assoc] using
      (Valuation.map_mem_higherUnits_iff P.valuation_algebraMap_le_iff).2 (hb _ mem)
  obtain ⟨i, close⟩ := w.exists_map_sub_pow_le_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap F M).injective) unit near
  -- If `τ` moves `s`, then by at least `|n|`, but by Krasner's inequality by at most `|s - ζ ^ i|`.
  by_contra moved
  refine lt_irrefl _ <| calc w n * w s
    _ ≤ w (τ s - s) :=
      w.map_natCast_mul_le_map_sub (by simp [← map_pow τ, s_pow]) (by simpa [s] using moved)
    _ ≤ w (s - algebraMap F M ζ ^ i.1) :=
      (valuation_smul_sub_le stable (by simp) s).trans_eq (w.map_sub_swap ..)
    _ ≤ w N * w n := close
    _ < w n := mul_lt_of_lt_one_left (by simp [zero_lt_iff, NeZero.ne n])
      (valuation_lt_one_of_mem_primesDividing M (by simpa using mem))
    _ = w n * w s := by rw [unit, mul_one]

variable [IsGalois F M] [NeZero N] (dvd : n ∣ N)
  (roots : ∀ u ∈ (primesDividing F N).unit F, ∃ t : M, t ^ n = algebraMap F M u)
  (generates : supportedOn (primesDividing F N) ⊔ (principal F).range = ⊤)
include dvd roots generates

/-- **The power residue symbols.** Let the set `S` of the primes dividing `N` generate the class
group, and let `M` hold the `n`-th roots of the `S`-units. Then there are a multiple `c` of `N` and,
for each `S`-unit `u`, an Artin symbol `Φ u` of a character of `Gal(M/F)` with three properties. It
is trivial on the `n`-th powers of ray classes modulo `c`. It determines `u` up to an `n`-th power.
It is trivial if `u` is an `n`-th power modulo `c`. The witness sends a prime with the Frobenius
element `σ` to `σ t / t`, where `t` is a root of `u`. -/
theorem exists_powerResidueSymbol :
    ∃ c ≠ 0, N ∣ c ∧
      ∃ Φ : ((primesDividing F N).unit F).toAddSubgroup → AddChar (Divisor F) ℂˣ,
      (∀ u, ∃ ψ : Gal(M/F) →* ℂˣ, IsArtinSymbol M (primesDividing F N) ψ (Φ u)) ∧
      (∀ u, rayPowers n (primesDividing F N) c ≤ (Φ u).ker) ∧
      (∀ u v, Φ u = Φ v → u.1 - v.1 ∈ (nsmulAddMonoidHom n).range) ∧
      ∀ u, u.1 ∈ powerResidues n (primesDividing F N) c → Φ u = 1 := by
  set S := primesDividing F N
  obtain ⟨c, hc, deep, reciprocity⟩ :=
    exists_ray_le_ker M Gal(M/F) (S := S) (NeZero.ne (N * n ^ 2)) fun _ mem => mem.mul_right _
  -- Let `ψ u` be the character `σ ↦ σ t / t` of a root `t` of `u`. It is even, as there are no
  -- complex conjugations, and unramified outside `S`. Let `Φ u` be its Artin symbol.
  obtain ⟨φ⟩ : Nonempty (M →+* ℂ) := inferInstance
  choose t root using fun u : (S.unit F).toAddSubgroup => roots u.1.toMul u.2
  choose ψ order value ker_iff using fun u => exists_kummerChar (root u) hζ φ
  have free (w : InfinitePlace M) : MulAction.stabilizer Gal(M/F) w = ⊥ :=
    (InfinitePlace.isUnramified_iff.2 (.inr (IsTotallyComplex.isComplex _))).stabilizer_eq_bot
  have even (u) : IsEvenChar M (ψ u) := fun w => (free w).trans_le bot_le
  have artin (u) : ∃ Φ, IsArtinSymbol M S (ψ u) Φ ∧ supportedOn S ≤ Φ.ker := by
    -- Inertia at a prime `P` not above `S` fixes `t`, as `P ∤ n` and `t ^ n = u` is a unit at `P`.
    refine exists_isArtinSymbol fun P away ι inertial => (ker_iff u ι).2 ?_
    have tame : P.valuation M n = 1 :=
      P.valuation_natCast_eq_one_iff.2 fun mem => away (by simpa [S] using mem.trans dvd)
    have unit : P.valuation M (t u ^ n) = 1 := by
      rw [root, P.valuation_algebraMap_eq_one_iff]
      exact u.2 _ away
    simpa using (P.valuation M).apply_eq_pow_of_pow
      (fun _ => P.valuation_smul_sub_pow_lt_one (actsAsPow_one_iff.2 inertial)) tame unit
      (by simp [root])
  choose Φ symbol primes using artin
  refine ⟨c, hc, dvd_of_mul_right_dvd deep, Φ, fun u => ⟨_, symbol u⟩, fun u => ?classes,
    fun u v same => ?determines, fun u near => ?trivial⟩
  case classes =>
    have powers : (nsmulAddMonoidHom n).range ≤ (Φ u).ker := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨σ, eq : ψ u σ = Φ u a⟩ := (symbol u).apply_mem_range (primes u) a
      calc Φ u (n • a) = ψ u σ ^ n := by simp [eq]
        _ = 1 := congr($(order u) σ)
    have rays : ray S c ≤ (Φ u).ker := reciprocity (symbol u) (even u) (primes u)
    exact sup_le (sup_le (primes u) powers) rays
  case determines =>
    -- The symbol determines the character, and so the root up to a factor `y ∈ F`.
    have eq : ψ u = ψ v := (symbol u).unique (finite_setOf_p_dvd (NeZero.ne N))
      (by simpa [same] using symbol v)
    obtain ⟨y, hy⟩ := IsGalois.exists_eq_mul_pow_of_forall_div_eq (root u) (root v)
      (Units.ne_zero _) fun σ => φ.injective (by rw [← value, ← value, eq])
    have power : y ^ n = (u.1 - v.1).toMul := by simp [hy]
    exact ⟨.ofMul (.ofPow _ y (NeZero.ne n) power), Units.ext power⟩
  case trivial =>
    -- The primes of `S` split in the field of the root, so `Φ u` is a symbol at all primes. Then it
    -- is trivial on principal divisors, and `S` generates the class group.
    grw [powerResidues, congruentOne_mono subset_rfl deep] at near
    have everywhere : IsArtinSymbol M ∅ (ψ u) (Φ u) := (symbol u).empty_of_split (primes u)
      fun P mem τ stable =>
        (ker_iff u τ).2 (apply_root_eq_of_congruent_pow hζ (root u) stable mem near)
    exact AddChar.eq_one_iff.2 fun a =>
      sup_le (primes u) (everywhere.range_principal_le_ker (even u)) (generates.ge (mem_top a))

/-- **Existence theorem** in exponent `n`, for a totally complex field `F` with a primitive `n`-th
root of unity and `n ∣ N`. Let the set `S` of the primes dividing `N` generate the
class group, and let `M` hold the `n`-th roots of all `S`-units. If the prime `𝔭 ∉ S` splits in `M`,
its ray class modulo `N` is an `n`-th power; more generally, if the `j`-th power of its Frobenius
element is trivial, this holds for the class of `𝔭 ^ j`. In classical terms, `M` contains the class
field of the ray class group divided by its `n`-th powers. -/
theorem single_mem_rayPowers {𝔭 : HeightOneSpectrum (𝓞 F)} {j : ℕ} (off : 𝔭 ∉ primesDividing F N)
    (split : IsFrobeniusPowAt M (1 : Gal(M/F)) 𝔭 j) :
    .single 𝔭 j ∈ rayPowers n (primesDividing F N) N := by
  -- Take the symbols `Φ u`. Their common kernel `H` holds `j 𝔭` and the `n`-th powers of classes.
  obtain ⟨c, hc, deep, Φ, symbol, classes, determines, trivial⟩ :=
    exists_powerResidueSymbol hζ dvd roots generates
  let S := primesDividing F N
  let H := ⨅ u, (Φ u).ker
  have mem : .single 𝔭 j ∈ H := mem_iInf.2 fun u => by simpa using (symbol u).choose_spec off split
  have le : rayPowers n S c ≤ H := le_iInf classes
  -- An `S`-unit that is an `n`-th power modulo `c` has the symbol of `1`, so it is an `n`-th power.
  -- Hence there are at most `q` ray classes modulo `n`-th powers, where `q` counts the `S`-units.
  have powers : powerResidues n S c ⊓ (S.unit F).toAddSubgroup ≤
      (nsmulAddMonoidHom n).range := fun u hu => by
    simpa using determines ⟨u, hu.2⟩ 0 ((trivial _ hu.1).trans (trivial 0 (zero_mem _)).symm)
  have : Fintype S := (finite_setOf_p_dvd (NeZero.ne N)).fintype
  let q := (nsmulAddMonoidHom n).range.relIndex (S.unit F).toAddSubgroup
  obtain ⟨pos, upper⟩ : (rayPowers n S c).index ∈ Set.Icc 1 q :=
    index_rayPowers_mem_Icc hζ generates hc (dvd.trans deep) powers
  -- The symbols are `q` distinct characters `f u` of the divisors modulo `H`.
  have : (rayPowers n S c).FiniteIndex := ⟨Nat.one_le_iff_ne_zero.1 pos⟩
  have : H.FiniteIndex := finiteIndex_of_le le
  let f (u) : Multiplicative (Divisor F ⧸ H) →* ℂˣ :=
    (QuotientAddGroup.lift H _ (iInf_le _ u)).toMultiplicativeLeft
  have lower := calc q
    _ ≤ Nat.card (Multiplicative (Divisor F ⧸ H) →* ℂˣ) := by
      refine (index_mem_Icc_of_fibers f fun u v same => ?_).2
      rw [neg_add_eq_sub]
      exact determines u v (AddChar.ext _ _ fun a => congr($same (.ofAdd a)))
    _ = H.index := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ..
  -- So the index of `H` is not smaller, and the two groups are equal.
  have eq : rayPowers n S c = H :=
    le.eq_of_not_lt fun lt => (index_strictAnti lt).not_ge (upper.trans lower)
  exact sup_le_sup_left (ray_mono deep) _ (eq.ge mem)

/-- **Existence theorem** for a subfield `E` of `F`, which need not hold roots of unity. Recall that
`M` holds the `n`-th roots of the units of `F` outside `N`. Let `m ∣ N`, and let `n` kill the ray
classes of `E` modulo `m`. If a prime `𝔭 ∤ N` of `E` splits in `M`, that is, has the Frobenius
element `1`, then its divisor lies in the ray group: it has a generator congruent to one modulo
`m`. -/
theorem single_mem_ray_of_split {E : Type} [Field E] [NumberField E] [Algebra E F] [Algebra E M]
    [IsScalarTower E F M] {m : ℕ} (m_dvd : m ∣ N)
    (kills : ∀ a, n • a ∈ supportedOn (primesDividing E N) ⊔ ray (primesDividing E N) m)
    {𝔭} (prime_to : 𝔭 ∉ primesDividing E N) (split : IsFrobeniusPowAt M (1 : Gal(M/F)) 𝔭 1) :
    .single 𝔭 1 ∈ ray (primesDividing E N) m := by
  -- The prime is the norm of a split divisor `j w` of `F`, whose ray class is an `n`-th power.
  obtain ⟨w, j, rfl, norm_eq, split_w⟩ := split.exists_norm_eq F
  set S := primesDividing E N
  have mem : .single w j ∈ rayPowers n (primesLyingOver F S) N := by
    simpa [S, primesLyingOver] using
      single_mem_rayPowers hζ dvd roots generates (by simpa [S] using prime_to) split_w
  -- The norm maps these three groups into the group `H` of divisors with trivial ray class.
  let H := supportedOn S ⊔ ray S m
  have primes : supportedOn (primesLyingOver F S) ≤ H.comap (norm E) :=
    (supportedOn_le_comap_norm F).trans (comap_mono le_sup_left)
  have powers : (nsmulAddMonoidHom n).range ≤ H.comap (norm E (L := F)) := by
    rintro _ ⟨a, rfl⟩
    simpa using kills (norm E a)
  have rays : ray (primesLyingOver F S) N ≤ H.comap (norm E) :=
    (ray_le_comap_norm F).trans (comap_mono (le_sup_of_le_right (ray_mono m_dvd)))
  have norm_mem : norm E (.single w j) ∈ H := sup_le (sup_le primes powers) rays mem
  rw [norm_eq] at norm_mem
  exact mem_ray_of_mem_sup norm_mem (single_mem_supportedOn prime_to 1)

end NumberField
