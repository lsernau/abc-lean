import Lib.Chevalley.Building.PadicGroup
import Lib.Hermitian.Adele.Finite
import Lib.Padic.Place.Basic
import Lib.Hermitian.Automorphism.RationalGroup
import Lib.LinearAlgebra.Congruence.UltrametricMatrix
import Lib.Topology.SmoothAction

/-!
# Principal congruence subgroups of the adelic general linear group

This file describes the topology of `GL ι` over the finite adeles of `ℚ` by congruences. The *level*
`N` is the group `FiniteAdele.congruenceSubgroup ι N` of the matrices in `GL ι ℤ̂` that are `1`
modulo `N`. The levels `N > 0` are compact and open, shrink as `N` gets more divisible and have
trivial intersection, so they form a
basis of neighbourhoods of `1` (`hasBasis_nhds_one_congruenceSubgroup`). For a group `H` of adelic
matrices, `H.level N` is the trace of the level `N` on `H`.

In the second half `D` is a hermitian datum: a Lie algebra `𝔤` on `ℤⁿ` with a point of a Hermitian
symmetric domain, in the role of an adjoint Shimura datum. Its *adelic closure* `D.adelicClosure` is
the closure of the group of *rational automorphisms*, the automorphisms of `𝔤 ⊗ ℚ` that preserve the
domain. Its elements are congruent to a rational automorphism modulo any positive level
(`exists_eq_toAdelicClosure_mul`). These notions are used in
`Lib.Hermitian.Adele.Denominator`, `Lib.Automorphic` and `New.Shimura.CanonicalTower`.

Reference: Milne, Introduction to Shimura varieties, 2017, Prop. 4.1.
-/

open Matrix Filter Topology RestrictedProduct

/-- An invertible rational matrix as an `l`-adic one. -/
noncomputable abbrev Matrix.GeneralLinearGroup.toPadic {n : ℕ} (l : ℕ) [Fact l.Prime] :
    GL (Fin n) ℚ →* GL (Fin n) ℚ_[l] :=
  map (Rat.castHom ℚ_[l])

/-- An invertible rational matrix as an adelic one, with the same component at every prime. -/
noncomputable abbrev Matrix.GeneralLinearGroup.toAdelic {n : ℕ} :
    GL (Fin n) ℚ →* GL (Fin n) FiniteAdele :=
  map FiniteAdele.ofRat

/-- Ring maps keep integer matrices. -/
theorem Matrix.GeneralLinearGroup.map_map_intCast {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (γ : GL ι ℤ) :
    (γ.map (Int.castRingHom R)).map f = γ.map (Int.castRingHom S) :=
  ext (by simp)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A ring map takes the entries of `g - 1` to those for the image of `g`. -/
theorem Matrix.GeneralLinearGroup.map_sub_one_apply {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : GL ι R) (i j) : ((g.map f).1 - 1) i j = f ((g.1 - 1) i j) := by
  simp [Matrix.one_apply, apply_ite f]

/-- A matrix `a` in `GL ι ℤ_l` has level `M` if and only if `M` divides all entries of `a - 1`. -/
theorem map_mem_padicCongruenceSubgroup_iff_dvd {M l : ℕ} [Fact l.Prime] {a : GL ι ℤ_[l]} :
    a.map (algebraMap _ ℚ_[l]) ∈ padicCongruenceSubgroup l M ↔
      ∀ i j, (M : ℤ_[l]) ∣ (a.1 - 1) i j := by
  -- It is integral with its inverse, and divisibility in `ℤ_l` compares absolute values.
  refine (and_iff_right (isBoundedWithInverse_one_iff_exists_map.2 ⟨a, rfl⟩)).trans ?_
  simp only [matrixNorm_padicAbs_le_iff (norm_nonneg _), a.map_sub_one_apply,
    PadicInt.dvd_iff_norm_le, PadicInt.algebraMap_apply, ← PadicInt.coe_natCast, PadicInt.norm_coe]

/-- A matrix over `ℚ_l` that is `1` modulo `M l ^ j` for all `j` is `1`. -/
theorem eq_one_of_forall_mem_padicCongruenceSubgroup {M l : ℕ} [Fact l.Prime] {g : GL ι ℚ_[l]}
    (congr : ∀ j : ℕ, g ∈ padicCongruenceSubgroup l (M * l ^ j)) : g = 1 := by
  ext i k
  have close (j : ℕ) : ‖(g.1 - 1) i k‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
    grw [(matrixNorm_padicAbs_le_iff (norm_nonneg _)).1 (congr j).2 i k,
      Padic.norm_natCast_le_of_dvd (dvd_mul_left ..), Nat.cast_pow, norm_pow]
  simpa [sub_eq_zero] using ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one) close

namespace FiniteAdele

variable {N N' : ℕ} {a b : GL ι FiniteAdele}

/-! ### Local components -/

/-- The `l`-adic component of an invertible matrix of finite adeles. -/
noncomputable abbrev localPart (l : ℕ) [Fact l.Prime] : GL ι FiniteAdele →* GL ι ℚ_[l] :=
  GeneralLinearGroup.map (component l)

theorem ext_localPart (eq : ∀ (l : ℕ) [Fact l.Prime], localPart l a = localPart l b) : a = b :=
  Units.ext (ext_component fun l _ ↦ congrArg Units.val (eq l))

@[simp]
theorem localPart_toAdelic {n l : ℕ} [Fact l.Prime] (α : GL (Fin n) ℚ) :
    localPart l α.toAdelic = α.toPadic l := rfl

/-- The invertible adelic matrix with the components `g l`, for invertible `l`-adic matrices `g l`
that have level `N`, so lie in `GL ι ℤ_l`, for almost all `l`. -/
@[irreducible] noncomputable def ofLocalParts :
    (Πʳ l : Nat.Primes, [GL ι ℚ_[l], padicCongruenceSubgroup (ι := ι) l N]) →*
      GL ι FiniteAdele :=
  MonoidHom.toHomUnits
    { toFun g i j := ⟨fun l ↦ (g l).1 i j,
        g.2.mono fun _ level ↦ (AbsoluteValue.le_matrixNorm i j).trans level.1.le⟩
      map_one' := ext_component fun _ _ ↦ (Matrix.map_one _ (map_zero _) (map_one _)).symm
      map_mul' _ _ := ext_component fun _ _ ↦ .symm Matrix.map_mul }

theorem localPart_ofLocalParts {g} (l : ℕ) [prime : Fact l.Prime] :
    localPart l (ofLocalParts (ι := ι) (N := N) g) = g ⟨l, prime.out⟩ := by
  rw [ofLocalParts]
  exact Units.ext rfl

section Place

variable {l : ℕ} [prime : Fact l.Prime] {g : GL ι ℚ_[l]}

variable (l) in
/-- The inclusion of `GL ι ℚ_l` in the adelic group: `placeAt l g` has the component `g` at `l` and
the component `1` at the other primes. -/
noncomputable def placeAt : GL ι ℚ_[l] →* GL ι FiniteAdele :=
  (ofLocalParts (N := 1)).comp <|
    mulSingleMonoidHom (G := fun q : Nat.Primes ↦ GL ι ℚ_[q]) _ ⟨l, prime.out⟩

@[simp]
theorem localPart_placeAt : localPart l (placeAt l g) = g :=
  (localPart_ofLocalParts l).trans (Pi.mulSingle_eq_same ..)

theorem localPart_placeAt_of_ne (q : ℕ) [Fact q.Prime] (ne : q ≠ l) :
    localPart q (placeAt l g) = 1 :=
  (localPart_ofLocalParts q).trans (Pi.mulSingle_eq_of_ne (Subtype.coe_ne_coe.1 ne) _)

/-- Let a subgroup `H q` be given at each prime `q`. If `g` lies in `H l`, then all components of
`placeAt l g` lie in these subgroups. -/
theorem localPart_placeAt_mem {H : ∀ (q : ℕ) [Fact q.Prime], Subgroup (GL ι ℚ_[q])} (hg : g ∈ H l)
    (q : ℕ) [Fact q.Prime] : localPart q (placeAt l g) ∈ H q := by
  obtain rfl | ne := eq_or_ne q l <;> simp [localPart_placeAt_of_ne, *]

/-- An adelic matrix `A` intertwines `placeAt l g` and `placeAt l g'` if its component at `l`
intertwines `g` and `g'`. -/
theorem semiconjBy_placeAt {A : Matrix ι ι FiniteAdele} {g'}
    (eq : SemiconjBy (A.map (component l)) g.1 g'.1) :
    SemiconjBy A (placeAt l g).1 (placeAt l g').1 := by
  have at_prime (q : ℕ) [Fact q.Prime] : SemiconjBy (A.map (component q))
      (localPart q (placeAt l g)).1 (localPart q (placeAt l g')).1 := by
    obtain rfl | ne := eq_or_ne q l
    · rwa [localPart_placeAt, localPart_placeAt]
    · simp [localPart_placeAt_of_ne q ne]
  exact ext_component fun q _ ↦ Matrix.map_mul.trans ((at_prime q).eq.trans Matrix.map_mul.symm)

@[fun_prop]
theorem continuous_localPart : Continuous fun a : GL ι FiniteAdele ↦ (localPart l a).1 :=
  Units.continuous_val.matrix_map (RestrictedProduct.continuous_eval _)

end Place

/-! ### Levels -/

variable (ι N) in
/-- The level `N`: the principal congruence subgroup of the matrices in `GL ι ℤ̂` that are congruent
to `1` modulo `N`, as a subgroup of the adelic general linear group. It is defined as the product of
the local congruence subgroups. The level `1` is `GL ι ℤ̂`. -/
noncomputable def congruenceSubgroup : Subgroup (GL ι FiniteAdele) :=
  ⨅ (l : ℕ) (_ : Fact l.Prime), (padicCongruenceSubgroup l N).comap (localPart l)

theorem mem_congruenceSubgroup_iff_localPart : a ∈ congruenceSubgroup ι N ↔
    ∀ (l : ℕ) [Fact l.Prime], localPart l a ∈ padicCongruenceSubgroup l N := by
  simp only [congruenceSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- An `l`-adic matrix that is `1` modulo `N`, extended by `1` at the other primes, has level
`N`. -/
theorem placeAt_mem_congruenceSubgroup {l : ℕ} [Fact l.Prime] {g : GL ι ℚ_[l]}
    (hg : g ∈ padicCongruenceSubgroup l N) : placeAt l g ∈ congruenceSubgroup ι N :=
  mem_congruenceSubgroup_iff_localPart.2 (localPart_placeAt_mem hg)

/-- A matrix `v` in `GL ι ℤ̂` has level `N` if and only if `N` divides all entries of `v - 1`. -/
theorem map_ofProfinite_mem_congruenceSubgroup_iff_dvd {v : GL ι ProfiniteInt} :
    v.map ofProfinite ∈ congruenceSubgroup ι N ↔ ∀ i j, (N : ProfiniteInt) ∣ (v.1 - 1) i j := by
  -- Both sides are conditions at each prime `l`, on the component of `v` in `GL ι ℤ_l`.
  have at_prime (l : Nat.Primes) : localPart l (v.map ofProfinite) ∈ padicCongruenceSubgroup l N ↔
      ∀ i j, (N : ℤ_[l]) ∣ (v.1 - 1) i j l := by
    simpa only [v.map_sub_one_apply] using!
      map_mem_padicCongruenceSubgroup_iff_dvd (a := v.map (Pi.evalRingHom _ l))
  simp only [mem_congruenceSubgroup_iff_localPart, pi_dvd_iff, Pi.natCast_apply]
  exact ⟨fun level i j l ↦ (at_prime l).1 (level l) i j,
    fun dvd l _ ↦ (at_prime ⟨l, Fact.out⟩).2 fun i j ↦ dvd i j _⟩

theorem map_ofProfinite_mem_congruenceSubgroup_iff [NeZero N] {v : GL ι ProfiniteInt} :
    v.map ofProfinite ∈ congruenceSubgroup ι N ↔ v.1.map (ProfiniteInt.reduce N) = 1 := by
  simp [map_ofProfinite_mem_congruenceSubgroup_iff_dvd, ← ProfiniteInt.reduce_eq_zero_iff_dvd,
    ← Matrix.ext_iff, sub_eq_zero, Matrix.one_apply, apply_ite (ProfiniteInt.reduce N)]

/-- The entries of a matrix of any level are integral at every prime. -/
theorem norm_le_one_of_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup ι N) (l : ℕ)
    [Fact l.Prime] (i j : ι) : ‖(localPart l a).1 i j‖ ≤ 1 :=
  (matrixNorm_padicAbs_le_iff zero_le_one).1 (mem_congruenceSubgroup_iff_localPart.1 ha l).1.le i j

/-- A matrix of any level lies in `GL ι ℤ̂`. -/
theorem exists_map_ofProfinite_eq (ha : a ∈ congruenceSubgroup ι N) :
    ∃ v : GL ι ProfiniteInt, v.map ofProfinite = a :=
  have integral {a} (ha : a ∈ congruenceSubgroup ι N) (i j) : a.1 i j ∈ ofProfinite.range :=
    ⟨fun l ↦ ⟨_, norm_le_one_of_mem_congruenceSubgroup ha l i j⟩, rfl⟩
  (Subring.mem_generalLinear_range_iff ofProfinite_injective).1 ⟨integral ha, integral (inv_mem ha)⟩

/-- For `N ≠ 0`, an adelic matrix has level `N` if and only if it is the image of a matrix in
`GL ι ℤ̂` that reduces to `1` modulo `N`. -/
theorem mem_congruenceSubgroup_iff_exists_profinite [NeZero N] : a ∈ congruenceSubgroup ι N ↔
    ∃ v : GL ι ProfiniteInt,
      GeneralLinearGroup.map ofProfinite v = a ∧ v.1.map (ProfiniteInt.reduce N) = 1 := by
  refine ⟨fun mem ↦ ?_, fun ⟨v, eq, congr⟩ ↦
    eq ▸ map_ofProfinite_mem_congruenceSubgroup_iff.2 congr⟩
  obtain ⟨v, rfl⟩ := exists_map_ofProfinite_eq mem
  exact ⟨v, rfl, map_ofProfinite_mem_congruenceSubgroup_iff.1 mem⟩

theorem map_ofProfinite_mem_congruenceSubgroup_one (v : GL ι ProfiniteInt) :
    GeneralLinearGroup.map ofProfinite v ∈ congruenceSubgroup ι 1 :=
  map_ofProfinite_mem_congruenceSubgroup_iff.2 (Subsingleton.elim _ _)

/-- An invertible integer matrix has level `1`. -/
theorem toRat_toAdelic_mem_congruenceSubgroup_one {n : ℕ} (γ : GL (Fin n) ℤ) :
    γ.toRat.toAdelic ∈ congruenceSubgroup _ 1 := by
  simpa using! map_ofProfinite_mem_congruenceSubgroup_one (γ.map (Int.castRingHom _))

theorem congruenceSubgroup_anti (dvd : N ∣ N') : congruenceSubgroup ι N' ≤ congruenceSubgroup ι N :=
  iInf₂_mono fun _ _ ↦ Subgroup.comap_mono
    fun _ ⟨bounded, near⟩ ↦ ⟨bounded, near.trans (Padic.norm_natCast_le_of_dvd dvd)⟩

/-- If the components of `a` at the prime factors of `N'` are `1`, then its level may be multiplied
by each power of `N'`, which is a unit at the other primes. -/
theorem mem_congruenceSubgroup_pow_mul (ha : a ∈ congruenceSubgroup ι N)
    (one : ∀ (l : ℕ) [Fact l.Prime], l ∣ N' → localPart l a = 1) (e : ℕ) :
    a ∈ congruenceSubgroup ι (N' ^ e * N) := by
  refine mem_congruenceSubgroup_iff_localPart.2 fun l prime ↦ ?_
  by_cases dvd : l ∣ N'
  · simp [one l dvd]
  · simpa [padicCongruenceSubgroup,
      Padic.norm_natCast_eq_one_iff.2 (prime.out.coprime_iff_not_dvd.2 dvd)] using
      mem_congruenceSubgroup_iff_localPart.1 ha l

/-- Every level is normalised by every other one. -/
theorem conj_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup ι N)
    (hb : b ∈ congruenceSubgroup ι N') : b * a * b⁻¹ ∈ congruenceSubgroup ι N := by
  -- The components of `b` have the denominator `1`.
  simp only [mem_congruenceSubgroup_iff_localPart, map_mul, map_inv] at ha hb ⊢
  exact fun l _ ↦ conj_mem_padicCongruenceSubgroup_of_mul_sq one_pos (by simpa using (hb l).1)
    (by simpa using ha l)

/-- An invertible integer matrix has level `N` if and only if it is `1` modulo `N`. -/
theorem map_intCast_mem_congruenceSubgroup_iff {γ : GL ι ℤ} :
    γ.map (Int.castRingHom _) ∈ congruenceSubgroup ι N ↔
      γ ∈ (Units.coeHom _).congruenceSubgroup N := by
  rw [← γ.map_map_intCast ofProfinite, map_ofProfinite_mem_congruenceSubgroup_iff_dvd,
    MonoidHom.mem_congruenceSubgroup_iff]
  -- Divisibility of integers is the same in `ℤ̂` and in `ℤ`.
  simp only [γ.map_sub_one_apply]
  exact forall₂_congr fun _ _ ↦ ProfiniteInt.intCast_dvd_iff (n := N)

/-- A rational matrix of any level is an invertible integer matrix, as `ℚ ∩ ℤ̂ = ℤ`. -/
theorem exists_map_intCast_eq {g : GL ι ℚ} (mem : g.map ofRat ∈ congruenceSubgroup ι N) :
    ∃ γ : GL ι ℤ, γ.map (Int.castRingHom ℚ) = g := by
  have integer {g : GL ι ℚ} (mem : g.map ofRat ∈ congruenceSubgroup ι N) (i j) :
      g.1 i j ∈ (Int.castRingHom ℚ).range :=
    Rat.exists_intCast_eq_iff_forall_norm_le_one.2 fun l _ ↦
      norm_le_one_of_mem_congruenceSubgroup mem l i j
  exact (Subring.mem_generalLinear_range_iff Int.cast_injective).1
    ⟨integer mem, integer (g := g⁻¹) (inv_mem mem)⟩

/-- The level `N` is open in the adelic general linear group if `N > 0`. -/
theorem isOpen_congruenceSubgroup (pos : 0 < N) :
    IsOpen (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) := by
  -- It is the image of the open set of the matrices in `GL ι ℤ̂` that reduce to `1` modulo `N`.
  have := NeZero.of_pos pos
  have embedding : IsOpenEmbedding fun v : Matrix ι ι ProfiniteInt ↦ v.map ofProfinite :=
    isOpenEmbedding_ofProfinite.matrix_map
  have isOpen : IsOpen {v : GL ι _ | v.1.map (ProfiniteInt.reduce N) = 1} :=
    (isOpen_discrete {1}).preimage
      (Units.continuous_val.matrix_map (ProfiniteInt.continuous_reduce N))
  convert Units.isOpenMap_map (f := ofProfinite.mapMatrix.toMonoidHom) embedding.injective
    embedding.isOpenMap _ isOpen
  exact Set.ext fun _ ↦ mem_congruenceSubgroup_iff_exists_profinite.trans
    (exists_congr fun _ ↦ and_comm)

/-- A positive level is an open, hence closed, subgroup of the compact group `GL ι ℤ̂`. -/
theorem isCompact_congruenceSubgroup (pos : 0 < N) :
    IsCompact (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) :=
  (isCompact_range continuous_ofProfinite.generalLinearGroup_map).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup pos))
    fun _ ↦ exists_map_ofProfinite_eq

/-- Only the identity has level `N` for all `N > 0`. -/
theorem eq_one_of_forall_mem_congruenceSubgroup (mem : ∀ N, 0 < N → a ∈ congruenceSubgroup ι N) :
    a = 1 :=
  ext_localPart fun l _ ↦ (eq_one_of_forall_mem_padicCongruenceSubgroup (M := 1) fun _ ↦
    mem_congruenceSubgroup_iff_localPart.1 (mem _ (NeZero.pos _)) l).trans (map_one _).symm

variable (ι) in
/-- The levels `N > 0` form a basis of neighbourhoods of `1` in the adelic general linear group. -/
theorem hasBasis_nhds_one_congruenceSubgroup :
    (𝓝 (1 : GL ι FiniteAdele)).HasBasis (0 < ·) fun N ↦
    (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨N, pos, subset⟩ ↦
    mem_of_superset ((isOpen_congruenceSubgroup pos).mem_nhds (one_mem _)) subset⟩⟩
  -- The levels are compact and decrease to one.
  obtain ⟨N, subset⟩ := exists_subset_nhds_of_isCompact
    (V := fun N : ℕ+ ↦ (congruenceSubgroup ι N : Set (GL ι FiniteAdele))) (U := U)
    (fun N M ↦ ⟨N * M, congruenceSubgroup_anti (dvd_mul_right _ _),
      congruenceSubgroup_anti (dvd_mul_left _ _)⟩)
    (fun N ↦ isCompact_congruenceSubgroup N.pos) <| mem_nhdsSet_iff_forall.2 fun a mem ↦ by
      rwa [eq_one_of_forall_mem_congruenceSubgroup fun N pos ↦ Set.mem_iInter.1 mem ⟨N, pos⟩]
  exact ⟨N, N.pos, subset⟩

/-- The closure of a set consists of the matrices that are congruent to one of its members modulo
every positive level. -/
theorem mem_closure_iff {S : Set (GL ι FiniteAdele)} :
    a ∈ closure S ↔ ∀ N, 0 < N → ∃ b ∈ S, a⁻¹ * b ∈ congruenceSubgroup ι N := by
  refine (mem_closure_iff_nhds_basis
    ((hasBasis_nhds_one_congruenceSubgroup _).nhds_of_one' a)).trans ?_
  simp [Set.mem_smul_set_iff_inv_smul_mem]

end FiniteAdele

namespace Subgroup

variable {N N' : ℕ} {H : Subgroup (GL ι FiniteAdele)}

variable (H N) in
/-- The level `N` of a group `H` of adelic matrices: its principal congruence subgroup, of the
elements congruent to `1` modulo `N`. -/
noncomputable abbrev level : Subgroup H := (FiniteAdele.congruenceSubgroup ι N).subgroupOf H

theorem level_anti (dvd : N ∣ N') : H.level N' ≤ H.level N :=
  comap_mono (FiniteAdele.congruenceSubgroup_anti dvd)

/-- A positive level is closed and open in its group. -/
theorem isClopen_level (pos : 0 < N) : IsClopen (H.level N : Set H) :=
  have isOpen := (FiniteAdele.isOpen_congruenceSubgroup pos).preimage continuous_subtype_val
  ⟨isClosed_of_isOpen _ isOpen, isOpen⟩

variable (H) in
/-- The positive levels form a basis of neighbourhoods of `1` in their group. -/
theorem hasBasis_nhds_one_level : (𝓝 1).HasBasis (0 < ·) fun N ↦ (H.level N : Set H) :=
  IsInducing.subtypeVal.basis_nhds (FiniteAdele.hasBasis_nhds_one_congruenceSubgroup _)

end Subgroup

namespace HermitianDatum

variable {n N : ℕ} {D : HermitianDatum n}

/-! ### The adelic closure -/

/-- The inclusion of the automorphisms of the Lie lattice `𝔤` that preserve the symmetric domain in
the automorphisms of `𝔤 ⊗ ℚ` that preserve it. -/
noncomputable def autToRational : D.aut →* D.rationalGroup :=
  ((GeneralLinearGroup.map (Int.castRingHom ℚ)).comp D.aut.subtype).codRestrict _
    fun γ => toRat_mem_rationalGroup_iff.2 γ.2

variable (D) in
/-- The adelic closure of the datum: the closure of the group of rational automorphisms of the
domain in the general linear group over the finite adeles. -/
noncomputable abbrev adelicClosure : Subgroup (GL (Fin n) FiniteAdele) :=
  (D.rationalGroup.map GeneralLinearGroup.toAdelic).topologicalClosure

variable (D) in
/-- The adelic automorphisms of level `N`: the automorphisms of `𝔤 ⊗ ℤ̂` that are congruent to `1`
modulo `N`. -/
noncomputable def adelicCongruenceSubgroup (N : ℕ) : Subgroup (GL (Fin n) FiniteAdele) :=
  D.autGroup FiniteAdele ⊓ FiniteAdele.congruenceSubgroup _ N

theorem toAdelic_mem_adelicClosure {α : GL (Fin n) ℚ} (hα : α ∈ D.rationalGroup) :
    α.toAdelic ∈ D.adelicClosure :=
  Subgroup.le_topologicalClosure _ ⟨α, hα, rfl⟩

variable (D) in
/-- The diagonal embedding of the rational automorphisms in their adelic closure. -/
noncomputable def toAdelicClosure : D.rationalGroup →* D.adelicClosure :=
  (GeneralLinearGroup.toAdelic.domRestrict _).codRestrict _ fun g ↦ toAdelic_mem_adelicClosure g.2

theorem denseRange_toAdelicClosure : DenseRange D.toAdelicClosure :=
  Subtype.dense_iff.2 (closure_mono fun _ ⟨g, hg, eq⟩ ↦ ⟨_, ⟨⟨g, hg⟩, rfl⟩, eq⟩)

/-- An integral automorphism has level `N` as an adelic matrix if and only if it is congruent to `1`
modulo `N`. -/
theorem toRat_toAdelic_mem_congruenceSubgroup_iff {γ : D.aut} :
    γ.1.toRat.toAdelic ∈ FiniteAdele.congruenceSubgroup _ N ↔ γ ∈ D.congruenceSubgroup N :=
  γ.1.map_map_intCast FiniteAdele.ofRat ▸ FiniteAdele.map_intCast_mem_congruenceSubgroup_iff

/-- A rational automorphism that has level `N` as an adelic matrix is an integral automorphism that
is congruent to `1` modulo `N`. -/
theorem exists_autToRational_eq {g} (level : D.toAdelicClosure g ∈ D.adelicClosure.level N) :
    ∃ γ ∈ D.congruenceSubgroup N, autToRational γ = g := by
  obtain ⟨g, rational⟩ := g
  obtain ⟨γ, rfl⟩ := FiniteAdele.exists_map_intCast_eq level
  exact ⟨⟨γ, toRat_mem_rationalGroup_iff.1 rational⟩,
    toRat_toAdelic_mem_congruenceSubgroup_iff.1 level, rfl⟩

/-- The elements of the adelic closure of a positive level form a compact set. -/
theorem isCompact_level (pos : 0 < N) : IsCompact (D.adelicClosure.level N : Set D.adelicClosure) :=
  (Subgroup.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isCompact_preimage
    (FiniteAdele.isCompact_congruenceSubgroup pos)

/-- An element of the adelic closure is rational up to a factor of any positive level. -/
theorem exists_eq_toAdelicClosure_mul (x : D.adelicClosure) (pos : 0 < N) :
    ∃ g, ∃ c ∈ D.adelicClosure.level N, x = D.toAdelicClosure g * c :=
  have ⟨_, ⟨g, hg, rfl⟩, close⟩ := FiniteAdele.mem_closure_iff.1 x.2 N pos
  ⟨⟨g, hg⟩, (x⁻¹ * D.toAdelicClosure ⟨g, hg⟩)⁻¹, inv_mem close, by group⟩

/-- An invertible adelic matrix whose components all preserve the bracket is an automorphism of `𝔤`
over the finite adeles. -/
theorem mem_autGroup_of_forall_localPart {a : GL (Fin n) FiniteAdele}
    (component : ∀ (l : ℕ) [Fact l.Prime], FiniteAdele.localPart l a ∈ D.autGroup ℚ_[l]) :
    a ∈ D.autGroup FiniteAdele :=
  fun x ↦ FiniteAdele.ext_component fun l _ ↦ by
    simpa only [Matrix.map_mul, D.map_ad, RingHom.comp_mulVec] using! component l _

/-- An `l`-adic automorphism, extended by `1` at the other primes, is an adelic automorphism. -/
theorem placeAt_mem_autGroup {l : ℕ} [Fact l.Prime] {g : GL (Fin n) ℚ_[l]}
    (hg : g ∈ D.autGroup ℚ_[l]) : FiniteAdele.placeAt l g ∈ D.autGroup FiniteAdele :=
  mem_autGroup_of_forall_localPart (FiniteAdele.localPart_placeAt_mem hg)

/-- The elements of the adelic closure are automorphisms of `𝔤` over the finite adeles. -/
theorem adelicClosure_le_autGroup : D.adelicClosure ≤ D.autGroup FiniteAdele :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.map_le_iff_le_comap.2 fun _ hg ↦ (rationalGroup_le_autGroup hg).map _)
    (D.isClosed_autGroup _)

/-- The component at `l` of an element of the adelic closure is an automorphism of `𝔤 ⊗ ℚ_l`. -/
theorem localPart_mem_autGroup {l : ℕ} [Fact l.Prime] {a} (ha : a ∈ D.adelicClosure) :
    FiniteAdele.localPart l a ∈ D.autGroup ℚ_[l] :=
  (adelicClosure_le_autGroup ha).map _

/-! ### Integrality -/

/-- An automorphism `g` of `𝔤 ⊗ ℚ_l` lies in the congruence subgroup of level `N` if and only if all
entries of `g - 1` lie in `N ℤ_l`, that is `‖g - 1‖ ≤ ‖N‖` in the sup norm. The inverse of such a
`g` is integral because its determinant is `± 1`. -/
theorem mem_padicCongruenceSubgroup_iff_norm_le {l : ℕ} [Fact l.Prime] {g : GL (Fin n) ℚ_[l]}
    (hg : g ∈ D.autGroup ℚ_[l]) :
    g ∈ padicCongruenceSubgroup l N ↔ (padicAbs l).matrixNorm (g.1 - 1) ≤ ‖(N : ℚ_[l])‖ := by
  refine ⟨And.right, fun near ↦ ⟨?_, near⟩⟩
  -- The matrix `g` comes from an automorphism `A` over `ℤ_l`.
  have integral : ∀ i j, ‖g.1 i j‖ ≤ 1 :=
    (matrixNorm_padicAbs_le_iff zero_le_one).1 (matrixNorm_le_one_of_sub_one_le near)
  let A : Matrix (Fin n) (Fin n) ℤ_[l] := fun i j ↦ ⟨_, integral i j⟩
  have aut : D.IsAutomorphism A :=
    .of_map D.isKilling (f := PadicInt.Coe.ringHom) Subtype.val_injective ⟨g.isUnit, hg⟩
  exact isBoundedWithInverse_one_iff_exists_map.2 ⟨aut.isUnit.unit, Units.ext rfl⟩

end HermitianDatum
