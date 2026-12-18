import New.Shimura.GaloisOrbit.Families.SparseTranslates
import New.Shimura.GaloisOrbit.Families.Degeneration

/-!
# Monodromy that often agrees with Galois conjugation

This is the `2`-adic part of the step "Dichotomy": monodromy that often agrees with Galois
conjugation lies in the linear span of the Galois group, and so gives a Galois degeneration. Take a
family of pairs of points of `Γ\Pt`, with deck group `G`. Along a punctured disc let the first point
`y` meet its *partner* `y'`, a translate of the second point, or have no limit, and then put
`y' = y`. Let `ρ, ρ' : G → Γ` be their monodromies and `λ` the turn about the puncture.
The *monodromy quotients* are the `c = ρ'(γ) ρ(λ) ^ k ρ(γ)⁻¹`. If the points meet, `ρ(λ) = 1` and
`k` plays no part; at a cusp the `c` are conjugates of powers of `ρ(λ)`. Read as matrices by an
integral representation `φ` of `Γ` that is trivial modulo `4` on a sublattice of finite index
(`LevelLattice`), they are assumed to span a space with bounded generators in some basis
(`HasSmallMonodromy`, defined here and proved in `SmallMonodromy`). Call `g ∈ Γ` *Galois* if
`g⁻¹ y'` is conjugate to `y` on a given level structure.

Main result (`HasSmallMonodromy.dvd_of_not_isSparse`): let `2 ^ m` be large against the rank and a
bound `K` for the generators. Let `n`
divide a linear form `ψ`, with values in `ℤ_[2]`, at all Galois elements. If for a proportion above
`1 / K` of the `γ` the `c` agree modulo `2 ^ m` with quotients that are Galois, then `n` divides
`2 ^ m ψ` at all `c`. Otherwise let `ε` be the least divisible value of `ψ` on the quotients. As the
lattice of the `c` contains `D` times its saturation, for some `D ≤ K`, the value `ψ (c)` is
divisible by nearly `2 ^ m ε` for that proportion of the `γ`.
This is rare, by Skolem's method (`LevelLattice.isSparse_two_pow_mul_dvd`): for an off-diagonal
matrix unit `E`, the entry `4 γ` of `1 + 4 γ E` is divisible by `4 · 2 ^ e` for a proportion
`2 ^ (-e)` of the `γ ∈ ℤ`. As `m` does not depend on `n`, `Families.GaloisDegeneration` lets `n`
grow, and a form that cuts out the Galois span is zero at all `c`.
-/

open Matrix Module Set

namespace UniformizedModel

variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
  {d X Z N s : ℕ} {σ : GrowthScale}

variable (M ι) in
/-- A lattice `ℤ^ι` with an action of `Γ` and a notion of points that are conjugate under `Aut ℂ`
compatibly with level structures modulo `r`. It imitates the homology of the universal abelian
variety with the Galois action on torsion points, and lets monodromy and Galois conjugation be
compared as matrices. -/
structure LevelLattice where
  /-- The action of the discrete group `Γ` on the lattice, by integral matrices. -/
  φ : M.Γ →* Matrix ι ι ℤ
  /-- The admitted changes of basis, such as the automorphisms of a Lie lattice. -/
  frames : Subgroup (GL ι ℤ)
  /-- `Γ` acts trivially modulo `4` on a sublattice of finite index, that is, after conjugation by
  `D`. So powers of its elements are `2`-adic analytic in the exponent. -/
  exists_sublattice : ∃ D : Matrix ι ι ℤ, D.det ≠ 0 ∧
    ∀ g, ∃ u : Matrix ι ι ℤ, u.map ((↑) : ℤ → ZMod 4) = 1 ∧ D * φ g = u * D
  /-- `IsConjugateMod r τ x x'`: the automorphism `τ` of `ℂ` carries `x` to `x'` and matches the
  level structures modulo `r`. -/
  IsConjugateMod (r : ℕ) [NeZero r] : (ℂ ≃+* ℂ) → Pt → Pt → Prop
  /-- If the identity of `ℂ` carries each `p` to `g • p` modulo `r`, then `g` acts trivially modulo
  `r`. -/
  map_eq_one {r : ℕ} [NeZero r] {g} :
    (∀ p, IsConjugateMod r (.refl ℂ) p (g • p)) → (φ g).map ((↑) : ℤ → ZMod r) = 1

/-- The action of `Γ` on the span of the lattice over a field `k`. -/
abbrev LevelLattice.ρ (L : M.LevelLattice ι) (k : Type) [Field k] : M.Γ →* Matrix ι ι k :=
  (Int.castRingHom k).mapMatrix.toMonoidHom.comp L.φ

/-- A linear form on a family of matrices is rarely much more divisible than a given nonzero value
(`isSparse_mul_pow_dvd` for a lattice of matrices); it is applied to monodromy quotients. Let
`c (g γ) = l c(γ) r`, for elements `l`, `r` of `Γ` that depend only on `g ∈ G`, and let
`ψ (c δ) ≠ 0`. Let `σ` be a fast growing sequence (`GrowthScale`), and let `σ.dim s` bound the
number of entries. If `1 ≤ N ≤ σ s` and `2 ^ m > σ (s + 20)`, then `N ψ (c γ)` is a multiple of
`2 ^ m ψ (c δ)` for at most a proportion `1 / σ s` of the `γ`: in each finite quotient of `G`, at
most this proportion of the classes consist of such `γ` only (`IsSparse`). The `20` steps absorb `N`
and the loss in Skolem's method. -/
theorem LevelLattice.isSparse_two_pow_mul_dvd (L : M.LevelLattice ι) {G : Type} [Group G]
    {c : G → M.Γ} (moves : ∀ g, ∃ l r, ∀ γ, c (g * γ) = l * c γ * r)
    {ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ_[2]} {δ : G} (ne : ψ (L.φ (c δ)) ≠ 0)
    (card : Fintype.card (ι × ι) ≤ σ.dim s) (pos : 0 < N) (le : N ≤ σ s) {m : ℕ}
    (large : σ (s + 20) < 2 ^ m) :
    IsSparse (σ s) fun γ ↦ 2 ^ m * ψ (L.φ (c δ)) ∣ N * ψ (L.φ (c γ)) := by
  -- Apply Skolem's method on a sublattice where `Γ` acts trivially modulo `4`, and absorb its loss
  -- in `2 ^ m`. The sublattice is given by a nonsingular `D`, and `h ∈ Γ` acts on it by an integral
  -- matrix `u h = D φ(h) D⁻¹ = 1 + 4 w h`. As `D` cancels, `u` is multiplicative.
  obtain ⟨D, det_ne, exists_eq⟩ := L.exists_sublattice
  choose u congruent (basis : ∀ h, D * L.φ h = u h * D) using exists_eq
  choose w (u_eq : ∀ h, u h = 1 + 4 • w h) using fun h ↦ map_zmod_eq_one_iff.1 (congruent h)
  have regular : IsRegular D := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero det_ne).left
  have mul (l r) : u (l * r) = u l * u r :=
    regular.right (by simp [← basis, mul_assoc (u l), ← mul_assoc])
  -- So each `g` moves the `u (c γ)` by a map `4 Z + 1`, as Skolem's method needs for the prime `2`.
  have level (g) : ∃ Z : End ℤ (Matrix ι ι ℤ), ∀ γ, u (c (g * γ)) = 4 • Z (u (c γ)) + u (c γ) := by
    obtain ⟨l, r, product⟩ := moves g
    refine ⟨.mulLeftRight ℤ (w l, u r) + .mulRight ℤ (w r), fun γ ↦ ?_⟩
    calc u (c (g * γ)) = u l * u (c γ) * u r := by rw [product, mul, mul]
      _ = 4 • (w l * u (c γ) * u r + u (c γ) * w r) + u (c γ) := by
        rw [u_eq l, u_eq r]
        noncomm_ring
  -- The adjugate leads back from `u h` to `det D · φ(h)`. So the form `χ` has the value
  -- `det D · N ψ (h)` at `u h`.
  have back (h) : D.adjugate * u h * D = D.det • L.φ h := by
    rw [mul_assoc, ← basis, ← mul_assoc, adjugate_mul, smul_one_mul]
  let χ := N • ψ ∘ₗ LinearMap.mulLeftRight ℤ (D.adjugate, D)
  have χ_eq (h) : χ (u h) = D.det * (N * ψ (L.φ h)) := calc
    _ = N • ψ (D.det • L.φ h) := congr(N • ψ $(back h))
    _ = _ := by
      rw [map_zsmul]
      ring
  -- For Skolem's method `r = σ.dim (s + 2)` points on a line are enough. Take a power `2 ^ a` above
  -- `σ s * r`. The method then loses the factor `2 ^ e`.
  let r := σ.dim (s + 2)
  have enough : 2 * Fintype.card (ι × ι) < r :=
    σ.add_le_dim (b := 1) (σ.two_pow_mul_le_dim card 1) (by small)
  obtain ⟨a, lt : σ (s + 4) < 2 ^ a, pow_le : 2 ^ a ≤ σ (s + 5)⟩ := σ.exists_lt_two_pow_le (s + 4)
  have above : σ s * r ≤ 2 ^ a := lt.le.trans' (by small)
  let e := (a + 3) * r
  have rare : IsSparse (σ s) fun γ ↦ χ (u (c δ)) * 2 ^ e ∣ χ (u (c γ)) :=
    isSparse_mul_pow_dvd (p := 2) (f := fun γ ↦ u (c γ)) level
      (by simp [χ_eq, ne, det_ne, pos.ne']) (by simpa [finrank_matrix] using enough) above
  -- The product of `N` and `2 ^ e` is below `2 ^ m`, as `σ` grows fast. So it divides `2 ^ m` in
  -- `ℤ_[2]`.
  have below : N * 2 ^ e < 2 ^ m :=
    calc N * 2 ^ e = N * (2 ^ a * 2 ^ 3) ^ r := by rw [pow_mul, pow_add]
      _ ≤ σ s * (σ (s + 5) * 2 ^ 3) ^ σ.dim (s + 2) := by grw [pow_le, le]
      _ ≤ σ (s + 20) := by small
      _ < 2 ^ m := large
  have loss : (N * 2 ^ e : ℤ_[2]) ∣ 2 ^ m := mod_cast PadicInt.intCast_dvd_pow (x := N * 2 ^ e)
    (mod_cast Nat.not_dvd_of_pos_of_lt (by positivity) below)
  -- Hence a multiple of `2 ^ m ψ (c δ)` gives a multiple of `χ (u (c δ)) 2 ^ e`.
  refine rare.mono fun γ multiple ↦ ?_
  calc χ (u (c δ)) * 2 ^ e = D.det * (N * 2 ^ e * ψ (L.φ (c δ))) := by
        rw [χ_eq]
        ring
    _ ∣ D.det * (N * ψ (L.φ (c γ))) :=
      mul_dvd_mul_left _ ((mul_dvd_mul_right loss _).trans multiple)
    _ = χ (u (c γ)) := (χ_eq _).symm

namespace PairChart.FamilyThroughPair.Degeneration

variable {x : Bool → Pt} {C : M.PairChart x} {𝓜 : Size.SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} (𝔡 : R.Degeneration) (φ : M.Γ →* Matrix ι ι ℤ) (a : GL ι ℤ)

/-- The *monodromy lattice* of a degeneration: the `ℤ`-span of the matrices of its monodromy
quotients (`monodromyQuotient`). -/
noncomputable abbrev monodromyLattice : Submodule ℤ (Matrix ι ι ℤ) :=
  .span ℤ (range (φ ∘ 𝔡.monodromyQuotient))

variable (N) in
/-- The members of the monodromy lattice whose entries in the basis `a` have absolute value at most
`N`. -/
def smallMatrices : Set (Matrix ι ι ℤ) :=
  {z ∈ 𝔡.monodromyLattice φ | ∀ i j, ((a * z * a⁻¹.1) i j).natAbs ≤ N}

/-- *Small monodromy*: the span of the monodromy quotients, though not the set of their matrices,
has bounded generators. Precisely, for some admitted basis `a` of `L` and some `1 ≤ D ≤ N`, every
integral matrix `z` in their rational span has `D z` in the `ℤ`-span of those members of the
monodromy lattice that have entries at most `N` in the basis `a`. For example, the powers `1 + k E`
of an elementary unipotent matrix are unbounded, but their lattice is generated by `1` and `E`. -/
def HasSmallMonodromy (L : M.LevelLattice ι) (N : ℕ) : Prop :=
  ∃ a ∈ L.frames, ∃ D ∈ Icc 1 N, ∀ z, ∀ n ≠ 0, n • z ∈ 𝔡.monodromyLattice L.φ →
    D • z ∈ Submodule.span ℤ (𝔡.smallMatrices N L.φ a)

variable {𝔡} {L : M.LevelLattice ι}

/-- Small monodromy for the bound `N` is small monodromy for each larger bound. -/
theorem HasSmallMonodromy.mono {N'} (small : 𝔡.HasSmallMonodromy L N) (le : N ≤ N') :
    𝔡.HasSmallMonodromy L N' := by
  unfold HasSmallMonodromy smallMatrices
  grw [← le]
  exact small

/-- **Monodromy that often acts as Galois conjugation inherits its congruences.** Let `Γ` act on a
lattice `L`, trivially modulo `4` on a sublattice of finite index (`LevelLattice`). Let
`y = x false` be the given point and `y'` its partner (`Degeneration.partner`). Call `g ∈ Γ`
*Galois* if `g⁻¹ y'` is conjugate to `y` on the cover `Λ'`, and let `n` divide a linear form `ψ` at
all Galois elements. Let the group of the cover `Λ` be trivial modulo `2 ^ m`. Suppose that for more
than a proportion `1 / σ s` of the `γ` (the negation of `IsSparse`) each quotient for `(k, γ)`
is congruent modulo this group to a monodromy quotient that is Galois. Then `n` divides `2 ^ m ψ` at
all monodromy quotients.

The term `σ s` of a fast growing sequence (`GrowthScale`) also bounds the generators of the span of
the quotients (`small`), and `2 ^ m` lies `20` steps above it, as Skolem's method asks
(`LevelLattice.isSparse_two_pow_mul_dvd`). The square of the rank of `L` is at most `σ.dim s`. -/
theorem HasSmallMonodromy.dvd_of_not_isSparse (small : 𝔡.HasSmallMonodromy L (σ s))
    (card : Fintype.card (ι × ι) ≤ σ.dim s) {m : ℕ}
    (large : σ (s + 20) < 2 ^ m) {Λ Λ' : M.Cover} {ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ_[2]}
    (level : ∀ g ∈ Λ.group, (L.φ g).map ((↑) : ℤ → ZMod (2 ^ m)) = 1) {n : ℤ_[2]}
    (acting : ∀ τ g, Λ'.IsConjugate τ (x false) (g⁻¹ • 𝔡.partner R.basePoint) → n ∣ ψ (L.φ g))
    (often : ¬ IsSparse (σ s) (𝔡.ActsAsGaloisConjugation Λ Λ')) :
    ∀ i, n ∣ 2 ^ m * ψ (L.φ (𝔡.monodromyQuotient i)) := by
  -- One value `ε` of `ψ` on the quotients `c` divides all others. Suppose that `n` does not divide
  -- `2 ^ m ε`.
  let c := L.φ ∘ 𝔡.monodromyQuotient
  obtain ⟨⟨k, δ⟩, dvd⟩ : ∃ j, ∀ i, ψ (c j) ∣ ψ (c i) := PadicInt.exists_forall_dvd _
  set ε := ψ (c (k, δ))
  suffices n ∣ 2 ^ m * ε from fun i ↦ this.trans (mul_dvd_mul_left _ (dvd i))
  by_contra not_dvd
  have ne : ε ≠ 0 := fun zero ↦ by simp [zero] at not_dvd
  have deep : 2 ^ m * ε ∣ n := (ValuationRing.dvd_total ..).resolve_left not_dvd
  -- For a small `D`, if a multiple of `z` lies in the monodromy lattice, so does `D z`. By
  -- Skolem's method it is rare that `2 ^ m ε` divides `D ψ (c (k, γ))`.
  obtain ⟨a, -, D, ⟨D_pos, D_le⟩, generated⟩ := small
  have saturated (z) (q : ℕ) (ne : q ≠ 0) (mem : q • z ∈ 𝔡.monodromyLattice L.φ) :
      D • z ∈ 𝔡.monodromyLattice L.φ := Submodule.span_le.2 (sep_subset ..) (generated z q ne mem)
  have rare : IsSparse (σ s) fun γ ↦ 2 ^ m * ε ∣ D * ψ (c (k, γ)) :=
    L.isSparse_two_pow_mul_dvd (fun g ↦ ⟨_, _, 𝔡.monodromyQuotient_mul k g⟩) ne card D_pos
      D_le large
  -- If `γ` acts as conjugation, `c (k, γ)` differs from a Galois member by some `2 ^ m u`.
  refine often (rare.mono fun γ acts ↦ ?_)
  obtain ⟨_, ⟨j, rfl⟩, alike, τ, conjugate⟩ := acts k
  obtain ⟨w, hw : _ = 1 + 2 ^ m • w⟩ := map_zmod_eq_one_iff.1 (level _ alike)
  let u := c (k, γ) * w
  have eq : c j - c (k, γ) = 2 ^ m • u := by
    simpa [u, c, ← map_mul, mul_add, sub_eq_iff_eq_add', -nsmul_eq_mul] using
      congr(c (k, γ) * $hw)
  -- This lies in the monodromy lattice, so `D u` does too, and `ε` divides `ψ` there.
  have lattice : 𝔡.monodromyLattice L.φ ≤ .comap ψ ((Ideal.span {ε}).restrictScalars ℤ) :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ Ideal.mem_span_singleton.2 (dvd i))
  have member (i) : c i ∈ 𝔡.monodromyLattice L.φ := Submodule.subset_span ⟨i, rfl⟩
  have multiple_mem : 2 ^ m • u ∈ 𝔡.monodromyLattice L.φ := eq ▸ sub_mem (member _) (member _)
  have u_mem : D • u ∈ 𝔡.monodromyLattice L.φ := saturated u _ (NeZero.ne _) multiple_mem
  have u_dvd : ε ∣ ψ (D • u) := Ideal.mem_span_singleton.1 (lattice u_mem)
  -- So `2 ^ m ε` divides `2 ^ m ψ (D u)`, and it divides `ψ` at the Galois member.
  have galois : 2 ^ m * ε ∣ ψ (c j) := deep.trans (acting τ _ conjugate)
  calc 2 ^ m * ε
    _ ∣ D * ψ (c j) - 2 ^ m * ψ (D • u) :=
      dvd_sub (galois.mul_left D) (mul_dvd_mul_left _ u_dvd)
    _ = D * ψ (c (k, γ)) := by
      rw [eq_add_of_sub_eq eq, map_add, map_nsmul, map_nsmul]
      grind [nsmul_eq_mul]

end PairChart.FamilyThroughPair.Degeneration

end UniformizedModel
