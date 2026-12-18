import Lib.Automorphic.Series.Poincare

/-!
# Vector-valued automorphic forms

This file shows that a bounded holomorphic function on a hermitian symmetric domain that satisfies
the congruence below is close, on a compact set, to a vector-valued automorphic form of large
level. Here `D` is a Lie algebra `𝔤` on
`ℤⁿ`, and the domain consists of points `y ∈ 𝔤_ℝ`, each determined by the `i`-eigenspace `𝔭⁺_y` of
`ad y`. The forms take values in pairs `(F, T)`. The vector `T = (T₀, T₁, …)` consists of scalar
forms and serves as projective coordinates; these determine `y` only up to the group. The `n × n`
matrix `F`, on whose columns the group acts, serves to recover `y` itself. For this one asks that
`F ν ≡ -i T₀ y` modulo `𝔭⁺_y` for a fixed vector `ν`, as part of the definition
(`IsVectorValuedForm`); then `𝔭⁺_y` is the eigenspace of `ad (F ν / T₀)` for `1`.

The main result, `exists_vectorValuedForms_norm_sub_le`, approximates a bounded holomorphic `h` that
satisfies this congruence (a form for the trivial group) by a form of large level, its Poincaré
series. The term for `γ = 1` dominates, as the other elements of a group of large level move the
compact set far away. Bounds are terms `σ s` of a sequence in which each term is at least the square
of the one before (`GrowthScale`). `New.Shimura.ZilberPink.Counting.MovingForm` extends the
approximation along a cusp.

Reference: for the convergence of Poincaré series, Baily, Borel, Compactification of arithmetic
quotients of bounded symmetric domains, 1966, Theorem 5.4; cf. Borel, Introduction to automorphic
forms, 1966.
-/

open Complex Filter Matrix Module Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The algebra of pairs `(F, T)` of an `n × n` complex matrix and `1 + dim` complex numbers
`T = (T₀, (T₁, …))`, in which the vector-valued forms take their values. The columns of `F` are
vectors of `𝔤_ℂ`, on which automorphisms act; the entries of `T` are scalars, and serve as
homogeneous coordinates. -/
abbrev MatrixVectorPair := Matrix (Fin n) (Fin n) ℂ × ℂ × (Fin D.dim → ℂ)

/-- The slash action of weight `k` on functions with values in pairs:
`((F, T) ∣ g)(x) = j(g, x) ^ (-k) (g⁻¹ F(g x), T(g x))`. It is meaningful where `g x` lies in the
domain. -/
def vectorSlash (k : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ ((Fin n → ℝ) → D.MatrixVectorPair) where
  toFun f x := (D.automorphyFactor g x ^ k)⁻¹ • ((g⁻¹, 1) * f (D.translate g x))
  map_add' f f' := funext fun x ↦ by simp [mul_add]
  map_smul' a f := funext fun x ↦ by simp [smul_comm a]

/-- The space of the pairs `(F, T)` with `F ν ≡ -i T₀ y` modulo `𝔭⁺_y`, the `i`-eigenspace of
`ad y`. If `T₀ ≠ 0`, such a pair determines `y` among the points of the domain. -/
def congruentPairs (ν : Fin n → ℂ) (y : Fin n → ℝ) : Submodule ℂ D.MatrixVectorPair where
  carrier := {z | z.2.1 • hodgeCocharacter y - z.1 *ᵥ ν ∈ D.pPlus y}
  add_mem' hz hz' := by simpa [add_smul, add_mulVec, add_sub_add_comm] using add_mem hz.out hz'.out
  zero_mem' := by simp
  smul_mem' a _ hz := by simpa [mul_smul, smul_mulVec, smul_sub] using (D.pPlus y).smul_mem a hz

/-- A function `f = (F, T)` with values in pairs is a vector-valued form of weight `k` for `Γ` and
the vector `ν ∈ 𝔤_ℂ`. The values at `y` lie in the subspace `F ν ≡ -i T₀ y` modulo `𝔭⁺_y`, which
the slash action carries along. For the trivial group only growth and this congruence are asked. -/
structure IsVectorValuedForm (ν : Fin n → ℂ) (Γ : Subgroup D.aut) (k : ℕ)
    (f : (Fin n → ℝ) → D.MatrixVectorPair) : Prop where
  /-- Each coordinate is holomorphic and of polynomial growth on the domain. -/
  moderateGrowth (l : Dual ℂ D.MatrixVectorPair) : l ∘ f ∈ D.moderateGrowth
  /-- `F(y) ν` is congruent to `-i T₀(y) y` modulo `𝔭⁺_y`. -/
  congruent : ∀ y ∈ D.domain, f y ∈ D.congruentPairs ν y
  /-- The group fixes `f` under the slash action. -/
  invariant : ∀ γ ∈ Γ, EqOn (D.vectorSlash k (γ.1.1.map (↑)) f) f D.domain

/-- The complex vector space of the vector-valued forms of weight `k` for `Γ` and `ν`. -/
def vectorValuedForms (ν : Fin n → ℂ) (Γ : Subgroup D.aut) (k : ℕ) :
    Submodule ℂ ((Fin n → ℝ) → D.MatrixVectorPair) where
  carrier := {f | D.IsVectorValuedForm ν Γ k f}
  add_mem' hf hf' :=
    { moderateGrowth l := by
        simpa [Function.comp_def] using! add_mem (hf.moderateGrowth l) (hf'.moderateGrowth l)
      congruent y hy := add_mem (hf.congruent y hy) (hf'.congruent y hy)
      invariant γ hγ y hy := by simp [hf.invariant γ hγ hy, hf'.invariant γ hγ hy] }
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  smul_mem' a _ hf :=
    { moderateGrowth l := by simpa [Function.comp_def] using! hf.moderateGrowth (a • l)
      congruent y hy := Submodule.smul_mem _ a (hf.congruent y hy)
      invariant γ hγ y hy := by simp [hf.invariant γ hγ hy] }

variable {D} {Γ Λ : Subgroup D.aut} {k M s : ℕ} {g g' : Matrix (Fin n) (Fin n) ℂ}
  {f f' h : (Fin n → ℝ) → D.MatrixVectorPair} {x y : Fin n → ℝ} {σ : GrowthScale} {ν : Fin n → ℂ}

namespace IsTranslate

variable (translate : D.IsTranslate g x y)
include translate

theorem vectorSlash_eq : D.vectorSlash k g f x =
    (D.automorphyFactor g x ^ k)⁻¹ • ((g⁻¹, 1) * f y) :=
  translate.translate_eq ▸ rfl

/-- Let `y = g x`. The value of `f ∣ g` at `x`, multiplied by `(g, 1)`, is `j(g, x) ^ (-k) f(y)`. -/
theorem mul_vectorSlash (unit : IsUnit g) :
    (g, 1) * D.vectorSlash k g f x = (D.automorphyFactor g x ^ k)⁻¹ • f y := by
  have := unit.invertible
  simp [translate.vectorSlash_eq, ← mul_assoc, Prod.mk_one_one]

/-- Slashing by `g' * g` is slashing by `g'` and then by `g`, at a point `x` that `g` maps into the
domain. -/
theorem vectorSlash_mul :
    D.vectorSlash k (g' * g) f x = D.vectorSlash k g (D.vectorSlash k g' f) x := by
  rw [translate.vectorSlash_eq]
  simp [vectorSlash, translate.translate_mul, translate.automorphyFactor_mul,
    Matrix.mul_inv_rev, mul_pow, mul_smul, ← mul_assoc]

/-- The slash of a form for `Γ` by `g` depends only on the coset `Γ g`. -/
theorem vectorSlash_mul_of_mem (hf : f ∈ D.vectorValuedForms ν Γ k) {γ} (hγ : γ ∈ Γ) :
    D.vectorSlash k (γ.1.1.map (↑) * g) f x = D.vectorSlash k g f x := by
  rw [translate.vectorSlash_mul, translate.vectorSlash_eq, translate.vectorSlash_eq,
    hf.invariant γ hγ translate.1]

/-- Let `y = g x`. If `A ≥ 1` bounds the norm of `g⁻¹` and the automorphy factor has
`|j(g, x)| ≥ 1 / C`, then in weight `k` the norm of `(f ∣ g)(x)` is at most `C ^ k A ‖f y‖`. -/
theorem norm_vectorSlash_le {A C : ℝ} (one_le : 1 ≤ A) (le : ‖g⁻¹‖ ≤ A)
    (factor : 1 ≤ C * ‖D.automorphyFactor g x‖) :
    ‖D.vectorSlash k g f x‖ ≤ C ^ k * (A * ‖f y‖) := by
  -- In `(f ∣ g)(x) = j ^ (-k) (g⁻¹, 1) f(y)` bound the two factors in front of `f(y)`.
  have pair : ‖((g⁻¹, 1) : D.MatrixVectorPair)‖ ≤ A := by simp [Prod.norm_def, le, one_le]
  have inverse : ‖D.automorphyFactor g x‖⁻¹ ≤ C :=
    (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 translate.automorphyFactor_ne_zero)).2 factor
  calc _ = ‖D.automorphyFactor g x‖⁻¹ ^ k * ‖(g⁻¹, 1) * f y‖ := by
        simp [translate.vectorSlash_eq, norm_smul]
    _ ≤ C ^ k * (A * ‖f y‖) := by grw [norm_mul_le, pair, inverse]

end IsTranslate

theorem vectorSlash_one (hx : x ∈ D.domain) : D.vectorSlash k 1 f x = f x := by
  simp [(isTranslate_one hx).vectorSlash_eq, automorphyFactor_one hx, Prod.mk_one_one]

section Real

variable {u : Matrix (Fin n) (Fin n) ℝ} (hu : D.IsRealAut u)
include hu

/-- If `f` is a vector-valued form for `Γ`, and the real automorphism `u` satisfies `u Λ u⁻¹ ⊆ Γ`,
then `f ∣ u` is a vector-valued form of the same weight for `Λ`. -/
theorem IsRealAut.vectorSlash_mem_vectorValuedForms (hf : f ∈ D.vectorValuedForms ν Γ k)
    (conj : ∀ δ ∈ Λ, ∃ γ ∈ Γ, u * D.realMatrix δ = D.realMatrix γ * u) :
    D.vectorSlash k (u.map ofReal) f ∈ D.vectorValuedForms ν Λ k where
  moderateGrowth l := by
    -- A coordinate of `f ∣ u` is the scalar slash of another coordinate of `f`.
    refine mem_moderateGrowth_of_eqOn (slash_mem_moderateGrowth (k := k)
      (hf.moderateGrowth (l ∘ₗ .mulLeft ℂ ((u.map ofReal)⁻¹, 1))) hu) fun y hy ↦ ?_
    simp [(hu.isTranslate hy).vectorSlash_eq, slash, div_eq_inv_mul]
  congruent y hy := by
    -- Let `f (u y) = (F, T)`. Then `-i T₀ u y - F ν` is `u ξ` for some `ξ ∈ 𝔭⁺_y`. Apply `u⁻¹`.
    have translate := hu.isTranslate hy
    have : Invertible (u.map ofReal) := (hu.isUnit.map ofRealHom.mapMatrix).invertible
    obtain ⟨ξ, hξ, eq⟩ := translate.2.le (hf.congruent _ translate.1)
    have back : ξ =
        (f (u *ᵥ y)).2.1 • hodgeCocharacter y - ((u.map ofReal)⁻¹ * (f (u *ᵥ y)).1) *ᵥ ν := by
      simpa [LieLattice.hodgeCocharacter_mulVec, mulVec_sub, mulVec_smul] using
        congr((u.map ofReal)⁻¹ *ᵥ $eq)
    -- The value of `f ∣ u` at `y` is a multiple of `(u⁻¹ F, T)`.
    rw [translate.vectorSlash_eq]
    exact Submodule.smul_mem _ _ (by simpa [congruentPairs, ← back])
  invariant δ hδ y hy := by
    obtain ⟨γ, hγ, real⟩ := conj δ hδ
    have eq : u.map ofReal * δ.1.1.map (↑) = γ.1.1.map (↑) * u.map ofReal := by
      simpa using! congr(ofRealHom.mapMatrix $real)
    rw [← (isTranslate_act δ hy).vectorSlash_mul, eq,
      (hu.isTranslate hy).vectorSlash_mul_of_mem hf hγ]

/-- The inverse of a real automorphism `u` is bounded in terms of any point `y` and its image, if
`σ s` bounds the structure constants. -/
theorem IsRealAut.norm_inv_le (size : D.toLieLattice.SizeIn σ s) (hy : y ∈ D.domain) :
    ‖(u.map ofReal)⁻¹‖ ≤ σ (s + 15) * ((1 + ‖u *ᵥ y‖) * (1 + ‖y‖)) := by
  -- The real automorphism `u⁻¹` takes `u y` to `y`, which bounds its entries.
  have entries (i j) : ‖(u.map ofReal)⁻¹ i j‖ ≤ σ (s + 9) * ((1 + ‖u *ᵥ y‖) * (1 + ‖y‖)) := by
    rw [show u.map ofReal = u.map ofRealHom from rfl, ← map_nonsing_inv]
    simpa [hu.inv_mul_cancel] using hu.inv.abs_apply_le size (hu.mapsTo hy) i j
  grw [linfty_opNorm_le_card_mul (by positivity) entries, Fintype.card_fin, ← mul_assoc]
  gcongr
  small [size.rank_le]

end Real

/-! ### Poincaré series -/

variable (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
  (bounded : ∀ y ∈ D.domain, ‖h y‖ ≤ σ s) (hk : k = 4 * n ^ 2 + 2)
include size base bounded hk

/-- **The tails of the Poincaré series of `h`.** The terms that move the point to a norm of about
`ω` or more contribute `O(1 / ω)`.

Let the term `σ s` of a fast growing sequence (`GrowthScale`) bound `h`, the structure constants and
the base point, and let `σ.dim s` bound the rank `n`. Let `u` be a real automorphism, and let `S` be
a finite set of integral automorphisms `γ` with `1 + ‖γ u y‖ ≥ ω`. In the weight `k = 4 n² + 2` the
sum of the `‖(h ∣ γ u)(y)‖` over `S` is at most `σ (s + 28) (1 + ‖y‖) ^ (n k + 1) / ω`; the offset
`28` is merely large enough. This gives both the convergence of the series and the smallness of its
tail. -/
theorem IsRealAut.sum_norm_vectorSlash_le {u : Matrix (Fin n) (Fin n) ℝ} (hu : D.IsRealAut u)
    (hy : y ∈ D.domain) {S : Finset Γ} {ω : ℝ} (pos : 0 < ω)
    (far : ∀ γ ∈ S, ω ≤ 1 + ‖γ.1 • (u *ᵥ y)‖) :
    ∑ γ ∈ S, ‖D.vectorSlash k (γ.1.1.1.map (↑) * u.map ofReal) h y‖ ≤
      σ (s + 28) * (1 + ‖y‖) ^ (n * k + 1) / ω := by
  -- The term of `g = γ u` is `O(‖g⁻¹‖ √K(g y) ^ k)`. Both `‖g⁻¹‖` and `ω` are `O(1 + ‖g y‖)`, so
  -- `ω` times the term is at most the Petersson norm at `g y` of a function `F` of growth `q = 2`.
  -- This fixes the weight in the convergence estimate.
  let A := (σ (s + 20) * (1 + ‖y‖) ^ n) ^ k * (σ (s + 15) * (1 + ‖y‖) * σ s)
  let F (x : Fin n → ℝ) := A * (1 + ‖x‖) ^ 2
  have term {g} (hg : D.IsRealAut g) (far : ω ≤ 1 + ‖g *ᵥ y‖) :
      ‖D.vectorSlash k (g.map ofReal) h y‖ * ω ≤ D.peterssonNorm k F (g *ᵥ y) := by
    -- The product `√K(g y) |j(g, y)| = √K(y)` is bounded below, which bounds `j(g, y) ^ (-k)` by a
    -- multiple of `√K(g y) ^ k`. Insert this and the bounds for `ω`, `g⁻¹` and `h`.
    have metric := one_le_mul_kernelMetric size base hy
    rw [← hg.kernelMetric_mul_norm_automorphyFactor hy, ← mul_assoc] at metric
    grw [far, (hg.isTranslate hy).norm_vectorSlash_le
      (by bound [σ.one_le_cast (s + 15)]) (hg.norm_inv_le size hy) metric, bounded _ (hg.mapsTo hy),
      peterssonNorm, ← Real.le_norm_self]
    exact le_of_eq (by ring)
  rw [le_div_iff₀ pos, Finset.sum_mul]
  calc _ ≤ ∑ γ ∈ S, D.peterssonNorm k F (γ.1 • (u *ᵥ y)) := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have le_term := term ((isRealAut_coe γ.1).mul hu)
        rw [map_ofReal_mul, ← mulVec_mulVec] at le_term
        exact le_term (far γ hγ)
    _ ≤ A * σ (s + 20) ^ k * σ (s + 26) :=
        sum_peterssonNorm_le_of_norm_le size base (by omega)
          (fun x _ ↦ (Real.norm_of_nonneg (by positivity)).le) (hu.mapsTo hy) S
    _ = σ (s + 15) * σ s * σ (s + 26) * σ (s + 20) ^ (2 * k) * (1 + ‖y‖) ^ (n * k + 1) := by
        simp only [A, mul_pow]
        ring
    _ ≤ _ := by
        -- The weight is quadratic in the rank, which is at most `σ s`.
        gcongr
        simp only [hk, sq n, pow_add, pow_mul]
        small [size.rank_le]

omit base bounded hk in
/-- Let `σ s` bound the structure constants, and `σ.dim s` the rank. If `M ≥ σ (s + 60)`, an element
`γ ≠ 1` of the principal congruence subgroup of level `M` moves each point `y` of the domain of norm
at most `σ s` so far that `1 + ‖γ y‖ ≥ σ (s + 35)`. -/
theorem le_one_add_norm_act (deep : σ (s + 60) ≤ M) {γ : D.congruenceSubgroup M} (ne : γ ≠ 1)
    (hy : y ∈ D.domainNormLE (σ s)) : (σ (s + 35) : ℝ) ≤ 1 + ‖γ.1 • y‖ := by
  by_contra! lt
  have near : D.HodgeNormsComparable (σ (s + 40)) y (γ.1 • y) :=
    (hodgeNormsComparable_mul_one_add_norm size hy.1 (act_mem_domain γ.1 hy.1)).mono
      (by grw [lt]; small [hy.2])
  exact ne (Subtype.ext
    ((isShortBasis_one_of_mem_domainNormLE size hy).eq_one_of_hodgeNormsComparable
    γ.2 near (mod_cast le_trans (by small) deep)))

/-- **Approximation by automorphic forms of large level.** Let `B = σ s`, a term of a fast growing
sequence, bound the structure constants, the base point and a form `h` for the trivial group and the
vector `ν`, and let `σ.dim s` bound the rank `n`. Let `M` be at least the later term `σ (s + 60)`.
Then some form `f` of weight `k = 4 n² + 2` and level `M`, for the same `ν`, has
`‖f y - h y‖ ≤ 1 / B` at the points of the domain with `‖y‖ ≤ B`. At these points its slashes by all
real automorphisms are at most `σ (s + 30)`. The offsets `30` and `60` are crude. -/
theorem exists_vectorValuedForms_norm_sub_le (hh : h ∈ D.vectorValuedForms ν ⊥ k)
    (deep : σ (s + 60) ≤ M) : ∃ f ∈ D.vectorValuedForms ν (D.congruenceSubgroup M) k,
    ∀ y ∈ D.domainNormLE (σ s), ‖f y - h y‖ ≤ (σ s : ℝ)⁻¹ ∧
      ∀ u, D.IsRealAut u → ‖D.vectorSlash k (u.map ofReal) f y‖ ≤ σ (s + 30) := by
  -- The sum `f` of the translates `T γ` converges normally, and can be translated term by term.
  classical
  let T (γ : D.congruenceSubgroup M) := D.vectorSlash k (γ.1.1.1.map (↑)) h
  let f (y) := ∑' γ, T γ y
  have term (γ) : T γ ∈ D.vectorValuedForms ν ⊥ k :=
    (isRealAut_coe γ.1).vectorSlash_mem_vectorValuedForms hh (by simp)
  let B (y : Fin n → ℝ) := σ (s + 28) * (1 + ‖y‖) ^ (n * k + 1)
  have B_le {y} (hy : y ∈ D.domainNormLE (σ s)) : B y ≤ σ (s + 30) := by
    simp only [B, hk, sq n, pow_add, pow_mul]
    small [hy.2, size.rank_le]
  have tail {y} (hy : y ∈ D.domain) {S ω} (pos : 0 < ω) (far : ∀ γ ∈ S, ω ≤ 1 + ‖γ.1 • y‖) :
      ∑ γ ∈ S, ‖T γ y‖ ≤ B y / ω := by
    simpa using isRealAut_one.sum_norm_vectorSlash_le size base bounded hk hy pos
      (by simpa using far)
  have sum {y} (hy : y ∈ D.domain) : HasSum (T · y) (f y) :=
    (summable_of_sum_le (fun _ ↦ norm_nonneg _) fun _ ↦ tail hy one_pos (by simp)).of_norm.hasSum
  have slash {g y y'} (translate : D.IsTranslate g y y') :
      HasSum (fun γ : D.congruenceSubgroup M ↦
        D.vectorSlash k (γ.1.1.1.map (↑) * g) h y) (D.vectorSlash k g f y) := by
    simpa only [T, translate.vectorSlash_mul, translate.vectorSlash_eq] using
      ((sum translate.1).mul_left _).const_smul _
  refine ⟨f, ⟨fun l ↦ ?moderate, fun y hy ↦ ?congruent, fun δ hδ y hy ↦ ?invariant⟩,
    fun y hy ↦ ⟨?near, fun u hu ↦ ?translates⟩⟩
  case moderate =>
    obtain ⟨C, pos, l_le : ∀ z, ‖l z‖ ≤ C * ‖z‖⟩ := l.toContinuousLinearMap.bound
    have growth : (fun y ↦ ∑' γ, l (T γ y)) ∈ D.growthLE (n * k + 1) :=
      tsum_mem_growthLE (C := C * σ (s + 28))
        (fun γ ↦ ((term γ).moderateGrowth l).1) fun y hy S ↦ by
        grw [l_le, ← Finset.mul_sum, tail hy one_pos (by simp), div_one, mul_assoc]
    exact mem_moderateGrowth_of_eqOn (mem_moderateGrowth_of_mem_growthLE growth) fun y hy ↦
      ((sum hy).mapL l.toContinuousLinearMap).tsum_eq.symm
  case congruent =>
    -- The values of the terms at `y` lie in a subspace of finite dimension, which is closed.
    exact tsum_mem (Submodule.isClosed_of_finiteDimensional _) fun γ ↦ (term γ).congruent y hy
  case invariant =>
    -- The translation by `δ` permutes the terms.
    refine (slash (isTranslate_act δ hy)).unique ?_
    simpa [Function.comp_def, T, map_mul_intCast] using
      (Equiv.mulRight ⟨δ, hδ⟩).hasSum_iff.2 (sum hy)
  case near =>
    -- The term of `γ = 1` is `h y`, and the other points `γ y` are far away.
    calc _ = ‖∑' γ, T γ y - ∑ γ ∈ {1}, T γ y‖ := by simp [f, T, vectorSlash_one hy.1]
      _ ≤ B y / σ (s + 35) := norm_tsum_sub_sum_le _ fun S hS ↦ tail hy.1 (σ.cast_pos _) fun γ hγ ↦
          le_one_add_norm_act size deep (by simpa using hS γ hγ) hy
      _ ≤ σ (s + 30) * (σ (s + 35) : ℝ)⁻¹ := by grw [B_le hy, div_eq_mul_inv]
      _ ≤ (σ s : ℝ)⁻¹ := σ.mul_inv_le_inv (by small)
  case translates =>
    refine le_of_tendsto' (slash (hu.isTranslate hy.1)).norm fun S ↦ ?_
    grw [norm_sum_le, hu.sum_norm_vectorSlash_le size base bounded hk hy.1 one_pos
      (by simp), div_one,
      ← B_le hy]

end HermitianDatum
