import Lib.Elimination.Variety.GenericSection
import Lib.Khovanskii.LimitSet
import New.Shimura.ZilberPink.Counting.SubspaceApproximation

/-!
# Integral points on a set of small dimension lie on a variety of that dimension

This file is the Bombieri–Pila step of the point count for Zilber–Pink; `SemiRational` iterates it.
Let `A` be a subset of a real vector space. A *tame set* is a polynomial image of a zero set `g = 0`
in a Khovanskii chain. In place of definability of `A`, take finitely many points that form a
*tame limit* in `A` of degree `d` (`IsTameLimit`, with an example in `TameMap`): they are covered
by `d` tame sets of degree `d` that avoid a given compact set outside `A`. Near the points let the
fibres in `A` of a linear map `π` to `ℝ ^ m` be countable; this stands for `dim A ≤ m`.
Main result (`IsTameLimit.exists_isShare_zerosDimLE`): if some linear coordinates are integers of
size at most `T`, then for a proportion `(d log T) ^ (-O(1))` of the points they lie on an algebraic
set of dimension at most `m` (`ZerosDimLE`) with equations of degree `(d log T) ^ O(1)`.

1. As the fibres are countable, most small spheres about the points in their fibres miss `A`; for a
   curve in the plane and `π (x, y) = x` a sphere is a pair of points above and below. Take a tame
   set `g = 0`, `g ≥ 0`, that misses them and holds many of the points. For `q` a general quadratic
   and `k` large, `k g + q` has a local minimum on the fibre inside the sphere about each of these.
   These critical points fill a manifold of dimension `m`.
2. By `SubspaceApproximation`, the vectors of monomials in `m + 1` of the coordinates lie near a
   subspace whose dimension is at most half the number of monomials.
3. Siegel's lemma gives a small integral linear form that is below `1` on these integral vectors, so
   zero. One such hypersurface for each `m + 1` coordinates gives dimension at most `m`.

Reference: Binyamini, Novikov, Zak, Wilkie's conjecture for Pfaffian structures, 2022, Prop. 23 and
Thm 2 (restricted Pfaffian, sharp derivatives); Binyamini, Carmon, Novikov 2026, Thms B, C.
-/

open Set Function Module Filter Topology

namespace Khovanskii

-- The standing hypotheses. In the growth scale `σ` (see `ControlledArea`) each step allows a power.
-- The terms `σ.dim` bound dimensions and the format, the number of variables of the tame sets; by
-- `hσ` one step absorbs `2 ^ ·` on these. The hypothesis `countable` says that all but countably
-- many points of the fibre of the linear map `π` near `pt a` lie outside `A`.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : GrowthScale} {s m : ℕ} {A : Set E} {α : Type} {P : Finset α} {pt : α → E}
  (hσ : σ.DimAbsorbs (2 ^ ·)) (dim : m ≤ σ.dim s)
  (π : E →ₗ[ℝ] Fin m → ℝ) (nonempty : P.Nonempty)
  (countable : ∀ a ∈ P, ∀ᶠ z in 𝓝 (pt a) ⊓ cocountable, π z = π (pt a) → z ∉ A)

include hσ dim nonempty countable

/-- **Values of a polynomial map lie near a small subspace.** On a set of dimension `m`, many values
of a bounded polynomial map are as close to one subspace as if the map were a Taylor polynomial of
order `κ` in `m` variables. Precisely, let the points `pt a`, `a ∈ P`, form a tame limit in
`A` (`IsTameLimit`, the substitute for a definable set) of degree `σ s` in at most `σ.dim s`
variables; here `σ` is a fast growing sequence of bounds. Near each point let its fibre in `A` under
the linear map `π : E → ℝ ^ m`, `m ≤ σ.dim s`, be countable. Let `F` be a polynomial map with
`‖F‖ < U` at the points, and let `σ s` bound its degree, its number of coordinates and `κ`. Then at
a proportion `1 / σ (s + 21)` of the points the values of `F` are within `O(1) ^ m U / 2 ^ κ` of one
subspace of dimension at most `(κ + 1) ^ m`. The constant `4 ^ 17` comes from Taylor's formula. -/
theorem IsTameLimit.exists_nearSubspace (tame : IsTameLimit (σ s) (σ.dim s) (pt '' P) A)
    {μ : Type} [Fintype μ] {κ : ℕ} {U : ℝ} {F : E → μ → ℝ} (hF : IsPoly ∅ (σ s) F)
    (card : Fintype.card μ ≤ σ s) (hκ : κ ≤ σ s) (bounded : ∀ a ∈ P, ‖F (pt a)‖ < U) :
    ∃ P', IsShare (σ (s + 21)) P' P ∧
      NearSubspace ((κ + 1) ^ m) (2 * ((4 ^ 17) ^ m * (U / 2 ^ κ))) (F ∘ pt) P' := by
  -- Move the points onto a tame manifold, by so little that `F` moves by less than the error.
  have continuous := hF.continuous
  have hU : 0 < U := (norm_nonneg _).trans_lt (bounded _ nonempty.choose_spec)
  set ε : ℝ := (4 ^ 17) ^ m * (U / 2 ^ κ)
  have stable (a) (ha : a ∈ P) : ∀ᶠ q in 𝓝 (pt a), ‖F q‖ < U ∧ dist (F q) (F (pt a)) < ε :=
    ((continuous.norm.tendsto _).eventually_lt_const (bounded a ha)).and
      (Metric.tendsto_nhds.1 (continuous.tendsto _) ε (by positivity))
  -- On a share `P₁` of the points there are regular solutions `z a` of a system `H = 0` in a
  -- chain `𝒢` on `E' × ℝ ^ m` whose images `φ (z a)` are that near to `pt a`. The pair `(φ, H)` has
  -- degree `σ (s + 2)`, and `dim E' ≤ σ.dim s`.
  obtain ⟨E', _, _, _, 𝒢, φ, H, P₁, dim', chain, poly_pair, share₁, exists_point⟩ :=
    tame.exists_regular_solutions_of_countable π nonempty stable countable
  -- Here `regular` says that `z a` is a regular solution of `(H z, z.2) = (0, π (pt a))`, and
  -- `near` is the conclusion of `stable` at `φ (z a)`.
  choose! z regular near using exists_point
  -- So the values of `F ∘ φ` are within `ε` of a subspace `L`. This costs a number of steps
  -- proportional to the dimensions, which are at most `t`. So count in a finer scale `τ`, with many
  -- terms between two terms of `σ`.
  obtain ⟨τ, le_τ, τ_le : ∀ r ≤ σ.dim (s + 10), τ r ≤ σ (s + 20)⟩ :=
    hσ.exists_growthScale_between_levels (s + 10)
  let t := σ.dim (s + 1)
  have lift {b} (le : b ≤ σ (s + 10)) : b ≤ τ t := le.trans (le_τ t)
  have poly_F : IsPoly 𝒢 (τ t) (F ∘ φ) := (hF.comp_of_empty poly_pair.fst).mono (lift (by small))
  have finrank_le : finrank ℝ (E' × (Fin m → ℝ)) ≤ t := by
    simp only [finrank_prod, finrank_fin_fun]
    small
  obtain ⟨P', share, L, dim_L, approx⟩ : ∃ P', IsShare (τ (2 * t + 100 * m)) P' P₁ ∧
      NearSubspace ((κ + 1) ^ m) ε ((F ∘ φ) ∘ z) P' :=
    (chain.mono (lift (by small)) (by small)).exists_nearSubspace (by small)
      (poly_pair.snd.mono (lift (by small))) poly_F (share₁.nonempty nonempty) hU
      (card := lift (by small)) (hκ := lift (by small)) (.snd ..) regular
      fun a ha => (near a ha).1.le
  replace share : IsShare (σ (s + 20)) P' P₁ := share.mono (τ_le _ (by small))
  -- Moving the points back costs another `ε`.
  refine ⟨P', (share.trans share₁).mono (by small), L, dim_L, fun a ha => ?_⟩
  obtain ⟨u, in_L, close⟩ := approx a ha
  have moved : ‖F (pt a) - F (φ (z a))‖ < ε := by
    simpa only [dist_eq_norm'] using (near a (share.subset ha)).2
  refine ⟨u, in_L, ?_⟩
  linarith! [norm_sub_le_norm_sub_add_norm_sub (F (pt a)) (F (φ (z a))) u]

/-- **Bombieri–Pila–Wilkie hypersurfaces.** A proportion `(d log T) ^ (-O(1))` of the integral
points of size `T` on a set of degree `d` and dimension `m` lies on an algebraic set of dimension
`m` and degree `(d log T) ^ O(1)`. Precisely, let the points `pt a`, `a ∈ P`, form a tame limit in
`A` (`IsTameLimit`) of degree `d = σ (s + 14)` in at most `σ.dim (s + 14)` variables, and let the
fibres in `A` of the linear map `π : E → ℝ ^ m`, `m ≤ σ.dim s`, be countable near them. Let at most
`σ.dim s` linear coordinates `x` take at them integral values `w a` of absolute value at most
`T = 2 ^ σ s`. Then for a proportion `1 / σ (s + 35)` of the points the common equations of the
`w a` of degree at most `σ (s + 12)` define a set of dimension at most `m`. This degree is below
`d`, so that the theorem can be applied again on that set. -/
theorem IsTameLimit.exists_isShare_zerosDimLE
    (tame : IsTameLimit (σ (s + 14)) (σ.dim (s + 14)) (pt '' P) A) {Λ : Type} [Fintype Λ]
    (x : E →ₗ[ℝ] Λ → ℝ) (card : Fintype.card Λ ≤ σ.dim s) {w : α → Λ → ℤ}
    (integral : ∀ a, x (pt a) = Int.cast ∘ w a) (bounded : ∀ a ∈ P, ‖w a‖ ≤ 2 ^ σ s) :
    ∃ P', IsShare (σ (s + 35)) P' P ∧ MvPolynomial.ZerosDimLE (.span {G : MvPolynomial Λ ℝ |
      G.totalDegree ≤ σ (s + 12) ∧ ∀ a ∈ P', G.eval (x (pt a)) = 0}) m := by
  -- Put `e = 39 (m + 1) σ s`. Take the `k ^ (m + 1)` monomials of degree below `k = 2 (e + 1) ^ m`
  -- in each of `m + 1` variables, and expansions of order `κ = e k`. Then the dimension
  -- `(κ + 1) ^ m` of the subspace is at most half their number. The monomials have degree at most
  -- `n = (m + 1) k` and size `U = 2 ^ (σ s n)`, and `2 ^ κ = U ^ 39` makes the error small.
  let e := 39 * (σ s * (m + 1))
  let k := 2 * (e + 1) ^ m
  have : NeZero k := ⟨by positivity⟩
  have half : 2 * (e * k + 1) ^ m ≤ k ^ (m + 1) :=
    calc _ ≤ 2 * (e * k + k) ^ m := by gcongr; exact NeZero.one_le
      _ = k ^ (m + 1) := by rw [← add_one_mul, mul_pow, ← mul_assoc, pow_succ']
  have e_le : e ≤ σ (s + 8) := by small
  have k_le : k ≤ σ (s + 10) := by small
  let n := (m + 1) * k
  have degree_le : n ≤ σ (s + 12) := by small
  let U : ℝ := (2 ^ σ s) ^ n
  let ε := 2 * ((4 ^ 17) ^ m * (U / 2 ^ (e * k)))
  -- The exponent is `39 = 34 + 3 + 2`: the expansion, the number of monomials, and their size.
  have error_lt : ε * ((k ^ (m + 1)) ^ 3 * U) < 1 :=
    calc _ < ε * (((2 ^ k) ^ (m + 1)) ^ 3 * U) := by
          gcongr
          exact mod_cast k.lt_two_pow_self
      _ = 2 ^ (1 + 34 * m + 3 * n + 2 * (σ s * n)) / 2 ^ (39 * (σ s * n)) := by
          simp only [ε, U, n, e, show (4 ^ 17 : ℝ) = 2 ^ 34 by norm_num, ← pow_mul]
          ring
      _ ≤ 1 := by
          refine div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two ?_) (by positivity)
          linarith [show m + 1 ≤ n from Nat.le_mul_of_pos_right _ (NeZero.pos k),
            Nat.le_mul_of_pos_left n (σ.one_le s)]
  -- Let `F` list the monomials in all tuples `j` of `m + 1` coordinates. They are below `U` at the
  -- points, so on a share they are within `ε` of a subspace of dimension `(κ + 1) ^ m`.
  let F (z) (l : (Fin (m + 1) → Λ) × _) := monomials k (x z ∘ l.1) l.2
  have poly_F : IsPoly ∅ n F := isPolyIn_pi_iff.2 fun (j, β) => by
    simpa using! IsPolyIn.prod (I := .univ) fun i _ =>
      ((isPolyIn_pi_iff.1 (isPoly_linear x) (j i)).pow (β i)).mono (e := k) (by simp)
  have value (a j β) : F (pt a) (j, β) = monomials k (w a ∘ j) β := by
    simp [F, monomials, integral]
  have hT : (1 : ℝ) < 2 ^ σ s := one_lt_pow₀ one_lt_two (by grind [σ.one_le s])
  replace bounded (j : Fin (m + 1) → Λ) (a) (ha : a ∈ P) : ‖w a ∘ j‖ ≤ 2 ^ σ s :=
    (pi_norm_comp_le _ j).trans (bounded a ha)
  have below (a) (ha : a ∈ P) : ‖F (pt a)‖ < U := by
    refine (pi_norm_lt_iff (by positivity)).2 fun (j, β) => ?_
    simpa only [value, Int.norm_cast_real] using norm_monomials_lt (bounded j a ha) hT β
  obtain ⟨P', share, near⟩ : ∃ P', IsShare (σ (s + 35)) P' P ∧
      NearSubspace ((e * k + 1) ^ m) ε (F ∘ pt) P' :=
    tame.exists_nearSubspace hσ (by small) π nonempty countable (poly_F.mono (by small))
      (card := by small) (hκ := by small) below
  -- By the box principle any `m + 1` coordinates `j` have a relation of degree at most `n`.
  refine ⟨P', share, MvPolynomial.zerosDimLE_of_rename_mem fun j => ?_⟩
  have near_j :
      NearSubspace ((e * k + 1) ^ m) ε (fun a => Int.cast ∘ monomials k (w a ∘ j)) P' := by
    simpa only [comp_def, value] using near.comp (Prod.mk j)
  obtain ⟨G, ne, degree, root⟩ :=
    near_j.exists_eval_eq_zero half hT (bounded j · <| share.subset ·) error_lt
  refine ⟨G, ne, Ideal.subset_span ⟨?_, ?_⟩⟩
  · grw [G.totalDegree_rename_le, degree, ← degree_le]
  · simpa only [MvPolynomial.eval_rename, integral] using! root

end Khovanskii
