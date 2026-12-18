import Lib.Complex.Holomorphic.ZeroSet
import Lib.CommAlg.Submodule.DegreeFiltration
import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Tactic
import Lib.Khovanskii.Poly
import Lib.Khovanskii.Regular

/-!
# Bézout's bound from the Hilbert function

A Khovanskii chain is a family of real functions, closed under differentiation up to polynomials, in
which systems of degree `d` have a number of regular solutions polynomial in `d`
(`IsKhovanskiiChain`). A solution is regular if the derivative of the system is invertible there.
This file gives the first examples: the families in `n` variables, closed under differentiation in
this sense (`IsNoetherianChain`), whose polynomials of degree `d` in the members and the coordinates
span only `O(d ^ n)` dimensions, such as the empty family (`isKhovanskiiChain_of_rank_le`); this is
a crude form of Bézout's bound. By a count of dimensions each coordinate satisfies an algebraic
equation of bounded degree over the components of the system (Perron), so the fibres off a
hypersurface are finite of bounded size. Regular solutions persist when the value moves a little, so
the bound holds for them in every fibre. The file also shows that Khovanskii chains are stable under
adding variables. `Lib.Khovanskii.Algebraic` applies the bound, `Lib.Khovanskii.Rolle` gives the
argument by which chains are enlarged, and `Lib.Khovanskii.TameImage` studies the sets they define.

Reference: Gabrielov, Vorobjov, Complexity of computations with Pfaffian and Noetherian functions,
2004, Theorem 3.1 with r = 0.
-/

open Set Filter Module MvPolynomial Topology
open Function hiding eval

namespace Khovanskii

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {𝒢 : FunctionFamily E} {σ : GrowthScale} {α α' c c' d t : ℕ} {H : E → V}

/-- The degree and the format of a Khovanskii chain can be increased. -/
theorem IsKhovanskiiChain.mono (h : IsKhovanskiiChain 𝒢 α c) (degree : α ≤ α') (format : c ≤ c') :
    IsKhovanskiiChain 𝒢 α' c' where
  isNoetherianChain := h.isNoetherianChain.mono degree
  encard_regularFiber_comap_le F _ _ _ π onto σ t hα dim _ hH y :=
    (h.encard_regularFiber_comap_le F π onto σ t (degree.trans hα) dim hH y).trans
      (Nat.cast_le.2 (σ.mono (by omega)))

/-- Adding variables, that is, pulling back along a linear surjection, takes a Khovanskii chain to
one of the same degree and format. -/
theorem IsKhovanskiiChain.comap (h : IsKhovanskiiChain 𝒢 α c) (π : F →L[ℝ] E)
    (onto : Surjective π) : IsKhovanskiiChain (comap π 𝒢) α c where
  isNoetherianChain := h.isNoetherianChain.comap π
  encard_regularFiber_comap_le G _ _ _ ρ hρ :=
    comap_comap ρ π ▸ h.encard_regularFiber_comap_le G (π ∘L ρ) (onto.comp hρ)

/-- In a Khovanskii chain of degree `α` and format `c` on `E`, systems of degree at most `σ t` have
at most `σ (t + c)` regular solutions, if `α ≤ σ t` and `dim E ≤ σ.dim t`. -/
theorem IsKhovanskiiChain.encard_regularFiber_le [FiniteDimensional ℝ E]
    (h : IsKhovanskiiChain 𝒢 α c) (hα : α ≤ σ t) (dim : finrank ℝ E ≤ σ.dim t)
    (hH : IsPoly 𝒢 (σ t) H) (y : V) : (regularFiber H y).encard ≤ σ (t + c) := by
  -- The derivative at a regular solution identifies `V` with `E`.
  obtain empty | ⟨x, -, regular⟩ := (regularFiber H y).eq_empty_or_nonempty
  · simp [empty]
  let e : V ≃ₗ[ℝ] E := .symm (.ofBijective (fderiv ℝ H x).toLinearMap regular)
  rw [← regularFiber_comp e]
  exact h.encard_regularFiber_comap_le E (.id ℝ E) surjective_id σ t hα dim
    ((hH.map e.toLinearMap).comap _) _

/-! ### Bézout's bound from the Hilbert function -/

open Submodule Cartier in
/-- Adding variables keeps the order of growth of the Hilbert function: a bound
`a (d + 1) ^ dim E` for the dimension of the polynomials of degree at most `d` on `E` gives the
bound `a (d + 1) ^ dim F` on a space `F` that projects onto `E`. -/
theorem rank_polySpace_comap_le [FiniteDimensional ℝ F] {π : F →L[ℝ] E} {a : ℕ}
    (onto : Surjective π)
    (rank_le : Module.rank ℝ (polySpace ℝ (adjoin 𝒢 id) d) ≤ (a * (d + 1) ^ finrank ℝ E : ℕ)) :
    Module.rank ℝ (polySpace ℝ (adjoin (comap π 𝒢) id) d) ≤ (a * (d + 1) ^ finrank ℝ F : ℕ) := by
  -- Let `S` be a complement of the linear forms that come from `E`. Let `𝒱 D` be spanned by the
  -- products of a polynomial in the forms in `S` and one on `E`, both of degree `D`.
  obtain ⟨S, compl⟩ := π.dualMap.range.exists_isCompl
  let pull : (E → ℝ) →ₐ[ℝ] F → ℝ := .pi fun z => Pi.evalAlgHom _ _ (π z)
  let A := affineForms ℝ (range (LinearMap.ltoFun ℝ F ℝ ℝ ∘ₗ S.subtype))
  let 𝒱 (D) := A ^ D * (polySpace ℝ (adjoin 𝒢 id) D).map pull.toLinearMap
  have product {D a f} (ha : a ∈ A) (hf : IsPoly 𝒢 D f) : a ^ D * pull f ∈ 𝒱 D :=
    mul_mem_mul (A.pow_mem_pow ha D) (mem_map_of_mem hf)
  have new (l : S) : ⇑l.1 ∈ 𝒱 1 := by
    simpa using! product (D := 1) (f := 1) (mem_affineForms ⟨l, rfl⟩) (.const 1)
  have old {D f} (hf : IsPoly 𝒢 D f) : pull f ∈ 𝒱 D := by simpa using product one_mem_affineForms hf
  have members : ∀ g ∈ adjoin (comap π 𝒢) id, g.2 ∈ 𝒱 g.1 := by
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · -- A member of `𝒢`.
      exact old (isPoly_of_mem hg)
    · -- A linear form on `F` is `l' ∘ π + l` with `l ∈ S`.
      obtain ⟨_, l, ⟨l', rfl⟩, hl, rfl⟩ := codisjoint_iff_exists_add_eq.1 compl.codisjoint l
      exact add_mem (old (isPoly_dual l')) (new ⟨l, hl⟩)
  have dim : finrank ℝ E + finrank ℝ S = finrank ℝ F := by
    -- The dual of `π` has the rank of `π`.
    rw [← finrank_top ℝ E, ← π.toLinearMap.range_eq_top.2 onto]
    simpa using finrank_add_eq_of_isCompl compl
  -- The spaces `𝒱 D` are graded and hold the generators, so they hold the polynomials.
  calc _
    _ ≤ Module.rank ℝ (𝒱 d) := rank_polySpace_le (old (.const 1)) members d
    _ ≤ ((d + 1) ^ finrank ℝ S : ℕ) * (a * (d + 1) ^ finrank ℝ E : ℕ) := by
      grw [rank_mul_le, rank_map_le, rank_le, rank_affineForms_range_pow_le]
    _ = (a * (d + 1) ^ finrank ℝ F : ℕ) := mod_cast by rw [← dim]; ring

/-- Let `𝒢` be a family on a space of dimension `n`, whose polynomials of each degree `D` have
dimension at most `a (D + 1) ^ n`. Then a continuously differentiable square system of degree
`d ≥ 1` has at most `((n + 1)! a (d + 1) ^ n) ^ n` regular solutions. -/
theorem encard_regularFiber_le_of_rank_le [FiniteDimensional ℝ E] {a n : ℕ}
    (hn : finrank ℝ E = n) (pos : 1 ≤ d)
    (rank_le : ∀ D, Module.rank ℝ (polySpace ℝ (adjoin 𝒢 id) D) ≤ (a * (D + 1) ^ n : ℕ))
    {H : E → E} (hH : IsPoly 𝒢 d H) (smooth : ContDiff ℝ 1 H) (y : E) :
    (regularFiber H y).encard ≤ (((n + 1).factorial * (a * (d + 1) ^ n)) ^ n : ℕ) := by
  -- In coordinates `e` on `E`, each coordinate has a relation `W i` with the system, by a weak
  -- form of Perron's theorem.
  let e : E ≃L[ℝ] Fin n → ℝ := .ofFinrankEq (by simpa)
  have poly (i) : ∀ o : Option (Fin n), IsPoly 𝒢 d fun x => o.elim (e x i) (e (H x))
    | none => (isPolyIn_pi_iff.1 (isPoly_linear e.toLinearMap) i).mono pos
    | some j => isPolyIn_pi_iff.1 (hH.map e.toLinearMap) j
  let L (i) : MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] E → ℝ :=
    .pi fun x => (aeval (Option.elim · (e x i) (e (H x)))).toLinearMap
  choose W W_ne W_le relation using fun i => exists_totalDegree_le_map_eq_zero_of_rank_le (L i)
    rank_le (by simp) fun _ _ => IsPolyIn.eval_mvPolynomial (poly i)
  -- Off the zeros of the product `b` of the leading coefficients, each coordinate of a solution
  -- is one of at most `N` roots.
  set N := (n + 1).factorial * (a * (d + 1) ^ n)
  let b := ∏ i, (optionEquivLeft ℝ _ (W i)).leadingCoeff
  have generic (y') (ne : eval (e y') b ≠ 0) : (regularFiber H y').encard ≤ (N ^ n : ℕ) := by
    have leading : ∀ i, aeval (e y') (optionEquivLeft ℝ _ (W i)).leadingCoeff ≠ 0 := by
      simpa [b, Finset.prod_eq_zero_iff] using ne
    calc (regularFiber H y').encard
      _ ≤ {v : Fin n → ℝ | ∀ i, aeval (Option.elim · (v i) (e y')) (W i) = 0}.encard :=
        encard_le_encard_of_injOn (fun x hx i => hx.1 ▸ congrFun (relation i) x) e.injective.injOn
      _ ≤ (N ^ n : ℕ) := by
        simpa only [Fintype.card_fin] using encard_setOf_aeval_eq_zero_le_pow_card W_le leading
  -- Such values are dense, as `b ≠ 0`, and regular solutions persist.
  have b_ne : b ≠ 0 := by simp [b, Finset.prod_eq_zero_iff, W_ne]
  have dense : Dense {y' | eval (e y') b ≠ 0} := (dense_eval_ne_zero b_ne).preimage e.isOpenMap
  have closed : IsClosed {y' | (regularFiber H y').encard ≤ (N ^ n : ℕ)} := by
    simp only [← ENat.toENNReal_le]
    exact (lowerSemicontinuous_encard_regularFiber smooth).isClosed_preimage _
  exact dense.induction generic closed y

/-- **Bézout's bound from the Hilbert function.** Let `𝒢` be a Noetherian chain of degree `α` on a
space of dimension `n`, whose polynomials of each degree `D` in the members and the coordinates have
dimension at most `α (D + 1) ^ n`. Then `𝒢` is a Khovanskii chain of degree `α` and format `9`, the
number of steps that the last bound takes in a growth scale. An example is the empty family, with
`α = 1`; the hypothesis implies that the members are algebraic functions of small degree. -/
theorem isKhovanskiiChain_of_rank_le (chain : IsNoetherianChain 𝒢 α)
    (rank_le : ∀ D, Module.rank ℝ (polySpace ℝ (adjoin 𝒢 id) D) ≤ (α * (D + 1) ^ finrank ℝ E : ℕ)) :
    IsKhovanskiiChain 𝒢 α 9 where
  isNoetherianChain := chain
  encard_regularFiber_comap_le F _ _ _ π onto σ s hα dim _ hH y :=
    -- With the added variables, `n` in all, the Hilbert function is at most `α (D + 1) ^ n`. So
    -- there are at most `((n + 1)! α (σ s + 1) ^ n) ^ n ≤ σ (s + 9)` regular solutions.
    (encard_regularFiber_le_of_rank_le rfl (σ.one_le s)
      (fun D => rank_polySpace_comap_le onto (rank_le D)) hH ((chain.comap π).contDiff hH) y).trans
      (Nat.cast_le.2 (by small))

end Khovanskii
