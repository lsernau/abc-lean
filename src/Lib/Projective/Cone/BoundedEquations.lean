import Lib.Combinatorics.MonomialsOfDegree
import Lib.Complex.Variety.Finite
import Lib.Elimination.Ideal.Relation
import Lib.Elimination.Variety.Component
import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.Projective.Cone.Basic

/-!
# Equations of bounded degree

A complex projective variety, given by a cone in `ℂ^κ`, is cut out by forms of bounded degree
(`exists_vanishingIdeal_coneOver_isCutOutBy`). So Macaulay's determinant eliminates a factor from a
Segre product: the projection to the other factor has a Zariski closed image
(`exists_segreProduct_mem_zeroLocus`). If points with small coordinates detect these forms, the
equations can be taken of bounded height too, by Cramer's rule
(`Ideal.IsCutOutBy.smallPolysOver`). The rest of the file concerns a bound `D` for the degree
of a cone of dimension `n`, in the form that any `n + 1` linear forms satisfy a polynomial relation
of degree `D` on it (`Ideal.ProjectsToDegree`). Such a bound follows from a count of dimensions
(`projectsToDegree_coneOver`). That it bounds the degrees of equations of an immersed cone is proved
in `Lib.Complex.Variety.ProperImmersion` (`IsImmersed.isCutOutBy_forms`). This is used for Chow's
theorem and for theta and automorphic embeddings.

Reference: Hartshorne, Algebraic Geometry, 1977, I.5.7A; Mumford, Varieties defined by quadratic
equations, 1970; Binyamini, Daw, Effective computations for weakly optimal subvarieties, 2021, §7.4.
-/

open Matrix MvPolynomial Set

variable {A ι κ : Type} {D : ℕ}

/-- The Zariski closure of the cone over `f(S)` is cut out by forms of bounded degree. -/
theorem exists_vanishingIdeal_coneOver_isCutOutBy [Finite κ] (f : A → κ → ℂ) (S : Set A) :
    ∃ m, (vanishingIdeal ℂ (coneOver f S)).IsCutOutBy {F | ∃ k ≤ m, F.IsHomogeneous k} := by
  -- Take the largest degree of finitely many generators `T` of the ideal.
  obtain ⟨T, generates⟩ := IsNoetherian.noetherian (vanishingIdeal ℂ (coneOver f S))
  refine ⟨T.sup totalDegree, fun x zero => ?_⟩
  rw [← generates, zeroLocus_span]
  exact fun F hF => eval_eq_zero_of_mem_vanishingIdeal_coneOver zero
    (generates.le (Ideal.subset_span hF)) (Finset.le_sup hF)

/-- **Small points give small equations.** Let forms of degree at most `d ≤ σ s` in at most
`σ.dim s` variables cut out the ideal `I`. Let `W` be a set of points with coordinates in `S`, such
that a form of this degree lies in `I` if and only if it vanishes on `W`. Then `I` is cut out by
integer polynomials in the variables and in elements of `S`, of degree and logarithmic height at
most `σ (s + 8)`. -/
theorem Ideal.IsCutOutBy.smallPolysOver [Fintype κ] {I : Ideal (MvPolynomial κ ℂ)} {d s : ℕ}
    {σ : GrowthScale} {S : Set ℂ} {W : Set (κ → ℂ)}
    (forms : I.IsCutOutBy {F | ∃ k ≤ d, F.IsHomogeneous k}) (hW : ∀ y ∈ W, ∀ i, y i ∈ S)
    (detects : ∀ k ≤ d, ∀ F, F.IsHomogeneous k → (F ∈ I ↔ F ∈ vanishingIdeal ℂ W))
    (card : Fintype.card κ ≤ σ.dim s) (le : d ≤ σ s) :
    I.IsCutOutBy (Size.smallPolysOver (σ (s + 8)) S κ) := by
  -- By Cramer's rule a form `F` in `I` is a combination of small forms `G` that vanish on `W`.
  refine fun x solves ↦ forms x fun F mem ⟨k, hk, hF⟩ ↦ ?_
  have spanned : F ∈ Submodule.span ℂ {G ∈ Size.smallPolysOver (σ (s + 8)) S κ |
      G.support ⊆ F.support ∧ G ∈ vanishingIdeal ℂ W} :=
    Size.mem_span_of_mem_vanishingIdeal hW card (hF.totalDegree_le.trans (hk.trans le))
      ((detects k hk F hF).1 mem)
  -- These lie in `I`, so they vanish at the common zero `x` of the small members of `I`.
  refine LinearMap.eqOn_span (f := (aeval x).toLinearMap) (g := 0) ?_ spanned
  rintro G ⟨small, support, on_W⟩
  exact solves G ((detects k hk G (hF.of_support_subset support)).2 on_W) small

/-! ### Projections of Segre products -/

/-- **Lifting along the projection `θ ⊗ ψ ↦ θ`.** Let `θ` and `ψ` be finite families of functions on
`V`, where `ψ` has no common zero. Over each `x` in the Zariski closure of the cone over `θ(V)` lies
some `x ⊗ u`, with `u ≠ 0`, in that of the cone over `(θ ⊗ ψ)(V)`. -/
theorem exists_segreProduct_mem_zeroLocus [Finite κ] [Fintype ι] {V : Set A}
    {θ : A → κ → ℂ} {ψ : A → ι → ℂ} {x : κ → ℂ}
    (hx : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ V))) (ne : ∀ q ∈ V, ψ q ≠ 0) :
    ∃ u ≠ 0, segreProduct x u ∈
      zeroLocus ℂ (vanishingIdeal ℂ (coneOver (fun q => segreProduct (θ q) (ψ q)) V)) := by
  -- The second closure is cut out by a set `𝒢` of forms of degree at most `m`. Read each `G ∈ 𝒢`
  -- as a form `H G` in `y` whose coefficients are polynomials in `a`.
  classical
  obtain ⟨m, cutOut⟩ :=
    exists_vanishingIdeal_coneOver_isCutOutBy (fun q => segreProduct (θ q) (ψ q)) V
  set I := vanishingIdeal ℂ (coneOver (fun q => segreProduct (θ q) (ψ q)) V)
  let 𝒢 := {G ∈ I | ∃ k ≤ m, G.IsHomogeneous k}
  let H : MvPolynomial (κ × ι) ℂ →ₐ[ℂ] MvPolynomial ι (MvPolynomial κ ℂ) :=
    aeval fun i => C (X i.1) * X i.2
  have value (G a y) : eval₂ (eval a) y (H G) = eval (segreProduct a y) G := by
    induction G using MvPolynomial.induction_on <;> simp [*, H, eval₂_add, eval₂_mul, segreProduct]
  have forms : ∀ G : 𝒢, ∃ k ≤ m, (H G).IsHomogeneous k := fun ⟨G, _, k, le, form⟩ =>
    ⟨k, le, by simpa using form.aeval _ fun i => isHomogeneous_C_mul_X (X i.1) i.2⟩
  -- They have a common zero `u` over `x`. Otherwise their Macaulay determinant is not zero at `x`.
  -- But it vanishes on the cone over `θ(V)`, where `ψ q` is a common zero.
  obtain ⟨u, hu, zero⟩ : ∃ u ≠ 0, ∀ G : 𝒢, eval₂ (eval x) u (H G) = 0 := by
    by_contra no_zero
    obtain ⟨M, -, det_ne, vanishes⟩ := exists_macaulay_det_ne_zero (eval x) forms
      (fun u zero => by_contra fun hu => no_zero ⟨u, hu, zero⟩) le_rfl
    refine det_ne (hx M.det fun a ⟨q, hq, above⟩ => vanishes (eval a) (ψ q) (ne q hq) ?_)
    exact fun ⟨G, mem, _⟩ => (value G a (ψ q)).trans (mem _ ⟨q, hq, above.segreProduct .rfl⟩)
  exact ⟨u, hu, cutOut _ fun G mem form => (value G x u).symm.trans (zero ⟨G, mem, form⟩)⟩

/-! ### A bound from the degree -/

/-- Let a linear map `L` take the forms of degree `D ≥ (d + 1)! δ` to a space of dimension at most
`δ (D + 1) ^ d`, and let the forms in its kernel vanish on a cone. Then any `d + 2` linear forms are
related in degree `D`. -/
theorem projectsToDegree_coneOver {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : A → κ → ℂ} {S : Set A}
    {d δ : ℕ} (L : MvPolynomial κ ℂ →ₗ[ℂ] V) (large : (d + 1).factorial * δ ≤ D)
    (rank_le : Module.rank ℂ ((homogeneousSubmodule κ ℂ D).map L) ≤ (δ * (D + 1) ^ d : ℕ))
    (vanish : ∀ P, P.IsHomogeneous D → L P = 0 → ∀ p ∈ S, eval (f p) P = 0) :
    (vanishingIdeal ℂ (coneOver f S)).ProjectsToDegree (d + 1) D := fun ν _ ℓ linear many => by
  -- The map `Q ↦ L (Q ∘ ℓ)` takes the forms of degree `D` in `d + 2` or more variables to a space
  -- of smaller dimension, so it kills one of them.
  have form {Q : MvPolynomial ν ℂ} (hQ : Q.IsHomogeneous D) : (aeval ℓ Q).IsHomogeneous D := by
    simpa using hQ.aeval _ linear
  obtain ⟨Q, ne, hQ, zero : L (aeval ℓ Q) = 0⟩ :=
    exists_isHomogeneous_map_eq_zero_of_rank_le (L ∘ₗ (aeval ℓ).toLinearMap) _ many large rank_le
      fun Q hQ => ⟨_, form hQ, rfl⟩
  exact ⟨Q, ne, hQ, (form hQ).mem_vanishingIdeal_coneOver_iff.2 (vanish _ (form hQ) zero)⟩
