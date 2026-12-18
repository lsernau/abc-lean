import Lib.Abelian.Galois.Conjugation
import Lib.Theta.NullCone.Basic
import Lib.Theta.Torus.Graph
import Lib.Theta.Torus.ZeroEstimate

/-!
# The theta constants determine the period matrix up to their stabiliser

This file describes the fibres of the map from Siegel space to projective space given by the theta
nulls, the theta constants of level `M`. Here `M` is a multiple of `largeThetaLevel g`, where
`g = |ι|` is the genus, and the theta nulls of `τ'` are `κ` times those of `τ`. Then the two points
differ by an element of `thetaNullStabilizer`, the group of integral symplectic matrices congruent
to `1` modulo `2 M` whose action on characteristics fixes the theta functions of level `M`
(`proportional_thetaNull_iff`). The idea is that the theta nulls determine the
projective coordinates of the `4 M`-torsion points of both tori. By a zero estimate on the product
of the tori, the pairs of points with proportional coordinates contain the graph of a symplectic
isomorphism `γ`. Two systems of theta functions that give the same map differ by a constant, and
the torsion points show that `γ` lies in the stabiliser. The result is used in
`Lib.Theta.NullCone.Uniformization` and `Lib.Theta.HeightComparison.KeyFormula`.

Reference: Freitag, Salvati Manni, On the variety associated to the ring of theta constants in genus
3, 2019 (abstract, introduction), crediting Igusa, Theta Functions, 1972, and Mumford, Equations
I-II, 1966-67.
-/

open Matrix Heisenberg

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

namespace SiegelSpace

variable {τ τ' : SiegelSpace ι} {κ : ℂ}

variable (large : largeThetaLevel (Fintype.card ι) ∣ M) (h : τ'.thetaNull M = κ • τ.thetaNull M)
include large h

/-- The torsion point `a / 4 M`. -/
local notation "t(" a ")" => fun s => (a s / (4 * M : ℕ) : ℝ)

omit large h [NeZero M] in
/-- The projective coordinates of `a / 4 M` are the theta values of level four at `a / M`. -/
theorem thetaBasis_four_div (a : ι ⊕ ι → ℤ) :
    τ.thetaBasis 4 t(a) = τ.unitaryThetaVector 4 (a · / M) :=
  congrArg (τ.unitaryThetaVector 4) (funext (by norm_num [field]))

/-- Let the theta nulls of level `M` of `τ'` be `κ` times those of `τ`. At every torsion point
`a / 4 M` the projective coordinates, the theta basis of level four, for `τ'` are `κ` times those
for `τ`. -/
theorem thetaBasis_torsion_eq_smul (a : ι ⊕ ι → ℤ) :
    τ'.thetaBasis 4 t(a) = κ • τ.thetaBasis 4 t(a) := by
  -- A coordinate is the value at the origin of a translate by `a / M`, so a theta null times a root
  -- of unity that is the same for both tori.
  ext c
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq a (c.raiseLevel M)
  have value (τ : SiegelSpace ι) : τ.thetaBasis 4 t(a) c =
      thetaRootOfUnity M ^ k * τ.thetaNull M (c.raiseLevel M + (↑) ∘ a) := by
    rw [thetaBasis_four_div,
      ← τ.unitaryThetaVector_raiseLevel (four_dvd_of_largeThetaLevel_dvd large)]
    simpa [twistedTranslation_apply] using congrFun (translate τ) 0
  simp only [value, h, Pi.smul_apply, smul_eq_mul, mul_left_comm κ]

omit h [DecidableEq ι] in
/-- If `largeThetaLevel g ∣ M` and `N ≤ (2 ^ (4 g + 3) * 16) ^ (4 g)`, then `2 g N² < 4 M`. The
bound on `N` is that of the zero estimate for theta functions of order `16` on a torus of dimension
`2 g`, and the inequality makes the `4 M`-torsion points dense up to level `N²`. -/
theorem mul_self_lt_of_largeThetaLevel_dvd {N : ℕ}
    (le : N ≤ (2 ^ (2 * Fintype.card (ι ⊕ ι) + 3) * 2 ^ 4) ^ (2 * Fintype.card (ι ⊕ ι))) :
    N * N * Fintype.card (ι ⊕ ι) < 4 * M := by
  grw [(Nat.lt_two_pow_self (n := Fintype.card _)).le, le, ← pow_add 2, ← pow_mul, ← pow_add,
    ← pow_add, Fintype.card_sum]
  calc _ ≤ M := Nat.le_of_dvd (NeZero.pos M) (two_pow_dvd_of_largeThetaLevel_dvd large (by lia))
    _ < 4 * M := by grind [NeZero.pos M]

/-- If `largeThetaLevel g ∣ M` and the theta nulls of level `M` of `τ'` are `κ` times those of `τ`,
then `τ = γ • τ'` for an integral symplectic matrix `γ`, and the projective coordinates (the theta
basis of level four) of each point `x` for `τ'` are `κ` times those of `γ x` for `τ`. -/
theorem exists_eq_smul_and_thetaBasis_eq_smul : ∃ γ : symplecticGroup ι ℤ, τ = γ • τ' ∧
    ∀ x, τ'.thetaBasis 4 x = κ • τ.thetaBasis 4 (γ.1.map (↑) *ᵥ x) := by
  -- Each torsion point `t a = a / 4 M` has proportional coordinates on the two tori.
  let t (a : ι ⊕ ι → ℤ) := t(a)
  have copy (a) : τ'.thetaBasis 4 (t a) = κ • τ.thetaBasis 4 (t a) :=
    thetaBasis_torsion_eq_smul large h a
  -- By the zero estimate, a projection `q` of the product torus, of small level `N`, maps the pairs
  -- `(t a, t a)` to zero, and its real kernel lies in the closure of their group.
  let P := τ'.prod τ
  let Δ : (ι ⊕ ι → ℤ) →+ _ := .mk' (fun a => pair (t a) (t a)) (by simp [t, add_div, ← Pi.add_def])
  obtain ⟨q, N, N_le, hq, kills : P.boundedDegreeZariskiClosure (4 ^ 2) Δ.range ≤ q.torusKer,
      mem : ∀ ξ, q.map Int.cast *ᵥ ξ = 0 → ξ ∈ P.boundedDegreeZariskiClosure (4 ^ 2) Δ.range⟩ :=
    P.exists_isProjection_boundedDegreeZariskiClosure_le_torusKer Δ.range (M := 4) (by decide)
  -- The equations `f` of the diagonal of projective space are theta functions of order `16` that
  -- vanish on these pairs, so on the closure. Hence coordinates are proportional on the kernel.
  have same {x' x} (zero : q.map (↑) *ᵥ pair x' x = 0) :
      Proportional (τ'.thetaBasis 4 x') (τ.thetaBasis 4 x) := by
    refine (proportional_iff_forall_mul_eq (τ'.thetaBasis_four_ne_zero _)).2
      ⟨τ.thetaBasis_four_ne_zero _, fun c d => ?_⟩
    let f := (P.thetaBasis 4 · (pair c d)) - (P.thetaBasis 4 · (pair d c))
    have on_pairs (a) : f (Δ a) = 0 := by simp [f, P, Δ, thetaBasis_pair, copy, mul_right_comm]
    have basis := P.isAmpleFamily_thetaBasis_four.mem
    have at_point : f (pair x' x) = 0 :=
      mem _ zero _ f (sub_mem (basis _) (basis _)) (by simpa using on_pairs)
    simpa [f, P, thetaBasis_pair, sub_eq_zero] using at_point
  -- Let `y ↦ (A' y, A y)` map into the kernel. The projective coordinates of `A' y` and of `A y`
  -- are theta functions of `y` that give the same map to projective space. So their types agree.
  have basis (τ : SiegelSpace ι) := τ.isAmpleFamily_thetaBasis_four.mem
  have forms {ν : Type} [Fintype ν] {j : Matrix ν ν ℝ} (A' A)
      (hA' : IsComplexTorusHom j τ'.complexStructure A')
      (hA : IsComplexTorusHom j τ.complexStructure A)
      (kernel : ∀ y : _ → ℝ, q.map (↑) *ᵥ pair (A'.map (↑) *ᵥ y) (A.map (↑) *ᵥ y) = 0) :
      Aᵀ * J ι ℤ * A = A'ᵀ * J ι ℤ * A' := by
    let E := 4 ^ 2 • -J ι ℤ
    have types : Aᵀ * E * A = A'ᵀ * E * A' :=
      type_eq_of_proportional
        (hf := fun c => comp_mem_thetaFunctions hA (basis τ c))
        (hg := fun c => comp_mem_thetaFunctions hA' (basis τ' c))
        (ne := fun _ => τ'.thetaBasis_four_ne_zero _) (same := fun y => same (kernel y))
    simpa [E, -nsmul_eq_mul] using types
  -- A period `a` has the coordinates of the origin. So if `(a, x)` lies in the kernel, then `x` has
  -- those of the origin on the torus of `τ`, and is a period by Lefschetz's theorem.
  have periods (a : ι ⊕ ι → ℤ) {x} (zero : q.map (↑) *ᵥ pair ((↑) ∘ a) x = 0) :
      x ∈ intVectors _ := by
    have base : Proportional (τ.thetaBasis 4 0) (τ'.thetaBasis 4 0) :=
      .symm (same (by simp [pair_zero]))
    have period : Proportional (τ'.thetaBasis 4 0) (τ'.thetaBasis 4 ((↑) ∘ a)) :=
      (proportional_thetaBasis_iff dvd_rfl).2 ⟨a, (sub_zero _).symm⟩
    simpa using (proportional_thetaBasis_iff dvd_rfl).1 (base.trans (period.trans (same zero)))
  -- So if the kernel contains all pairs `(N x, C x)`, then `C` kills the `N`-torsion points.
  have := NeZero.mk hq.pos.ne'
  have divisible (C : Matrix _ _ ℤ)
      (kernel : ∀ x : _ → ℝ, q.map (↑) *ᵥ pair (N • x) (C.map (↑) *ᵥ x) = 0) : ∃ ψ, C = N • ψ :=
    exists_eq_nsmul fun a => periods a <| by
      simpa [Pi.mul_def, mul_div_cancel₀, NeZero.ne] using! kernel (a · / N)
  -- The points `t a` are dense up to level `N²` and lift to the kernel. Hence the kernel contains
  -- the graph of an isomorphism `γ`.
  have dense : τ'.IsDenseUpToLevel (.range t) (N * N) :=
    isDenseUpToLevel_torsion_of_lt (mul_self_lt_of_largeThetaLevel_dvd large N_le)
  have lifts (a) : ∃ x, pair (t a) x ∈ q.torusKer :=
    ⟨t a, kills (le_boundedDegreeZariskiClosure ⟨a, rfl⟩)⟩
  obtain ⟨γ, rfl, graph : ∀ x : _ → ℝ, q.map Int.cast *ᵥ pair x (γ.1.map Int.cast *ᵥ x) = 0⟩ :=
    hq.exists_graph (dense.mono (Set.range_subset_iff.2 lifts) le_rfl) forms divisible
  -- The coordinates of `x` and of `γ x` give the same map, so they differ by a constant `c`. At the
  -- origin it is `κ`.
  obtain ⟨c, -, law⟩ := exists_eq_smul_of_proportional (basis τ')
    (fun c => comp_mem_thetaFunctions (τ'.isComplexTorusHom_smul γ) (basis _ c))
    (fun _ => thetaBasis_four_ne_zero _ _) fun x => (same (graph x)).symm
  obtain rfl : c = κ := smul_left_injective ℂ (thetaBasis_four_ne_zero _ 0)
    (by simpa [t, ← Pi.zero_def, law] using copy 0)
  exact ⟨γ, rfl, congrFun law⟩

/-- Let the level `M` be large (a multiple of `largeThetaLevel g`), and let the theta nulls of level
`M` of `τ'` be `κ` times those of `τ`. Then `τ = γ τ'` for an integral symplectic matrix `γ` that
fixes the theta functions of level `M` (`thetaNullStabilizer`), and the theta function of `τ'` at
`x` is `κ` times that of `τ` at `γ x`. -/
theorem exists_mem_thetaNullStabilizer_theta_eq_mul : ∃ γ ∈ thetaNullStabilizer ι M, γ • τ' = τ ∧
    ∀ x, τ'.theta x 0 = κ * τ.theta (γ.1.map (↑) *ᵥ x) 0 := by
  -- The points `γ t` and `t = a / 4 M` have the same coordinates, so they differ by a period. Hence
  -- `γ = 1 + 4 M Y` for an integer matrix `Y`.
  obtain ⟨γ, τ_eq, law⟩ := exists_eq_smul_and_thetaBasis_eq_smul large h
  have κ_ne : κ ≠ 0 := left_ne_zero_of_smul (h.symm.trans_ne (τ'.thetaNull_ne_zero large))
  have same (a : ι ⊕ ι → ℤ) : τ.thetaBasis 4 t((γ.1 *ᵥ a)) = τ.thetaBasis 4 t(a) :=
    smul_right_injective _ κ_ne <| by
      simpa [law, map_intCast_mulVec_div] using thetaBasis_torsion_eq_smul large h a
  obtain ⟨Y, eq⟩ : ∃ Y, γ.1 - 1 = (4 * M) • Y := exists_eq_nsmul fun a => by
    have period : t((γ.1 *ᵥ a)) - t(a) ∈ intVectors _ :=
      (τ.proportional_thetaBasis_iff dvd_rfl).1 (by simpa only [same] using .rfl)
    simpa [Matrix.map_sub, sub_mulVec, map_intCast_mulVec_div] using period
  have level : γ ∈ symplecticGroup.congruenceSubgroup ι (2 * M) :=
    map_zmod_eq_one_iff.2 ⟨2 • Y, (eq_add_of_sub_eq' eq).trans (by module)⟩
  -- The law for `θ` at `4 y` is that for the coordinate of characteristic zero at `y`.
  refine ⟨γ, ⟨level, fun τ₁ l => funext fun z => ?_⟩, τ_eq.symm, (nsmul_surjective 4).forall.2
    fun y => by simpa only [← thetaBasis_zero, mulVec_smul] using! congrFun (law y) 0⟩
  -- It remains to show `θ(τ₁; γ x; z) = θ(τ₁; x; z)` for `x = l / M`. The matrix `γ` moves `x` by
  -- `w = 4 Y l`. This multiplies the theta functions of level four by a phase, which is one.
  let x (s) : ℝ := l s / M
  let w : ι ⊕ ι → ℝ := (↑) ∘ (4 • Y *ᵥ l)
  have shift : ((γ.1 *ᵥ l) · / M : _ → ℝ) = x + w := funext fun s => by
    simp [x, w, eq_add_of_sub_eq' eq, add_mulVec, smul_mulVec, add_div, mul_right_comm,
      -nsmul_eq_mul]
  obtain ⟨c, ne : τ.unitaryTheta c.toReal x ≠ 0⟩ :=
    Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero (M := 4) (by decide) x)
  have invariant : τ.unitaryTheta c.toReal (x + w) = τ.unitaryTheta c.toReal x := by
    simpa only [thetaBasis_four_div, shift] using! congrFun (same l) c
  have phase : symplecticPhase x w = 1 := by
    -- The semicharacter of a function of level four is trivial at `w`.
    rw [apply_add_eq_symplecticPhase_mul (τ.unitaryTheta _),
      (τ.unitaryTheta_mem_thetaFunctions _).2] at invariant
    simpa [exp_mul_neg_one_zpow_nsmul (by decide) c, ne, -nsmul_eq_mul, -map_neg] using invariant
  -- The same phase relates `θ(τ₁; x + w; z)` to `θ(τ₁; x; z)`.
  rw [shift, theta_add_intCast, Even.neg_one_zpow_nsmul_dotProduct (by decide), phase, one_mul,
    one_mul]

omit h in
/-- **Injectivity.** If `largeThetaLevel g ∣ M`, two points of Siegel space have proportional theta
nulls of level `M` if and only if they differ by an element of `thetaNullStabilizer`. -/
theorem proportional_thetaNull_iff : Proportional (τ.thetaNull M) (τ'.thetaNull M) ↔
    ∃ γ ∈ thetaNullStabilizer ι M, γ • τ = τ' := by
  refine ⟨fun same => ?_, fun ⟨γ, mem, eq⟩ => eq ▸ τ.proportional_thetaNull_smul mem⟩
  obtain ⟨κ, -, nulls⟩ := same.symm
  obtain ⟨γ, mem, eq, -⟩ := exists_mem_thetaNullStabilizer_theta_eq_mul large nulls
  exact ⟨γ, mem, eq⟩

end SiegelSpace

end
