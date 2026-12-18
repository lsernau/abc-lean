import Lib.Chevalley.RootSystem.Minuscule
import Lib.Chevalley.RootSystem.Exceptional
import Lib.Lie.Representation.TwoStep

/-!
# Type `E` in Deligne's list: minuscule coweights that are not of abelian type

This file proves a part of Deligne's list of the simple root systems that can carry a Shimura datum
not of abelian type, without using the classification. Here `H` is a Chevalley lattice (a split
semisimple Lie algebra over `ℤ`) and `𝒩` a set of minuscule coweights (all roots take the values
`0`, `± 1` on them). A representation has two steps if, for each member of `𝒩`, the product of two
operators of the same nonzero degree vanishes. The set is of nonabelian type if `H` is simple, `𝒩`
has a nonzero member, and no representation with a nontrivial action has two steps.

Then the type is `E` if two orthogonal roots are one on all nonzero members
(`IsNonabelianType.exists_isTypeE`); this hypothesis excludes the type `D`, which is not treated.
The idea is that no minuscule representation has two steps, so from each nonzero minuscule weight
one can subtract two orthogonal roots of degree one for a conjugate of some member
(`IsNonabelianType.exists_mem_lowering`). The results are used in `New.Extras.MumfordTate`.

Reference: Deligne, Variétés de Shimura: interprétation modulaire, 1979, 1.3.5-1.3.10; Milne,
Shimura varieties and moduli, arXiv 1105.0887, 2011, 10.5-10.8, 10.10 and after; Satake 1965.
-/

open Matrix Finset

namespace ChevalleyLattice

variable {n : ℕ} (H : ChevalleyLattice n)

/-- The set `𝒩` of coweights is of nonabelian type: it consists of minuscule coweights of a simple
Lie algebra, not all zero, that grade no nontrivial representation in two steps. This is the failure
of Deligne's condition for a Shimura datum to be of abelian type; an example is a nonzero minuscule
coweight of `E₆` or `E₇`. -/
structure IsNonabelianType (𝒩 : Set (Fin H.rank → ℤ)) : Prop where
  /-- The root system is irreducible. -/
  isSimple : H.IsSimple
  /-- All members are minuscule. -/
  subset : 𝒩 ⊆ H.minuscule
  /-- Some member is not zero. -/
  exists_ne_zero : ∃ μ ∈ 𝒩, μ ≠ 0
  /-- There is no finite-dimensional complex representation `ρ ≠ 0` with `ρ a * ρ b = 0` for all
  `a` and `b` of the same nonzero degree for a member of `𝒩`. -/
  not_hasTwoStepRep : ¬ H.HasTwoStepRep ⊤ (H.coweight ℂ '' 𝒩)

variable {H} {𝒩 : Set (Fin H.rank → ℤ)} {μ x : Fin H.rank → ℤ} {u : ℤ}

attribute [local instance] LieRing.ofAssociativeRing

/-- Let the basis vector `p` of a representation `ρ` have the weight `t p`, and let `[μ, a] = k a`.
If the entry `p q` of `ρ a` is not zero, then `t p - t q` is a root or zero, with the value `k` on
`μ`. -/
theorem exists_sub_eq_degree {m k a p q} {ρ : (Fin n → ℂ) →ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ}
    {t : Fin m → (Fin H.rank → ℤ) →+ ℚ}
    (cartan : ∀ ν, ρ (H.coweight ℂ ν) = diagonal fun p ↦ (t p ν : ℂ))
    (ha : a ∈ H.degreePart (H.coweight ℂ μ) k) (ne : ρ a p q ≠ 0) :
    ∃ i, H.degree μ i = k ∧ ∀ ν, t p ν - t q ν = H.degree ν i := by
  obtain ⟨i, occurs, links⟩ : ∃ i, a i ≠ 0 ∧ ρ (Pi.single i 1) p q ≠ 0 := by
    rw [pi_eq_sum_univ' a, map_sum, Matrix.sum_apply] at ne
    simpa using exists_ne_zero_of_sum_ne_zero ne
  refine ⟨i, ?_, fun ν ↦ Rat.cast_injective (α := ℂ) ?_⟩
  · -- Take the coordinate `i` of `[μ, a] = k a`.
    simpa [coweight_lie_apply, occurs] using congrFun (LieLattice.mem_degreePart.1 ha) i
  · -- Take the entry `p q` of `[ρ ν, ρ eᵢ] = αᵢ(ν) ρ eᵢ`.
    simpa [cartan, diagonal_lie_apply, links] using congr(ρ $(coweight_lie_single (K := ℂ) ν i) p q)

namespace IsNonabelianType

variable (nonabelian : H.IsNonabelianType 𝒩)
include nonabelian

/-- Let `𝒩` be of nonabelian type and `y` a minuscule weight that is nonzero at some coweight `x`.
Then two orthogonal roots lower `y` along a Weyl conjugate `w μ` of a member `μ` of `𝒩`: both take
the value one on `w μ`, and `y` takes the value one on their coroots. This is the only consequence
of the absence of two-step representations that is used. -/
theorem exists_mem_lowering {y} (hy : y ∈ H.minusculeWeights) (ne : y x ≠ 0) :
    ∃ μ ∈ 𝒩, ∃ w : H.weylGroup, ∃ i ∈ H.lowering (w μ) y, ∃ j ∈ H.lowering (w μ) y,
      H.degree (H.coroot j) i = 0 := by
  -- Otherwise the representation `ρ` whose weights `t p` are the conjugates of `y` has two steps.
  by_contra! none
  obtain ⟨m, t, ρ, ⟨p, rfl⟩, conj, cartan⟩ := H.exists_minuscule_representation hy
  have ρ_ne : ¬ ⊤ ≤ ρ.toLinearMap.ker := fun kills ↦ by
    have zero : ρ (H.coweight ℂ x) = 0 := kills trivial
    simpa [cartan, ne] using congr($zero p p)
  refine nonabelian.not_hasTwoStepRep ⟨m, ρ, ρ_ne, fun a _ b _ ↦ ρ.map_lie a b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩ k k_ne a ⟨-, ha⟩ b ⟨-, hb⟩
  show ρ a * ρ b = 0
  have hμ' : μ ∈ H.minuscule := nonabelian.subset hμ
  -- Two weights do not differ by the sum of two roots of degree one: these would give such a pair.
  have apart (q r) {i j} (hi : H.degree μ i = 1) (hj : H.degree μ j = 1) :
      ¬ ∀ ν, t q ν - t r ν = H.degree ν i + H.degree ν j := fun eq ↦ by
    obtain ⟨left, -⟩ := mem_lowering_of_sub_eq hμ' (conj q).1 (conj r).1 hi hj eq
    obtain ⟨right, perp⟩ :=
      mem_lowering_of_sub_eq hμ' (conj q).1 (conj r).1 hj hi (by simpa only [add_comm])
    obtain ⟨-, w, t_eq⟩ := conj q
    have moved {i} (hi : i ∈ H.lowering μ (t q)) : w • i ∈ H.lowering (w μ) (t p) := by
      simpa [lowering, t_eq] using hi
    exact none μ hμ w _ (moved left) _ (moved right) (by simpa)
  -- But a nonzero entry of the product gives such a difference, in the degree `k = ± 1`.
  ext q r
  refine (Matrix.mul_apply ..).trans (sum_eq_zero fun s _ ↦ ?_)
  by_contra ne : ρ a q s * ρ b s r ≠ 0
  obtain ⟨i, hi, left⟩ := exists_sub_eq_degree cartan ha (left_ne_zero_of_mul ne)
  obtain ⟨j, hj, right⟩ := exists_sub_eq_degree cartan hb (right_ne_zero_of_mul ne)
  have sum (ν) : t q ν - t r ν = H.degree ν i + H.degree ν j := by
    rw [← left, ← right, sub_add_sub_cancel]
  obtain rfl | rfl : k = 1 ∨ k = -1 := by grind [hμ' i]
  · exact apart q r hi hj sum
  · -- Exchange the weights and negate the roots.
    refine apart r q (i := H.oppositeRoot j) (j := H.oppositeRoot i)
      (by simp [hj]) (by simp [hi]) fun ν ↦ ?_
    simpa using congr(-$(sum ν))

/-- Let the set `𝒩` of coweights be of nonabelian type (`IsNonabelianType`), and let all coroots
have the Killing norm `2 u`. If some nonzero coweight `x` has norm at most `u`, so does some nonzero
member of `𝒩`. -/
theorem exists_mem_form_self_le (laced : H.IsSimplyLaced u) (le : H.form x x ≤ u) (ne : x ≠ 0) :
    ∃ μ ∈ 𝒩, μ ≠ 0 ∧ H.form μ μ ≤ u := by
  -- The form turns `x` into a minuscule weight `y`.
  have hx : x ∈ H.minuscule := laced.mem_minuscule_of_form_self_lt (by linarith [laced.pos])
  let y : (Fin H.rank → ℤ) →+ ℚ := .mk' (H.form · x / u) (by simp [add_div])
  have weight : y ∈ H.minusculeWeights := fun i ↦ by
    obtain eq | eq | eq := Int.abs_le_one_iff.1 (hx i) <;>
      simp [y, laced.form_coroot, laced.pos.ne', eq]
  have y_ne : y x ≠ 0 := by simp [y, laced.pos.ne', (form_self_pos ne).ne']
  -- So two orthogonal roots are one on `x` and on a conjugate of a member `μ`. These two are equal.
  obtain ⟨μ, hμ, w, i, hi, j, hj, perp⟩ := nonabelian.exists_mem_lowering weight y_ne
  have one {i} (hi : i ∈ H.lowering (w μ) y) : H.degree (w μ) i = 1 ∧ H.degree x i = 1 := by
    simpa [lowering, y, laced.form_coroot, laced.pos.ne'] using hi
  obtain rfl : w μ = x :=
    laced.eq_of_form_le le (apply_mem_minuscule w (nonabelian.subset hμ)) (one hi) (one hj) perp
  exact ⟨μ, hμ, by simpa using ne, by rwa [← form_map_map w]⟩

/-- Let the set `𝒩` of coweights be of nonabelian type (`IsNonabelianType`: it grades no
nontrivial representation in two steps). Let two orthogonal roots take the value one on all nonzero
members. Then the type is `E`: for some `u` all coroots have the Killing norm `2 u`, and
no nonzero coweight has norm at most `u`. The two roots exclude the case of type `D` in Deligne's
list (*Variétés de Shimura*, 1.3), where `𝒩` holds conjugates of `e₁` and of `(½, …, ± ½)`. -/
theorem exists_isTypeE {i j} (perp : H.degree (H.coroot j) i = 0)
    (one : ∀ ν ∈ 𝒩, ν ≠ 0 → H.degree ν i = 1 ∧ H.degree ν j = 1) : ∃ u, H.IsTypeE u := by
  -- Take a minuscule weight `y` with no integer value on the conjugates of a member `μ ≠ 0`. Two
  -- orthogonal roots lower it along a conjugate of a member `ν`, so there is one root length.
  obtain ⟨μ, hμ, μ_ne⟩ := nonabelian.exists_ne_zero
  obtain ⟨y, hy, fractional⟩ := exists_forall_apply_ne_intCast (nonabelian.subset hμ) μ_ne
  obtain ⟨ν, hν, w, a, ha, b, hb, perp'⟩ := nonabelian.exists_mem_lowering hy (fractional 1 0)
  obtain ⟨u, laced⟩ : ∃ u, H.IsSimplyLaced u := ⟨_, isSimplyLaced_of_mem_lowering
    (apply_mem_minuscule w (nonabelian.subset hν)) hy ha hb perp' nonabelian.isSimple⟩
  -- If a coweight `≠ 0` has norm at most `u`, so does a member `x ≠ 0`. It is the only nonzero one.
  refine ⟨u, laced, fun _ ne ↦ lt_of_not_ge fun le ↦ ?_⟩
  obtain ⟨x, hx, ne, le⟩ := nonabelian.exists_mem_form_self_le laced le ne
  have only {ρ} (hρ : ρ ∈ 𝒩) (ρ_ne : ρ ≠ 0) : ρ = x := laced.eq_of_form_le le (nonabelian.subset hρ)
    ⟨(one ρ hρ ρ_ne).1, (one x hx ne).1⟩ ⟨(one ρ hρ ρ_ne).2, (one x hx ne).2⟩ perp
  obtain rfl : ν = x := only hν fun zero ↦ by simpa [zero, degree] using ha.1
  obtain rfl : μ = ν := only hμ μ_ne
  -- So `w μ` is half the sum of the two coroots, and `y` is one on it.
  rw [← form_map_map w] at le
  have value : y (w μ) + y (w μ) = 1 + 1 := by
    rw [← map_add, laced.add_self_eq_coroot_add_coroot le ha.1 hb.1 perp', map_add, ha.2, hb.2]
  have ne_one : y (w μ) ≠ 1 := fractional w 1
  exact ne_one (by linarith)

end IsNonabelianType

end ChevalleyLattice
