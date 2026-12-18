import Lib.CommAlg.Submodule.DegreeFiltration

/-!
# Two bounds for Hilbert functions

This file proves two dimension counts that serve to bound the order of vanishing of a form by its
degree. A *form* is a homogeneous polynomial in `r` variables over a field `K`, and the Hilbert
function `H_I(d)` of an ideal `I` is the dimension of the forms of degree `d` modulo `I`. In the
statements a commutative `K`-algebra `A` takes the place of the quotient ring.

The upper bound is `H_J((d + r) u) ≤ H_I(d) H_J(r u)` for `J = I ^ u` and `u > 0`
(`MvPolynomial.finrank_map_homogeneousSubmodule_le`). By Macaulay's basis theorem `H_I(d)` counts
the monomials that lead no form in `I`, and leading monomials multiply. For the lower bound, let a
non-zero-divisor `F` map each of a sequence of subspaces of `A` into the next. If each also contains
a copy of a space `V` with no nonzero multiple of `F`, the dimension grows by at least `dim V` at
each step, so it is at least `ρ dim V` after `ρ` steps (`Submodule.exists_dvd_of_finrank_lt`, in
contrapositive form). `Lib.Derivation.HomogeneousOrder` uses both bounds, and
`Lib.Automorphic.Degree.HeckeOrbit` the second. The description of the forms in an ideal of forms
(`homogeneousComponent_mem_of_mem_span`) also serves the projective Nullstellensatz.
-/

open Module Submodule

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]

/-- Divisibility from a count of dimensions. Let multiplication by a non-zero-divisor `F` map each
finite-dimensional subspace `S r` of `A` into the next, and for `r < ρ` let `L r` be a linear map
from `V` to `S (r + 1)`. If `dim (S ρ) < ρ dim V`, then `F` divides `L r v` for some `r < ρ` and
`v ≠ 0`. -/
theorem Submodule.exists_dvd_of_finrank_lt {S : ℕ → Submodule K A} [∀ r, Module.Finite K (S r)] {F}
    (mul_mem : ∀ r, ∀ G ∈ S r, F * G ∈ S (r + 1)) (regular : ∀ G, F * G = 0 → G = 0)
    [Module.Finite K V] {L : ℕ → V →ₗ[K] A} {ρ : ℕ}
    (hL : ∀ r < ρ, ∀ v, L r v ∈ S (r + 1)) (many : finrank K (S ρ) < ρ * finrank K V) :
    ∃ r < ρ, ∃ v ≠ 0, F ∣ L r v := by
  -- Otherwise the maps `T (v, G) = L r v - F G` are injective, and each step adds `dim V`.
  by_contra! free
  have step (r) (lt : r < ρ) : finrank K (V × S r) ≤ finrank K (S (r + 1)) := by
    let T := ((L r).coprod (-.mulLeft K F ∘ₗ (S r).subtype)).codRestrict (S (r + 1))
      fun (v, G) ↦ add_mem (hL r lt v) (neg_mem (mul_mem r G G.2))
    refine T.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero T).2 fun (v, G) zero ↦ ?_)
    have eq : L r v = F * G := add_neg_eq_zero.1 congr($zero)
    obtain rfl : v = 0 := by_contra (free r lt v · ⟨G, eq⟩)
    simpa using regular G (by simp [← eq])
  have grows (r) (le : r ≤ ρ) : r * finrank K V ≤ finrank K (S r) := by
    induction r with
    | zero => simp
    | succ r ih => grw [← step r le, finrank_prod, ← ih (by omega), add_one_mul, add_comm]
  exact many.not_ge (grows ρ le_rfl)

/-- **The forms of degree `e` in an ideal of forms** are spanned by the multiples of degree `e` of
the generators by monomials: a subspace `W` that contains these multiples contains the part of
degree `e` of each member of the ideal. -/
theorem MvPolynomial.homogeneousComponent_mem_of_mem_span {ι : Type} {F : Set (MvPolynomial ι K)}
    {W : Submodule K (MvPolynomial ι K)} {p e} (mem : p ∈ Ideal.span F)
    (multiples : ∀ f ∈ F, ∃ d, f.IsHomogeneous d ∧ ∀ u, u.degree + d = e → monomial u 1 * f ∈ W) :
    homogeneousComponent e p ∈ W := by
  -- The ideal is spanned by all multiples, and the part of degree `e` of each is itself or zero.
  refine restrictScalars_span_le (N := W.comap _) (fun u f hf ↦ ?_) mem
  obtain ⟨d, form, multiple⟩ := multiples f hf
  have product : (monomial u 1 * f).IsHomogeneous (u.degree + d) :=
    (isHomogeneous_monomial 1 rfl).mul form
  simp +contextual [homogeneousComponent_of_mem product, ite_mem, multiple]

variable {r d u : ℕ} (pos : 0 < u)
include pos

/-- For `u > 0`, a monomial of degree `(d + r) u` in `r` variables is a multiple of the `u`-th power
of a monomial of degree `d`. -/
theorem Finsupp.exists_nsmul_le {α : Fin r →₀ ℕ} (eq : α.degree = (d + r) * u) :
    ∃ κ, κ.degree = d ∧ u • κ ≤ α := by
  -- Divide the exponents by `u` and round down. This leaves a degree of at least `d`.
  have large := calc (d + r) * u
    _ = ∑ i, α i := by rw [← eq, degree_eq_sum]
    _ ≤ ∑ i, u * (α i / u + 1) := Finset.sum_le_sum fun i _ ↦ (Nat.lt_mul_div_succ _ pos).le
    _ = ((α ⌊/⌋ u).degree + r) * u := by
      simp [degree_eq_sum, ← Finset.mul_sum, Finset.sum_add_distrib, mul_comm]
  obtain ⟨κ, le, κ_eq⟩ := (α ⌊/⌋ u).exists_le_degree_eq d (by simpa [pos] using large)
  exact ⟨κ, κ_eq, (le_floorDiv_iff_smul_le pos).1 le⟩

namespace MvPolynomial

omit pos in
instance : Module.Finite K (homogeneousSubmodule (Fin r) K d) :=
  .of_fg (homogeneousSubmodule_fg ..)

omit pos in
/-- **Macaulay's basis theorem.** The rank of a linear map `φ` on the forms of degree `d` is the
number of *standard monomials*: those of degree `d` that are not the leading monomial, for the
order `m`, of a form in the kernel of `φ`. -/
theorem rank_map_homogeneousSubmodule (m : MonomialOrder (Fin r))
    (φ : MvPolynomial (Fin r) K →ₗ[K] V) : Module.rank K ((homogeneousSubmodule _ K d).map φ) =
      .mk ↥({κ | κ.degree = d} \ m.degree '' {g | g ≠ 0 ∧ g.IsHomogeneous d ∧ φ g = 0}) := by
  -- The map `φ` is injective on the span `S` of the standard monomials.
  rw [(basisRestrictSupport K _).mk_eq_rank'']
  set B := {g | g ≠ 0 ∧ IsHomogeneous g d ∧ φ g = 0}
  set S := restrictSupport K (_ \ _)
  have form : S ≤ homogeneousSubmodule _ K d := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact restrictSupport_mono K Set.sdiff_subset
  have free : S ⊓ φ.ker = ⊥ := eq_bot_iff.2 fun g ⟨hg, zero⟩ ↦
    by_contra fun ne ↦ (hg (m.degree_mem_support ne)).2 ⟨g, ⟨ne, form hg, zero⟩, rfl⟩
  rw [← φ.rank_map_add_rank_inf_ker S, free, rank_bot, add_zero]
  -- And `S` spans modulo the kernel. Divide a form `P` by the forms in the kernel, with the
  -- remainder `R`, and take the parts of degree `d`.
  refine le_antisymm (rank_mono (φ.map_le_map_iff.2 fun P hP ↦ ?_)) (rank_mono (map_mono form))
  obtain ⟨q, R, eq, -, reduced : ∀ κ ∈ R.support, ∀ g ∈ B, ¬m.degree g ≤ κ⟩ :=
    m.div_set (B := B) (by simp +contextual [B]) P
  have remainder : homogeneousComponent d R ∈ S := fun κ mem ↦ by
    obtain ⟨degree, mem⟩ : κ.degree = d ∧ κ ∈ R.support := by
      simpa [coeff_homogeneousComponent] using mem
    exact ⟨degree, fun ⟨g, hg, lead⟩ ↦ reduced κ mem g hg lead.le⟩
  have multiples : homogeneousComponent d (P - R) ∈ φ.ker :=
    homogeneousComponent_mem_of_mem_span
      ((Finsupp.mem_span_iff_linearCombination _ B _).2 ⟨q, eq_sub_of_add_eq eq.symm⟩)
      fun g ⟨_, hg, zero⟩ ↦ ⟨d, hg, by simp +contextual [Finsupp.degree_eq_zero_iff, zero]⟩
  simpa [homogeneousComponent_eq_self hP] using add_mem_sup remainder multiples

open MonomialOrder in
/-- A bound for the Hilbert function of a power of an ideal. On the polynomials in `r` variables let
`φ` be a linear map and `π` an algebra map, and let `u > 0`. Suppose that `π g ^ u = 0` for each
form `g` of degree `d` with `φ g = 0`. Then the rank of `π` on the forms of degree `(d + r) u` is at
most the rank of `φ` on those of degree `d` times the rank of `π` on those of degree `r u`. For
example, `φ` and `π` may be the quotient maps by an ideal and by its `u`-th power. -/
theorem finrank_map_homogeneousSubmodule_le {π : MvPolynomial (Fin r) K →ₐ[K] A}
    {φ : MvPolynomial (Fin r) K →ₗ[K] V}
    (nilpotent : ∀ g, IsHomogeneous g d → φ g = 0 → π g ^ u = 0) :
    finrank K ((homogeneousSubmodule _ K ((d + r) * u)).map π.toLinearMap) ≤
      finrank K ((homogeneousSubmodule _ K d).map φ) *
        finrank K ((homogeneousSubmodule _ K (r * u)).map π.toLinearMap) := by
  -- Count standard monomials. Write one of degree `(d + r) u` for `π` as `(X ^ κ) ^ u X ^ β`.
  classical
  refine finrank_le_of_rank_le ?_
  simp only [Nat.cast_mul, finrank_eq_rank, rank_map_homogeneousSubmodule lex]
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (Cardinal.mk_image2_le (f := (u • · + ·)))
  rintro α ⟨degree, standard⟩
  obtain ⟨κ, κ_eq, le⟩ := Finsupp.exists_nsmul_le pos degree
  obtain ⟨β, rfl⟩ := exists_add_of_le le
  have β_eq : β.degree = r * u := by simpa [κ_eq, mul_comm u, add_mul] using degree
  rw [add_mul] at standard
  refine ⟨κ, ⟨κ_eq, ?_⟩, β, ⟨β_eq, ?_⟩, rfl⟩ <;> rintro ⟨g, ⟨ne, form, zero⟩, lead⟩
  · -- If `X ^ κ` led a form `g` in the kernel of `φ`, the monomial would lead `g ^ u X ^ β`.
    exact standard ⟨g ^ u * monomial β 1, ⟨by simp [ne],
      (form.pow u).mul (isHomogeneous_monomial 1 β_eq), by simp [nilpotent g form zero]⟩,
      by simp [degree_mul, degree_pow, degree_monomial, ne, lead]⟩
  · -- If `X ^ β` led a form `g` in the kernel of `π`, it would lead `(X ^ κ) ^ u g`.
    exact standard ⟨monomial κ 1 ^ u * g, ⟨by simp [ne],
      ((isHomogeneous_monomial 1 κ_eq).pow u).mul form, by simp_all⟩,
      by simp [degree_mul, degree_pow, degree_monomial, ne, lead]⟩

end MvPolynomial
