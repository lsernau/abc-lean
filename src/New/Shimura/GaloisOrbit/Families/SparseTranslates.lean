import Lib.Elimination.Tactic
import Lib.LinearAlgebra.Determinant.Cramer
import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.Padic.Interpolation

/-!
# A linear form that is very divisible on a positive proportion of an orbit

In the step "Dichotomy" a linear form on matrices is known to be very divisible by a prime `p` on a
positive proportion of the monodromy of a degeneration, and `MonodromyCongruence` needs this on all
of it. Let each element `g` of a group `G` move the vectors `f γ`, `γ ∈ G`, of a lattice of rank `n`
to the `f (g γ)` by a map `1 + p² Z`. Let `ψ` be a linear form with values in `ℤ_[p]`, and
`ε = ψ (f δ)` a nonzero value. Main result (`isSparse_mul_pow_dvd`): for each `K` there is a power
`q` of `p`, polynomial in `p K` for fixed `n`, such that `q ε` divides `ψ (f γ)` for at most a
proportion `1 / K` of the `γ`. So what divides the form on a larger proportion divides `q` times the
form everywhere. As `G` may be infinite, proportions are taken in its finite
quotients (`IsSparse`).

If `k` is prime to the order of a finite quotient of `G`, then `g ↦ g ^ k` permutes it. By averaging
over such `k`, a proportion can be computed on the *lines* `k ↦ g ^ k δ`. On a line the form is a
`p`-adic analytic function of `k`, which is small at few points (Skolem's method,
`Lib.Padic.Interpolation`). The lattice in use is that of matrices, multiplied on both sides
(`LevelLattice.isSparse_two_pow_mul_dvd`).
-/

open Submodule Set Function
open scoped Matrix Pointwise

variable {G : Type*} [Group G]

/-! ### Sparse properties -/

/-- The property `P` of elements of `G` is *sparse*, of density at most `1 / K`: a subset of a
finite quotient of `G` on whose whole preimage `P` holds has proportion at most `1 / K`. This is a
density for a group without an invariant measure. For example, membership of a subgroup `H` of
finite index is sparse exactly for `K ≤ [G : H]`. -/
def IsSparse (K : ℕ) (P : G → Prop) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (π : G →* Q), Surjective π →
    ∀ S : Set Q, (∀ γ, π γ ∈ S → P γ) → S.ncard * K ≤ Nat.card Q

variable {K : ℕ} {P P' : G → Prop}

theorem IsSparse.mono (h : IsSparse K P') (imp : ∀ γ, P γ → P' γ) : IsSparse K P :=
  fun Q _ _ π onto S holds ↦ h Q π onto S fun γ mem ↦ imp γ (holds γ mem)

/-- A property is sparse if a right translate of it is. -/
theorem IsSparse.of_mul_right (δ : G) (h : IsSparse K fun γ ↦ P (γ * δ)) : IsSparse K P := by
  intro Q _ _ π onto S holds
  rw [← ncard_image_of_injective S (mul_left_injective (π δ)⁻¹)]
  exact h Q π onto _ fun γ mem ↦ holds _ (by simpa using mem)

open Finset Classical in
/-- **Averaging over permutations.** Let a finite nonempty family of permutations of a finite set
`Ω` be given. If each point is sent into `B` by at most a proportion `1 / K` of the family, then `B`
has proportion at most `1 / K` in `Ω`. -/
theorem Set.ncard_mul_le_of_perm {T Ω : Type*} [Finite T] [Nonempty T] [Finite Ω]
    (π : T → Equiv.Perm Ω) {B : Set Ω} (few : ∀ ω, {t | π t ω ∈ B}.ncard * K ≤ Nat.card T) :
    B.ncard * K ≤ Nat.card Ω := by
  -- Count the pairs `(t, ω)` with `π t ω ∈ B`.
  have := Fintype.ofFinite T
  have := Fintype.ofFinite Ω
  have level (t) : #{ω | π t ω ∈ B} = B.ncard :=
    (card_equiv (π t) (by simp)).trans (ncard_eq_toFinset_card' B).symm
  refine le_of_mul_le_mul_left ?_ (Nat.card_pos (α := T))
  calc Nat.card T * (B.ncard * K) = (∑ t, #{ω | π t ω ∈ B}) * K := by simp [level, mul_assoc]
    _ = ∑ ω, #{t | π t ω ∈ B} * K := by simp only [card_filter, ← sum_mul, sum_comm (γ := T)]
    _ ≤ Nat.card T * Nat.card Ω := by
      simpa [mul_comm, ncard_eq_toFinset_card'] using sum_le_sum (s := .univ) fun ω _ ↦ few ω

/-- A subset `B` of a finite `G`-set `Ω` has at most `|Ω| / K` points if, for each `ω ∈ B`, the
return set `{γ | γ • ω ∈ B}` has density at most `1 / K`. In use, `Ω` is a set of branches that the
monodromy permutes. -/
theorem IsSparse.ncard_mul_le {Ω : Type} [Finite Ω] [MulAction G Ω] {B : Set Ω}
    (rare : ∀ ω ∈ B, IsSparse K fun γ : G ↦ γ • ω ∈ B) : B.ncard * K ≤ Nat.card Ω := by
  -- The group acts through a finite quotient `Q` of permutations; average over it. So it is enough
  -- that few members of `Q` move a given point `ω` into `B`.
  let Q := (MulAction.toPermHom G Ω).range
  suffices few : ∀ ω, {u : Q | u.1 ω ∈ B}.ncard * K ≤ Nat.card Q from ncard_mul_le_of_perm _ few
  intro ω
  obtain empty | ⟨⟨_, γ, rfl⟩, mem : γ • ω ∈ B⟩ := {u : Q | u.1 ω ∈ B}.eq_empty_or_nonempty
  · simp [empty]
  -- The orbit of `ω` meets `B` in `γ • ω`: translate the return set of that point.
  have returns : IsSparse K fun g : G ↦ g • ω ∈ B :=
    .of_mul_right γ (by simpa only [mul_smul] using rare _ mem)
  exact returns Q _ (MonoidHom.rangeRestrict_surjective _) _ fun _ ↦ id

open Finset Classical in
/-- **Density on lines.** Let `K s ≤ φ(m)`, for Euler's function `φ`. Suppose that on
each line `k ↦ g ^ k` the property `P` holds for at most `s` exponents `k` that are
incongruent modulo `m`. Then `P` has density at most `1 / K`. -/
theorem IsSparse.of_forall_card_le {s m : ℕ} [NeZero m] (le : K * s ≤ m.totient)
    (few : ∀ g (T : Finset ℕ), (∀ k ∈ T, P (g ^ k)) →
      (T : Set ℕ).Pairwise (¬ · ≡ · [MOD m]) → #T ≤ s) :
    IsSparse K P := fun Q _ _ π onto S holds ↦ by
  -- Each unit `t` modulo `m` lifts to an exponent `k t` that is prime to the order of `Q`.
  have lift (t : (ZMod m)ˣ) : ∃ k : ℕ, (Nat.card Q).Coprime k ∧ (k : ZMod m) = t := by
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_left m (Nat.card Q)) t
    exact ⟨u.1.val, (ZMod.val_coe_unit_coprime u).coprime_mul_right_right.symm,
      by simp [ZMod.unitsMap]⟩
  choose k coprime residue using lift
  have apart : Pairwise (¬ k · ≡ k · [MOD m]) := fun t t' ↦ by
    simp [← ZMod.natCast_eq_natCast_iff, residue, Units.val_inj]
  -- The powers `u ↦ u ^ k t` permute `Q`; average over them.
  refine ncard_mul_le_of_perm (fun t ↦ powCoprime (coprime t)) (onto.forall.2 fun g ↦ ?_)
  -- The exponents `k t` that send `π g` into `S` give points of one line at which `P` holds.
  have on_line (t) (mem : t ∈ ({t | π g ^ k t ∈ S} : Finset _)) : P (g ^ k t) :=
    holds _ (by simpa using mem)
  have line : #{t | π g ^ k t ∈ S} ≤ s := by
    rw [← card_image_of_injective (f := k) _ fun t t' eq ↦ apart.eq (by simp [eq, Nat.ModEq])]
    exact few g _ (forall_mem_image.2 on_line)
      (by simpa only [coe_image] using (apart.set_pairwise _).image)
  have count : #{t | π g ^ k t ∈ S} * K ≤ m.totient := by grw [line, ← le, mul_comm]
  simpa [ncard_eq_toFinset_card'] using count

/-! ### Groups of level `p²` -/

open Module in
/-- **A form on an orbit is rarely much more divisible than a given nonzero value.** Let each
`g ∈ G` move the vectors `f γ` of a lattice of rank `n` to the `f (g γ)` by a map `1 + p² Z`. Let
`ψ (f δ) ≠ 0`, and let `s > 2 n`, a number of points on a line that is enough for Skolem's
method. If `K s ≤ p ^ a`, then the `γ` at which `ψ (f γ)` is a multiple of
`p ^ ((a + 3) s) ψ (f δ)` have density at most `1 / K`. -/
theorem isSparse_mul_pow_dvd {p : ℕ} [prime : Fact p.Prime] {V : Type} [AddCommGroup V]
    [Free ℤ V] [Module.Finite ℤ V] {ψ : V →ₗ[ℤ] ℤ_[p]} {f : G → V} {δ : G}
    (level : ∀ g, ∃ Z : End ℤ V, ∀ γ, f (g * γ) = (p ^ 2 • Z + 1) (f γ)) (ne : ψ (f δ) ≠ 0)
    {s a : ℕ} (lt : 2 * finrank ℤ V < s) (le : K * s ≤ p ^ a) :
    IsSparse K fun γ ↦ ψ (f δ) * p ^ ((a + 3) * s) ∣ ψ (f γ) := by
  -- Count on lines through `δ`, with exponents that are incongruent modulo `p ^ (a + 1)`.
  have totient : K * s ≤ (p ^ (a + 1)).totient := by
    rw [Nat.totient_prime_pow_succ prime.1]
    exact le.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt prime.1.one_lt))
  refine .of_mul_right δ (.of_forall_card_le totient fun g T multiple apart ↦ ?_)
  -- The line is an orbit of `1 + p² Z`, so Skolem's method bounds the number of multiples on it.
  obtain ⟨Z, moves⟩ := level g
  have power (k) : ((p ^ 2 • Z + 1) ^ k) (f δ) = f (g ^ k * δ) := by
    simpa only [pow_apply_eq_iterate, mul_left_iterate] using
      (Semiconj.iterate_right moves k δ).symm
  exact (Z.card_lt_of_mul_pow_dvd ne lt apart (by simpa only [power] using multiple)).le
