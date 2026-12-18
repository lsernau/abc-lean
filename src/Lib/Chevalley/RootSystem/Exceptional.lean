import Lib.Chevalley.RootSystem.Irreducible

/-!
# Minuscule coweights in the root systems of type `E`

This file bounds the norms of the minuscule coweights of `E₆`, `E₇`, `E₈` without the
classification. Here `H` is a split simple Lie algebra over `ℤ` (`ChevalleyLattice`) whose coroots
all have the Killing norm `2 u`. The *norm* of a coweight `ν` is `H.form ν ν / u`, so coroots have
norm two, and `H.degree ν α` is `⟨α, ν⟩`. A coweight is *minuscule* if all roots take the values
`0`, `± 1` on it. *Type `E`* is defined by the condition that every nonzero coweight has norm more
than one (`IsTypeE`). Then no nonzero coweight is shorter than a minuscule one
(`IsTypeE.eq_zero_of_form_self_lt`), a minuscule coweight has norm less than two
(`IsTypeE.form_self_lt`), and no two nonzero ones are orthogonal (`IsTypeE.form_ne_zero`).

The roots orthogonal to a root `α` form an irreducible system that spans `α^⊥`. So on `α^⊥` the sum
of the squares of the roots `β` at `60°` from `α` is a multiple `r` of the norm, by a form of
Schur's lemma (`IsTypeE.exists_card_inter_acuteRoots_eq`, `IsTypeE.sum_degree_smul_coroot`). Compare
a nonzero minuscule coweight of norm `N` with the coroot `ν` of such a root:
`r (2 - N) = ∑ (⟨β, ν⟩² - ⟨β, ν⟩) = 4` (`IsTypeE.mul_sub_form_self_of_mem_minuscule`).
`Lib.Chevalley.RootSystem.Deligne` gives a criterion for type `E`, and
`New.Extras.MumfordTate.CoweightEmbedding` uses the bounds.
-/

open Matrix Finset

namespace ChevalleyLattice

variable {n : ℕ} (H : ChevalleyLattice n)

/-- The root system has type `E`: it is irreducible (or empty), all coroots have the Killing norm
`2 u`, and no nonzero coweight has Killing norm at most `u`. This excludes the types `A` and `D`,
where the first fundamental coweight has Killing norm at most `u`, and leaves `E₆`, `E₇`, `E₈` and
the empty root system. -/
structure IsTypeE (u : ℤ) : Prop extends H.IsSimplyLaced u where
  /-- Every nonzero coweight has Killing norm more than `u`, which is half that of a coroot. -/
  lt_form : ∀ ν ≠ 0, u < H.form ν ν

/-- The indices of the roots that take the value one on the coroot of `α`. In a simply laced root
system these are the roots at `60°` from `α`. -/
noncomputable def acuteRoots (α : Fin n) : Finset (Fin n) := {β | H.degree (H.coroot α) β = 1}

variable {H} {u t : ℤ} {α β γ : Fin n} {ν μ ρ : Fin H.rank → ℤ}

theorem mem_acuteRoots : β ∈ H.acuteRoots α ↔ H.degree (H.coroot α) β = 1 := by simp [acuteRoots]

/-- The map `β ↦ α - β` permutes the roots at `60°` from `α`. -/
theorem exists_perm_acuteRoots (root : H.wt α ≠ 0) : ∃ τ : Equiv.Perm (Fin n),
    (∀ β, β ∈ H.acuteRoots α ↔ τ β ∈ H.acuteRoots α) ∧
      ∀ β ∈ H.acuteRoots α, ∀ ν, H.degree ν (τ β) = H.degree ν α - H.degree ν β := by
  refine ⟨(MulAction.toPerm (H.reflection α)).trans (H.oppositeRoot_involutive.toPerm _), ?_⟩
  simp +contextual [mem_acuteRoots, degree_reflection_smul, degree_coroot_self root, mul_two]

/-- The values of the roots at `60°` from `α` on a coweight orthogonal to `α` add up to zero. -/
theorem sum_acuteRoots_eq_zero (root : H.wt α ≠ 0) (perp : H.degree ν α = 0) :
    ∑ β ∈ H.acuteRoots α, H.degree ν β = 0 := by
  obtain ⟨τ, mem, degree_eq⟩ := exists_perm_acuteRoots root
  rw [← neg_eq_self, ← sum_neg_distrib]
  exact sum_equiv τ mem fun β hβ ↦ by simp [degree_eq β hβ, perp]

/-! ### Simply laced lattices -/

namespace IsSimplyLaced

variable (laced : H.IsSimplyLaced u)
include laced

/-- The coroot of a root `γ` orthogonal to `α` is an eigenvector of the quadratic form `∑ β²`,
summed over the roots at `60°` from `α`: for every `ν`, `∑ ⟨β, γ^∨⟩ ⟨β, ν⟩ = r ⟨γ, ν⟩`, where `r`
is the number of roots at `60°` from both `α` and `γ`. -/
theorem sum_degree_coroot_mul_degree (root : H.wt γ ≠ 0) (perp : H.degree (H.coroot α) γ = 0) (ν) :
    ∑ β ∈ H.acuteRoots α, H.degree (H.coroot γ) β * H.degree ν β =
      #(H.acuteRoots α ∩ H.acuteRoots γ) * H.degree ν γ := by
  -- These roots differ from `± γ`, so their values `y` on its coroot are `0` or `± 1`.
  let y := H.degree (H.coroot γ)
  have values (β) (hβ : β ∈ H.acuteRoots α) : y β = -1 ∨ y β = 0 ∨ y β = 1 := by
    have le {k} (oblique : H.degree (H.coroot α) k ≠ 0) : y k ≤ 1 :=
      laced.degree_coroot_le_one fun eq ↦ oblique (by rwa [eq])
    grind [mem_acuteRoots, le (k := β), le (k := H.oppositeRoot β), degree_oppositeRoot]
  -- The reflection `σ` in `γ` permutes these roots and negates the terms `f` of the difference.
  let σ : Equiv.Perm (Fin n) := MulAction.toPerm (H.reflection γ)
  let f (β) := y β * H.degree ν β - if y β = 1 then H.degree ν γ else 0
  have odd (β) (hβ : β ∈ H.acuteRoots α) : -f β = f (σ β) := by
    obtain eq | eq | eq := values β hβ <;>
      simp [f, y, σ, degree_reflection_smul, degree_coroot_self root,
        show H.degree (H.coroot γ) β = _ from eq]
  have zero : ∑ β ∈ H.acuteRoots α, f β = 0 := by
    rw [← neg_eq_self, ← sum_neg_distrib]
    exact sum_equiv σ (by simp [σ, mem_acuteRoots, degree_reflection_smul, perp]) odd
  -- The second parts of the terms add up to `r ⟨γ, ν⟩`.
  simpa [f, y, sub_eq_zero, ← mem_acuteRoots] using zero

/-- Let `γ` lie at `60°` from the root `α`. Then `∑ (⟨β, γ^∨⟩² - ⟨β, γ^∨⟩) = 4`, summed over the
roots `β` at `60°` from `α`. -/
theorem sum_degree_coroot_sq_sub (root : H.wt α ≠ 0) (hγ : γ ∈ H.acuteRoots α) :
    ∑ β ∈ H.acuteRoots α, (H.degree (H.coroot γ) β ^ 2 - H.degree (H.coroot γ) β) = 4 := by
  -- The values `y` at `β` and `τ β = α - β` add up to one. Write `γ = τ δ`.
  obtain ⟨τ, mem, sum⟩ := exists_perm_acuteRoots root
  set y := H.degree (H.coroot γ)
  have one : y α = 1 := (laced.degree_coroot_comm ..).trans (mem_acuteRoots.1 hγ)
  have two : y γ = 2 := degree_coroot_self (wt_ne_zero_of_degree_eq_one (mem_acuteRoots.1 hγ))
  obtain ⟨δ, rfl⟩ := τ.surjective γ
  -- At roots other than `γ` and `δ` both values are at most one, so they are `0` and `1`.
  have values (β) (hβ : β ∈ H.acuteRoots α) (other : β ≠ τ δ ∧ β ≠ δ) : y β = 0 ∨ y β = 1 := by
    grind [laced.degree_coroot_le_one other.1, laced.degree_coroot_le_one (τ.injective.ne other.2)]
  -- So only the terms of `γ` and `δ` remain, with the values `2` and `-1`. Each term is two.
  have minus_one : y δ = -1 := by grind
  rw [sum_eq_add_of_mem _ δ hγ] <;> grind

/-- Let the root `α` vanish on the coweights `ν` and `ρ`, and let every root orthogonal to `α`
vanish on at least one of them. Then one of the two has the same absolute value on all roots at
`60°` from `α`. -/
theorem abs_degree_const_on_acuteRoots_or (root : H.wt α ≠ 0) (perp : H.degree ν α = 0)
    (perp' : H.degree ρ α = 0)
    (apart : ∀ δ, H.degree (H.coroot α) δ = 0 → H.degree ν δ = 0 ∨ H.degree ρ δ = 0) :
    (∃ t, ∀ β ∈ H.acuteRoots α, |H.degree ν β| = t) ∨
    ∃ t, ∀ β ∈ H.acuteRoots α, |H.degree ρ β| = t := by
  -- One of `γ` and `α - γ` is at an acute angle from `β`, so differs from it by some `δ` that
  -- is zero or a root orthogonal to `α`.
  have same {β γ} (hβ : β ∈ H.acuteRoots α) (hγ : γ ∈ H.acuteRoots α) :
      |H.degree ν β| = |H.degree ν γ| ∨ |H.degree ρ β| = |H.degree ρ γ| := by
    obtain ⟨τ, mem, degree_eq⟩ := exists_perm_acuteRoots root
    wlog pos : 0 < H.degree (H.coroot β) γ generalizing γ with close
    · have pos' : 0 < H.degree (H.coroot β) (τ γ) := by
        linarith [degree_eq γ hγ (H.coroot β), laced.degree_coroot_comm β α, mem_acuteRoots.1 hβ]
      simpa [degree_eq γ hγ, perp, perp'] using close ((mem γ).1 hγ) pos'
    obtain ⟨δ, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos pos
    have split (x) : H.degree x β = H.degree x γ + H.degree x δ := degree_add_degree sum
    obtain zero | zero := apart δ (by grind [mem_acuteRoots]) <;> simp [split, zero]
  -- If `|ν|` tells `j` from `β` and `|ρ|` tells `k` from `β`, then both tell `j` from `k`.
  by_contra! ⟨varies, varies'⟩
  obtain ⟨β, hβ, -⟩ := varies 0
  obtain ⟨j, hj, ne⟩ := varies |H.degree ν β|
  obtain ⟨k, hk, ne'⟩ := varies' |H.degree ρ β|
  grind only [same hj hβ, same hk hβ, same hj hk]

end IsSimplyLaced

/-! ### The roots at `60°` from a root, in type `E` -/

namespace IsTypeE

variable (exceptional : H.IsTypeE u)
include exceptional

section

variable (root : H.wt α ≠ 0)
include root

/-- In type `E`, a short coweight orthogonal to a root `α` that has constant absolute value on the
roots at `60°` from `α` is zero. Precisely, let `ν` vanish on `α` and have the absolute value `t` on
these roots. Suppose that either `t = 0`, or `ν` is no longer than `t α^∨`, whose Killing norm is
`t² · 2 u`. Then `t = 0` and `ν = 0`. It follows that the roots orthogonal to `α` span `α^⊥` and
form an irreducible system. -/
theorem eq_zero_of_abs_degree_eq (perp : H.degree ν α = 0)
    (const : ∀ β ∈ H.acuteRoots α, |H.degree ν β| = t)
    (le : t ≠ 0 → H.form ν ν ≤ t * t * (2 * u)) : t = 0 ∧ ν = 0 := by
  -- If `t ≠ 0`, then `(α^∨ + ν / t) / 2` is a nonzero coweight of norm at most one.
  have two := degree_coroot_self root
  -- The values of `t α^∨ + ν` are `0` or `2 t` on the roots at an acute angle from `α`, and these
  -- generate the root lattice.
  have dvd (k) (pos : 0 < H.degree (H.coroot α) k) : 2 * t ∣ H.degree (t • H.coroot α + ν) k := by
    obtain rfl | other := eq_or_ne k α
    · simp [two, perp, mul_comm, -zsmul_eq_mul]
    have one : H.degree (H.coroot α) k = 1 := (exceptional.degree_coroot_le_one other).antisymm pos
    obtain value | value := eq_or_eq_neg_of_abs_eq (const k (mem_acuteRoots.2 one))
    all_goals simp [one, value, two_mul, -zsmul_eq_mul]
  obtain ⟨x, eq⟩ : ∃ x, t • H.coroot α + ν = (2 * t) • x :=
    exists_eq_smul_of_dvd exceptional.isSimple (coroot_ne_zero root) dvd
  -- If `t ≠ 0`, the quotient `x` is a nonzero coweight of norm at most one.
  suffices t = 0 by simpa [this] using eq
  by_contra ne
  have norm : t * t * (2 * u) + H.form ν ν = t * t * (4 * H.form x x) := by
    have square := congr(H.form $eq $eq)
    simp only [form_add_self, map_smul, LinearMap.smul_apply, exceptional.form_coroot, two, perp,
      smul_eq_mul] at square
    linarith
  have x_ne : x ≠ 0 := fun zero ↦ by
    simpa [zero, two, perp, ne, -zsmul_eq_mul] using congr(H.degree $eq α)
  have short : H.form x x ≤ u := le_of_mul_le_mul_left (by linarith [le ne]) (mul_self_pos.2 ne)
  exact short.not_gt (exceptional.lt_form x x_ne)

/-- In type `E`, every root `α` has a root at `60°` from it. -/
theorem acuteRoots_nonempty : (H.acuteRoots α).Nonempty := by
  by_contra! empty
  simpa [empty, degree, exceptional.pos.le] using
    exceptional.eq_zero_of_abs_degree_eq root (ν := 0) (t := 1)

/-- A coweight that vanishes on the root `α` and on all roots orthogonal to `α` is zero. -/
theorem eq_zero_of_degree_eq_zero (perp : H.degree ν α = 0)
    (zero : ∀ δ, H.degree (H.coroot α) δ = 0 → H.degree ν δ = 0) : ν = 0 := by
  -- It is `± t` on the roots at `60°`, so its norm is at most that of `t α^∨`, term by term.
  obtain ⟨t, const⟩ : ∃ t, ∀ β ∈ H.acuteRoots α, |H.degree ν β| = t := by
    simpa using exceptional.abs_degree_const_on_acuteRoots_or root perp perp fun δ hδ ↦
      .inl (zero δ hδ)
  have term (k) : H.degree ν k * H.degree ν k ≤
      t * t * (H.degree (H.coroot α) k * H.degree (H.coroot α) k) := by
    -- The left side is zero, or `± k` is at `60°` from `α`.
    wlog nonneg : 0 ≤ H.degree (H.coroot α) k generalizing k with positive
    · simpa using positive (H.oppositeRoot k) (by simpa using le_of_not_ge nonneg)
    obtain vanishes | sees := eq_or_ne (H.degree ν k) 0
    · simp [vanishes, mul_nonneg, mul_self_nonneg]
    have other : k ≠ α := fun eq ↦ sees (by rwa [eq])
    have one : H.degree (H.coroot α) k = 1 :=
      (exceptional.degree_coroot_le_one other).antisymm (nonneg.lt_of_ne' (mt (zero k) sees))
    simp [← const k (mem_acuteRoots.2 one), one]
  have le : H.form ν ν ≤ t * t * (2 * u) := by
    rw [← exceptional.form_coroot_self α root, form_apply, form_apply, mul_sum]
    exact sum_le_sum fun k _ ↦ term k
  exact (exceptional.eq_zero_of_abs_degree_eq root perp const fun _ ↦ le).2

/-- The number `r` of roots at `60°` from both `α` and a root `γ` orthogonal to `α` does not depend
on `γ`, because the roots orthogonal to `α` form an irreducible system. -/
theorem exists_card_inter_acuteRoots_eq : ∃ r, ∀ γ, H.wt γ ≠ 0 → H.degree (H.coroot α) γ = 0 →
    #(H.acuteRoots α ∩ H.acuteRoots γ) = r := by
  -- The coroots are eigenvectors. Two that are not orthogonal have the same eigenvalue `f`.
  let f (k) := #(H.acuteRoots α ∩ H.acuteRoots k)
  have joined {j δ} (hj : H.degree (H.coroot α) j = 0) (hδ : H.degree (H.coroot α) δ = 0)
      (near : H.degree (H.coroot j) δ ≠ 0) : f δ = f j := by
    refine Int.ofNat_inj.1 (mul_right_cancel₀ near ?_)
    rw [← exceptional.sum_degree_coroot_mul_degree (wt_ne_zero_of_degree_ne_zero near) hδ,
      exceptional.degree_coroot_comm,
      ← exceptional.sum_degree_coroot_mul_degree (wt_ne_zero_of_degree_coroot near) hj]
    simp only [mul_comm]
  -- If `f j ≠ f k`, no root orthogonal to `α` is oblique to both. So one of the two coroots is
  -- `± t` on all roots at `60°`; but it is too short for that, by `eq_zero_of_abs_degree_eq`.
  by_contra! differ
  obtain ⟨k, hk, perp', -⟩ := differ 0
  obtain ⟨j, hj, perp, ne : f j ≠ f k⟩ := differ (f k)
  have apart (δ) (hδ : H.degree (H.coroot α) δ = 0) :
      H.degree (H.coroot j) δ = 0 ∨ H.degree (H.coroot k) δ = 0 := by
    by_contra! near
    exact ne ((joined perp hδ near.1).symm.trans (joined perp' hδ near.2))
  have varies {j} (hj : H.wt j ≠ 0) (perp : H.degree (H.coroot j) α = 0) :
      ¬ ∃ t, ∀ β ∈ H.acuteRoots α, |H.degree (H.coroot j) β| = t := by
    rintro ⟨t, const⟩
    refine coroot_ne_zero hj (exceptional.eq_zero_of_abs_degree_eq root perp const fun ne ↦ ?_).2
    rw [← exceptional.form_coroot_self j hj]
    exact le_mul_of_one_le_left (form_self_nonneg _) (mul_self_pos.2 ne)
  rw [exceptional.degree_coroot_comm] at perp perp'
  exact (exceptional.abs_degree_const_on_acuteRoots_or root perp perp' apart).elim
    (varies hj perp) (varies hk perp')

-- Exactly `r` roots lie at `60°` from both `α` and any given root orthogonal to `α`.
variable {r : ℕ} (count : ∀ γ, H.wt γ ≠ 0 → H.degree (H.coroot α) γ = 0 →
  #(H.acuteRoots α ∩ H.acuteRoots γ) = r)
include count

/-- **A form of Schur's lemma for the roots orthogonal to `α`.** Let exactly `r` roots lie at `60°`
from both `α` and `γ`, for each root `γ` orthogonal to `α` (some `r` does so, by
`exists_card_inter_acuteRoots_eq`). Then on `α^⊥` the operator `ρ ↦ ∑ ⟨β, ρ⟩ β^∨`, summed over the
roots at `60°` from `α`, is the scalar `r`. -/
theorem sum_degree_smul_coroot (hρ : H.degree ρ α = 0) :
    ∑ β ∈ H.acuteRoots α, H.degree ρ β • H.coroot β = (r : ℤ) • ρ := by
  -- The root `α` and the roots orthogonal to it vanish on the difference of the two sides.
  have value (k) : H.degree (∑ β ∈ H.acuteRoots α, H.degree ρ β • H.coroot β - (r : ℤ) • ρ) k =
      ∑ β ∈ H.acuteRoots α, H.degree (H.coroot k) β * H.degree ρ β - r * H.degree ρ k := by
    simp only [exceptional.degree_coroot_comm k, map_sub, map_smul]
    simp [mul_comm, -zsmul_eq_mul]
  refine sub_eq_zero.1 (exceptional.eq_zero_of_degree_eq_zero root ?_ fun k orthogonal ↦ ?_)
  · -- On `α` the sum is `∑ ⟨β, ρ⟩ = 0`.
    rw [value, sum_congr rfl fun β hβ ↦ by rw [mem_acuteRoots.1 hβ, one_mul]]
    simp [sum_acuteRoots_eq_zero root hρ, hρ]
  obtain zero | hk := eq_or_ne (H.wt k) 0
  · simp [degree, zero]
  · -- The coroot of `k` is an eigenvector for the eigenvalue `r`.
    rw [value, exceptional.sum_degree_coroot_mul_degree hk orthogonal, count k hk orthogonal,
      sub_self]

/-! ### Minuscule coweights -/

/-- **The norm of a minuscule coweight.** In type `E`, with coroots of Killing norm `2 u`, let
exactly `r` roots lie at `60°` from both `α` and `γ`, for each root `γ` orthogonal to `α`. Then the
norm `N = H.form μ μ / u` of a minuscule coweight `μ ≠ 0` is `2 - 4 / r`. In `E₆` this is `4 / 3`,
with `r = 6`, and in `E₇` it is `3 / 2`, with `r = 8`. -/
theorem mul_sub_form_self_of_mem_minuscule (hμ : μ ∈ H.minuscule) (ne : μ ≠ 0) :
    r * (2 * u - H.form μ μ) = 4 * u := by
  -- Let `ν` be the coroot of a root `ε` at `60°` from `α`.
  obtain ⟨ε, hε⟩ := exceptional.acuteRoots_nonempty root
  let ν := H.coroot ε
  have one : H.degree ν α = 1 := (exceptional.degree_coroot_comm ..).trans (mem_acuteRoots.1 hε)
  have norm : H.form ν ν = 2 * u :=
    exceptional.form_coroot_self ε (wt_ne_zero_of_degree_eq_one (mem_acuteRoots.1 hε))
  -- A conjugate `x` of `μ` takes the value one on `α`, so zero or one on the roots at `60°`.
  obtain ⟨w, one'⟩ := exists_degree_apply_eq_one exceptional.isSimple hμ ne root
  replace hμ := apply_mem_minuscule w hμ
  rw [← form_map_map w μ μ]
  set x := w μ
  -- Apply Schur's lemma to `ν - x`, and take the product with `ρ = ν + x - α^∨`.
  let ρ := ν + x - H.coroot α
  have term (β) (hβ : β ∈ H.acuteRoots α) :
      H.degree (ν - x) β * H.degree ρ β = H.degree ν β ^ 2 - H.degree ν β := by
    have values : H.degree x β = 0 ∨ H.degree x β = 1 := by
      grind [mem_acuteRoots, hμ β, abs_degree_sub_degree_coroot_le_one hμ one' β]
    obtain eq | eq := values <;> simp [ρ, mem_acuteRoots.1 hβ, eq] <;> ring
  have product : H.form (ν - x) ρ = H.form ν ν - H.form x x := by
    simp [ρ, form_comm _ (H.coroot α), form_comm x ν, exceptional.form_coroot, one, one']
    ring
  calc _ = H.form (∑ β ∈ H.acuteRoots α, H.degree (ν - x) β • H.coroot β) ρ := by
        rw [exceptional.sum_degree_smul_coroot root count (by simp [one, one']),
          LinearMap.map_smul₂, product, norm, smul_eq_mul]
    _ = u * ∑ β ∈ H.acuteRoots α, H.degree (ν - x) β * H.degree ρ β := by
        simp [exceptional.form_coroot, mul_sum, mul_left_comm u, -zsmul_eq_mul]
    _ = _ := by rw [sum_congr rfl term, exceptional.sum_degree_coroot_sq_sub root hε, mul_comm]

end

variable (hμ : μ ∈ H.minuscule) (hν : ν ∈ H.minuscule)
include hμ

/-- In type `E`, a minuscule coweight is shorter than a coroot: its Killing norm is less than
`2 u`. -/
theorem form_self_lt : H.form μ μ < 2 * u := by
  obtain rfl | ne := eq_or_ne μ 0
  · simpa using exceptional.pos
  obtain ⟨α, root⟩ := H.exists_wt_ne_zero ne
  obtain ⟨r, count⟩ := exceptional.exists_card_inter_acuteRoots_eq root
  have pos : 0 < r * (2 * u - H.form μ μ) := by
    linarith [exceptional.mul_sub_form_self_of_mem_minuscule root count hμ ne, exceptional.pos]
  exact sub_pos.1 (pos_of_mul_pos_right pos (Nat.cast_nonneg _))

/-- In type `E`, no nonzero coweight is shorter than a minuscule one. So all nonzero minuscule
coweights have the same norm. -/
theorem eq_zero_of_form_self_lt (shorter : H.form ρ ρ < H.form μ μ) : ρ = 0 := by
  -- Otherwise `ρ` is minuscule too, and both norms `N` solve `r (2 - N) = 4`.
  by_contra ρ_ne
  have hρ : ρ ∈ H.minuscule :=
    exceptional.mem_minuscule_of_form_self_lt (shorter.trans (exceptional.form_self_lt hμ))
  have μ_ne : μ ≠ 0 := fun zero ↦ (form_self_nonneg ρ).not_gt (by simpa [zero] using shorter)
  obtain ⟨α, root⟩ := H.exists_wt_ne_zero μ_ne
  obtain ⟨r, count⟩ := exceptional.exists_card_inter_acuteRoots_eq root
  have eq := exceptional.mul_sub_form_self_of_mem_minuscule root count hμ μ_ne
  have r_ne : r ≠ 0 := fun zero ↦ by simp [zero, exceptional.pos.ne'] at eq
  simpa [← eq, r_ne, shorter.ne] using
    exceptional.mul_sub_form_self_of_mem_minuscule root count hρ ρ_ne

include hν

/-- In type `E`, two minuscule coweights whose Killing product is at least `u` in absolute value,
half the Killing norm of a coroot, are equal or opposite. -/
theorem eq_or_eq_neg_of_le_abs_form (le : u ≤ |H.form μ ν|) : μ = ν ∨ μ = -ν := by
  -- Their difference or their sum is shorter than `μ`.
  have lt := exceptional.form_self_lt hν
  rw [← sub_eq_zero, ← add_eq_zero_iff_eq_neg]
  exact (le_abs.1 le).imp
    (fun _ ↦ exceptional.eq_zero_of_form_self_lt hμ (by linarith [H.form_sub_self μ ν]))
    fun _ ↦ exceptional.eq_zero_of_form_self_lt hμ (by linarith [H.form_add_self μ ν])

/-- In type `E`, two nonzero minuscule coweights are not orthogonal. -/
theorem form_ne_zero (μ_ne : μ ≠ 0) (ν_ne : ν ≠ 0) : H.form μ ν ≠ 0 := fun perp ↦ by
  -- Otherwise some root `i` is `± 1` on both. The reflection `x` of `ν` in it has the product `± u`
  -- with `μ`, so `x = ± μ` and `μ` has the norm `u`.
  obtain ⟨i, sees, sees'⟩ := exists_degree_ne_zero (exceptional.isSimple μ_ne) ν_ne
  have one {ρ} (hρ : ρ ∈ H.minuscule) (ne : H.degree ρ i ≠ 0) : |H.degree ρ i| = 1 :=
    (hρ i).antisymm (abs_pos.2 ne)
  let x := H.reflection i ν
  have product : |H.form x μ| = u := by
    simp [x, reflection_apply, perp, form_comm ν, exceptional.form_coroot, one hμ sees,
      one hν sees', abs_of_pos exceptional.pos, -zsmul_eq_mul]
  have norm : H.form μ μ = u := by
    obtain eq | eq : x = μ ∨ x = -μ :=
      exceptional.eq_or_eq_neg_of_le_abs_form (apply_mem_minuscule _ hν) hμ product.ge
    all_goals simpa [eq, abs_of_nonneg (form_self_nonneg μ)] using product
  exact (exceptional.lt_form μ μ_ne).ne' norm

end IsTypeE

end ChevalleyLattice
