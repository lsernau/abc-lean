import New.Period.Translates.AuxiliaryForms.Main
import New.Period.Translates.Determinant.Main
import New.Period.Translates.SliceIsogeny.Colour
import New.Period.Translates.SliceIsogeny.Hypersurfaces

/-!
# The determinant method on powers of the domain

This file turns the interpolation determinant of `Determinant.Main` into the bound that the two
translates lemma needs: a prime `r` is polynomially bounded
(`IsBoundedQuasiSplit.le_of_forcesVanishing`, where the hypotheses are listed; used in
`NearlyCommutes`). `𝔛` is the hermitian domain of `𝔤 ⊗ F`, `Γ` its group of integral automorphisms,
and the `β i` are Hecke maps. For a set of points, count the linear conditions for a combination of
auxiliary forms to vanish on it to high order; the *total* is the count for all of `𝔛`. The proof is
the chain `total ≲ count y ≤ 2 count z ≲ total / r`.

The model is `Γ = SL₂(ℤ)`, with a CM point `z` and the projection `m` onto its line in `𝔰𝔩₂`. A
*colour* is a linear condition `φ (g m g⁻¹) = c` modulo `r` on `g ∈ Γ` (`Colour`). For each colour
count on the points `g β i y`, or `g β i z`, with `g` of this colour, and take the mean over
colours.
1. Let zeros on the orbits `Γ(r) β i y` spread to a set `Ξ` (`ForcesVanishing`, a zero estimate)
   kept by a unipotent `γ` that does not commute with `m` modulo `r`. The `g γ ^ j` show `r`
   conjugates of `m`, so for half of the colours one of them gives the conditions on `g Ξ`. These
   span all conditions, so the mean count at `y` is at least half the total.
2. Let forms of given degree and height (*dominated* forms, `IsDominatedForm`) vanish at `y` if they
   have zeros of high order on a set `Z` (`ForcesZeroAt`, Liouville's inequality along the isogeny
   modulo `p`). Then the count at `y` is at most twice that at some `z ∈ Z`.
3. The points `β i z` commute with small matrices, so zeros spread to them from a few points and
   their images under the centraliser of `m` modulo `r`. The conditions at `g β i z` are thus
   bounded in terms of `g m g⁻¹`, which satisfies the share `1 / r` of the colours.

Why powers? Step 2 chooses `z` after the colours are fixed, and each `z` has its own conjugate of
`m`. So `Γ` acts on some `𝔽_r ^ A`, these conjugates give vectors `w ≠ 0` of one subspace `W`, and a
colour of `g` is a linear form that kills the whole graph of `g` on `W`. Only the share `1 / |W|` of
the forms kills a given graph, so step 1 needs `|W|` graphs that meet in zero, while `γ` has `r`
powers. Tuples in `Γ ^ κ`, with `|A|` positions for each of several maps `γ t`, supply them, and the
forms live on `(𝔛 × 𝔛) ^ κ`, with conditions at points of the diagonal `𝔛 ^ κ` (`colourCount`).
-/

open Matrix Matrix.GeneralLinearGroup Set Module Submodule Pointwise

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {j : ℕ}

/-- If forms with zeros of high order on `Ξ'` vanish on `Ξ` (`ForcesVanishing`), the same holds for
the images of the two sets under an integral automorphism. -/
theorem ForcesVanishing.image {c Ξ Ξ'} (spread : D.ForcesVanishing c Ξ' Ξ) (β : D.aut) :
    D.ForcesVanishing c (β • Ξ') (β • Ξ) := by
  rintro Λ _ l F hF vanishes ⟨_, mem⟩ ⟨y, hy, rfl⟩
  have aut := isRealAut_coe β
  lift y to D.domain using (smul_mem_smul_set_iff (a := β)).1 (aut.image_domain.ge mem)
  -- The translate of `F` by `β` is a form for the normal core of `Λ`, with zeros on `Ξ'`.
  have form : aut.slashHom l F ∈ D.formSpace Λ.normalCore l :=
    slashHom_coe_mem_formSpace (formSpace_anti Λ.normalCore_le hF) β
  have order (x : D.domain) (hx : x.1 ∈ Ξ') : aut.slashHom l F ∈ D.vanishingIdeal x (c * (l + 1)) :=
    aut.slashHom_mem_vanishingIdeal.2 (vanishes _ ⟨x, hx, rfl⟩)
  -- So it vanishes at `y ∈ Ξ`, and `F` vanishes at `β y`.
  exact aut.slashHom_apply_eq_zero_iff.1 (spread inferInstance l _ form order y hy)

variable {r : ℕ} [Fact r.Prime] {A : Type} [Fintype A]

/-- The *count* of the set `Ξ`. Let the integral automorphisms act by `ρ` on `𝔽_r ^ A`, with a
subspace `W`. For each `g` take the linear conditions on the products of two functions `Ψ` to vanish
to order `j` at the points `(ξ, ξ)`, `ξ ∈ g Ξ` (`jetConditions`). Their tensor product along a tuple
`h` consists of the conditions at the product of the sets `h c Ξ`. Add these spaces over the tuples
of one colour (`colourSpace`), and their dimensions over all colours. -/
noncomputable def colourCount (ρ : D.aut →* End (ZMod r) (A → ZMod r))
    (W : Submodule (ZMod r) (A → ZMod r)) (κ : Type) [Fintype κ] {ι : Type} (Ψ : ι → D.holomorphic)
    (Ξ : Set (Fin n → ℝ)) (j : ℕ) : ℕ :=
  ∑ f : W.Colour κ, finrank ℂ (ρ.colourSpace (fun g ↦ D.jetConditions Bool Ψ (g • Ξ) j) f)

/-!
From here on `X` is the extension of scalars `𝔤 ⊗ F` to a totally real field. An *auxiliary family*
`Ψ` (`IsAuxiliaryFamily`) consists of the forms, for a group `Λ`, from which the determinant is
built. It is made for orders of vanishing near `m`, and its estimates lose powers of a factor `Q`.
The total of the head is `diagonalConditionCount Ψ j ^ card κ`.

A picture, for a modular curve: let the points `β i z` be CM points, each with the projection onto
its own line in `𝔰𝔩₂` as its matrix. This matrix determines the point. If it has a small
denominator, the point lies in one of few orbits of the modular group. So modulo `Λ` all translates
give few times `[Γ : Λ]` points. Together they impose at most their number times the conditions at
one point, and that is about the number of all conditions.
-/

variable {T : D.CongruenceTower} {X : D.WeilRestriction}
    {ρ : X.datum.aut →* End (ZMod r) (A → ZMod r)}
  {W : Submodule (ZMod r) (A → ZMod r)} {Y c : ℕ} {κ θ ι : Type} [Fintype κ] [Fintype θ]
  {Ξ Ξ' : Set (Fin X.lieDim → ℝ)} {β : ι → GL (Fin X.lieDim) ℚ} {γ : θ → X.datum.aut}

/-- The count does not grow when a set is replaced by its orbit under a group `Γ'` that acts
trivially. -/
theorem colourCount_orbit_le {k} {Ψ : Fin k → X.datum.holomorphic} {Γ'} (trivial : Γ' ≤ ρ.ker) :
    colourCount ρ W κ Ψ (Zariski.orbit Γ' Ξ) j ≤ colourCount ρ W κ Ψ Ξ j := by
  -- The translate of the orbit by `g` is the union of the sets `g n Ξ`, `n ∈ Γ'`.
  have union (g : X.datum.aut) : g • Zariski.orbit Γ' Ξ = ⋃ n : Γ', (g * n) • Ξ := by
    simp [← iUnion_smul_set, smul_set_iUnion, mul_smul, iUnion_subtype]
  refine Finset.sum_le_sum fun f _ ↦ Submodule.finrank_mono (iSup₂_le fun h kills ↦ ?_)
  simp only [union, jetConditions_iUnion]
  refine (tensor_iSup_le _).trans (iSup_le fun n ↦ ?_)
  -- The tuple of the `h c * n c` has the colours of `h`.
  have same (c) : ρ (h c * n c) = ρ (h c) := by rw [map_mul, trivial (n c).2, mul_one]
  exact le_iSup₂_of_le (fun c ↦ h c * n c) (by simpa only [same] using kills) le_rfl

namespace CongruenceTower.IsAuxiliaryFamily

variable {m k Q : ℕ} {Λ : Subgroup X.datum.aut} {Ψ : Fin k → X.datum.holomorphic}
  (aux : T.IsAuxiliaryFamily X Λ m Ψ Y Q)
include aux

/-- **Lower bound.** Let forms of weight `l` vanish everywhere if they vanish to order `c (l + 1)`,
`c < Q`, on all translates of `Ξ`, and on `Ξ` if they vanish to order `l + 1` on `Ξ'`
(`ForcesVanishing`). Let maps `γ t` keep `Ξ`, have `r`-th powers that act trivially, and fix no
vector but zero in `W`. Index the tuples by the pairs of a `t` and a coordinate in `A`. Then the
mean count of `Ξ'` in the order `m Q ^ 4` is at least half of the total in the order `m`. -/
theorem card_mul_diagonalConditionCount_pow_le (c_lt : c < Q)
    (fills : X.datum.ForcesVanishing c (Zariski.orbit (⊤ : Subgroup X.datum.aut) Ξ) univ)
    (spreads : X.datum.ForcesVanishing 1 Ξ' Ξ) (keeps : ∀ t, γ t ∈ MulAction.stabilizer _ Ξ)
    (order : ∀ t, ρ (γ t) ^ r = 1) (free : ∀ w ∈ W, (∀ t, ρ (γ t) w = w) → w = 0) :
    Nat.card (W.Colour (θ × A)) * X.datum.diagonalConditionCount Ψ m ^ Fintype.card (θ × A) ≤
      2 * colourCount ρ W (θ × A) Ψ Ξ' (m * Q ^ 4) := by
  -- The conditions on the translates `g Ξ` span all conditions.
  let C (Z j) := X.datum.jetConditions Bool Ψ Z j
  have two_le := aux.two_le
  have total : C univ m ≤ ⨆ g : X.datum.aut, C (g • Ξ) (m * Q ^ 2) :=
    (aux.jetConditions_le m le_rfl c c_lt (fills.mono Zariski.subset_orbit subset_rfl)).trans_eq
      (by simp [C, ← jetConditions_iUnion, ← iUnion_smul_set])
  -- If `h` keeps `Ξ`, zeros spread from `g h Ξ'` to `g h Ξ = g Ξ`.
  have spread (g) (h) (keeps : h ∈ MulAction.stabilizer X.datum.aut Ξ) :
      C (g • Ξ) (m * Q ^ 2) ≤ C ((g * h) • Ξ') (m * Q ^ 2 * Q ^ 2) :=
    aux.jetConditions_le _ (by bound) 1 two_le <|
      (spreads.image (g * h)).mono Zariski.subset_orbit (by rw [mul_smul, keeps])
  -- So the stabiliser of `Ξ`, which has no fixed vector in `W`, gives half of the total.
  calc _ ≤ Nat.card (W.Colour (θ × A)) *
        finrank ℂ ↥(⨆ g : X.datum.aut, C (g • Ξ) (m * Q ^ 2)) ^ Fintype.card (θ × A) := by
        grw [diagonalConditionCount, Submodule.finrank_mono total]
    _ ≤ 2 * colourCount ρ W (θ × A) Ψ Ξ' (m * Q ^ 2 * Q ^ 2) :=
        MonoidHom.card_mul_pow_le_sum_finrank_colourSpace keeps order free spread
    _ = _ := by ring_nf

/-- **Upper bound.** Let `j ≥ m` and `c < Q`, and let `Λ` act trivially. Let `H` be the stabiliser
of a vector `w ≠ 0` of `W`, and let forms of weight `l` vanish on `Ξ` if they vanish to order
`c (l + 1)` on the orbit `H 𝒩` of a finite set. Then the mean count of `Ξ` in the order `j` is at
most `(i |𝒩| (j Q ^ 2) ^ (2 d)) ^ |κ| / r`. Here `i` is the index of `Λ` and `d = dim 𝔛`; the
exponent is `2 d` because each point `ξ` counts as the point `(ξ, ξ)` of `𝔛 × 𝔛`. -/
theorem mul_colourCount_le (le_j : m ≤ j) (c_lt : c < Q) (level : Λ ≤ ρ.ker) {w} (mem : w ∈ W)
    (ne : w ≠ 0) {𝒩 : Finset (Fin X.lieDim → ℝ)}
    (forces : X.datum.ForcesVanishing c ({g | ρ g w = w} • (𝒩 : Set _)) Ξ) :
    r * colourCount ρ W κ Ψ Ξ j ≤ Nat.card (W.Colour κ) *
      (Λ.index * 𝒩.card * ((j * Q ^ 2) ^ X.datum.dim) ^ 2) ^ Fintype.card κ := by
  -- Let `δ` run over representatives of the right cosets of `Λ`. Sort the points `δ x`, `x ∈ 𝒩`, by
  -- the vector `δ w`.
  classical
  have := aux.finiteIndex
  obtain ⟨Δ, cosets, -, card⟩ := Λ.exists_transversal ⊤
  let P (v) := {σ ∈ Δ ×ˢ 𝒩 | ρ σ.1 w = v}
  let U (v) := X.datum.jetConditions Bool Ψ ((P v).image fun σ ↦ σ.1 • σ.2) (j * Q ^ 2)
  -- Zeros spread to `g Ξ` from `g H 𝒩`, which lies in the orbit under `Λ` of the points for `g w`.
  have le (g) : X.datum.jetConditions Bool Ψ (g • Ξ) j ≤ U (ρ g w) := by
    refine aux.jetConditions_le j le_j c c_lt ((forces.image g).mono ?_ subset_rfl)
    rintro _ ⟨_, ⟨h, fixes : ρ h w = w, x, hx, rfl⟩, rfl⟩
    obtain ⟨⟨⟨a, ha⟩, δ, hδ⟩, eq⟩ := cosets.2 ⟨g * h, trivial⟩
    replace eq : a * δ = g * h := congr($eq.1)
    have same : ρ δ w = ρ g w := by simpa [show ρ a = 1 from level ha, fixes] using congr(ρ $eq w)
    have point : (δ, x) ∈ P (ρ g w) := by simpa [P, same] using ⟨hδ, hx⟩
    exact ⟨a, ha, _, Finset.mem_image_of_mem _ point, by simpa [mul_smul] using! congr($eq • x)⟩
  -- Each of the `i |𝒩|` points imposes few conditions.
  have sorted : Λ.index * 𝒩.card = ∑ v, (P v).card := by
    rw [← Λ.relIndex_top_right, ← card, ← Finset.card_product]
    exact Finset.card_eq_sum_card_fiberwise (by simp)
  have all : ∑ v, finrank ℂ (U v) ≤ Λ.index * 𝒩.card * ((j * Q ^ 2) ^ X.datum.dim) ^ 2 := by
    grw [finrank_jetConditions_le, Finset.card_image_le, Fintype.card_bool, sorted, Finset.sum_mul]
  grw [← all]
  exact MonoidHom.mul_sum_finrank_colourSpace_le mem ne le

/-- **The determinant for counts.** Let the set `Z` force dominated forms to vanish at `y` with a
slope `c < Q` (`ForcesZeroAt`), let `|κ| ≤ Q`, and let the Hecke maps `β i` have denominators at
most `2 ^ Y`. Then the count of the points `β i y` in the order `m Q ^ 4` is at most
twice that of the points `β i z` in the order `m Q ^ 14`, for some `z ∈ Z`. -/
theorem exists_colourCount_le {y Z} (c_lt : c < Q) (forces : T.ForcesZeroAt c Z y)
    (card : Fintype.card κ ≤ Q) (hβ : ∀ i, β i ∈ X.datum.autDenLE (2 ^ Y)) :
    ∃ z ∈ Z, colourCount ρ W κ Ψ (range (β · • X.diagonalPoint y)) (m * Q ^ 4) ≤
      2 * colourCount ρ W κ Ψ (range (β · • X.diagonalPoint z)) (m * Q ^ 14) := by
  -- The conditions at the images under the Hecke maps `g (β i)` have dominated jets. So have their
  -- sums over `i`, and the sums of tensor products of these, with the logarithmic height `e`.
  let j := m * Q ^ 4
  let V (g : X.datum.aut) (x : D.domain) (i) :=
    X.datum.jetConditions Bool Ψ (g • range (β · • X.diagonalPoint x)) i
  have moved (g : X.datum.aut) (i) : toRat g.1 * β i ∈ X.datum.autDenLE (2 ^ Y) := by
    simpa using mul_mem_autDenLE (toRat_mem_autDenLE g one_pos) (hβ i)
  have points (g : X.datum.aut) (x : Fin X.lieDim → ℝ) :
      g • range (β · • x) = ⋃ i, {(toRat g.1 * β i) • x} := by
    simp [smul_set_range, mul_smul, Subgroup.smul_def]
  have one (g) : T.HasDominatedJets (V g) y j (2 * (j * Q)) := by
    simpa only [V, points, jetConditions_iUnion] using
      .iSup fun i ↦ aux.hasDominatedJets _ (moved g i) y
  let e := Fintype.card κ * (2 * (j * Q))
  have tuples (f : W.Colour κ) : T.HasDominatedJets (fun x i ↦ ρ.colourSpace (V · x i) f) y j e :=
    .iSup fun h ↦ .iSup fun _ ↦ .tensor fun c ↦ one (h c)
  -- There are `(k ^ 2) ^ #κ` products, at most `2 ^ e`. The order `j Q ^ 10 = m Q ^ 14` is high
  -- enough.
  have two_le := aux.two_le
  have pos : 0 < j := by positivity [aux.pos]
  classical
  have few : Fintype.card (κ → Bool → Fin k) ≤ 2 ^ e :=
    calc _ = (k ^ 2) ^ Fintype.card κ := by simp
      _ ≤ (((2 ^ Q) ^ j) ^ 2) ^ Fintype.card κ := by
        grw [← Nat.le_self_pow (by omega) (2 ^ Q), aux.card_le]
      _ = _ := by ring
  have order := calc 2 * c * (3 * e + 1) + e
    _ ≤ 2 * (c + 1) * (3 * e + 1) := by lia
    _ ≤ 2 * Q * (3 * (Q * (2 * (j * Q))) + j * Q ^ 2) := by
        unfold e
        gcongr <;> bound
    _ ≤ j * (2 ^ 7 * Q ^ 3) := by lia
    _ ≤ m * Q ^ 14 := by grw [two_le, mul_assoc, ← pow_add, ← pow_add]
  exact forces.exists_sum_finrank_le tuples few order

end CongruenceTower.IsAuxiliaryFamily

/-- **The determinant method on powers.** Let the tower be quasi-split and bounded by `σ s`, with
the same exponents for `σ` and `τ` (`hT`). Let `τ s` bound the field `F` (`hF`), and let the Hecke
maps `β i` of `𝔤 ⊗ F` have denominators at most `2 ^ τ s`. Let the integral automorphisms act by `ρ`
on `𝔽_r ^ A` with a subspace `W`, `r ≤ 2 ^ τ s`, those of level `r` trivially. Suppose the
following.
* (`liouville`) Dominated forms with zeros of high order on `Z` vanish at `y`, with the slope `τ s`
  (`ForcesZeroAt`).
* (`spreads`, `keeps`, `order`, `free`) Forms of weight `l` with zeros of order `l + 1` on the
  orbits `Γ(r) β i y` vanish on a set `Ξ` that meets the domain. Maps `γ t` keep `Ξ`, their `r`-th
  powers act trivially, and they fix no vector but zero in `W`. Their number times `|A|` is at most
  `τ.dim s`.
* (`marks`) For each `z ∈ Z` the points `β i z` commute with matrices `M i` of denominator at most
  `τ s` whose Hilbert–Schmidt norm at `β i z` is at most that of the identity (`IsHodgeMatrix`), and
  the maps that conjugate one of these to another fix a vector `w ≠ 0` of `W`.
Then `r ≤ τ (s + 2 * 10 ^ 8 + 100)`; read this as a polynomial in `τ s` (`GrowthScale`). It bounds a
power of the factor `Q = τ (s + 2 * 10 ^ 8)` of `exists_isAuxiliaryFamily`. -/
theorem CongruenceTower.IsBoundedQuasiSplit.le_of_forcesVanishing {σ τ : GrowthScale} {s : ℕ}
    (hT : T.IsBoundedQuasiSplit σ τ s) (hF : X.F.IsSmallNumberField τ s)
    (hβ : ∀ i, β i ∈ X.datum.autDenLE (2 ^ τ s))
    (r_le : r ≤ 2 ^ τ s) (level : X.datum.congruenceSubgroup r ≤ ρ.ker) {y Z}
    (liouville : T.ForcesZeroAt (τ s) Z y) {p₀} (mem : p₀ ∈ Ξ ∩ X.datum.domain)
    (spreads : X.datum.ForcesVanishing 1
      (Zariski.orbit (X.datum.congruenceSubgroup r) (range (β · • X.diagonalPoint y))) Ξ)
    (keeps : ∀ t, γ t ∈ MulAction.stabilizer _ Ξ) (order : ∀ t, ρ (γ t) ^ r = 1)
    (free : ∀ w ∈ W, (∀ t, ρ (γ t) w = w) → w = 0)
    (card : Fintype.card (θ × A) ≤ τ.dim s)
    (marks : ∀ z ∈ Z, ∃ w ∈ W, w ≠ 0 ∧ ∃ M : ι → Matrix _ _ ℚ,
      (∀ i, X.datum.IsHodgeMatrix (M i) (β i • X.diagonalPoint z) ∧ (M i).den ≤ τ s) ∧
      ∀ (g : X.datum.aut) i i', SemiconjBy (toRat g.1).1 (M i) (M i') → ρ g w = w) :
    r ≤ τ (s + 2 * 10 ^ 8 + 100) := by
  -- We may assume `Q ≤ r`. Count the conditions on an auxiliary family at the points `β i x`, up
  -- to powers of `Q`.
  set Q := τ (s + 2 * 10 ^ 8) with hQ
  obtain le_Q | Q_le := le_total r Q
  · exact le_Q.trans (τ.mono le_self_add)
  obtain ⟨Λ, Λ_le, m, k, Ψ, aux : T.IsAuxiliaryFamily X Λ m Ψ (τ s) Q⟩ :=
    hT.exists_isAuxiliaryFamily hF ⟨Q_le, r_le⟩
  have disc : X.datum.DiscrLE τ (s + 89) := (hT.hasSmallSpecialBasePoint_datum hF).discrLE
  have two_le := aux.two_le
  have lt_Q {u} (le : u < s + 2 * 10 ^ 8 := by omega) : τ u < Q := τ.strictMono le
  -- Tuples have the length `e`, and there are `O` colours.
  set e := Fintype.card (θ × A)
  let O := Nat.card (W.Colour (θ × A))
  let count (x : D.domain) := colourCount ρ W (θ × A) Ψ (range (β · • X.diagonalPoint x))
  let total := X.datum.diagonalConditionCount Ψ m ^ e
  -- At `y` the mean count is at least half of the total, as zeros on an orbit spread to the domain.
  -- The maps of level `r` act trivially, so do not add to the count.
  have fills : X.datum.ForcesVanishing _ (Zariski.orbit (⊤ : Subgroup X.datum.aut) Ξ) univ :=
    forcesVanishing_univ disc mem
  have lower : O * total ≤ 2 * count y (m * Q ^ 4) :=
    (aux.card_mul_diagonalConditionCount_pow_le lt_Q fills spreads keeps order free).trans
      (Nat.mul_le_mul_left 2 (colourCount_orbit_le level))
  -- At some `z` the count, in a higher order, is at least half of that.
  obtain ⟨z, hz, compare⟩ : ∃ z ∈ Z, count y (m * Q ^ 4) ≤ 2 * count z (m * Q ^ 14) :=
    aux.exists_colourCount_le lt_Q liouville (by small) hβ
  -- But there zeros spread from the orbit of a small set `𝒩` under the stabiliser of `w`.
  obtain ⟨w, w_mem, w_ne, M, hodge, fixes⟩ := marks z hz
  obtain ⟨𝒩, card_𝒩, net⟩ := exists_forcesVanishing_isHodgeMatrix (H := {g | ρ g w = w}) disc ⊤
    (forall_mem_range.2 fun i ↦ (hodge i).2.trans (τ.mono le_self_add))
    (fun g _ ↦ forall_mem_range.2 fun i ↦ forall_mem_range.2 (fixes g i))
  rw [Subgroup.index_top, mul_one] at card_𝒩
  have upper : r * count z (m * Q ^ 14) ≤
      O * (Λ.index * 𝒩.card * ((m * Q ^ 14 * Q ^ 2) ^ X.datum.dim) ^ 2) ^ e :=
    aux.mul_colourCount_le (by bound) lt_Q (Λ_le.trans level) w_mem w_ne
      (net.mono subset_rfl (range_subset_iff.2 fun i ↦ ⟨_, ⟨i, rfl⟩, (hodge i).1⟩))
  -- There are at least `μ / Q` conditions in each factor. Compare and cancel `O μ ^ e`.
  let μ := Λ.index * (m ^ X.datum.dim) ^ 2
  have many : μ ^ e ≤ Q ^ e * total :=
    (Nat.pow_le_pow_left aux.index_mul_le e).trans_eq (mul_pow ..)
  have pos : 0 < O * μ ^ e := by
    positivity [show 0 < O from Nat.card_pos, aux.pos, aux.finiteIndex.index_ne_zero]
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc r * (O * μ ^ e)
    _ ≤ r * Q ^ e * (O * total) := by grw [many, mul_left_comm O, mul_assoc]
    _ ≤ 4 * Q ^ e * (r * count z (m * Q ^ 14)) := by
        grw [lower, compare]
        lia
    _ ≤ 4 * (Q * 𝒩.card * ((Q ^ 16) ^ X.datum.dim) ^ 2) ^ e * (O * μ ^ e) := by
        -- The order is `m Q ^ 16`; the index of `Λ` and the powers of `m` make up `μ`.
        grw [upper]
        exact le_of_eq (by ring)
    _ ≤ τ (s + 2 * 10 ^ 8 + 100) * (O * μ ^ e) := by
        -- The loss is a polynomial in `Q` and `|𝒩|`, with the small exponents `dim 𝔛` and `e`.
        gcongr
        small [X.datum.dim_le_rank.trans disc.dim_le]

end HermitianDatum
