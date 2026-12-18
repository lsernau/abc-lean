import Lib.Hermitian.Adele.Marking
import New.Shimura.GaloisOrbit.Isolated
import Lib.Hermitian.SliceConjugation.Stable

/-!
# Degrees of isolated points, and descent of complexity

This file has the parts of the inductive step, on the Mumford–Tate algebra `mt y`, by which
`New.Period.Main` proves step 16, "Large orbits" (for towers see `UniformizedModel.Tower`). Here
`X ⊆ 𝔤_ℝ` is a hermitian symmetric domain. A rational subalgebra `U` with `[y, U_ℝ] ⊆ U_ℝ` has a
*slice* `X ∩ (y + U_ℝ)` and a *denominator*, that of the Killing-orthogonal projection onto `U`. The
*hull* of `y` is the least special subdomain through it, and its *complexity* the denominator of the
normaliser `N(mt y)`, which cuts out the hull. Bounds are values `σ s` of a `GrowthScale`:
read `σ (s + c)` as polynomial in `σ s`, while `σ.dim s` bounds exponents and dimensions.

The step, assembled in `IsBoundedQuasiSplit.exists_mumfordTateAlgebra_lt`: if `y` has small degree
and a small slice, there is a point `x` of small degree with `mt x ⊊ mt y` whose complexity bounds
that of `y`. A *small slice* (`HasSmallSlice`) is that of an ideal `U` of `mt y`, of small
denominator and not central; a Galois degeneration gives one. A point `x` of it has `mt y = U + mt
x`, and `mt x ⊊ mt y` if a maximal torus `C` of `U` fixes `x`
(`mumfordTateAlgebra_lt_of_mem_slice`). A subalgebra `R` of `𝔤 × 𝔤` of small denominator determines
`x` from `y` in `X × X` (`IsTorusAt.isIsolatedInFiber`), and likewise for the conjugates; so `x` has
small degree (`IsIsolatedInFiber.exists_isDefinedOver`). The same `R` pulls `N(mt x)` back to `N(mt
y)` (`mem_normalizer_mumfordTateAlgebra_iff`), so carries the bound back
(`complexity_le_of_preimage`). Example: on `X₁ × X₂` with `U = 𝔤₂`, move `(y₁, y₂)` to `(y₁, x₂)`
for a CM point `x₂` of small discriminant. The correspondence `R` resembles a *descent* of
`New.Mixed.Descent.Basic` (`IsDescent`), but that notion is not used here, and the induction runs on
`mt y`. `SmallSlice` shows where small slices come from; its head may be read first.
-/

open Matrix NumberField Module IntermediateField HermitianDatum.CongruenceTower

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {T : D.CongruenceTower}
    {T' : D'.CongruenceTower}
  {σ : GrowthScale} {s B : ℕ} {x y : Fin n → ℝ} {x' y' : Fin n' → ℝ} {k : IntermediateField ℚ ℂ}
  {U : Submodule ℚ (Fin n → ℚ)} {φ : ℂ ≃+* ℂ} {u : T.K} {v : T'.K}

/-- Isolation passes to conjugates. Let the subalgebra `R` isolate `x` in the directions `U`:
`[x, R] ⊆ R_ℝ`, and the elements of `U` that normalise `R` commute with `x`. Let
`φ ∈ Aut ℂ` take `x` to `y`, acting on level structures by the marking `u`, an automorphism of
`𝔤 ⊗ ℤ̂`. If `u` maps `U ⊗ 𝔸_f` onto itself, then some subalgebra `R'`, the image of `R` under `u`,
isolates `y` in the directions `U` and has the same denominator. -/
theorem IsIsolatedBySubalgebra.of_marking {R} (isolated : D.IsIsolatedBySubalgebra R U x)
    (marking : T.Marking φ x y u) (keeps : U.IsAdelicImage u.1 U) :
    ∃ R', D.IsIsolatedBySubalgebra R' U y ∧ D.den R' = D.den R := by
  obtain ⟨R', stable', image⟩ :=
    exists_isNormalisedSubalgebra_isAdelicImage marking isolated.toIsNormalisedSubalgebra
  -- The marking keeps the denominator, and carries `N(R) ∩ U` onto `N(R') ∩ U` and the stabiliser
  -- of `x` onto that of `y`.
  refine ⟨R', ⟨stable', ?_⟩, image.den_eq⟩
  exact ((image.transporter image).inf keeps).mono marking.isAdelicImage_stabilizer
    isolated.le_stabilizer

/-- Let `(x, x')` be *isolated in its fibre*: a subalgebra `R` of `𝔤 × 𝔤'` isolates it in the
directions `0 × 𝔤'`, so that `R` and `x` determine `x'`. If `φ ∈ Aut ℂ` takes `x` to `y` and `x'` to
`y'`, with markings `u` and `v`, then a subalgebra of the same denominator isolates `(y, y')` in its
fibre, as the marking `u ⊕ v` of the pair preserves `0 × 𝔤'`. -/
theorem IsIsolatedInFiber.of_marking {R} (isolated : D.IsIsolatedInFiber D' R x x')
    (marking : T.Marking φ x y u) (marking' : T'.Marking φ x' y' v) :
    ∃ R', D.IsIsolatedInFiber D' R' y y' ∧ (D.prod D').den R' = (D.prod D').den R := by
  have pair := marking_prod marking marking'
  have keeps : (sndFactor n n').IsAdelicImage (.directSum (u.1, v.1)) (sndFactor n n') := by
    -- The first block `u a` of the image of `(a, b)` vanishes if and only if `a` does.
    simp [Submodule.isAdelicImage_iff, Fin.forall_append, directSum_mulVec_append,
      mem_piBaseChange_sndFactor, Function.comp_def,
      (mulVec_injective_of_isUnit u.1.isUnit).eq_iff' (mulVec_zero _)]
  exact IsIsolatedBySubalgebra.of_marking isolated pair keeps

/-! ### Degrees -/

section

variable (reduces : D.SiegelSetCovers T.Γ (σ s))
include reduces

/-- **A point isolated in all directions has small degree.** Let `n ≤ σ.dim s`, let every point of
`X` have a `Γ`-translate in the Siegel set with constant `σ s`, and let a subalgebra of denominator
at most `σ s` isolate `x` in all directions, as a maximal torus does a special point. Then every
number field `k ∋ ζ` has an extension of relative degree at most `σ (s + 34)` over which `x` is
defined. -/
theorem IsIsolatedBySubalgebra.exists_isDefinedOver
    (isolated : D.IsIsolatedBySubalgebra U ⊤ x) (den : D.den U ≤ σ s) (dim_le : n ≤ σ.dim s)
    [FiniteDimensional ℚ k] (ζ_mem : T.ζ ∈ k) :
    ∃ k₁ ≥ k, T.IsDefinedOver k₁ x ∧ finrank ℚ k₁ ≤ σ (s + 34) * finrank ℚ k := by
  -- Each conjugate `y` of `x` is among the points counted: a subalgebra `U'` isolates it too.
  refine exists_isDefinedOver_of_encard_le ζ_mem isolated.mem reduces
    (D.encard_isIsolatedBySubalgebra_le ⊤ x dim_le) fun _ _ y _ marking => ⟨by simp, ?_⟩
  obtain ⟨U', isolated' : D.IsIsolatedBySubalgebra U' ⊤ y, same : D.den U' = D.den U⟩ :=
    isolated.of_marking marking (by simp [Submodule.isAdelicImage_iff])
  exact ⟨U', isolated', same.trans_le den⟩

/-- **A point isolated over `y` has small degree over the field of `y`.** Let `n + n' ≤ σ.dim s`,
let all points of `X` and `X'` have translates in the Siegel sets with constant `σ s`, and let a
subalgebra `R` of `𝔤 × 𝔤'` of denominator at most `σ s` determine `y'` over `y`
(`IsIsolatedInFiber`), as the graph of a morphism does. If `y` is defined over `k` and `k` contains
the field of definition `ℚ(ζ)` of `T'`, then `y'` is defined over an extension of `k` of relative
degree at most `σ (s + 34)`: its conjugates over `k` are isolated over one translate of `y` in the
Siegel set. -/
theorem IsIsolatedInFiber.exists_isDefinedOver {R} (isolated : D.IsIsolatedInFiber D' R y y')
    (den : (D.prod D').den R ≤ σ s) (reduces' : D'.SiegelSetCovers T'.Γ (σ s))
    (dim_le : n + n' ≤ σ.dim s) (hy : T.IsDefinedOver k y) (ζ_mem : T'.ζ ∈ k) :
    ∃ k₁ ≥ k, T'.IsDefinedOver k₁ y' ∧ finrank ℚ k₁ ≤ σ (s + 34) * finrank ℚ k := by
  have := hy.finiteDimensional
  obtain ⟨γ, hγ, reduced : γ • y ∈ D.siegelSet 1 (σ s)⟩ := reduces hy.mem
  refine exists_isDefinedOver_of_encard_le ζ_mem (append_mem_domain_prod.1 isolated.mem).2 reduces'
    (encard_isIsolatedInFiber_le dim_le reduced) fun φ fixes x' _ marking => ?_
  -- An automorphism `φ` over `k` that takes `y'` to `x'` fixes `y`, so also takes it to `γ y`.
  obtain ⟨u, fixing : T.Marking φ y y u⟩ := hy.exists_marking fixes
  obtain ⟨R', isolated' : D.IsIsolatedInFiber D' R' (γ • y) x', same⟩ :=
    isolated.of_marking (marking_act_right fixing ⟨γ, hγ⟩) marking
  exact ⟨R', isolated', same.trans_le den⟩

end

variable (T') in
/-- If `y` is defined over the number field `k` and a subalgebra `R` of `𝔤 × 𝔤'` determines `y'`
over `y` (`IsIsolatedInFiber`), then `y'` is defined over a finite extension of `k`. -/
theorem CongruenceTower.IsDefinedOver.exists_of_isIsolatedInFiber {R} (hy : T.IsDefinedOver k y)
    (isolated : D.IsIsolatedInFiber D' R y y') : ∃ k' ≥ k, T'.IsDefinedOver k' y' := by
  -- The denominator of `R` and the ranks are small at some level `s` of a scale `σ`.
  let σ := GrowthScale.slowest
  obtain ⟨s, reduces, reduces', den, dim_le⟩ : ∃ s, D.SiegelSetCovers T.Γ (σ s) ∧
      D'.SiegelSetCovers T'.Γ (σ s) ∧ (D.prod D').den R ≤ σ s ∧ n + n' ≤ σ.dim s := by
    refine Filter.Eventually.exists (f := .atTop) ?_
    filter_upwards [eventually_siegelSetCovers T.Γ σ, eventually_siegelSetCovers T'.Γ σ,
      σ.eventually_le ((D.prod D').den R), (D.prod D').eventually_sizeLE σ] with s hD hD' den size
    exact ⟨hD, hD', mod_cast den, size.dim_le⟩
  -- Adjoin `ζ` to `k`; the result is a number field, over which the degree is bounded.
  have := hy.finiteDimensional
  have := adjoin.finiteDimensional (K := ℚ) T'.isIntegral_ζ.tower_top
  have ζ_mem : T'.ζ ∈ k ⊔ ℚ⟮T'.ζ⟯ := le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)
  obtain ⟨k', le : k ⊔ ℚ⟮T'.ζ⟯ ≤ k', defined, -⟩ :=
    isolated.exists_isDefinedOver reduces den reduces' dim_le (hy.mono le_sup_left) ζ_mem
  exact ⟨k', le_sup_left.trans le, defined⟩

/-! ### Slices in the hull -/

variable (D y) in
/-- The point `y` has a *small slice*: its Mumford–Tate algebra has an ideal `U`, of denominator at
most `B`, that is not central. Then `X ∩ (y + U_ℝ)` is a weakly special subdomain of positive
dimension, a factor of the hull of `y`. The induction for large Galois orbits descends along it. -/
def HasSmallSlice (B : ℕ) : Prop :=
  ∃ U, U.IsIdeal (D.mumfordTateAlgebra y) ∧ D.den U ≤ B ∧ ¬ U ≤ D.stabilizer y

theorem HasSmallSlice.mono {B'} (moves : D.HasSmallSlice y B) (le : B ≤ B') :
    D.HasSmallSlice y B' :=
  have ⟨U, ideal, den, moves⟩ := moves
  ⟨U, ideal, den.trans le, moves⟩

/-- If the normaliser of a subalgebra `R` with `[x, R] ⊆ R_ℝ` commutes with `x`, then so does
`mt x`, which it contains. So `x` has no small slice (`HasSmallSlice`), whatever the bound. -/
theorem IsIsolatedBySubalgebra.not_hasSmallSlice {R}
    (isolated : D.IsIsolatedBySubalgebra R ⊤ x) : ¬ D.HasSmallSlice x B := by
  have fixes : R.normalizer ≤ D.stabilizer x := by simpa using isolated.le_stabilizer
  exact fun ⟨U, ideal, _, moves⟩ ↦
    moves (ideal.le.trans (isolated.mumfordTateAlgebra_le_normalizer.trans fixes))

section Ideal

variable (ideal : U.IsIdeal (D.mumfordTateAlgebra y)) (hx : x ∈ D.slice U y)
include ideal hx

/-- If `x` lies in the slice through `y` of an ideal `U` of `mt y`, then `mt x ⊆ mt y`, as the real
span of `mt y` contains `x = (x - y) + y`. -/
theorem mumfordTateAlgebra_le_of_mem_slice : D.mumfordTateAlgebra x ≤ D.mumfordTateAlgebra y :=
  have mem : x - y + y ∈ (D.mumfordTateAlgebra y).realSpan :=
    add_mem (Submodule.piBaseChange_mono ideal.le hx.2) D.mem_realSpan_mumfordTateAlgebra
  mumfordTateAlgebra_le isSubalgebra_mumfordTateAlgebra (by simpa using mem)

/-- If `x` lies in the slice through `y` of an ideal `U` of `mt y`, then `mt y = U + mt x`. -/
theorem mumfordTateAlgebra_eq_sup_of_mem_slice :
    D.mumfordTateAlgebra y = U ⊔ D.mumfordTateAlgebra x := by
  -- The sum is a subalgebra whose real span contains `y = -(x - y) + x`.
  have le : D.mumfordTateAlgebra x ≤ D.mumfordTateAlgebra y :=
    mumfordTateAlgebra_le_of_mem_slice ideal hx
  have sum : (U ⊔ D.mumfordTateAlgebra x).IsSubalgebra :=
    Submodule.IsSubalgebra.sup_of_le_normalizer (ideal.le.trans ideal.normalizes)
      isSubalgebra_mumfordTateAlgebra (le.trans ideal.normalizes)
  have mem : -(x - y) + x ∈ (U ⊔ D.mumfordTateAlgebra x).realSpan :=
    Submodule.piBaseChange_sup.ge
      (Submodule.add_mem_sup (neg_mem hx.2) D.mem_realSpan_mumfordTateAlgebra)
  exact le_antisymm (mumfordTateAlgebra_le sum (by simpa using mem)) (sup_le ideal.le le)

variable {C} (torus : D.IsTorusAt C x) (maximal : D.IsCartanIn U C)
include torus maximal

/-- **The Mumford–Tate algebra drops.** Let `U` be an ideal of `mt y` that is not central. Let
`x ∈ X ∩ (y + U_ℝ)` be fixed by a torus `C` that is its own centraliser in `U`. Then `mt x` is
properly contained in `mt y`. -/
theorem mumfordTateAlgebra_lt_of_mem_slice (moves : ¬ U ≤ D.stabilizer y) :
    D.mumfordTateAlgebra x < D.mumfordTateAlgebra y := by
  -- Otherwise `C` fixes `y`, so commutes with `U`, and `U = C`.
  refine (mumfordTateAlgebra_le_of_mem_slice ideal hx).lt_of_ne fun eq ↦ moves ?_
  have fixes : C ≤ D.stabilizer y := by
    simpa only [stabilizer, eq] using torus.le_stabilizer
  have commute : U ≤ C.centralizer := ideal.le.trans (Submodule.le_transporter_comm.1 fixes)
  exact (le_inf le_rfl commute).trans (maximal.inf_centralizer.trans_le fixes)

/-- **The normaliser of `mt y` is a preimage of that of `mt x`.** Let `U` be an ideal of `mt y`, and
let `x ∈ X ∩ (y + U_ℝ)` be fixed by a torus `C` that is its own centraliser in `U`. Then `a`
normalises `mt y` if and only if `a - b ∈ U` for some `b` that normalises `mt x` and `U` and
commutes with `C`. These pairs `(a, b)` lie in the subalgebra (`pairAlgebra`) that determines `x`
from `y`; so the complexity of `x` bounds that of `y` (`complexity_le_of_preimage`). -/
theorem mem_normalizer_mumfordTateAlgebra_iff (hy : y ∈ D.domain) (a) :
    a ∈ (D.mumfordTateAlgebra y).normalizer ↔
    ∃ b ∈ (D.mumfordTateAlgebra x).normalizer,
      Fin.append a b ∈ pairAlgebra U (U.normalizer ⊓ C.centralizer) := by
  have sum := mumfordTateAlgebra_eq_sup_of_mem_slice ideal hx
  have stable := isNormalisedSubalgebra_mumfordTateAlgebra hy
  simp only [append_mem_pairAlgebra]
  refine ⟨fun ha ↦ ?_, fun ⟨b, on_x, (congr : a - b ∈ U), on_U, _⟩ ↦ ?_⟩
  · -- Write `a = u + m + z` with `u ∈ U`, `m ∈ mt x` and `z ∈ Z(mt y)`, and take `b = m + z`.
    obtain ⟨_, part, z, hz, rfl⟩ := Submodule.mem_sup.1 (stable.normalizer_eq_sup_centralizer.le ha)
    obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.1 (sum.le part)
    have le := mumfordTateAlgebra_le_of_mem_slice ideal hx
    have commute : z ∈ U.centralizer := Submodule.centralizer_antitone ideal.le hz
    have on_x : m + z ∈ (D.mumfordTateAlgebra x).normalizer :=
      add_mem (isSubalgebra_mumfordTateAlgebra m hm) (Submodule.transporter_mono le bot_le hz)
    have on_U : m + z ∈ U.normalizer :=
      add_mem (ideal.normalizes (le hm)) (Submodule.centralizer_le_normalizer commute)
    have on_C : m + z ∈ C.centralizer :=
      add_mem (Submodule.le_transporter_comm.1 torus.le_stabilizer hm)
        (Submodule.centralizer_antitone maximal.le commute)
    exact ⟨m + z, on_x, by simpa [add_assoc], on_U, on_C⟩
  · -- The element `b` normalises `U + mt x = mt y`, and so does `a - b`.
    have on_y : b ∈ (D.mumfordTateAlgebra y).normalizer :=
      sum ▸ Submodule.mem_normalizer_sup on_U on_x
    simpa using add_mem (stable.le_normalizer (ideal.le congr)) on_y

end Ideal

/-- Let the subspace `U` be the preimage of `V` under a linear relation `R`. If `R` and `V` are
spanned by integral vectors with entries at most `σ s`, and `σ.dim s` bounds the dimension, then `U`
is spanned by integral vectors with entries at most `σ (s + 6)`. -/
theorem spanSizeLE_of_preimage {R : Submodule ℚ (Fin (n + n') → ℚ)} {V : Submodule ℚ (Fin n' → ℚ)}
    (hR : R.SpanSizeLE (σ s)) (hV : V.SpanSizeLE (σ s))
    (dim_le : n + n' ≤ σ.dim s) (preimage : ∀ a, a ∈ U ↔ ∃ b ∈ V, Fin.append a b ∈ R) :
    U.SpanSizeLE (σ (s + 6)) := by
  -- The space `U` is the first projection of `R ∩ (ℚ ^ n × V)`.
  let fst := LinearMap.funLeft ℚ ℚ (Fin.castAdd (n := n) n')
  let snd := LinearMap.funLeft ℚ ℚ (Fin.natAdd (m := n') n)
  have product : (V.comap snd).SpanSizeLE (σ s) := by
    simpa using! (Submodule.spanSizeLE_top (σ.one_le _)).sum hV finSumFinEquiv
  have eq : U = (R ⊓ V.comap snd).map fst := by
    -- Write the vectors of the intersection as pairs.
    simp [Submodule.ext_iff, preimage, fst, snd, (Fin.appendEquiv n n').surjective.exists,
      Fin.appendEquiv, LinearMap.funLeft, Function.comp_def, and_comm]
  exact eq ▸ (hR.inf product (by simpa)).map_funLeft _

/-- **Complexity along a relation.** Let `(y, y')` normalise the subalgebra `R` of `𝔤 × 𝔤'`, and let
the normaliser of `mt y` be the preimage of that of `mt y'` under the relation `R`. Let `σ.dim s`
bound both ranks and the structure constants of `𝔤`, and let translates of the Siegel sets with
constant `σ s` cover both domains. If `σ s` bounds the denominator of `R` and the complexity of
`y'`, then `σ (s + 47)` bounds the complexity of `y`. -/
theorem IsNormalisedSubalgebra.complexity_le_of_preimage {R Γ Γ'}
    (hR : (D.prod D').IsNormalisedSubalgebra R (Fin.append y y')) (den : (D.prod D').den R ≤ σ s)
    (reduces : D.SiegelSetCovers Γ (σ s)) (reduces' : D'.SiegelSetCovers Γ' (σ s))
    (size : D.toLieLattice.SizeLE (σ.dim s)) (n'_le : n' ≤ σ.dim s)
    (preimage : ∀ a, a ∈ (D.mumfordTateAlgebra y).normalizer ↔
      ∃ b ∈ (D'.mumfordTateAlgebra y').normalizer, Fin.append a b ∈ R)
    (complexity : D'.complexity y' ≤ σ s) : D.complexity y ≤ σ (s + 47) := by
  -- Move both points to Siegel sets. There a small denominator gives small generators, at the cost
  -- of `30` levels (one more for the product, of larger rank). The preimage costs `6` levels, and
  -- the way back from generators to the denominator `10`.
  obtain ⟨hy, hy'⟩ := append_mem_domain_prod.1 hR.mem
  obtain ⟨⟨γ, -, reduced⟩, γ', -, reduced'⟩ := reduces hy, reduces' hy'
  have n_le := size.dim_le
  set U := (D.mumfordTateAlgebra y).normalizer
  set V := (D'.mumfordTateAlgebra y').normalizer
  have V_small : (γ' • V).SpanSizeLE (σ (s + 30)) :=
    (isNormalisedSubalgebra_mumfordTateAlgebra hy').normalizer.spanSizeLE_smul γ' n'_le reduced'
      complexity
  let δ := prodAut (γ, γ')
  have R_small : (δ • R).SpanSizeLE (σ (s + 31)) := by
    refine hR.spanSizeLE_smul _ (by small) ?_ (by small [den])
    rw [prodAut_smul_append]
    exact siegelSet_mono (by small) (append_mem_siegelSet_one reduced reduced')
  -- The translate `γ U` is the preimage of `γ' V` under `δ R`, for `δ = (γ, γ')`.
  have mem_V (b) : γ' • b ∈ γ' • V ↔ b ∈ V := Set.smul_mem_smul_set_iff
  have moved (a : Fin n → ℚ) (b) :
      δ.1 • Fin.append a b = Fin.append (γ • a) (γ' • b) := act_directSum_append
  have mem_R (a b) : Fin.append (γ • a) (γ' • b) ∈ δ • R ↔ Fin.append a b ∈ R :=
    moved a b ▸ Set.smul_mem_smul_set_iff
  have translate (a) : a ∈ γ • U ↔ ∃ b' ∈ γ' • V, Fin.append a b' ∈ δ • R := by
    obtain ⟨a, rfl⟩ := MulAction.surjective γ a
    calc _ ↔ a ∈ U := Set.smul_mem_smul_set_iff
      _ ↔ ∃ b ∈ V, Fin.append a b ∈ R := preimage a
      _ ↔ _ := by
        simp only [(MulAction.surjective γ').exists (p := fun b' ↦ b' ∈ γ' • V ∧ _), mem_V, mem_R]
  have U_small : (γ • U).SpanSizeLE (σ (s + 37)) :=
    spanSizeLE_of_preimage R_small (V_small.mono (by small)) (by small) translate
  calc D.den U = D.den (γ • U) := (isMorphism_of_mem_aut γ.2).den_smul.symm
    _ ≤ σ (s + 47) := D.den_le_of_spanSizeLE (size.mono (by small)) U_small

end HermitianDatum

