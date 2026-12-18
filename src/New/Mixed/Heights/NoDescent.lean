import New.Mixed.Counting.Points
import New.Mixed.Dichotomy.Main
import New.Mixed.Heights.Szpiro
import New.Mixed.Heights.PeriodBound

/-!
# Optimal points that do not descend have bounded complexity

This is one of the two cases in the induction by which `New.Mixed.Optimal` proves Zilber–Pink for
mixed Shimura varieties; in the other it passes to the image of a descent. A point *descends*
(`Descends`) if a special correspondence of bounded complexity lowers the dimension of its special
closure. One may contract the whole closure if it is small, so a point that does not descend is
special or has a closure of large complexity, like the rational points `(2 ^ i, 2 ^ j)` of `𝔾ₘ²`
for large coprime `i`, `j`.
Main result (`ConstantsLE.isSpecialOfComplexityLE_of_not_descends`): if an optimal point `p` of a
subvariety `Y` does not descend, its special closure has bounded complexity. This replaces large
Galois orbits, which fail for those rational points. Let `p` have height `H`, let `K` be the field
of `Y`, over which degrees are taken, and let `J` be a large bound. A set of `ℓ`-adic places of `ℂ`
has a *mass* (`OutsideFewPlaces`); that of all places above one prime `ℓ` is `log ℓ`.

The tool is the dichotomy (`outsideFewPlaces_of_not_descends`): for any bound `A` on the degree over
`K`, a point of height at most `T ≥ A ^ c` with no descent of complexity `A ^ c` is newly ramified
at a mass of at most `T / A`. A larger `A` gives a smaller mass, but more descents must be excluded.

1. Let `p` have degree at most `m + 1 > J`. The hypothesis excludes descents of complexity `J ^ c`
   only. So take a descent of complexity `B` to a point `q` that has none up to a far higher power
   of `B`; here `m < B`, and that power is below a fixed power of `m`, which we assume `H` exceeds.
   The height of `q` may be as large as `B ^ a H`. Apply the dichotomy to `q` with `A = B ^ a'`,
   where `a'` is so much larger than `a` that `A` bounds the degree of `q` and
   `B ^ a H / A ≤ H / (m (m + 1)) = H / m - H / (m + 1)`. So `K(q)` is newly ramified at this mass
   only. Over `K(q)` the count (`Counting.Points`) lowers the degree of `p` from `m + 1` to `m`
   (`exists_pointDegreeLE_of_succ`).
2. Repeat until the degree is at most `J`; the masses telescope to at most `H / J`. Now the
   dichotomy applies to `p`, with `A = J`, and adds `H / J`. So if `p` has degree at most `m ≥ J`
   and `H` exceeds a power of `m`, the places at which `K` is unramified but `p` is ramified or
   meets the boundary have mass at most `2 H / J` (`outsideFewPlaces_isGoodAt`).
3. An inequality of Szpiro type (`Szpiro`) bounds `H` by a multiple of this mass, up to a power of
   `m`, with a factor far below `J`. So `H` is at most a power of `m`, and by the period bound
   (`Heights.PeriodBound`) so is the complexity (`isSpecialOfComplexityLE_pow_of_not_descends`).
4. Then the count lowers the degree over `K` itself, so `m` is not large.
-/

open NumberField Module Set

namespace PolarizedMixedDatum.ThetaTower

/-! ### Ramification, height and complexity

Throughout, `σ s` bounds the constants of the projective model `𝒯` (`h`) and the degree and height
of the equations of `Y` (`hY`), in a growth scale `σ` (`GrowthScale`) that absorbs Ackermann's
function `ack 9`: applying it raises the index `s` by one, as the equations of special subvarieties
require. So `σ (s + c)` is bounded in terms of `𝒯` and `Y`, and offsets such as `9000` count
steps of the proof and are not sharp. The hypothesis `still` says that `p` is an optimal point of
`Y`, `rigid` that it does not descend, and `few` bounds its degree. The number field `K` contains
the roots of integer polynomials of degree at most `σ s` and `ℓ¹`-norm at most `2 ^ σ s`
(`numbers`), among
them the coefficients of the equations of `Y` and the generator `ζ` of the field of definition of
`𝒯`. The term `σ.exp (m + 2) t` is `(m + 2) ^ σ t`. -/

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s : ℕ} {Y : Set M.Point}
  {p : M.Point} {K : IntermediateField ℚ ℂ} (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s))
  (hY : 𝒯.model.HasEquationsOfSize (σ s) Y) (still : 𝒯.specialStructure.IsOptimalPoint Y p)

namespace ConstantsLE

include h hY

/-- The threshold: a degree above which the point count of `Counting.Points` applies. -/
local notation "J" => GrowthScale.size σ (s + 7800)

section Field

variable [NumberField K] (numbers : Size.smallPolyRoots (σ s) ∅ ⊆ (K : Set ℂ))
include numbers hσ still

/-- **The degree falls over a little ramified extension.** Let `m` be as large as the point count of
`Counting.Points` asks (`hm`). Let the optimal point `p` have degree at most `m + 1` over `K` and a
height `H` that exceeds a power of `m` (`high`). Then `p` has degree at most `m` over an extension
`k` that, outside a set of places of mass `H / m - H / (m + 1)`, is unramified wherever `K` is. Here
the places above one prime `ℓ` have the *mass* `log ℓ`. -/
theorem exists_pointDegreeLE_of_succ {m : ℕ} (hm : σ (s + 6200) ≤ m)
    (few : 𝒯.model.PointDegreeLE K (m + 1) p)
    (high : σ.exp (m + 1 + 2) (s + 200) ≤ 𝒯.model.height p) :
    ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), K ≤ k ∧ 𝒯.model.PointDegreeLE k m p ∧
      OutsideFewPlaces (𝒯.model.height p / m - 𝒯.model.height p / (m + 1 :))
        fun w => K ≤ w.v.inertiaField → k ≤ w.v.inertiaField := by
  -- Let `p` descend to a point `q` that descends no further. The complexity `ρ r` is the `B` of the
  -- head of the file, and `ρ (r + c)` are powers of it, with exponents above the constants `σ`.
  let 𝒯' := 𝒯.centralQuotientTower
  obtain ⟨ρ, r, ⟨exponent : σ (s + 130) ≤ ρ.dim r, m_le : m + 1 ≤ ρ r,
      top_le : ρ (r + 1000) ≤ σ.exp (m + 1 + 2) (s + 200)⟩,
      q, descent : 𝒯.DescendsTo 𝒯' p q (ρ r), rigid : ¬ 𝒯'.Descends q (ρ (r + 1000))⟩ :=
    h.exists_descendsTo_not_descends hσ (m + 1) (hY.isClosed.subset still.mem)
  set H := 𝒯.model.height p
  replace high : ρ (r + 1000) ≤ H := high.trans' (mod_cast top_le)
  -- The degree and the height of `p` bound those of `q`.
  have target : 𝒯'.ConstantsLE (σ (s + 1)) := h.centralQuotientTarget hσ
  obtain ⟨few_q : 𝒯'.model.PointDegreeLE K (ρ (r + 40)) q,
      height_q : 𝒯'.model.height q ≤ ρ (r + 26) * (H + 1)⟩ :=
    (h.mono (by small)).pointDegreeLE_and_height_le hσ target (exponent.trans' (by small))
      descent (few.mono m_le)
  -- So the dichotomy applies to `q`, for the degree `ρ (r + 40)` and the complexity `ρ (r + 1000)`.
  have ζ_mem : 𝒯.pureTower.ζ ∈ K := numbers h.pure.ζ_mem_smallPolyRoots
  have one_le : 1 ≤ H := (ρ.one_le_cast _).trans high
  have complexity_le : ρ (r + 1000) ≤ ρ (r + 26) * (H + 1) := by
    nlinarith [ρ.one_le_cast (r + 26)]
  have rare : OutsideFewPlaces (ρ (r + 26) * (H + 1) / ρ (r + 40)) fun w =>
      K ≤ w.v.inertiaField → 𝒯'.IsGoodAt q w :=
    target.outsideFewPlaces_of_not_descends hσ ζ_mem (by small) descent.mem_domain.2 few_q rigid
      height_q complexity_le
  have pos : 0 < m := (σ.one_le _).trans hm
  -- This mass is at most `H / (m (m + 1))`, as the degree `ρ (r + 40)` is so large.
  have wide : ρ (r + 26) * (2 * m * (m + 1 :) : ℝ) ≤ ρ (r + 40) := by
    small [le_of_add_le_left m_le]
  have share := calc ρ (r + 26) * (H + 1) / ρ (r + 40)
    _ ≤ ρ (r + 26) * (H + H) / (ρ (r + 26) * (2 * m * (m + 1 :))) := by
      gcongr
      positivity [ρ.cast_pos (r + 26)]
    _ = H / m - H / (m + 1 :) := by
      push_cast
      field [(ρ.cast_pos _).ne']
  -- Take `k = K(q)`. Over it the count lowers the degree of `p`.
  obtain ⟨k, _, ⟨⟨K_le : K ≤ k, ratios : HasRatiosIn k (𝒯'.θ q)⟩, least⟩, -⟩ :=
    𝒯'.exists_isDefinedOver_of_pointDegreeLE ζ_mem descent.mem_domain.2 few_q
  obtain ⟨d, lt, fewer⟩ : ∃ d < m + 1, 𝒯.model.PointDegreeLE k d p :=
    (h.mono (by small)).exists_lt_pointDegreeLE_of_descendsTo hσ (K := k.toSubfield) (K_le ζ_mem)
      (hY.mono (numbers.trans K_le) (σ.mono (by omega))) still (hm.trans m.le_succ)
      (descent.mono (top_le.trans' (by small))) ratios
  -- Where `q` is good, the inertia field contains `K` and the ratios of `q`, hence `k` (`least`).
  exact ⟨k, ‹_›, K_le, fewer.mono (by omega),
    (rare.trans_le share).mono fun _ good le => least ⟨le, (good le).1⟩⟩

variable {m : ℕ} (rigid : ¬ 𝒯.Descends p (σ.exp (σ (s + 7800) + 2) (s + 100)))
  (hm : σ (s + 7800) ≤ m) (few : 𝒯.model.PointDegreeLE K m p)
include rigid hm few

/-- **A high optimal point that does not descend is good at most places.** Let the optimal point `p`
have degree at most `m` over `K` and a height `H` that exceeds a power of `m` (`high`). Let `m` be
at least the threshold `J = σ (s + 7800)`, and let no special correspondence of complexity
polynomial in `J` lower the dimension of the special closure of `p` (`rigid`). Then outside a set of
places of mass `2 H / J - H / m`, wherever `K` is unramified, the point is unramified and reduces
off the boundary (`IsGoodAt`). -/
theorem outsideFewPlaces_isGoodAt (high : σ.exp (m + 2) (s + 200) ≤ 𝒯.model.height p) :
    OutsideFewPlaces (2 * (𝒯.model.height p / J) - 𝒯.model.height p / m)
      fun w => K ≤ w.v.inertiaField → 𝒯.IsGoodAt p w := by
  induction m, hm using Nat.le_induction generalizing K with
  | base =>
    -- At the degree `J` the dichotomy applies to `p` itself.
    rw [two_mul, add_sub_cancel_right]
    exact h.outsideFewPlaces_of_not_descends hσ (numbers h.pure.ζ_mem_smallPolyRoots) le_rfl
      (hY.isClosed.subset still.mem) few rigid le_rfl (high.trans' (by small))
  | succ m hm ih =>
    -- Pass to a field `k` over which the degree is at most `m`, and add the masses.
    obtain ⟨k, _, K_le, fewer, unramified⟩ :=
      h.exists_pointDegreeLE_of_succ hσ hY still numbers (hm.trans' (by small)) few high
    have good := ih (numbers.trans K_le) fewer
      (high.trans' (mod_cast Nat.pow_le_pow_left (by omega) _))
    exact ((good.and unramified).trans_le (sub_add_sub_cancel ..).le).mono
      fun _ ⟨good, unramified⟩ => good ∘ unramified

/-- **The complexity is polynomial in the degree.** Let `J = σ (s + 7800)` be the threshold of the
point count, and let the optimal point `p` not descend: no special correspondence of complexity
`(J + 2) ^ σ (s + 100)` lowers the dimension of its special closure (`Descends`). If `m` bounds `J`,
the degree and discriminant of `K`, and the degree of `p` over `K`, then the special closure of `p`
has complexity at most `(m + 2) ^ σ (s + 1800)`. -/
theorem isSpecialOfComplexityLE_pow_of_not_descends (finrank_le : finrank ℚ K ≤ m)
    (discr_le : (discr K).natAbs ≤ m) :
    IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ.exp (m + 2) (s + 1800)) := by
  -- The field `k` of `p` over `K` has small degree in the scale `ω = σ.exp (m + 2)`.
  have absorbs := hσ.id_of_ack
  set ω := σ.exp (m + 2)
  have exponent (v) : σ v ≤ ω.dim v := le_rfl
  have m_le : m ≤ ω s := σ.le_pow s m
  obtain ⟨k, _, ⟨⟨le, -⟩, least⟩, degree_le, defined⟩ :=
    exists_isDefinedOver_of_pointDegreeLE (numbers h.pure.ζ_mem_smallPolyRoots)
      (hY.isClosed.subset still.mem) few
  have k_le : finrank ℚ k ≤ ω (s + 1) := degree_le.trans (ω.mul_le m_le (finrank_le.trans m_le))
  -- By the period bound it is enough to bound the height `H`. Suppose that it is large.
  set H := 𝒯.model.height p
  suffices low : H ≤ ω (s + 200) from
    (h.isSpecialOfComplexityLE_specialClosure hσ defined (by small) low).mono
      (ω.pow_le_size_succ_of_le_dim (by small) (σ.mono (by omega)))
  by_contra! high
  have pos : 0 < H := high.trans_le' (by positivity)
  -- At most places `K` is unramified and `p` is good, and there `k` is unramified.
  have unramified : OutsideFewPlaces m (K ≤ ·.v.inertiaField) :=
    (OutsideFewPlaces.le_inertiaField K).trans_le
      (by grw [Real.log_le_self (by positivity), discr_le])
  have good : OutsideFewPlaces (2 * (H / J)) fun w => K ≤ w.v.inertiaField → 𝒯.IsGoodAt p w :=
    (h.outsideFewPlaces_isGoodAt hσ hY still numbers rigid hm few high.le).trans_le
      (sub_le_self _ (by positivity))
  have mass : OutsideFewPlaces (2 * (H / J) + m) fun w => k ≤ w.v.inertiaField ∧ 𝒯.IsGoodAt p w :=
    (good.and unramified).mono fun _ ⟨good, K_le⟩ => ⟨least ⟨K_le, (good K_le).1⟩, good K_le⟩
  -- In the Szpiro bound both the share of the height and the rest are at most half of it.
  let c := σ (s + 100)
  have szpiro : H ≤ c * (2 * (H / J) + m + 6 * finrank ℚ k + finrank ℚ k ^ c) :=
    h.height_le_of_isOptimalPoint hσ hY still defined (numbers.trans le) mass
  have share : 4 * c * (H / J) ≤ H := by
    grw [show (4 * c : ℝ) ≤ J by small, mul_div_cancel₀ _ (σ.cast_pos _).ne']
  have rest : 2 * c * (m + 6 * finrank ℚ k + finrank ℚ k ^ c : ℝ) ≤ ω (s + 200) := by small
  linarith

end Field

include hσ still in
/-- **An optimal point that does not descend has a special closure of bounded complexity.** Let `Y`
have equations of size `σ s`, and let `p` be an optimal point of `Y` such that no descent of
complexity `σ (s + 9000)` lowers the dimension of its special closure (`Descends`). Then this
closure is given by a Lie algebra with integer generators at most `σ (s + 9000)`. -/
theorem isSpecialOfComplexityLE_of_not_descends (rigid : ¬ 𝒯.Descends p (σ (s + 9000))) :
    IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ (s + 9000)) := by
  -- Let `p` have degree `d` over the field `K` of the small numbers.
  obtain ⟨K, ⟨finrank_le, discr_le⟩, numbers⟩ :=
    IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset hσ.id_of_ack s
  have : Countable K.toSubfield := inferInstanceAs (Countable K)
  have hζ : 𝒯.pureTower.ζ ∈ K.toSubfield := numbers h.pure.ζ_mem_smallPolyRoots
  obtain ⟨d, few, least⟩ : ∃ d, IsLeast {d | 𝒯.model.PointDegreeLE K d p} d :=
    (𝒯.isDefinedOver_specialStructure hζ).exists_isLeast_pointDegreeLE
      (hY.mono numbers le_rfl) still
  -- The powers of the threshold `J` are below the bound of the statement.
  have power {v} (hv : v ≤ s + 7800 := by omega) : σ.exp (J + 2) v ≤ σ (s + 9000) :=
    (σ.pow_le_size_succ_of_le_dim (s := s + 7801) (by small)
      (hσ.id_of_ack.le_dim_succ_of_le_size (σ.mono hv))).trans (by small)
  -- For each bound `m ≥ J` of the degree, the complexity is at most a power of `m + 2`.
  have simple {m} (large : J ≤ m) (d_le : d ≤ m) :
      IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ.exp (m + 2) (s + 1800)) :=
    h.isSpecialOfComplexityLE_pow_of_not_descends hσ hY still numbers (mt (·.mono power) rigid)
      large (few.mono d_le) (large.trans' (by small)) (large.trans' (by small))
  -- If `d` were large, the point count would lower it. So we may take `m = J`.
  have d_le : d ≤ J := by
    by_contra! large
    obtain ⟨d', lt, fewer⟩ : ∃ d' < d, 𝒯.model.PointDegreeLE K d' p :=
      (h.mono (by small)).exists_lt_pointDegreeLE_of_isSpecialOfComplexityLE hσ hζ
        (hY.mono numbers (by small)) still large.le (simple large.le le_rfl)
    exact lt.not_ge (least fewer)
  exact (simple le_rfl d_le).mono power

end ConstantsLE

end PolarizedMixedDatum.ThetaTower
