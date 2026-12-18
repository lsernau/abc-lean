import Lib.Padic.Ring.Fraction
import Lib.Padic.Ring.Frobenius
import Lib.Padic.Ring.Rationalization

/-!
# Dwork's trick and logarithmic growth

This file shows that a Frobenius matrix with slowly growing poles has no pole at the origin. Let
`y : B → A` be a map of `p`-torsion free, `p`-adically complete rings that is injective modulo `p`.
Let `Φ` act on power series by an endomorphism of `B` and by `X_i ↦ X_i ^ p`. Let `Y` be invertible
over `B[1/p]⟦X⟧` with `Y(0) = 1`, let `V` be invertible over `A⟦X⟧`, and let `Y V = V(0) W` for
`W = μ Φ(Y) μ⁻¹`, with a constant matrix `μ`. Then `Y` has *logarithmic growth*: for some `N` and
all `s`, the coefficients of `p ^ (N s) Y` and `p ^ (N s) Y⁻¹` of degree below `p ^ s` lie in `B`
(`RingHom.IsInjectiveMod.exists_isIntegralUpToPow`). The proof is *Dwork's trick*: each use of the
equation multiplies the degree by `p` and adds a fixed denominator. Now let `V` and `V⁻¹` have
*poles of polynomial order*: for a series `g` over `B`, nonzero modulo each maximal ideal, and a
polynomial `P`, their multiples by `g ^ P(m)` are defined over `B` modulo `p ^ m` for all `m`. Then
`V(0) = Y V W⁻¹` is invertible over `B` (`RingHom.IsInjectiveMod.exists_map_eq_map_constantCoeff`).
`Lib.Padic.Display.Extension` applies this to the horizontal sections of a connection.

Reference: Katz, Travaux de Dwork, 1973, Prop. 3.1; de Jong, 1998, Lemma 6.3 (as cited in Kedlaya,
Notes on isocrystals, 2016, Rem. 4.8); Dwork, On p-adic differential equations II, 1973.
-/

open MvPowerSeries

noncomputable section

variable {p n k q : ℕ} {A B F σ : Type} [CommRing A] [CommRing B] [CommRing F]

/-! ### Denominators, degree by degree -/

namespace Matrix.GeneralLinearGroup

variable {g : GL (Fin n) F} {S : Subring F}

/-- Integrality up to `p ^ k` over a subring, stated entry by entry. -/
theorem isIntegralUpToPow_subring_iff :
    g.IsIntegralUpToPow p k S ↔ ∀ i j, p ^ k • g.1 i j ∈ S ∧ p ^ k • g⁻¹.1 i j ∈ S := by
  simp only [IsIntegralUpToPow, show (algebraMap S F).range = S from S.range_subtype, forall_and]
  rfl

/-- The image of `g` under a ring map is integral up to `p ^ k` over a subring `S` if and only if
`g` is so over the preimage of `S`. -/
theorem isIntegralUpToPow_map_iff {f : F →+* A} {S : Subring A} :
    (g.map f).IsIntegralUpToPow p k S ↔ g.IsIntegralUpToPow p k (S.comap f) := by
  simp [isIntegralUpToPow_subring_iff, ← map_inv, -coe_units_inv]

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup (isIntegralUpToPow_map_iff isIntegralUpToPow_subring_iff)

variable [Fact p.Prime]

variable (σ) in
/-- The ring of the power series over `F` whose coefficients of total degree below `q` lie in the
subring `S`. It serves to bound denominators degree by degree. -/
def Subring.seriesBelow (S : Subring F) (q : ℕ) : Subring (MvPowerSeries σ F) where
  carrier := {f | ∀ I, I.degree < q → coeff I f ∈ S}
  zero_mem' _ _ := zero_mem S
  one_mem' := by classical simp [coeff_one, apply_ite]
  neg_mem' hf I lt := neg_mem (hf I lt)
  add_mem' hf hg I lt := add_mem (hf I lt) (hg I lt)
  mul_mem' hf hg I lt := by
    classical
    rw [coeff_mul]
    refine sum_mem fun J mem ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 mem, map_add] at lt
    exact mul_mem (hf J.1 (by omega)) (hg J.2 (by omega))

/-- Let `φ` map the subring `S` into itself. If the coefficients of `f` of degree below `q` lie in
`S`, then so do the coefficients of degree below `p q` of the series obtained from `f` by applying
`φ` to the coefficients and `X_i ↦ X_i ^ p`. -/
theorem Subring.frobenius_mem_seriesBelow {S : Subring F} {φ : F →+* F}
    (maps : ∀ a ∈ S, φ a ∈ S) {f}
    (mem : f ∈ S.seriesBelow σ q) : frobenius p φ f ∈ S.seriesBelow σ (p * q) := fun I lt ↦ by
  -- A nonzero coefficient has an index `p J`.
  by_cases zero : coeff I (frobenius p φ f) = 0
  · simp [zero]
  obtain ⟨J, -, rfl : p • J = I⟩ := support_expand_subset p (NeZero.ne p) (f.map φ) zero
  simpa [MvPowerSeries.frobenius] using maps _ (mem J (by simpa [NeZero.pos p] using lt))

variable {ψ : B →+* B}

local notation "𝕊" => MvPowerSeries σ A
local notation "ι" => map (σ := σ) (algebraMap A (Rationalization A))
local notation "Ψ" => frobenius (σ := σ) p (RingHom.rationalize ψ : Rationalization B →+* _)
local notation "𝓑" => Subring.seriesBelow σ (RingHom.range (algebraMap B (Rationalization B)))

/-! ### Logarithmic growth -/

namespace RingHom.IsInjectiveMod

variable [IsPadicRing p A] [IsPadicRing p B] {y : B →+* A} (hy : y.IsInjectiveMod p)
  {Y W : GL (Fin n) (MvPowerSeries σ (Rationalization B))} {b c V : GL (Fin n) (MvPowerSeries σ A)}
  {μ : GL (Fin n) (Rationalization B)}
include hy

local notation "ŷ" => map (σ := σ) (RingHom.rationalize y)
local notation "V₀" => V.map (RingHom.comp (C (σ := σ)) constantCoeff)

/-- **Integral factors keep bounds on denominators.** Let `Y` and `W` be invertible matrices of
series over `B ⊗ ℚ`, with `y(Y) = b y(W) c` for `b` and `c` invertible over `A⟦X⟧`. If the
coefficients of `p ^ k W` and `p ^ k W⁻¹` of degree below `q` lie in `B`, the same holds for `Y`. -/
theorem isIntegralUpToPow_of_map_eq (eq : Y.map ŷ = b.map ι * W.map ŷ * c.map ι)
    (bound : W.IsIntegralUpToPow p k (𝓑 q)) : Y.IsIntegralUpToPow p k (𝓑 q) := by
  -- As `A ∩ (B ⊗ ℚ) = B`, the bounds may be tested over `A`.
  let 𝓐 := (algebraMap A (Rationalization A)).range.seriesBelow σ q
  have inter : 𝓐.comap ŷ = 𝓑 q :=
    Subring.ext fun f ↦ forall₂_congr fun I _ ↦ hy.rationalize_mem_range_iff
  have integral (b : GL (Fin n) 𝕊) : (b.map ι).IsIntegralUpToPow p 0 𝓐 :=
    isIntegralUpToPow_map_iff.2 <| isIntegralUpToPow_subring_iff.2 fun i j ↦
      ⟨fun _ _ ↦ ⟨_, rfl⟩, fun _ _ ↦ ⟨_, rfl⟩⟩
  rw [← inter, ← isIntegralUpToPow_map_iff] at bound ⊢
  simpa [eq] using ((integral b).mul bound).mul (integral c)

/-- **Dwork's trick: logarithmic growth.** Let `y : B → A` be a map of `p`-adic rings that is
injective modulo `p`. Let `Y` be an invertible matrix of power series over `B ⊗ ℚ` with `Y(0) = 1`,
and let `Ψ` extend an endomorphism `ψ` of `B` by `X_i ↦ X_i ^ p`. Suppose that
`y(Y) = b y(μ Ψ(Y) μ⁻¹) c`, with `b` and `c` invertible over `A⟦X⟧` and `μ` constant. Then there is
`N` such that, for all `s`, the coefficients of `p ^ (N s) Y` and `p ^ (N s) Y⁻¹` of degree below
`p ^ s` lie in `B`. -/
theorem exists_isIntegralUpToPow (one : Y.map constantCoeff = 1)
    (eq : Y.map ŷ = b.map ι * (μ.map C * Y.map Ψ * (μ.map C)⁻¹).map ŷ * c.map ι) :
    ∃ N : ℕ, ∀ s : ℕ, Y.IsIntegralUpToPow p (N * s) (𝓑 (p ^ s)) := by
  -- Each use of the equation multiplies the degree by `p` and adds the denominator of `μ` twice.
  obtain ⟨N, hμ⟩ := μ.exists_isIntegralUpToPow p B
  refine ⟨2 * N, fun s ↦ ?_⟩
  induction s with
  | zero =>
    -- Below the degree `1` there is only the constant term `Y(0) = 1`.
    have origin : 𝓑 1 = (algebraMap B _).range.comap constantCoeff :=
      Subring.ext (by simp [Subring.seriesBelow, Finsupp.degree_eq_zero_iff])
    rw [pow_zero, origin, ← isIntegralUpToPow_map_iff, one]
    simp [isIntegralUpToPow_subring_iff, Matrix.one_apply, ite_mem]
  | succ s ih =>
    have constant : (μ.map C).IsIntegralUpToPow p N (𝓑 (p ^ (s + 1))) :=
      hμ.map _ fun a ↦ (Subring.range_subtype _).ge
        fun I _ ↦ ⟨coeff I (C a), by simp [← coeff_map]⟩
    have image : (Y.map Ψ).IsIntegralUpToPow p (2 * N * s) (𝓑 (p ^ (s + 1))) :=
      ih.map _ fun f ↦
        ⟨⟨_, pow_succ' p s ▸ Subring.frobenius_mem_seriesBelow (by simp) f.2⟩, rfl⟩
    refine hy.isIntegralUpToPow_of_map_eq eq ?_
    convert (constant.mul image).mul constant.inv using 1
    ring

/-! ### Poles of the constant term -/

variable {g : MvPowerSeries σ B}
  (ne : ∀ {k : Type} [Field k] (π : B →+* k), (p : k) = 0 → map π g ≠ 0)
include ne

/-- **Low coefficients of the powers of `g` generate the unit ideal.** Let `g ∈ B⟦X⟧` stay nonzero
under each map from `B` to a field of characteristic `p`, and let `a ∈ A`. Suppose that for all `d`
and `m` there is a power `g ^ k` whose coefficients of degree `d k` are denominators of `a`
modulo `p ^ m`: their products with `a` lie in `y(B) + p ^ m A`. Then `a` lies in `y(B)`. -/
theorem mem_range_of_coeff_pow_mul_mem {a : A} (clears : ∀ d m : ℕ, ∃ k : ℕ,
    ∀ I, I.degree = d * k → y (coeff I (g ^ k)) * a ∈ y.rangeMod p m) : a ∈ y.range := by
  -- The image of `y` is closed, so we work modulo `p ^ m`. The denominators of `a` form an ideal.
  -- Suppose that it lies in a maximal ideal.
  suffices near : ∀ m, a ∈ y.rangeMod p m from
    mem_range_of_forall_pow_dvd_sub hy.pow_dvd_iff (mem_rangeMod.1 <| near ·)
  by_contra! ⟨m, pole⟩
  let D : Ideal B :=
    { carrier := {b | y b * a ∈ y.rangeMod p m}
      zero_mem' := by simp
      add_mem' hb hc := by simpa [add_mul] using add_mem hb hc
      smul_mem' c b hb := by simpa [mul_assoc] using mul_mem (apply_mem_rangeMod c) hb }
  obtain ⟨𝔪, maximal, le⟩ := D.exists_le_maximal (D.ne_top_iff_one.2 (by simpa [D] using pole))
  have char : ↑p ∈ 𝔪 := maximal.isPrime.mem_of_pow_mem m (le (mem_rangeMod.2 ⟨0, by simp⟩))
  -- Modulo `𝔪` the series `g` has a finite order `d`, so `g ^ k` has the order `d k`.
  let := Ideal.Quotient.field 𝔪
  let π := Ideal.Quotient.mk 𝔪
  obtain ⟨d, order⟩ : ∃ d : ℕ, d = (map π g).order :=
    ⟨_, ne_zero_iff_order_finite.1 (ne π (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 char))⟩
  obtain ⟨k, clears⟩ := clears d m
  have order_pow : (map π (g ^ k)).order = (d * k : ℕ) := by
    simpa [← order, mul_comm] using order_prod (fun _ ↦ map π g) (.range k)
  -- But its coefficients of degree `d k` are denominators, so they lie in `𝔪`.
  obtain ⟨I, nonzero, degree⟩ : ∃ I, π (coeff I (g ^ k)) ≠ 0 ∧ I.degree = d * k := by
    exact_mod_cast (order_eq_nat.1 order_pow).1
  exact nonzero (Ideal.Quotient.eq_zero_iff_mem.2 (le (clears I degree)))

/-- **Logarithmic growth beats poles of polynomial order.** Let `y(Y) V y(W) = V(0)`, where `V` is
invertible over `A⟦X⟧` and `Y`, `W` have logarithmic growth: below the degree `p ^ s` they and their
inverses have the denominator `p ^ (N s)`. Let `g ∈ B⟦X⟧` stay nonzero under each map from `B` to a
field of characteristic `p`. If the entries of `V` have poles of polynomial order along `g`
(`polynomialPoles`), then the entries of `V(0)` lie in `y(B)`. -/
theorem constantCoeff_mem_range_of_mem_polynomialPoles
    (eq : Y.map ŷ * V.map ι * W.map ŷ = (V₀).map ι) {N : ℕ}
    (bound : ∀ s : ℕ, Y.IsIntegralUpToPow p (N * s) (𝓑 (p ^ s)))
    (bound' : ∀ s : ℕ, W.IsIntegralUpToPow p (N * s) (𝓑 (p ^ s)))
    (poles : V.1 ∈ ((map y).polynomialPoles p g).matrix) (i j) :
    constantCoeff (V i j) ∈ y.range := by
  -- Given `d` and `m`, some `e = g ^ k` with `d k < p ^ s` is a denominator of `V` modulo `p ^ r`,
  -- where `r = 2 N s + m`.
  refine hy.mem_range_of_coeff_pow_mul_mem ne fun d m ↦ ?_
  obtain ⟨s, k, lt, clears⟩ := exists_mul_lt_pow (fun q : _ × _ ↦ poles q.1 q.2) d (N + N) m
  set r := (N + N) * s + m
  set e := map y g ^ k
  -- Let `S` be the ring of the series whose coefficients below the degree `p ^ s` lie in `y(B)`
  -- modulo `p ^ r`. It contains the images of the series with such coefficients in `B`, so the
  -- entries of `p ^ (N s) Y` and `p ^ (N s) W`, and it contains the entries of `e V`.
  let S := ((y.rangeMod p r).map (algebraMap A (Rationalization A))).seriesBelow σ (p ^ s)
  have maps (f : 𝓑 (p ^ s)) : ŷ f ∈ S := fun I lt ↦
    have ⟨t, eq⟩ := f.2 I lt
    ⟨y t, apply_mem_rangeMod t, by simp [← eq]⟩
  have image {Y : GL (Fin n) _} (bound : Y.IsIntegralUpToPow p (N * s) (𝓑 (p ^ s))) :
      p ^ (N * s) • Y.1.map ŷ ∈ S.matrix :=
    fun i j ↦ S.range_subtype.le ((bound.map ŷ (S.range_subtype.ge <| maps ·)).1 i j)
  have middle : ι e • V.1.map ι ∈ S.matrix := fun i j I _ ↦ by
    obtain ⟨b, dvd : (p : 𝕊) ^ r ∣ e * V i j - map y b⟩ := mem_rangeMod.1 (clears (i, j))
    rw [← map_natCast C, ← map_pow, C_dvd_iff_forall_dvd_coeff] at dvd
    exact ⟨coeff I (e * V i j), mem_rangeMod.2 ⟨coeff I b, dvd I⟩, by simp [← map_mul]⟩
  -- So it contains the entries of the product, which is `p ^ (2 N s) e V(0)`.
  have product : p ^ ((N + N) * s) • ι e • ((V₀).map ι).1 ∈ S.matrix := by
    rw [← eq, Units.val_mul, Units.val_mul, ← smul_mul_assoc, ← mul_smul_comm (ι e), add_mul,
      pow_add, ← smul_mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem (mul_mem (image (bound s)) middle) (image (bound' s))
  -- Read off the coefficient at `I`, and cancel `p ^ (2 N s)`.
  refine ⟨k, fun I degree ↦ hy.mem_rangeMod_of_pow_mul (k := (N + N) * s) ?_⟩
  have coefficient : p ^ ((N + N) * s) • (coeff I e * constantCoeff (V i j)) ∈ y.rangeMod p r :=
    (IsRationalization.injective A).mem_set_image.1 <| by
      simpa [-nsmul_eq_mul] using product i j I (degree.trans_lt lt)
  simpa [e, ← map_pow] using coefficient

/-- **A Frobenius matrix with poles of polynomial order has no pole at the origin.** Let `y : B → A`
be a map of `p`-adic rings that is injective modulo `p`. Let `Y` be an invertible matrix of power
series over `B ⊗ ℚ` with `Y(0) = 1`, and let `Ψ` extend an endomorphism of `B` by `X_i ↦ X_i ^ p`.
Suppose that `y(Y) = V(0) y(μ Ψ(Y) μ⁻¹) V⁻¹`, with `V` invertible over `A⟦X⟧` and `μ` constant. Let
`g ∈ B⟦X⟧` stay nonzero under each map from `B` to a field of characteristic `p`. If the entries of
`V` and `V⁻¹` have poles of polynomial order along `g`, then `V(0)` is invertible over `B`. -/
theorem exists_map_eq_map_constantCoeff (one : Y.map constantCoeff = 1)
    (eq : Y.map ŷ = (V₀).map ι * (μ.map C * Y.map Ψ * (μ.map C)⁻¹).map ŷ * V⁻¹.map ι)
    (poles : V ∈ ((map y).polynomialPoles p g).generalLinear _) :
    ∃ U : GL (Fin n) B, U.map y = V.map constantCoeff := by
  -- By Dwork's trick `Y` has logarithmic growth, and so has `W = V(0)⁻¹ Y V`.
  obtain ⟨N, bound⟩ := hy.exists_isIntegralUpToPow one eq
  generalize μ.map C * Y.map Ψ * (μ.map C)⁻¹ = W at eq
  have bound' (s : ℕ) : W.IsIntegralUpToPow p (N * s) (𝓑 (p ^ s)) := hy.isIntegralUpToPow_of_map_eq
    (b := (V₀)⁻¹) (c := V) (by simp [eq, mul_assoc]) (bound s)
  -- Now use `V(0) = Y V W⁻¹` and `V(0)⁻¹ = W V⁻¹ Y⁻¹`.
  refine (Subring.mem_generalLinear_range_iff hy.injective).1 ⟨?_, ?_⟩
  · exact hy.constantCoeff_mem_range_of_mem_polynomialPoles ne (by simp [eq]) bound
      (bound' · |>.inv) poles.1
  · exact hy.constantCoeff_mem_range_of_mem_polynomialPoles (V := V⁻¹) ne
      (by simp [eq, mul_assoc]) bound' (bound · |>.inv) poles.2

end RingHom.IsInjectiveMod
