import Lib.Polynomial.Homogeneous.Direction
import Lib.WittJet.Weight

/-!
# A function that vanishes at infinity, from a Bezoutian

This file constructs a function `y` that is not zero at a given point and vanishes to high order at
infinity, in the sense that multiplying it by polynomials of high degree does not raise its weight.
Let `S` be a commutative algebra over a field `K`, filtered by the subspaces `𝒥 d` of elements of
*weight* at most `d`, with `z₀, z₁ ∈ 𝒥 1`. Consider two equations `H(z) = 0` and
`E = ∑ ζ l * e l (z) = 0`, with `H, e l ∈ K[X₀, X₁]` and `ζ l ∈ 𝒥 (w l)`. Let `H ≠ 0` and
`deg H ≤ g`, let the terms of `E` have weight at most `c`, and let `n ≥ g + c`.

Suppose that the `e l` have no nontrivial linear relation modulo `H` with coefficients of degree at
most `κ + g + 1 + w l` (`IsIndependentMod`). Given a point where some `ζ l` is `1`, there is
`y ∈ 𝒥 n`, not zero there, with `φ(z) y ∈ 𝒥 n` modulo `H(z)` and `E` for all `φ` of degree at most
`n + κ` (`IsIndependentMod.exists_vanishingAtInfinity`). One of the equations serves unless the
point is a common zero. In that case write `H(X) - H(z)` and `E(X) - E` as combinations of the
`X i - z i`. The determinant `B` of the coefficients is the *Bezoutian*. By Cramer's rule
`φ(z) B = φ(X) B` modulo `H(X)`, `E(X)` and the two equations, as for the kernel of a residue
pairing: the factor `φ` moves from `z` to `X`, where it costs no weight. So let `y = ρ B` for a
linear form `ρ` on `K[X₀, X₁]` that kills the multiples of `H` and the low multiples of the `e l`.
Independence keeps `B` at the point out of the span of these, so some `ρ` does not kill it. This is
applied to the first `p`-jet space of a plane curve in `New.Corollaries.Mordell.AuxiliaryFunction`.
-/

open MvPolynomial Module Submodule SetLike TensorProduct Algebra.TensorProduct

variable {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι] {𝒥 : ℕ → Submodule K S}
  {d : ℕ}

namespace PlaneModel

variable {H : MvPolynomial (Fin 2) K} {e : ι → MvPolynomial (Fin 2) K} {w : ι → ℕ}

/-! ### Determinants of two vectors -/

/-- The determinant of the `2 × 2` matrix with the rows `a` and `b`. -/
def cross {T : Type} [CommRing T] (a b : Fin 2 → T) : T := a 0 * b 1 - a 1 * b 0

/-- The determinant of a vector with entries in `𝒥 i` and a vector with entries in `𝒥 j` lies in
`𝒥 (i + j)`. -/
theorem cross_mem [GradedMonoid 𝒥] {a b : Fin 2 → S} {i j : ℕ} (ha : ∀ l, a l ∈ 𝒥 i)
    (hb : ∀ l, b l ∈ 𝒥 j) : cross a b ∈ 𝒥 (i + j) :=
  sub_mem (mul_mem_graded (ha 0) (hb 1)) (mul_mem_graded (ha 1) (hb 0))

/-! ### Independence modulo an equation -/

/-- The polynomials `e l` are independent modulo `G` up to the total degrees `w l`: if `G` divides
`x ⬝ᵥ e = ∑ x l * e l` and each `x l` has total degree at most `w l`, then `G` divides every `x l`.
So on the curve `G = 0` the `e l` have no nontrivial linear relation with coefficients of these
degrees. -/
def IsIndependentMod (w : ι → ℕ) (G : MvPolynomial (Fin 2) K) (e : ι → MvPolynomial (Fin 2) K) :
    Prop :=
  ∀ x : ι → MvPolynomial (Fin 2) K, (∀ l, (x l).totalDegree ≤ w l) → G ∣ x ⬝ᵥ e → ∀ l, G ∣ x l

/-- Polynomials that are independent modulo `H ≠ 0` are independent modulo every power of `H`, with
the same bounds for the total degrees. -/
theorem IsIndependentMod.pow (h : IsIndependentMod w H e) (ne : H ≠ 0) (i : ℕ) :
    IsIndependentMod w (H ^ i) e := by
  -- The coefficients of a relation modulo `H ^ (i + 1)` are multiples of `H`. Divide them by `H`.
  induction i with
  | zero => simp [IsIndependentMod]
  | succ i ih =>
    intro x x_le (relation : H ^ (i + 1) ∣ x ⬝ᵥ e)
    have dvd : ∀ l, H ∣ x l := h x x_le ((dvd_pow_self H i.succ_ne_zero).trans relation)
    choose y y_le hy using fun l ↦
      exists_totalDegree_le_and_eq_mul_of_dvd (dvd l) (le_add_right (x_le l))
    obtain rfl : x = H • y := funext hy
    simp only [smul_dotProduct, Pi.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left ne]
      at relation ⊢
    exact ih y y_le relation

/-- **A linear form that does not vanish on the Bezoutian at a point.** Let two curves `H = 0` and
`∑ ε l * e l = 0` pass through the point `p`, where `H ≠ 0` and `ε l₀ = 1`. Write their equations as
combinations of the `u i = X i - p i` with coefficients `h` and `α`; the determinant of `h` and `α`
is the Bezoutian at `p`. Let `h` have degree at most `b + 1`, and let the `e l` be independent
modulo `H` up to the degrees `b + 1 + w l`. Then some linear form vanishes on all multiples of `H`
and on the `e l * v` with `deg v ≤ b + w l`, but not on the Bezoutian. -/
theorem IsIndependentMod.exists_dual_apply_cross_ne_zero {b : ℕ}
    (independent : IsIndependentMod (b + 1 + w ·) H e) (ne : H ≠ 0) {p : Fin 2 → K} {ε : ι → K}
    {l₀ : ι} (one : ε l₀ = 1)
    {u h α : Fin 2 → MvPolynomial (Fin 2) K} (hu : u = fun i ↦ X i - C (p i))
    (hh : ∀ i, (h i).totalDegree ≤ b + 1) (H_eq : H = u ⬝ᵥ h) (e_eq : ∑ l, ε l • e l = u ⬝ᵥ α) :
    ∃ ρ : Dual K (MvPolynomial (Fin 2) K), ρ (cross h α) ≠ 0 ∧ (∀ v, ρ (H * v) = 0) ∧
      ∀ l v, v.totalDegree ≤ b + w l → ρ (e l * v) = 0 := by
  -- It is enough that the determinant is not in the space `W` of the `H q + x ⬝ᵥ e` with
  -- `deg (x l) ≤ b + w l`.
  classical
  let V := pi .univ fun l ↦ restrictTotalDegree (Fin 2) K (b + w l)
  let W := (LinearMap.mulLeft K H).range ⊔ V.map ((dotProductBilin K K).flip e)
  suffices notMem : cross h α ∉ W by
    obtain ⟨ρ, ρ_ne, kills⟩ := exists_le_ker_of_notMem notMem
    exact ⟨ρ, ρ_ne, fun v ↦ kills (mem_sup_left ⟨v, rfl⟩), fun l v le ↦ kills (mem_sup_right
      ⟨Pi.single l v,
        le_comap_single_pi _ ((mem_restrictTotalDegree ..).2 le), by simp [mul_comm]⟩)⟩
  rw [mem_sup]
  rintro ⟨_, ⟨q, rfl⟩, _, ⟨x, low, rfl⟩, eq : H * q + x ⬝ᵥ e = cross h α⟩
  -- A relation `u i • x + a • ε` among the `e l` has low degree, so it vanishes modulo `H`.
  have divides (i) {a : MvPolynomial (Fin 2) K} (ha : a.totalDegree ≤ b + 1)
      (relation : H ∣ u i * x ⬝ᵥ e + a * ∑ l, ε l • e l) : H ∣ u i * x l₀ + a := by
    let y (l) := u i * x l + ε l • a
    have y_le (l) : (y l).totalDegree ≤ b + 1 + w l := by
      grw [totalDegree_add, totalDegree_mul, totalDegree_smul_le, ha, hu, totalDegree_sub_C_le,
        totalDegree_X, (mem_restrictTotalDegree ..).1 (low l trivial)]
      omega
    have sum_eq : y ⬝ᵥ e = u i * x ⬝ᵥ e + a * ∑ l, ε l • e l := by
      simp [y, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simpa [y, one] using independent y y_le (sum_eq ▸ relation) l₀
  -- By Cramer's rule `u 0 * cross h α = α 1 * H - h 1 * E` and
  -- `u 1 * cross h α = h 0 * E - α 0 * H` for `E = ∑ ε l • e l`. This gives two such relations.
  simp only [dotProduct, Fin.sum_univ_two] at H_eq e_eq
  rw [cross] at eq
  obtain ⟨q₀, eq₀ : u 0 * x l₀ + h 1 = H * q₀⟩ := divides 0 (hh 1)
    ⟨α 1 - u 0 * q, by linear_combination u 0 * eq + h 1 * e_eq - α 1 * H_eq⟩
  obtain ⟨q₁, eq₁ : u 1 * x l₀ + -h 0 = H * q₁⟩ := divides 1 ((totalDegree_neg _).trans_le (hh 0))
    ⟨-α 0 - u 1 * q, by linear_combination u 1 * eq - h 0 * e_eq + α 0 * H_eq⟩
  -- Together with `H = u 0 * h 0 + u 1 * h 1` they put `1` in the ideal of the point.
  have unit : u 1 * q₀ - u 0 * q₁ = 1 :=
    mul_left_cancel₀ ne (by linear_combination u 0 * eq₁ - u 1 * eq₀ - H_eq)
  simpa [hu] using congr(eval p $unit)

/-! ### Vanishing at infinity -/

variable (𝒥) in
/-- The function `y` *vanishes at infinity* on the common zeros of `a` and `b`: for each polynomial
`φ` of degree at most `j`, the product `φ(z) y` has weight at most `n` modulo `a` and `b`, with
cofactors of weight at most `2 j`. The picture: the factor `φ` could raise the weight by `j`, and
does not raise it above `n`, as for a form of degree `n` with a zero of order `j` at infinity. -/
def VanishesAtInfinity (z : Fin 2 → S) (a b : S) (n j : ℕ) (y : S) : Prop :=
  ∀ φ : MvPolynomial (Fin 2) K, φ.totalDegree ≤ j →
    ∃ r ∈ 𝒥 (2 * j), ∃ q ∈ 𝒥 (2 * j), aeval z φ * y - a * r - b * q ∈ 𝒥 n

/-! ### Polynomials over a filtered algebra

The polynomials in `X₀, X₁` over `S` are written as the tensor product of `S` and `K[X₀, X₁]`, so
that a linear form `ρ` on `K[X₀, X₁]` extends to them as `ρ.baseChange S`. -/

variable (𝒥) in
/-- The polynomials over `S` of weight at most `d`: sums of terms `s u(X)` in which the weight of
`s ∈ S` and the total degree of `u` add up to at most `d`. -/
noncomputable def tensorWeightLE (d : ℕ) : Submodule K (S ⊗[K] MvPolynomial (Fin 2) K) :=
  span K {x | ∃ i, ∃ s ∈ 𝒥 i, ∃ u, i + u.totalDegree ≤ d ∧ s ⊗ₜ u = x}

theorem tmul_mem_tensorWeightLE {i s u} (hs : s ∈ 𝒥 i) (le : i + u.totalDegree ≤ d) :
    s ⊗ₜ u ∈ tensorWeightLE 𝒥 d :=
  subset_span ⟨i, s, hs, u, le, rfl⟩

/-- Applying a `K`-algebra homomorphism `π : S → K` to the coefficients of a polynomial over `S` of
weight at most `d` gives a polynomial over `K` of total degree at most `d`. -/
theorem totalDegree_productMap_le (π : S →ₐ[K] K) {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    (productMap ((Algebra.ofId K _).comp π) (.id K _) P).totalDegree ≤ d := by
  induction hP using span_induction with
  | mem _ hx =>
    obtain ⟨i, s, -, u, le, rfl⟩ := hx
    simpa [C_mul'] using (totalDegree_smul_le ..).trans (le_of_add_le_right le)
  | zero => simp
  | add => grw [map_add, totalDegree_add, max_le ‹_› ‹_›]
  | smul => grw [map_smul, totalDegree_smul_le, ‹totalDegree _ ≤ d›]

variable [GradedMonoid 𝒥]

/-- Weights add under multiplication: `1` has weight at most `0`, and a product of polynomials of
weights at most `i` and `j` has weight at most `i + j`. -/
instance : GradedMonoid (tensorWeightLE 𝒥) where
  one_mem := tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simp)
  mul_mem i j x y hx hy := by
    refine (span_mul_span ..).trans_le (span_le.2 ?_) (mul_mem_mul hx hy)
    rintro _ ⟨_, ⟨i, s, hs, u, hu, rfl⟩, _, ⟨j, s', hs', u', hu', rfl⟩, rfl⟩
    simpa using tmul_mem_tensorWeightLE (mul_mem_graded hs hs') (by lia [totalDegree_mul u u'])

variable (mono : Monotone 𝒥)
include mono

/-- A linear form `ρ` on `K[X₀, X₁]` that vanishes on enough multiples of a polynomial `u` lowers
the weight. Let `s ∈ S` have weight at most `i`, and let the polynomial `P` over `S` have weight at
most `d`. If `ρ (u v) = 0` for all polynomials `v` with `deg v + n < i + d`, then the `S`-linear
extension of `ρ` sends `s u(X) P` to an element of weight at most `n`. -/
theorem baseChange_mul_mem {ρ : Dual K (MvPolynomial (Fin 2) K)} {s u i n P} (hs : s ∈ 𝒥 i)
    (hP : P ∈ tensorWeightLE 𝒥 d) (kills : ∀ v, v.totalDegree + n < i + d → ρ (u * v) = 0) :
    ρ.baseChange S (s ⊗ₜ u * P) ∈ 𝒥 n := by
  -- A term `s' v(X)` of `P` contributes only if `deg v + n ≥ i + d`, and then `s s'` has weight at
  -- most `n`.
  let L := (ρ.baseChange S).restrictScalars K ∘ₗ .mulLeft K (s ⊗ₜ u)
  refine (span_le (p := (𝒥 n).comap L)).2 ?_ hP
  rintro _ ⟨i', s', hs', v, le, rfl⟩
  obtain lt | ge := lt_or_ge (v.totalDegree + n) (i + d)
  · simp [L, kills v lt]
  · simpa [L] using smul_mem _ _ (mono (by omega) (mul_mem_graded hs hs'))

variable {z : Fin 2 → S} (hz : ∀ i, z i ∈ 𝒥 1)
include hz

omit mono in
/-- **Difference quotients.** For a polynomial `P` over `S` of weight at most `d`, the difference
`P(X) - P(z)` is a combination of the `X i - z i` with coefficients of weight at most `d`. -/
theorem exists_sub_eq_dotProduct {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    ∃ m, (∀ i, m i ∈ tensorWeightLE 𝒥 d) ∧
      P - productMap (.id K S) (aeval z) P ⊗ₜ 1 = (fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1) ⬝ᵥ m := by
  -- Let `V` be the space of these combinations, and let `Δ P = P(X) - P(z)`.
  set U : Fin 2 → S ⊗[K] MvPolynomial (Fin 2) K := fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1
  let V := (pi .univ fun _ ↦ tensorWeightLE 𝒥 d).map (dotProductBilin K K U)
  let Δ := .id - (includeLeft.comp (productMap (.id K S) (aeval z))).toLinearMap
  suffices Δ P ∈ V from this.imp fun m hm ↦ ⟨(hm.1 · trivial), hm.2.symm⟩
  -- First let `P = s u(X)` for a monomial `u`, and induct on the number of variables in `u`.
  have monomial_mem (n a) :
      ∀ i, ∀ s ∈ 𝒥 i, i + (monomial n a).totalDegree ≤ d → Δ (s ⊗ₜ monomial n a) ∈ V := by
    refine induction_on_monomial (fun a _ _ _ _ ↦ ?_) (fun u j ih i s hs le ↦ ?_) n a
    · simp [Δ, C_eq_smul_one, smul_tmul']
    obtain rfl | ne := eq_or_ne u 0
    · simp
    rw [totalDegree_mul_of_isDomain ne (X_ne_zero j), totalDegree_X] at le
    -- Replace one factor `X j` by `z j`, which raises the weight of `s` by one.
    have step : Δ (s ⊗ₜ (u * X j)) = U j * s ⊗ₜ u + Δ ((s * z j) ⊗ₜ u) := by
      simp [Δ, U, mul_sub, mul_comm, mul_assoc]
    have first : U j * s ⊗ₜ u ∈ V := ⟨Pi.single j (s ⊗ₜ u),
      le_comap_single_pi _ (tmul_mem_tensorWeightLE hs (by omega)), by simp⟩
    exact step ▸ add_mem first (ih _ _ (mul_mem_graded hs (hz j)) (by omega))
  -- These terms span the polynomials of weight at most `d`.
  refine (span_le (p := V.comap Δ)).2 ?_ hP
  rintro _ ⟨i, s, hs, u, le, rfl⟩
  rw [u.as_sum, tmul_sum]
  exact sum_mem fun n hn ↦ monomial_mem n _ i s hs <| le.trans' <|
    add_le_add_right ((totalDegree_monomial_le ..).trans (le_totalDegree hn)) i

/-! ### The function -/

/-- **A function that vanishes at infinity**: on the common zeros of two equations it behaves like a
form of degree `n` with a zero of order `n + κ` at infinity. Let `S` be filtered by the `𝒥 d`, with
`z₀, z₁ ∈ 𝒥 1`. The equations are `H(z) = 0`, with `H ≠ 0` of degree at most `g`, and
`E = ∑ ζ l * e l (z) = 0`, with `ζ l ∈ 𝒥 (w l)` and `w l + deg (e l) ≤ c`; let `n ≥ g + c`. Suppose
that the `e l` have no nontrivial relation modulo `H` with coefficients of degree at most
`κ + g + 1 + w l`, and let `π : S → K` be a point with `π (ζ l₀) = 1`. Then there is `y ∈ 𝒥 n` with
`π y ≠ 0` such that for every polynomial `φ` of degree at most `n + κ` one has `φ(z) y ∈ 𝒥 n` modulo
`E` and `H(z)` (`VanishesAtInfinity`). -/
theorem IsIndependentMod.exists_vanishingAtInfinity {g c n κ : ℕ} (hn : g + c ≤ n)
    (independent : IsIndependentMod (κ + g + 1 + w ·) H e) (ne : H ≠ 0) (hH : H.totalDegree ≤ g)
    (he : ∀ l, w l + (e l).totalDegree ≤ c) {ζ : ι → S} (hζ : ∀ l, ζ l ∈ 𝒥 (w l)) {E : S}
    (hE : E = ∑ l, ζ l * aeval z (e l)) (π : S →ₐ[K] K) {l₀ : ι} (one : π (ζ l₀) = 1) :
    ∃ y ∈ 𝒥 n, π y ≠ 0 ∧ VanishesAtInfinity 𝒥 z E (aeval z H) n (n + κ) y := by
  -- If one of the equations is not zero at `π`, take it for `y`.
  have values {f : MvPolynomial (Fin 2) K} {d} (hf : f.totalDegree ≤ d) : aeval z f ∈ 𝒥 d :=
    aeval_mem_of_mem_weightLE 𝒥 mono hz (mem_weightLE_one_iff_totalDegree_le.2 hf)
  have E_mem : E ∈ 𝒥 c :=
    hE ▸ sum_mem fun l _ ↦ mono (he l) (mul_mem_graded (hζ l) (values le_rfl))
  obtain off | root := ne_or_eq (π (aeval z H)) 0
  · exact ⟨_, values (by omega), off, fun φ hφ ↦
      ⟨0, zero_mem _, aeval z φ, values (by omega), by simp [mul_comm]⟩⟩
  obtain off | root' := ne_or_eq (π E) 0
  · exact ⟨E, mono (by omega) E_mem, off, fun φ hφ ↦
      ⟨aeval z φ, values (by omega), 0, zero_mem _, by simp [mul_comm]⟩⟩
  -- Otherwise expand `H(X) - H(z)` and `E(X) - E` in the `U i = X i - z i`, with coefficients `h`
  -- and `α`.
  let F := tensorWeightLE 𝒥
  let U (i) : S ⊗[K] MvPolynomial (Fin 2) K := 1 ⊗ₜ X i - z i ⊗ₜ 1
  have expand {f d} (hf : f.totalDegree ≤ d) :
      ∃ m, (∀ i, m i ∈ F d) ∧ 1 ⊗ₜ f - aeval z f ⊗ₜ 1 = U ⬝ᵥ m := by
    simpa using exists_sub_eq_dotProduct hz (tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simpa))
  obtain ⟨h, h_mem, H_eq⟩ := expand hH
  obtain ⟨α, α_mem, E_eq⟩ : ∃ α, (∀ i, α i ∈ F c) ∧ ∑ l, ζ l ⊗ₜ e l - E ⊗ₜ 1 = U ⬝ᵥ α := by
    simpa [hE] using exists_sub_eq_dotProduct hz
      (sum_mem (t := .univ) fun l _ ↦ tmul_mem_tensorWeightLE (hζ l) (he l))
  -- Apply `π` to the coefficients, and take a linear form `ρ` that does not vanish on the image of
  -- the Bezoutian `cross h α`.
  let atPoint := productMap ((Algebra.ofId K (MvPolynomial (Fin 2) K)).comp π) (.id K _)
  have H_at : H = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| h ·) := by
    simpa [atPoint, U, dotProduct, root] using congr(atPoint $H_eq)
  have E_at : ∑ l, π (ζ l) • e l = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| α ·) := by
    simpa [atPoint, U, dotProduct, root', C_mul'] using congr(atPoint $E_eq)
  obtain ⟨ρ, ρ_ne, kills_H, kills_e⟩ := independent.exists_dual_apply_cross_ne_zero ne one rfl
    (fun i ↦ (totalDegree_productMap_le π (h_mem i)).trans (by omega)) H_at E_at
  -- Its extension `ρ'` to polynomials over `S` does not raise the weight. Put `y = ρ' (cross h α)`.
  let ρ' := ρ.baseChange S
  have low {P d j} (hP : P ∈ F d) (u) (le : d ≤ j) : ρ' (1 ⊗ₜ u * P) ∈ 𝒥 j :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) hP (by omega)
  have low₁ {P d j} (hP : P ∈ F d) (le : d ≤ j) : ρ' P ∈ 𝒥 j := one_mul P ▸ low hP 1 le
  have B_mem : cross h α ∈ F (g + c) := cross_mem h_mem α_mem
  have value (P) : π (ρ' P) = ρ (atPoint P) := by
    induction P with
    | tmul s u => simp [ρ', atPoint, C_mul', mul_comm (ρ u)]
    | add => simp [*]
  have y_ne : π (ρ' (cross h α)) ≠ 0 := by simpa [value, cross] using ρ_ne
  refine ⟨_, low₁ B_mem hn, y_ne, fun φ hφ ↦ ?_⟩
  -- Expand `φ(X) - φ(z)` too, with coefficients `m`. Cramer's rule for three vectors in the plane,
  -- `det(h, α) m = det(m, α) h + det(h, m) α`, relates the three expansions.
  obtain ⟨m, m_mem, φ_eq : 1 ⊗ₜ φ - aeval z φ ⊗ₜ 1 = U ⬝ᵥ m⟩ := expand hφ
  have r_mem : cross h m ∈ F (g + (n + κ)) := cross_mem h_mem m_mem
  have q_mem : cross m α ∈ F (n + κ + c) := cross_mem m_mem α_mem
  have cramer : aeval z φ ⊗ₜ 1 * cross h α - E ⊗ₜ 1 * cross h m - aeval z H ⊗ₜ 1 * cross m α =
      1 ⊗ₜ φ * cross h α - (∑ l, ζ l ⊗ₜ e l) * cross h m - 1 ⊗ₜ H * cross m α := by
    linear_combination (norm := grind [cross, dotProduct, Fin.sum_univ_two])
      cross m α * H_eq + cross h m * E_eq - cross h α * φ_eq
  -- Apply `ρ'`, which is linear over `S`. On the right it leaves terms of weight at most `n` only.
  have linear (s P) : ρ' (s ⊗ₜ 1 * P) = s * ρ' P := by
    simpa [Algebra.smul_def] using ρ'.map_smul s P
  have identity : aeval z φ * ρ' (cross h α) - E * ρ' (cross h m) - aeval z H * ρ' (cross m α) =
      ρ' (1 ⊗ₜ φ * cross h α) - ∑ l, ρ' (ζ l ⊗ₜ e l * cross h m) - ρ' (1 ⊗ₜ H * cross m α) := by
    simpa only [map_sub, linear, Finset.sum_mul, map_sum] using congr(ρ' $cramer)
  have E_term (l) : ρ' (ζ l ⊗ₜ e l * cross h m) ∈ 𝒥 n :=
    baseChange_mul_mem mono (hζ l) r_mem fun v _ ↦ kills_e l v (by omega)
  have H_term : ρ' (1 ⊗ₜ H * cross m α) ∈ 𝒥 n :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) q_mem fun v _ ↦ kills_H v
  exact ⟨_, low₁ r_mem (by omega), _, low₁ q_mem (by omega),
    identity ▸ sub_mem (sub_mem (low B_mem φ hn) (sum_mem fun l _ ↦ E_term l)) H_term⟩

end PlaneModel
