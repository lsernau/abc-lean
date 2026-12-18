import Lib.Cartier.Reduction

/-!
# Cartier-stable filtrations and conductor elements

This file contains the argument in characteristic `p` behind effective bigness
(`Lib.Birational.Effective`), where the steps of a filtration stand for the sections of multiples of
a divisor. Let `Λ` be a field of characteristic `p` with a multiplicative filtration `M`
(`IsAlgebraFiltration`); the members of the step `M l` have *level* `l`. The filtration
is *Cartier-stable* if a Cartier operator `C` takes level `l p` to level `l + 1`. If such a
filtration has a level `ν p` that spans `Λ` over `Λ^p`, then no nonzero derivation vanishes on level
`3 ν + 1` (`IsCartierStableFiltration.detectsDerivations`). This is the analogue modulo `p` of a
generically finite linear system.

The rest of the file finds such a level. A *conductor element* of a subfield `F` is an `a ≠ 0` such
that `a F` lies in the `F^p`-span of `M (μ p)`; then `f ↦ C (f a)` divides levels by `p` in the
`F`-spans of the `M l` too. Let `r` divide `p - 1`, and let `B` be spanned by `1` and `r`-th powers
of fixed points of `C`. Let `γ` be integral over `B`, with `γ U ⊆ B U` for a space `U` such that
`B U` has level `p` in the `F`-spans. Then the multiples `a γ^i B U`, `i ≤ (p - 1) / r`, have level
`(μ + 3) p` in these spans, whatever the level of `γ`
(`IsConductorElement.mul_pow_mul_le_span_step_of_integral`). For such a space `X` of multiples is
spanned by functions of low level and by values of `C` on products with `p - 1` factors from `X`,
and `C` divides levels by `p`. One more factor `a` brings them into a span over `Λ^p`. If this holds
for coordinates `z`, products of these multiples span `Λ` over `Λ^p` (`pow_eq_top_of_mul_pow_mem`),
and they have level `O(p)`.

Reference: cf. Schwede, 2014 (the Frobenius-stable sections `S⁰`).
-/

open Filter FunctionField Set Submodule
open scoped Pointwise

variable {κ E Λ σ : Type} [Field κ] [Field E] [Field Λ] [Algebra κ Λ] [Algebra E Λ] [Fintype σ]

/-- The space of functions `V` detects derivations: only the zero derivation of `Λ / κ` vanishes on
it. In characteristic zero this says that `Λ` is algebraic over `κ(V)`. So if `1 ∈ V`, the linear
system `V` is big: it defines a generically finite map. Modulo `p` it takes the place of bigness. -/
def Submodule.DetectsDerivations (V : Submodule κ Λ) : Prop :=
  ∀ δ : Derivation κ Λ Λ, V ≤ δ.ker → δ = 0

theorem Submodule.DetectsDerivations.mono {V W : Submodule κ Λ} (h : V.DetectsDerivations)
    (le : V ≤ W) : W.DetectsDerivations :=
  fun δ kills ↦ h δ (le.trans kills)

/-! ### Multiplicative filtrations -/

/-- A multiplicative filtration of `Λ`: subspaces `M l` that contain `1` and satisfy
`M l * M l' ≤ M (l + l')`. The model is the polynomials of degree at most `l`. The union need not be
all of `Λ`. -/
structure Submodule.IsAlgebraFiltration (M : ℕ → Submodule κ Λ) : Prop where
  /-- Each step of the filtration contains `1`. -/
  one_mem (l) : 1 ∈ M l
  /-- Levels add up in products. -/
  mul_le (l l') : M l * M l' ≤ M (l + l')

namespace Submodule.IsAlgebraFiltration

variable {M : ℕ → Submodule κ Λ} (h : IsAlgebraFiltration M)
include h

theorem mono : Monotone M :=
  monotone_nat_of_le_succ fun _ ↦
    (le_mul_of_one_le_right' (one_le.2 (h.one_mem 1))).trans (h.mul_le ..)

theorem pow_le (l n : ℕ) : M l ^ n ≤ M (l * n) := by
  induction n with
  | zero => exact one_le.2 (h.one_mem _)
  | succ n ih => grw [pow_succ, ih, h.mul_le, mul_add_one]

theorem mul_mem {f g : Λ} {l l' : ℕ} (hf : f ∈ M l) (hg : g ∈ M l') : f * g ∈ M (l + l') :=
  h.mul_le l l' (mul_mem_mul hf hg)

variable (E) in
/-- The spans of the steps of a filtration over another field of scalars `E` form a filtration. -/
theorem span : IsAlgebraFiltration fun l ↦ span E (M l : Set Λ) where
  one_mem l := subset_span (h.one_mem l)
  mul_le _ _ := (span_mul_span ..).trans_le (span_mono (mul_subset_iff.2 fun _ hf _ ↦ h.mul_mem hf))

end Submodule.IsAlgebraFiltration

namespace Cartier

/-- If the set `G` lies in step `c` of a filtration, the polynomials of degree at most `e` in `G`
over another field `E` lie in the `E`-span of each step `l ≥ c e`. -/
theorem affineForms_pow_le_span_step {M : ℕ → Submodule κ Λ} (h : IsAlgebraFiltration M)
    {G : Set Λ} {c e l : ℕ} (mem : G ⊆ M c) (le : c * e ≤ l) :
    affineForms E G ^ e ≤ span E (M l : Set Λ) := by
  grw [affineForms, insert_subset (h.one_mem c) mem, (h.span E).pow_le, h.mono le]

/-- The span over a subfield lies in the span over a larger subfield. -/
theorem span_subset_span_of_le {F F' : Subfield Λ} (le : F ≤ F') {A : Set Λ} :
    (span F A : Set Λ) ⊆ span F' A :=
  span_subset_span F (Subfield.extendScalars le) A

/-! ### Cartier-stable filtrations -/

/-- A multiplicative filtration `M` such that the map `φ` takes `M (l p)` into `M (l + ν)` for all
`l`; the shift `ν` is one unless it is given. The simplest example is the filtration of polynomials
over a perfect field by degree, with the Cartier operator. -/
structure IsCartierStableFiltration (p : ℕ) (φ : Λ → Λ) (M : ℕ → Submodule E Λ) (ν : ℕ := 1) :
    Prop extends IsAlgebraFiltration M where
  /-- The map divides levels by `p`, up to the shift `ν`. -/
  apply_mem (l : ℕ) : ∀ f ∈ M (l * p), φ f ∈ M (l + ν)

variable {p : ℕ} [Fact p.Prime] [CharP Λ p] {u z : σ → Λ} {M : ℕ → Submodule κ Λ}
  {F : Subfield Λ} {a : Λ} {c l q r μ ν : ℕ}

local notation "C" => cartierOperator p u

variable (κ p u) in
/-- The Cartier-stable filtration *generated* by the set `G` in step `c`: the intersection of all
filtrations that are stable under the Cartier operator of the coordinates `u` and contain `G` in
this step. Modulo `p` it takes the place of the sections of the multiples of a divisor. -/
noncomputable def generatedFiltration (G : Set Λ) (c : ℕ) : ℕ → Submodule κ Λ :=
  sInf {M | IsCartierStableFiltration p C M ∧ G ⊆ M c}

/-- The generated filtration is the least Cartier-stable one that contains `G` in step `c`. -/
theorem isLeast_generatedFiltration {G : Set Λ} :
    IsLeast {M | IsCartierStableFiltration p C M ∧ G ⊆ M c} (generatedFiltration κ p u G c) := by
  set S := {M : ℕ → Submodule κ Λ | IsCartierStableFiltration p C M ∧ G ⊆ M c}
  have mem {a l} : a ∈ sInf S l ↔ ∀ M ∈ S, a ∈ M l := by simp
  have stable : IsCartierStableFiltration p C (sInf S) :=
    { one_mem l := mem.2 fun _ hM ↦ hM.1.one_mem l
      mul_le l l' := mul_le.2 fun _ hf _ hg ↦
        mem.2 fun M hM ↦ hM.1.mul_mem (mem.1 hf M hM) (mem.1 hg M hM)
      apply_mem l f hf := mem.2 fun M hM ↦ hM.1.apply_mem l f (mem.1 hf M hM) }
  exact ⟨⟨stable, fun _ ha ↦ mem.2 fun _ hM ↦ hM.2 ha⟩, fun _ ↦ sInf_le⟩

/-! ### A level that spans detects derivations -/

/-- Let the Cartier operator in `p`-independent coordinates take each step `M (l p)` of a filtration
into `M (l + 1)`. If `M (ν p)` spans the field over its `p`-th powers, then a derivation that
vanishes on `M (3 ν + 1)` is zero. -/
theorem IsCartierStableFiltration.detectsDerivations (h : IsCartierStableFiltration p C M)
    (independent : IsPIndependent p u)
    (spans : span (frobenius Λ p).fieldRange (M (ν * p) : Set Λ) = ⊤) :
    (M (3 * ν + 1)).DetectsDerivations := by
  intro δ kills
  -- The derivation kills `C (U³)`, for `U = M (ν p)`. Then the set of `y` with `δ C (U y) = 0` is
  -- stable under multiplication by `U`. So it contains `f^p` for `f ∈ U`, which forces `δ f = 0`.
  set U := M (ν * p)
  have one : 1 ∈ U := h.one_mem _
  have triple {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : δ (C (a * b * c)) = 0 :=
    kills (h.apply_mem _ _ (h.mono (by linarith) (h.mul_mem (h.mul_mem ha hb) hc)))
  have expand (y : Λ) : ∃ (n : ℕ) (e : Fin n → Λ) (w : Fin n → U), ∑ i, e i ^ p * w i = y := by
    obtain ⟨n, e, w, rfl⟩ := mem_span_set'.1 (eq_top_iff'.1 spans y)
    choose root eq using fun i ↦ (e i).2
    exact ⟨n, root, w, by simp [Subfield.smul_def, ← eq, frobenius_def]⟩
  -- The pairing `C (x y)` is perfect, because `C` takes the value `1`.
  have perfect {y : Λ} (zero : ∀ x ∈ U, C (x * y) = 0) : y = 0 := by
    by_contra ne
    obtain ⟨n, e, w, eq⟩ := expand ((∏ i, u i ^ (p - 1)) / y)
    have value : C ((∑ i, e i ^ p * w i) * y) = 1 := by
      simpa [eq, ne] using independent.cartierOperator_pow_mul_prod_pow_sub_one 1
    simp [Finset.sum_mul, mul_assoc, cartierOperator_pow_mul, zero] at value
  -- For `y = ∑ e^p w` we have `C (a b y) = ∑ e C (a b w)`, and `δ` acts on the `e` only.
  have adjoint (y : Λ) : ∃ y', ∀ a ∈ U, ∀ b ∈ U, δ (C (a * b * y)) = C (a * b * y') := by
    obtain ⟨n, e, w, rfl⟩ := expand y
    refine ⟨∑ i, δ (e i) ^ p * w i, fun a ha b hb ↦ ?_⟩
    simp [Finset.mul_sum, mul_left_comm (a * b), cartierOperator_pow_mul, triple ha hb,
      mul_comm (δ _)]
  -- If `δ` kills `C (U y)`, then `y' = 0`, so `δ` kills `C (U² y)`. Apply this to the powers of
  -- `f`.
  have powers {f : Λ} (hf : f ∈ U) (n : ℕ) : ∀ x ∈ U, δ (C (x * f ^ n)) = 0 := by
    induction n with
    | zero => exact fun x hx ↦ by simpa using triple hx one one
    | succ n ih =>
      obtain ⟨y', hy⟩ := adjoint (f ^ n)
      obtain rfl : y' = 0 := perfect fun x hx ↦ by simpa [ih x hx] using (hy x hx 1 one).symm
      exact fun x hx ↦ by simpa [pow_succ', mul_assoc] using hy x hx f hf
  -- Now `0 = δ C (x f^p) = δ f · C x = C (x (δ f)^p)` for all `x ∈ U`.
  have constant (f : Λ) (hf : f ∈ U) : δ f = 0 := by
    refine eq_zero_of_pow_eq_zero (n := p) (perfect fun x hx ↦ ?_)
    have zero : δ (C x) = 0 := by simpa using powers hf 0 x hx
    simpa [mul_comm x, cartierOperator_pow_mul, zero, or_comm] using powers hf p x hx
  ext y
  obtain ⟨n, e, w, rfl⟩ := expand y
  simp [constant]

/-! ### Lowering the level -/

omit [CharP Λ p] in
/-- **Lowering the level.** Let `ψ` take each step `N (m p)` of a filtration into `N (m + ν)`. Let
`Z ≤ N p`, and let `X` lie in some step. If `X` is spanned by members of `N ((ν + 2) p)` and values
of `ψ` on `X^(p-1) Z`, then `X ≤ N ((ν + 2) p)`. The reason is that `ψ` divides levels by `p`, while
only `p - 1` factors come from `X`. -/
theorem IsCartierStableFiltration.le_step_of_le_span_union_image {N : ℕ → Submodule E Λ}
    {ψ : Λ → Λ} (h : IsCartierStableFiltration p ψ N ν) {X Z : Submodule E Λ} (hZ : Z ≤ N p)
    (values : X ≤ span E (N ((ν + 2) * p) ∪ ψ '' ↑(X ^ (p - 1) * Z)))
    (level : X ≤ N l) : X ≤ N ((ν + 2) * p) := by
  replace level : X ≤ N ((ν + 2) * p + l) := level.trans (h.mono le_add_self)
  induction l with
  | zero => exact level
  | succ l ih =>
    -- If `X` has level `m + ν + 1`, the arguments have level `m p`, so the values have level
    -- `m + ν`.
    obtain ⟨e, rfl⟩ : ∃ e : ℕ, p = e + 1 := Nat.exists_eq_add_one.2 (NeZero.pos p)
    let m := ν * e + 2 * (e + 1) + l
    have argument : X ^ e * Z ≤ N (m * (e + 1)) := by
      grw [level, h.pow_le, hZ, h.mul_le]
      exact h.mono (by grind)
    refine ih (values.trans (span_le.2 ?_))
    rintro _ (low | ⟨w, hw, rfl⟩)
    · exact h.mono le_self_add low
    · exact h.mono (by grind) (h.apply_mem m w (argument hw))

/-! ### Conductor elements -/

variable (p) in
/-- A conductor element of level `μ` for the subfield `F`: a function `a ≠ 0` such that `a F` lies
in the span over `F^p` of `M (μ p)`. Like an element of the conductor of an order, it multiplies a
larger module into a smaller one. It serves to pass from the filtration `M` to its span over `F`. -/
structure IsConductorElement (M : ℕ → Submodule κ Λ) (F : Subfield Λ) (a : Λ) (μ : ℕ) : Prop where
  ne_zero : a ≠ 0
  /-- A multiple of `a` by `F` is a combination over `F^p` of functions of level `μ p`. -/
  mul_mem : ∀ e ∈ F, e * a ∈ span (F.map (frobenius Λ p)) (M (μ * p) : Set Λ)

namespace IsConductorElement

variable (conductor : IsConductorElement p M F a μ)
include conductor

/-- Let `a` be a conductor element of level `μ` for `F`. If `f` lies in the `F`-span of `M (l p)`,
then `f a` lies in the span of `M ((μ + l) p)` over any subfield `F'` that contains `F^p`. -/
theorem mul_mem_span (h : IsAlgebraFiltration M) (F' : Subfield Λ) (powers : ∀ e ∈ F, e ^ p ∈ F')
    {f : Λ} (hf : f ∈ span F (M (l * p) : Set Λ)) : f * a ∈ span F' (M ((μ + l) * p) : Set Λ) := by
  -- Write `f = ∑ e x` with `e ∈ F` and `x` of level `l p`. Then `f a = ∑ (e a) x`.
  obtain ⟨_, e, x, rfl⟩ := mem_span_set'.1 hf
  have scalars : F.map (frobenius Λ p) ≤ F' := Subfield.map_le_iff_le_comap.2 powers
  have term (i) : e i * a * x i ∈ span F' (M (μ * p + l * p) : Set Λ) := (h.span F').mul_mem
    (span_subset_span_of_le scalars (conductor.mul_mem _ (e i).2)) (subset_span (x i).2)
  simpa only [add_mul, Finset.sum_mul, Subfield.smul_def, smul_eq_mul, mul_right_comm] using
    sum_mem fun i _ ↦ term i

variable (h : IsCartierStableFiltration p (cartierOperator p u) M)
include h

/-- **Division of levels over `F`.** Let the Cartier operator `C` take each `M (l p)` into
`M (l + 1)`, and let `a` multiply the subfield `F` into the `F^p`-span of `M (μ p)`. Then the
`F`-spans of the `M l` are stable for `f ↦ C (f a)`, with the shift `μ + 1`. This is what a
conductor element is for. -/
theorem isCartierStableFiltration_span :
    IsCartierStableFiltration p (fun f ↦ C (f * a)) (fun l ↦ span F (M l : Set Λ)) (μ + 1) := by
  refine ⟨h.span F, fun l f hf ↦ ?_⟩
  -- Write `f a = ∑ b^p x` with `b ∈ F` and `x` of level `(μ + l) p`. Then `C (f a) = ∑ b C x`.
  obtain ⟨_, e, x, eq⟩ :=
    mem_span_set'.1 (conductor.mul_mem_span h.1 (F.map (frobenius Λ p)) (⟨·, ·, rfl⟩) hf)
  rw [← eq, map_sum]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨b, hb, root : b ^ p = e i⟩ := (e i).2
  have value : C (x i) ∈ M (l + (μ + 1)) := h.mono (by omega) (h.apply_mem _ _ (x i).2)
  rw [Subfield.smul_def, ← root, smul_eq_mul, cartierOperator_pow_mul]
  exact smul_mem _ (⟨b, hb⟩ : F) (subset_span value)

/-- **Integral dependence bounds the poles of high powers.** Let the filtration `M` be
Cartier-stable. Write `N l` for the `F`-span of `M l` (think of poles of order at most `l`). Let
`p = r q + 1`, and let `a ≠ 0` have `a F` in the `F^p`-span of `M (μ p)`. Let `B` be the
`F`-span of `1` and a set `T` of `r`-th powers of fixed points of the Cartier operator `C`.
Let `γ` be integral over `B` as in the determinant trick: `γ U ⊆ B U` for an auxiliary space `U`,
with `B U ⊆ N p`. If `γ` lies in some `M c`, then `a γ^i B U ⊆ N ((μ + 3) p)` for `i ≤ q`, a bound
that does not depend on `c`. -/
theorem mul_pow_mul_le_span_step_of_integral (hp : p = r * q + 1) {T : Set Λ}
    (powers : ∀ t ∈ T, ∃ η, C η = η ∧ η ^ r = t) {γ : Λ} (mem : γ ∈ M c) {U : Submodule F Λ}
    (integral : (F ∙ γ) * U ≤ affineForms F T * U)
    (hU : affineForms F T * U ≤ span F (M p : Set Λ)) {i : ℕ} (le : i ≤ q) :
    (F ∙ a * γ ^ i) * (affineForms F T * U) ≤ span F (M ((μ + 3) * p) : Set Λ) := by
  set Z := affineForms F T * U
  let N (n) := span F (M n : Set Λ)
  have hN : IsCartierStableFiltration p (fun f ↦ C (f * a)) N (μ + 1) :=
    conductor.isCartierStableFiltration_span h
  induction i with
  | zero =>
    have a_le : (F ∙ a) ≤ N (μ * p) := by
      simpa using conductor.mul_mem_span h.1 F (fun _ he ↦ pow_mem he p) (l := 0) (hN.one_mem _)
    grw [pow_zero, mul_one, a_le, hU, hN.mul_le]
    exact hN.mono (by linarith)
  | succ i ih =>
    -- Let `y = a γ^(i+1)`. The space `X = y Z` has some level, and `y U ⊆ a γ^i Z` has the right
    -- one.
    replace ih : (F ∙ a * γ ^ i) * Z ≤ N ((μ + 3) * p) := ih (by omega)
    set y := a * γ ^ (i + 1)
    set X := (F ∙ y) * Z
    have split : (F ∙ y) = (F ∙ a * γ ^ i) * (F ∙ γ) := by
      simp [span_mul_span, y, pow_succ, mul_assoc]
    have level : (F ∙ y) * Z ≤ N ((μ + 3) * p + c) := by
      grw [split, mul_right_comm, ih, span_mono (singleton_subset_iff.2 mem), hN.mul_le]
    have low : (F ∙ y) * U ≤ N ((μ + 3) * p) := by grw [split, mul_assoc, integral, ih]
    -- The space `X` is spanned by the `y u`, which are low, and the `y t u`.
    have spans : X = span F ({y} * (insert 1 T * (U : Set Λ))) := by
      simp only [X, Z, affineForms, ← span_mul_span, span_eq]
    refine hN.le_step_of_le_span_union_image hU (spans.trans_le (span_mono ?_)) level
    rintro _ ⟨_, rfl, _, ⟨t, rfl | ht, u, hu, rfl⟩, rfl⟩
    · exact .inl (low (mul_mem_mul (mem_span_singleton_self y) (by simpa)))
    -- Each `y t u` is a value of `C (· a)` on `X^(p-1) Z`. As `p > 1`, the exponent is positive:
    -- write `t = η^(r+1)` and `q = i + 1 + j`. The argument is `y^(p-1)` times a product `s` of
    -- `p` members of `Z`.
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 :=
      Nat.exists_eq_add_one.2 (by grind [(Fact.out : p.Prime).one_lt])
    obtain ⟨η, fixed, rfl⟩ := powers t ht
    obtain ⟨j, hq : q = i + 1 + j⟩ := Nat.exists_eq_add_of_le le
    have first : η ^ (r + 1) * u ∈ Z := mul_mem_mul (mem_affineForms ht) hu
    have second : γ * u ∈ Z := integral (mul_mem_mul (mem_span_singleton_self γ) hu)
    have third : 1 * u ∈ Z := mul_mem_mul one_mem_affineForms hu
    let s := (η ^ (r + 1) * u) ^ (r * q + 1) * (γ * u) ^ (i + 1) * (1 * u) ^ j
    have s_mem : s ∈ Z ^ p := by
      rw [show p = r * q + 1 + (i + 1) + j by linarith, pow_add, pow_add]
      exact mul_mem_mul (mul_mem_mul (pow_mem_pow Z first _) (pow_mem_pow Z second _))
        (pow_mem_pow Z third j)
    have argument : y ^ (p - 1) * s ∈ X ^ (p - 1) * Z := by
      rw [mul_pow, mul_assoc, pow_sub_one_mul (NeZero.ne p)]
      exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self y) _) s_mem
    have value := calc C (y ^ (p - 1) * s * a)
      _ = C ((y * η ^ r * u) ^ p * η) := by
        subst hp hq
        exact congrArg _ (by rw [Nat.add_sub_cancel]; ring)
      _ = y * (η ^ (r + 1) * u) := by
        rw [cartierOperator_pow_mul, fixed]
        ring
    exact .inr ⟨_, argument, value⟩

end IsConductorElement

/-! ### A power that spans -/

/-- **Multiples of powers of coordinates span.** Let `n` coordinates `z` generate `Λ` over `Λ^p`,
let `p = r q + 1`, and let `A` be a space over `Λ^p`. For each `i` let some `b ≠ 0` multiply the
powers `zᵢ^j` with `j ≤ q` into `A`. Then `A^(n r)` is all of `Λ`. -/
theorem pow_eq_top_of_mul_pow_mem [DecidableEq σ] {A : Submodule (frobenius Λ p).fieldRange Λ}
    (all : ∀ f, f ∈ pthField p z) (hp : p = r * q + 1)
    (powers : ∀ i, ∃ b ≠ 0, ∀ j ≤ q, b * z i ^ j ∈ A) : A ^ (Fintype.card σ * r) = ⊤ := by
  -- Products of `s` factors reach the exponents up to `s q`, and `r q = p - 1`.
  choose b b_ne powers using powers
  have factor (i) (s j : ℕ) (le : j ≤ s * q) : b i ^ s * z i ^ j ∈ A ^ s := by
    induction s generalizing j with
    | zero => simp_all [← Submodule.one_le]
    | succ s ih =>
      have split : b i ^ (s + 1) * z i ^ j =
          b i ^ s * z i ^ (j - q) * (b i * z i ^ min j q) := by
        rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_min_cancel, pow_succ]
      rw [split, pow_succ A]
      exact mul_mem_mul (ih _ (by grind)) (powers i _ (min_le_right j q))
  -- So `A^(n r)` contains the products of some `x ≠ 0` with the monomials. They span `x Λ = Λ`.
  let x := ∏ i, b i ^ r
  have monomial (α : σ → Fin p) : x * ∏ i, z i ^ (α i : ℕ) ∈ A ^ (Fintype.card σ * r) := by
    rw [← Finset.prod_mul_distrib]
    simpa using! SetLike.prod_mem_graded (A ^ ·) (fun _ ↦ r) _
      fun i _ ↦ factor i r (α i) (by omega)
  have multiple (f) : x * f ∈ A ^ (Fintype.card σ * r) := by
    obtain ⟨e, rfl⟩ := mem_pthField_iff.1 (all f)
    simp only [Finset.mul_sum, mul_left_comm x]
    exact sum_mem fun α _ ↦ smul_mem _ (⟨_, e α, rfl⟩ : (frobenius Λ p).fieldRange) (monomial α)
  have ne : x ≠ 0 := by simp [x, b_ne, Finset.prod_eq_zero_iff]
  exact eq_top_iff'.2 ((mul_left_surjective₀ ne).forall.2 multiple)

end Cartier
