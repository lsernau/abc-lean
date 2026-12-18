import Lib.Padic.Period.Cris
import New.Period.Crystalline.MaximumPrinciple

/-!
# The maximum principle for values in `B_dR⁺`

This file extends the maximum principle on the `p`-adic unit disc from values in valuation rings
to values in Fontaine's period ring `B_dR⁺`. Let `F`, `K`, `L` be complete algebraically closed
fields over `ℚ_p`, with valuation rings `F°`, `K°`, `L°`. The ring `B_dR⁺(K)` contains `ℚ_p`, is
complete for `ξ`, and has a map `θ` to `K` with kernel `(ξ)`. A *point* of the disc over `F` is a
ring map `e : F°⟦X⟧ → K°`; it lies on the *rim* if `e X` is a unit.

Let a set `Val K e` of finite tuples in `B_dR⁺(K)`, the *values*, be given for each point, and let
it be *natural*: compatible with ultraproducts of the fields `K` (`CompleteField.IsNatural`), where
limits in `B_dR⁺` are taken through `B_dR⁺` of the product of the `K°` (`DeRhamPlus.Tends`). If the
values on the rim lie in a compact set `Ξ` of tuples in `ℚ_p`, then all values lie in `Ξ`
(`DeRhamPlus.subset_of_isNatural`). The idea is to expand in powers of `ξ`. The images `θ c` of
the values are bounded, so they lie in `Ξ` by `Crystalline.MaximumPrinciple`. The quotients
`(c - θ c) / ξ` are again natural and vanish on the rim; by induction every power of `ξ` divides
them. Read by `Crystalline.Main`.
-/

open CompleteField Filter Topology PowerSeries
open WittVector (frobenius_map frobenius_eq_self_iff ofPadicInt)

noncomputable section

namespace DeRhamPlus

variable {p : ℕ} [Fact p.Prime] {ι I : Type} {𝒰 : Ultrafilter I}
  {K : I → CompleteField p} {F L : CompleteField p} (π : Limit 𝒰 K L) {Ξ : Set (ι → ℚ_[p])}

local notation "ε" => Pi.evalRingHom _
local notation "θ" L:max => theta p (CompleteField.ring L) (CompleteField.carrier L)
local notation "𝔮" => ofPadic p _
local notation "φ" => WittVector.frobenius
local notation "ξ" j:max => map p j (fontaineXi p _)

/-- The embedding `ℚ_p → B_dR⁺(L) → L` is an isometry. -/
@[simp] theorem norm_theta_ofPadic (q : ℚ_[p]) : ‖(θ L) (𝔮 q)‖ = ‖q‖ :=
  L.isPadic.apply_map_eq (u := NormedField.toAbsoluteValue _)
    ⟨Fact.out, Padic.nonarchimedean, Padic.norm_p⟩ ((θ L).comp 𝔮)
    (Subtype.forall'.2 fun z : ℤ_[p] ↦ show _ ∈ L.ring by simp) q

/-- A map `j : F° → L°` of valuation rings commutes with the embeddings of `ℚ_p` in `F` and `L`: if
`t ∈ F°` is the image of `q ∈ ℚ_p`, so is `j t`. -/
theorem coe_eq_theta_ofPadic (j : F.ring →+* L.ring) {q} {t : F.ring} (eq : (θ F) (𝔮 q) = t) :
    j t = (θ L) (𝔮 q) := by
  simpa [eq] using congr($(theta_comp_map j) (𝔮 q)).symm

/-! ### The uniformiser of the base field

A ring map `j : F° → O` takes the uniformiser `ξ` of `B_dR⁺(F)` to a generator `ξ j` of the kernel
of `θ` on `B_dR⁺(O)`. These generators are compatible with ring maps (`map_map_xi`). -/

section

variable {O : Type} [CommRing O] [IsClosedPerfectoid p O] (j : F.ring →+* O)

theorem map_map_xi (f : O →+* L.ring) : map p f (ξ j) = ξ (f.comp j) := by
  have comp : (PreTilt.map p f).comp (PreTilt.map p j) = PreTilt.map p (f.comp j) :=
    PreTilt.ringHom_ext (by simp)
  simpa only [fontaineXi, map_ofAInf] using! congr(ofAInf p _ (WittVector.map $comp _))

/-- The image `ξ j` of the uniformiser of `B_dR⁺(F)` generates the kernel of `θ` on `B_dR⁺(O)`. -/
theorem map_xi_dvd_iff (C : Type) [CommRing C] [Algebra O C] [Algebra ℚ C] [IsRationalization O C]
    {x} : ξ j ∣ x ↔ theta p O C x = 0 := by
  rw [← (associated_map_xi j).dvd_iff_dvd_left, ← Ideal.mem_span_singleton, ← ker_theta C,
    RingHom.mem_ker]

end

theorem map_xi_ne_zero (j : F.ring →+* L.ring) : ξ j ≠ 0 :=
  (associated_map_xi j).ne_zero_iff.1 isRegular_xi.ne_zero

/-- In an expansion `q + ξ z` in `B_dR⁺(L)` with `q ∈ ℚ_p` the quotient `z` is unique. -/
theorem eq_of_add_mul_eq {j : F.ring →+* L.ring} {q q' z z'}
    (eq : 𝔮 q + ξ j * z = 𝔮 q' + ξ j * z') : z = z' := by
  obtain rfl : q = q' :=
    ((θ L).comp 𝔮).injective (by simpa [(map_xi_dvd_iff j L).1] using congr((θ L) $eq))
  simpa [map_xi_ne_zero] using eq

/-! ### Limits -/

/-- Let `π` embed the ultraproduct of the fields `K s` in `L` (`CompleteField.Limit`). This is
the ring of the pairs `(c, b)`, of a family `c s ∈ B_dR⁺(K s)` and an element `b ∈ B_dR⁺(L)`,
that come from one element `w` of `B_dR⁺(∏ (K s)°)`: each `c s` is the `s`-th component of `w`, and
`b` is its image under `π`. It is the analogue for `B_dR⁺` of the graph of the map
`π.ring : ∏ (K s)° → L°`, which takes a family to its limit along the ultrafilter. -/
def graph : Subring ((∀ s, DeRhamPlus p (K s).ring) × DeRhamPlus p L.ring) :=
  have := nonempty_of_neBot 𝒰.1
  ((RingHom.pi fun s ↦ map p (ε s)).prod (map p π.ring)).range

/-- The tuple `b` over `B_dR⁺(L)` is a *limit* of the tuples `c s` over `B_dR⁺(K s)`: for some set
`J` of the ultrafilter, `b` and the `c s` with `s ∈ J` are the images of one tuple over
`B_dR⁺(∏_{s ∈ J} (K s)°)` (see `graph`). This is the notion of limit used in `IsNatural` for values
in `B_dR⁺`. -/
def Tends (c : ∀ s, ι → DeRhamPlus p (K s).ring) (b : ι → DeRhamPlus p L.ring) : Prop :=
  ∃ J, ∃ large : J ∈ 𝒰, ∀ i, (fun s : J ↦ c s i, b i) ∈ graph (π.restrict large)

/-- The constant family `q ∈ ℚ_p` and `q` itself form a pair of `graph π`. -/
theorem ofPadic_mem (q : ℚ_[p]) : (fun _ ↦ 𝔮 q, 𝔮 q) ∈ graph π :=
  have := nonempty_of_neBot 𝒰.1
  ⟨𝔮 q, by ext <;> simp⟩

/-- A bounded family in `ℚ_p` has a limit in `B_dR⁺`. If the `q s` lie in a compact subset of `ℚ_p`,
then their images in the `B_dR⁺(K s)` and the image in `B_dR⁺(L)` of some `q' ∈ ℚ_p` form a pair of
`graph π`. -/
theorem exists_ofPadic_mem_graph {S : Set ℚ_[p]} (compact : IsCompact S) {q : I → ℚ_[p]}
    (mem : ∀ s, q s ∈ S) : ∃ q', (fun s ↦ 𝔮 (q s), 𝔮 q') ∈ graph π := by
  -- The `q s` are multiples `u * n s` of integers.
  obtain ⟨u, absorbs⟩ := (compact.isVonNBounded ℚ_[p] (Metric.closedBall_mem_nhds 0 one_pos)).exists
  choose m integral multiple using fun s ↦ absorbs (mem s)
  let n (s) : ℤ_[p] := ⟨m s, by simpa using integral s⟩
  -- The `n s` are the components of a Frobenius-fixed element `w` of `A_inf` of the product.
  have := nonempty_of_neBot 𝒰.1
  obtain ⟨w, value⟩ : ∃ w, ∀ s, AInf.map p (ε s) w = ofPadicInt p (PreTilt (K s).ring p) (n s) :=
    (AInf.pi_bijective.2 _).imp fun _ ↦ congrFun
  have fixed : φ w = w := AInf.pi_bijective.1 <| funext fun s ↦ by
    -- Frobenius fixes each component `n s`.
    simp [← frobenius_map, value]
  -- So Frobenius fixes its image over `L`, which is then an integer `z`.
  obtain ⟨z, eq⟩ :=
    (frobenius_eq_self_iff (w := AInf.map p π.ring w)).1 (by rw [frobenius_map, fixed])
  have limit : (fun s ↦ 𝔮 (n s), 𝔮 z) ∈ graph π :=
    ⟨ofAInf p _ w, Prod.ext (funext fun s ↦ by simp [value]) (by simp [eq])⟩
  refine ⟨u * z, ?_⟩
  simpa only [← multiple, smul_eq_mul, map_mul] using! mul_mem (ofPadic_mem π u) limit

variable {π} in
/-- Fontaine's map `θ` is compatible with limits. For a pair `(c, b)` of `graph π` and any family
`y s ∈ (K s)°`, the distances `‖θ (c s) - y s‖` tend to the distance from `θ b` to the limit
`π.ring y`. -/
theorem tendsto_norm_theta {x} (mem : x ∈ graph π) (y : ∀ s, (K s).ring) :
    Tendsto (fun s ↦ ‖(θ (K s)) (x.1 s) - y s‖) 𝒰 (𝓝 ‖(θ L) x.2 - π.ring y‖) := by
  -- Over the product `O` some multiple `z = d n` of `d = θ w - y` by a nonzero integer is integral.
  have := nonempty_of_neBot 𝒰.1
  obtain ⟨w, rfl⟩ := mem
  let O := ∀ s, (K s).ring
  let d := theta p O (Rationalization O) w - algebraMap O _ y
  obtain ⟨⟨z, _, n, ne, rfl⟩, eq : d * algebraMap O _ n = algebraMap O _ z⟩ :=
    Localization.isLocalization.surj _ d
  -- Map this by any `f`, which commutes with `θ`, and take norms.
  have product {L : CompleteField p} (f : O →+* L.ring) :
      ‖f z‖ = ‖(θ L) (map p f w) - f y‖ * ‖f n‖ := by
    simpa [d, ← RingHom.comp_apply _ (theta ..), ← theta_comp_map] using
      congr(‖(f.rationalize $eq : L)‖).symm
  -- The norms of the components of `z` and `n` tend to the norms of their limits. Cancel `n`.
  have tends := π.tendsto z
  rw [product π.ring] at tends
  exact (tendsto_mul_iff_of_ne_zero (π.tendsto n) (by simpa using ne)).1
    (tends.congr fun s ↦ product (ε s))

/-- A bounded family in `ℚ_p` converges in `B_dR⁺` to its limit. Let the `q s` lie in a compact
subset of `ℚ_p` and tend to `q'` along the ultrafilter. Then their images in the `B_dR⁺(K s)` and
the image of `q'` in `B_dR⁺(L)` come from one element over the product of the `(K s)°`
(`graph π`). -/
theorem ofPadic_mem_graph_of_tendsto {S : Set ℚ_[p]} (compact : IsCompact S) {q : I → ℚ_[p]}
    (mem : ∀ s, q s ∈ S) {q'} (tends : Tendsto q 𝒰 (𝓝 q')) :
    (fun s ↦ 𝔮 (q s), 𝔮 q') ∈ graph π := by
  -- The `q s` have some limit `q''` in `B_dR⁺`. Apply `θ` to see that it is their limit in `ℚ_p`.
  obtain ⟨q'', limit⟩ := exists_ofPadic_mem_graph π compact mem
  have tends' : Tendsto (fun s ↦ ‖q s - q''‖) 𝒰 (𝓝 0) := by
    simpa [← RingHom.map_sub, -map_sub] using
      tendsto_norm_theta (sub_mem limit (ofPadic_mem π q'')) 0
  rwa [tendsto_nhds_unique tends (tendsto_iff_norm_sub_tendsto_zero.2 tends')]

variable {π}

/-- If `b` is a limit of the tuples `c s`, then for `u ∈ ℚ_p` and `y s ∈ (K s)°` the distances
`‖θ (u c s i) - y s‖` tend to the distance from `θ (u b i)` to the limit `π.ring y`. -/
theorem Tends.tendsto {c b} (tends : Tends π c b) (i : ι) (u) (y : ∀ s, (K s).ring) :
    Tendsto (fun s ↦ ‖(θ (K s)) (𝔮 u * c s i) - y s‖) 𝒰 (𝓝 ‖(θ L) (𝔮 u * b i) - π.ring y‖) := by
  obtain ⟨J, large, tends⟩ := tends
  rw [← tendsto_comap'_iff (i := ((↑) : J → I)) (by simpa), ← π.ring_restrict large]
  exact tendsto_norm_theta (mul_mem (ofPadic_mem _ u) (tends i)) (y ·)

/-- Division by `ξ` is compatible with limits. If the family `ξ z s` and `b` form a pair of
`graph π`, then `b = ξ y` for some `y` that forms such a pair with the family `z s`. Each `ξ` is
the image of the uniformiser of `B_dR⁺(F)`, under `j s` or under the limit of these maps. -/
theorem exists_mem_graph_of_xi_mul_mem {j : ∀ s, F.ring →+* (K s).ring} {z b}
    (mem : (fun s ↦ ξ (j s) * z s, b) ∈ graph π) :
    ∃ y, (z, y) ∈ graph π ∧ ξ (π.ring.comp (.pi j)) * y = b := by
  -- Let `w` have the components `ξ z s` and the image `b`.
  have := nonempty_of_neBot 𝒰.1
  obtain ⟨w, eq⟩ := mem
  obtain ⟨values : (fun s ↦ map p (ε s) w) = _, rfl : map p π.ring w = _⟩ := Prod.mk.inj eq
  -- As `θ w` is zero in each factor, it is zero, so `w = ξ w'`.
  have zero : theta p _ (Rationalization (∀ s, (K s).ring)) w = 0 :=
    Rationalization.toPi_injective (F := (K ·)) <| funext fun s ↦ by
      simpa [congrFun values s, (map_xi_dvd_iff (j s) _).1] using
        congr($(theta_comp_map (C' := K s) (ε s)) w).symm
  obtain ⟨w', rfl⟩ := (map_xi_dvd_iff (.pi j) _).2 zero
  -- Cancel `ξ` in each factor.
  simp only [map_mul, map_map_xi] at values ⊢
  have factor (s) : map p (ε s) w' = z s := mul_left_cancel₀ (map_xi_ne_zero _) congr($values s)
  exact ⟨_, ⟨w', Prod.ext (funext factor) rfl⟩, rfl⟩

/-- **Quotients converge.** Let tuples `q s + ξ z s`, with all `q s` in a compact set of tuples in
`ℚ_p`, have the limit `q' + ξ z'` with `q'` a tuple in `ℚ_p`. Then the `z s` have the limit
`z'`. -/
theorem Tends.of_add_mul (compact : IsCompact Ξ) {j : ∀ s, F.ring →+* (K s).ring} {q : I → _}
    (mem : ∀ s, q s ∈ Ξ) {z : ∀ _, ι → _} {q' z' : ι → _}
    (tends : Tends π (fun s i ↦ 𝔮 (q s i) + ξ (j s) * z s i)
      fun i ↦ 𝔮 (q' i) + ξ (π.ring.comp (.pi j)) * z' i) : Tends π z z' := by
  -- Subtract the `q s`, which have a limit `q''`. So the `z s` have a limit `y` with
  -- `ξ y = q' + ξ z' - q''` (`eq`), and `y = z'`.
  obtain ⟨J, large, tends⟩ := tends
  refine ⟨J, large, fun i ↦ ?_⟩
  obtain ⟨q'', constant⟩ := exists_ofPadic_mem_graph (π.restrict large)
    (compact.image (continuous_apply i)) (q := fun s : J ↦ q s i) fun s ↦ ⟨_, mem s, rfl⟩
  obtain ⟨y, limit, eq⟩ := exists_mem_graph_of_xi_mul_mem (z := fun s : J ↦ z s i) <| by
    simpa [Pi.sub_def] using sub_mem (tends i) constant
  have constants : (π.restrict large).ring.comp (.pi (j ·)) = π.ring.comp (.pi j) :=
    RingHom.ext fun a ↦ π.ring_restrict large (j · a)
  rw [constants] at eq
  obtain rfl : y = z' i := eq_of_add_mul_eq (q := q'') (q' := q' i) (add_eq_of_eq_sub' eq)
  exact limit

/-! ### Natural families of values on the disc -/

variable {Val : ∀ K : CompleteField p, (F.ring⟦X⟧ →+* K.ring) → Set (ι → DeRhamPlus p K.ring)}
  (h : IsNatural Tends Val)
include h

/-- Let the sets `Val K e` of tuples in `B_dR⁺(K)` be compatible with ultraproducts (`IsNatural`).
Then the `i`-th entries of their members have bounded images under `θ`: some nonzero `u ∈ ℚ_p`
gives `‖θ (u c i)‖ < 1` for all `K`, `e` and `c ∈ Val K e`. -/
theorem exists_forall_norm_theta_lt_one (i) :
    ∃ u ≠ 0, ∀ K e, ∀ c ∈ Val K e, ‖(θ K) (𝔮 u * c i)‖ < 1 := by
  -- Else `‖p ^ n θ c n‖ ≥ 1` for some values `c n`. But the `‖θ c n‖` have a limit.
  by_contra! unbounded
  choose K e c mem large using fun n : ℕ ↦ unbounded (p ^ n) (NeZero.ne _)
  obtain ⟨L, π, -⟩ := exists_limit (.of atTop) K
  obtain ⟨b, -, tends⟩ := h.exists_limit π mem
  have powers := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm
  have zero : Tendsto (fun n ↦ ‖(θ (K n)) (𝔮 (p ^ n) * c n i)‖) (Ultrafilter.of atTop).1 (𝓝 0) := by
    simpa [-map_pow] using (powers.mono_left (Ultrafilter.of_le _)).mul (tends.tendsto i 1 0)
  exact (ge_of_tendsto' zero large).not_gt one_pos

variable [Finite ι] (rim : ∀ K e, IsUnit (e X) → Val K e ⊆ (ofPadic p _ ∘ ·) '' Ξ)
  (compact : IsCompact Ξ)
include rim compact

/-- The maximum principle modulo `ξ`. Let the sets `Val K e` be compatible with ultraproducts
(`IsNatural`) and lie in the compact set `Ξ` whenever `e X` is a unit (`rim`). Then for every `e`
each member of `Val K e` is congruent modulo `ξ` to a member of `Ξ`. -/
theorem exists_eq_ofPadic_add_xi_mul (K e c) (mem : c ∈ Val K e) :
    ∃ z : ι → _, ∃ q ∈ Ξ, c = fun i ↦ 𝔮 (q i) + ξ (e.comp C) * z i := by
  -- The images under `θ`, scaled by `u`, form a natural family with values of norm below 1.
  choose u ne small using exists_forall_norm_theta_lt_one h
  have integral (K e c) (mem : c ∈ Val K e) : ∃ y : ι → K.ring, ∀ i, (θ K) (𝔮 (u i) * c i) = y i :=
    ⟨fun i ↦ ⟨_, (small i K e c mem).le⟩, fun _ ↦ rfl⟩
  let Scaled (K e) := {y : ι → ring K | ∃ c ∈ Val K e, ∀ i, (θ K) (𝔮 (u i) * c i) = y i}
  have natural :
      IsNatural (V := (ι → ·.ring)) (fun π a b ↦ (fun i ↦ π.ring (a · i)) = b) Scaled := by
    -- If `c s` tends to `b`, then the images `y s` of the `c s` tend to the image `z` of `b`.
    refine h.image _ integral fun π _ c b y z tends values limit ↦ funext fun i ↦ ?_
    show π.ring (y · i) = z i
    -- The distances `‖θ (u c s) - y s‖` are zero, and so is their limit.
    have zero : 0 = ‖z i - π.ring (y · i)‖ := by
      simpa [values, limit, -map_mul] using tends.tendsto i (u i) (y · i)
    exact (eq_of_norm_sub_eq_zero zero.symm).symm
  have small' (K e y) : y ∈ Scaled K e → ∀ i, ‖(y i : K)‖ < 1 :=
    fun ⟨c, hc, eq⟩ i ↦ eq i ▸ small i K e c hc
  -- The integral constants `u q` with `q ∈ Ξ` form a closed set `T`.
  let scale (q : ι → ℚ_[p]) (i) := (θ F) (𝔮 (u i * q i))
  let T : Set (ι → F.ring) := {t | (fun i ↦ (t i : F)) ∈ scale '' Ξ}
  have isometry : Isometry fun q ↦ (θ F) (𝔮 q) :=
    AddMonoidHomClass.isometry_of_norm ((θ F).comp 𝔮) norm_theta_ofPadic
  have continuous : Continuous scale :=
    continuous_pi fun i ↦ isometry.continuous.comp (by fun_prop)
  have closed : IsClosed T := (compact.image continuous).isClosed.preimage (by fun_prop)
  -- On the rim a value is some `q ∈ Ξ`, and its image is the constant `u q`, which is integral.
  have onRim (K e) (unit : IsUnit (e X)) : Scaled K e ⊆ (e.comp C ∘ ·) '' T := by
    rintro y ⟨_, mem, eq⟩
    obtain ⟨q, hq, rfl⟩ := rim K e unit mem
    have le (i) : ‖scale q i‖ ≤ 1 := by simpa [scale] using (small i K e _ mem).le
    let t (i) : F.ring := ⟨scale q i, le i⟩
    refine ⟨t, ⟨q, hq, rfl⟩, funext fun i ↦ Subtype.ext ?_⟩
    calc (e.comp C (t i) : K) = (θ K) (𝔮 (u i * q i)) := coe_eq_theta_ofPadic _ rfl
      _ = y i := by simpa using eq i
  -- By the maximum principle `θ (u c) = θ (u q)` for some `q ∈ Ξ`. Cancel `u` and divide by `ξ`.
  obtain ⟨y, hy⟩ := integral K e c mem
  obtain ⟨t, ⟨q, hq, eq⟩, rfl⟩ := natural.mem_image_of_isClosed ⟨c, mem, hy⟩ small' onRim closed
  have scaled (i) : (θ K) (𝔮 (u i) * c i) = (θ K) (𝔮 (u i * q i)) :=
    (hy i).trans (coe_eq_theta_ofPadic _ (congrFun eq i))
  have zero (i) : (θ K) (c i - 𝔮 (q i)) = 0 := by
    simpa [sub_eq_zero, ← norm_eq_zero (a := (θ K) (𝔮 _)), ne] using scaled i
  choose z hz using fun i ↦ (map_xi_dvd_iff (e.comp C) K).2 (zero i)
  exact ⟨z, q, hq, by simp [← hz]⟩

/-- Let `Val` be natural (`IsNatural`) with values in the compact set `Ξ` on the rim, where `e X` is
a unit. Then each value is some `q + ξ z` with `q ∈ Ξ`, and the quotients `z` lie in a natural
family that vanishes on the rim. -/
theorem exists_isNatural_quotient :
    ∃ Quot : ∀ K : CompleteField p, (F.ring⟦X⟧ →+* K.ring) → Set (ι → DeRhamPlus p K.ring),
      IsNatural Tends Quot ∧ (∀ K e, IsUnit (e X) → Quot K e ⊆ (ofPadic p _ ∘ ·) '' {0}) ∧
        ∀ K e, ∀ c ∈ Val K e, ∃ z ∈ Quot K e, ∃ q ∈ Ξ,
          c = fun i ↦ 𝔮 (q i) + ξ (e.comp C) * z i := by
  let Quot (K e) := {y : ι → _ | ∃ c ∈ Val K e, ∃ q ∈ Ξ, c = fun i ↦ 𝔮 (q i) + ξ (e.comp C) * y i}
  have expansion := exists_eq_ofPadic_add_xi_mul h rim compact
  have natural : IsNatural Tends Quot := by
    refine h.image _ expansion ?_
    -- If values `c s = q s + ξ y s` tend to `q' + ξ y'`, then the `y s` tend to `y'`.
    rintro _ _ _ _ π _ c _ y y' tends values ⟨q', -, rfl⟩
    choose q mem eq using values
    obtain rfl := funext eq
    exact tends.of_add_mul compact mem
  refine ⟨Quot, natural, fun K e unit ↦ ?_, fun K e c mem ↦ ?_⟩
  · -- On the rim compare `q + ξ y` with `q' + ξ 0`.
    rintro y ⟨_, mem, q, -, rfl⟩
    obtain ⟨q', -, eq⟩ := rim K e unit mem
    exact ⟨0, rfl, funext fun i ↦ eq_of_add_mul_eq (by simpa using congr($eq i))⟩
  obtain ⟨z, eq⟩ := expansion K e c mem
  exact ⟨z, ⟨c, mem, eq⟩, eq⟩

omit rim compact in
/-- If a natural family vanishes on the rim, then each power of `ξ` divides each entry of each of
its values. As `B_dR⁺` is `ξ`-adically separated, this forces the values to vanish. -/
theorem xi_pow_dvd (vanishes : ∀ K e, IsUnit (e X) → Val K e ⊆ (𝔮 ∘ ·) '' {0}) (n : ℕ) {K e c}
    (mem : c ∈ Val K e) (i) : fontaineXi p _ ^ n ∣ c i := by
  induction n generalizing Val c with
  | zero => simp
  | succ n ih =>
    -- Write `c = ξ z`. By induction `ξ ^ n` divides `z`, a member of the family of the quotients.
    obtain ⟨Quot, natural, vanishes', expansion⟩ :=
      exists_isNatural_quotient h vanishes isCompact_singleton
    obtain ⟨z, quotient, _, rfl, rfl⟩ := expansion K e c mem
    simpa [pow_succ'] using mul_dvd_mul (associated_map_xi _).dvd (ih natural vanishes' quotient)

/-- **The maximum principle for `B_dR⁺`.** Let a set `Val K e` of finite tuples in `B_dR⁺(K)` be
given for each point `e : F°⟦X⟧ → K°` of the disc, compatibly with ultraproducts (`IsNatural`). If
these sets lie in a compact set `Ξ` of tuples in `ℚ_p` whenever `e X` is a unit, then they lie in
`Ξ` for all `e`. -/
theorem subset_of_isNatural (K e) : Val K e ⊆ (𝔮 ∘ ·) '' Ξ := fun c mem ↦ by
  obtain ⟨Quot, natural, vanishes, expansion⟩ := exists_isNatural_quotient h rim compact
  obtain ⟨z, quotient, q, hq, rfl⟩ := expansion K e c mem
  have zero (i) : z i = 0 :=
    IsHausdorff.eq_zero_of_forall_pow_dvd (xi_pow_dvd natural vanishes · quotient i)
  exact ⟨q, hq, funext (by simp [zero])⟩

end DeRhamPlus
