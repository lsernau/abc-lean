import Lib.Field.LinearDisjointness.FibrePower
import Lib.Field.Automorphism.GenericPoint
import Lib.BDivisor.MeanValue
import Lib.Field.PointSpecialization

/-!
# Duality between pseudo-effective divisors and movable curves

This file proves the main direction of the duality theorem of Boucksom, Demailly, Păun and
Peternell: if `D · C ≥ 0` for enough curves `C` that move in covering families, then the divisor `D`
is pseudo-effective, that is, its sum with every big divisor is big
(`IsNonnegOnMovableCurves.add_isBig`). Here `K / k` is a function field in characteristic zero
and `D` is a b-divisor, a `ℚ`-Cartier divisor on some model of `K`. The curves are the generic
fibres `K / F` of dimension one: not all movable curves, but among them the general complete
intersections of very ample divisors on models, the strongly movable curves of the source.

For the proof, a multiple of `D` is a difference `(w) - (x)` of two divisors of poles. By the mean
value inequality, adding `(w)` raises the volume by at least as much as subtracting `(x)` lowers it.
From a large class the volume grows only by a bounded factor, so a long walk can subtract nearly as
often as it adds (`exists_forall_pos_add_nsmul`, after Chebyshev's inequality for a random walk).
The results are used in `Lib.BDivisor.EffectiveDuality`, in `Lib.BDivisor.Mass` and for positivity
on moduli of pointed curves.

Reference: Boucksom, Demailly, Păun, Peternell, The pseudo-effective cone of a compact Kähler
manifold, 2004/2013, Thm 0.2, 2.2.
-/

namespace FunctionField

open CartierBDivisor Filter

variable {k K : Type} [Field k] [Field K] [Algebra k K] {D H : CartierBDivisor k K}

namespace CartierBDivisor

/-- **Steps that keep a volume in the mean.** Let the number `v Λ` measure the b-divisor `Λ` as a
volume in dimension `n` does (`scale`), and let it be positive somewhere. Let the group `I` be
cofinal: each b-divisor lies below a member. Let each `Λ` in `I` have two steps `a` and `S - a` in
`I`, with the fixed sum `S` and with `a` in a finite set `𝒯`, that do not lower `v` in the mean.
Then `S` is pseudo-effective for `v`: for some `C` all `C + q S` have `v > 0`. The proof imitates
Chebyshev's inequality for a random walk, but chooses the better step each time: a multiple of
`C + q S` lies above the end of a walk that takes each `a` nearly as often as `S - a`. -/
theorem exists_forall_pos_add_nsmul {I : AddSubgroup (CartierBDivisor k K)}
    {𝒯 : Finset (CartierBDivisor k K)}
    {S B : CartierBDivisor k K} {v : CartierBDivisor k K → ℝ} {n : ℕ}
    (scale : ∀ X Y (l : ℕ), X ≤ l • Y → v X ≤ l ^ n * v Y) (pos : 0 < v B)
    (cofinal : IsCofinal (I : Set (CartierBDivisor k K)))
    (mean : ∀ Λ ∈ I, ∃ a ∈ 𝒯, a ∈ I ∧ S - a ∈ I ∧ 2 * v Λ ≤ v (Λ + a) + v (Λ + (S - a))) :
    ∃ C, ∀ q : ℕ, 0 < v (C + q • S) := by
  -- Take `W` in `I` above `0`, `B` and all steps, and `C = W + ∑ |a - S / 2|`.
  classical
  obtain ⟨W₀, bound⟩ := ({0, B} ∪ 𝒯 ∪ 𝒯.image (S - ·)).exists_le
  obtain ⟨W, W_mem, W₀_le⟩ := cofinal W₀
  have nonneg : 0 ≤ W := (bound 0 (by simp)).trans W₀_le
  have le_W (a) (ha : a ∈ 𝒯) : a ≤ W ∧ S - a ≤ W :=
    ⟨(bound _ (by grind)).trans W₀_le, (bound _ (by grind)).trans W₀_le⟩
  refine ⟨W + ∑ a : 𝒯, |a - (2⁻¹ : ℚ) • S|, fun q ↦ ?_⟩
  -- Walk from `t W` for `2 q t` steps, where `t = p ^ (n + 1)` and `p = 2 q + 1`. Let
  -- `v (t W) = p t η`.
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * q + 1 := ⟨_, rfl⟩
  obtain ⟨t, t_eq⟩ : ∃ t, t = p * p ^ n := ⟨_, rfl⟩
  have ⟨p_pos, ht⟩ : 0 < p ∧ 0 < t := by simp [t_eq, hp]
  have first : v B ≤ v (t • W) := by
    simpa using scale B (t • W) 1
      (by grw [one_smul, bound B (by simp), W₀_le, ← le_self_nsmul nonneg ht.ne'])
  obtain ⟨η, hη, start⟩ : ∃ η > 0, v (t • W) = p * t * η :=
    ⟨_ / (p * t), by positivity [pos.trans_le first], (mul_div_cancel₀ _ (by positivity)).symm⟩
  -- After `l` steps the class is `Λ = t W + l S / 2 + ∑ d a • (a - S / 2)`, where `d a` counts the
  -- steps `a` less the steps `S - a`. By the parallelogram law `v - η |d|²` falls by at most `η`
  -- for the better step.
  have walk (l : ℕ) : ∃ Λ ∈ I, ∃ d : EuclideanSpace ℝ 𝒯, Λ ≤ (t + l) • W ∧
      (∀ u, Λ u = t * W u + l * (S u / 2) + d ⬝ᵥ (·.1 u - S u / 2)) ∧
      v (t • W) - l * η ≤ v Λ - η * ‖d‖ ^ 2 := by
    induction l with
    | zero => exact ⟨t • W, nsmul_mem W_mem t, 0, by simp⟩
    | succ l ih =>
      obtain ⟨Λ, mem, d, le, eq, reached⟩ := ih
      obtain ⟨a, ha, plus, minus, mean⟩ := mean Λ mem
      let e : EuclideanSpace ℝ 𝒯 := .single ⟨a, ha⟩ 1
      have below {X} (X_le : X ≤ W) : Λ + X ≤ (t + (l + 1)) • W := by
        grw [le, X_le, ← add_assoc, succ_nsmul]
      -- If both steps were worse, the sum of the two losses would contradict the mean.
      by_contra! worse
      have worse_plus : v (Λ + a) - η * ‖d + e‖ ^ 2 < v (t • W) - (l + 1) * η := mod_cast
        worse _ (add_mem mem plus) (d + e) (below (le_W a ha).1) fun u ↦ by simp [eq, e]; ring
      have worse_minus : v (Λ + (S - a)) - η * ‖d - e‖ ^ 2 < v (t • W) - (l + 1) * η := mod_cast
        worse _ (add_mem mem minus) (d - e) (below (le_W a ha).2) fun u ↦ by simp [eq, e]; ring
      have parallelogram : ‖d + e‖ ^ 2 + ‖d - e‖ ^ 2 = 2 * (‖d‖ ^ 2 + 1) := by
        simp [parallelogram_law_with_norm ℝ, e]
      linarith [congrArg (η * ·) parallelogram]
  -- So it is still `t η > 0` at the end, where `Λ ≤ p t W`. Then `v Λ ≤ η t²` gives `|d| ≤ t`.
  obtain ⟨Λ, -, d, le, eq, reached⟩ := walk (2 * q * t)
  have lt : η * ‖d‖ ^ 2 < v Λ := sub_pos.1 <| calc
    0 < t * η := by positivity
    _ = p * t * η - (2 * q * t : ℕ) * η := by simp [hp]; ring
    _ ≤ _ := start ▸ reached
  have square : η * ‖d‖ ^ 2 ≤ η * t ^ 2 := calc
    _ ≤ v Λ := lt.le
    _ ≤ p ^ n * v (t • W) := scale _ _ p (le.trans_eq (by rw [hp]; module))
    _ = η * t ^ 2 := by
      rw [start, t_eq]
      push_cast
      ring
  have small (a) : |d a| ≤ t := (d.norm_apply_le a).trans
    (le_of_sq_le_sq (le_of_mul_le_mul_left square hη) t.cast_nonneg)
  -- It is enough that `Λ` lies below `t` times the class.
  suffices Λ ≤ t • (W + ∑ a : 𝒯, |a - (2⁻¹ : ℚ) • S| + q • S) from pos_of_mul_pos_right
    ((lt.trans_le' (by positivity)).trans_le (scale _ _ t this)) (by positivity)
  intro u
  have drift : d ⬝ᵥ (·.1 u - S u / 2) ≤ ∑ a : 𝒯, t * |a.1 u - S u / 2| :=
    Finset.sum_le_sum fun a _ ↦ by grw [le_abs_self (_ * _), abs_mul, small]
  calc Λ u ≤ t * W u + 2 * q * t * (S u / 2) + t * ∑ a : 𝒯, |a.1 u - S u / 2| := by
        simpa [eq, Finset.mul_sum] using drift
    _ = _ := by simp [div_eq_inv_mul]; ring

/-- **Duality** (Boucksom–Demailly–Păun–Peternell), main direction. Let `K / k` be a finitely
generated field extension in characteristic zero. A b-divisor `D` of nonnegative degree on all
curves through the generic point is pseudo-effective: `D + H` is big for each big `H`. -/
theorem IsNonnegOnMovableCurves.add_isBig [CharZero k] [Algebra.EssFiniteType k K]
    (h : D.IsNonnegOnMovableCurves) (big : H.IsBig) : (D + H).IsBig := by
  -- Write `m D = (w) - (x)` with divisors of poles.
  obtain ⟨n, dimension⟩ := exists_hasDimension k K
  obtain ⟨m, hm, _, _, w, x, eq⟩ := D.exists_nsmul_eq_poleDivisor_sub
  set L := poleDivisor k w
  have curves : (L - poleDivisor k x).IsNonnegOnMovableCurves := eq ▸ h.nsmul m
  -- The steps `L` and `m D - L = -(x)` keep the volume in the mean, so all `C + R m D` are big.
  have mean (Λ : CartierBDivisor k K) : 2 * Λ.volume ≤
      (Λ + L).volume + (Λ + (m • D - L)).volume := by
    simpa [eq, ← sub_eq_add_neg] using curves.two_mul_volume_le Λ
  obtain ⟨C, walk⟩ : ∃ C, ∀ R : ℕ, (C + R • m • D).IsBig :=
    exists_forall_pos_add_nsmul (I := ⊤) (𝒯 := {L}) (n := n)
      (fun _ _ _ le ↦ by grw [le, volume_nsmul]) big .univ (by simp [mean])
  -- Choose `R` with `R m H - C` big, and add.
  obtain ⟨R, -, room : (R • m • H - C).IsBig⟩ := (big.nsmul hm).exists_nsmul_sub C
  exact ((walk R).add room).of_le_nsmul (m := R * m) (le_of_eq (by module))

end CartierBDivisor

end FunctionField
