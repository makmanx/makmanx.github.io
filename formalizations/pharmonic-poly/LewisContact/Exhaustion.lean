import LewisContact.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lewis Conjecture — Section 2: Complex-Disc Exhaustion `ρ` and Order of Contact

This file formalizes Lemma 2.1 (`lem:disc`) and the contact-order implication (`eq:contact`):
* Cauchy–Schwarz and parallelogram-area formula for `L(w)² = r(w)² - |Q(w)|²`;
* Equivalence `L(w) = 0 ↔ IsRealRay w`;
* Constant value and constant Wirtinger derivative on the isotropic disc `w_τ = η̄/2 + τ η`;
* Uniform quadratic Taylor remainder bound for `ρ(w + δ)` off `IsRealRay`;
* The order-of-contact implication `(2 * k : ℕ∞) ≤ analyticOrderAt (fun s => η · (x(s) - x)) 0`.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Metric

namespace LewisContact

section Helpers

lemma conj_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]

lemma mul_conj_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, conj_mul_self]

lemma sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

lemma star_two_eq : star (2 : ℂ) = 2 := by
  simp

end Helpers

section CauchySchwarz

lemma two_mul_sq_sum_sub_sum_mul_sq {n : ℕ} (a b : Fin n → ℝ) :
    2 * ((∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) - (∑ i : Fin n, a i * b i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 := by
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * (a i * b i) * (a j * b j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexpand]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, a i ^ 2 * b j ^ 2) =
      (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, a j ^ 2 * b i ^ 2) =
      (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, 2 * (a i * b i) * (a j * b j)) =
      2 * (∑ i : Fin n, a i * b i) ^ 2 := by
    have hmul : ∀ i j : Fin n, 2 * (a i * b i) * (a j * b j) = 2 * ((a i * b i) * (a j * b j)) :=
      fun _ _ => mul_assoc _ _ _
    simp_rw [hmul]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1, hswap, h2]
  ring

lemma sum_mul_sq_le_sq_mul_sq_real {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, a i ^ 2) * (∑ j : Fin n, b j ^ 2) := by
  have h := two_mul_sq_sum_sub_sum_mul_sq a b
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma normSq_cdotC_le {n : ℕ} (x y : Fin n → ℂ) :
    Complex.normSq (cdotC x y) ≤ normSqC x * normSqC y := by
  have htri : ‖cdotC x y‖ ≤ ∑ i : Fin n, ‖x i‖ * ‖y i‖ := by
    calc
      ‖cdotC x y‖ = ‖∑ i : Fin n, x i * y i‖ := rfl
      _ ≤ ∑ i : Fin n, ‖x i * y i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖x i‖ * ‖y i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hsq : ‖cdotC x y‖ ^ 2 ≤ (∑ i : Fin n, ‖x i‖ * ‖y i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := sum_mul_sq_le_sq_mul_sq_real (fun i => ‖x i‖) (fun i => ‖y i‖)
  rw [Complex.normSq_eq_norm_sq]
  have hx : normSqC x = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    simp only [normSqC, Complex.normSq_eq_norm_sq]
  have hy : normSqC y = ∑ i : Fin n, ‖y i‖ ^ 2 := by
    simp only [normSqC, Complex.normSq_eq_norm_sq]
  rw [hx, hy]
  exact hsq.trans hcs

lemma norm_cdotC_le {n : ℕ} (x y : Fin n → ℂ) :
    ‖cdotC x y‖ ≤ Real.sqrt (normSqC x) * Real.sqrt (normSqC y) := by
  have h := normSq_cdotC_le x y
  rw [Complex.normSq_eq_norm_sq] at h
  calc
    ‖cdotC x y‖ = Real.sqrt (‖cdotC x y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (normSqC x * normSqC y) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (normSqC x) * Real.sqrt (normSqC y) := Real.sqrt_mul (normSqC_nonneg x) _

lemma abs_re_cdotC_le {n : ℕ} (x y : Fin n → ℂ) :
    |(cdotC x y).re| ≤ Real.sqrt (normSqC x) * Real.sqrt (normSqC y) :=
  (Complex.abs_re_le_norm (cdotC x y)).trans (norm_cdotC_le x y)

lemma norm_cdotC_self_le {n : ℕ} (x : Fin n → ℂ) : ‖cdotC x x‖ ≤ normSqC x := by
  have h := norm_cdotC_le x x
  rwa [← Real.sqrt_mul (normSqC_nonneg x), Real.sqrt_mul_self (normSqC_nonneg x)] at h

end CauchySchwarz

section ExhaustionDefs

variable {n : ℕ}

def r_fn (w : Fin n → ℂ) : ℝ := normSqC w

def Q_fn (w : Fin n → ℂ) : ℂ := cdotC w w

def L_sq (w : Fin n → ℂ) : ℝ := r_fn w ^ 2 - Complex.normSq (Q_fn w)

def L_fn (w : Fin n → ℂ) : ℝ := Real.sqrt (L_sq w)

def rho (w : Fin n → ℂ) : ℝ := r_fn w + L_fn w

def eta_fn (w : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ((rho w : ℂ) * star (w i) - star (Q_fn w) * w i) / (L_fn w : ℂ)

def t_fn (w : Fin n → ℂ) : ℂ :=
  Q_fn w / (2 * (rho w : ℂ))

def w_disc (η : Fin n → ℂ) (τ : ℂ) : Fin n → ℂ :=
  fun i => star (η i) / 2 + τ * η i

lemma r_fn_eq_re_im (w : Fin n → ℂ) :
    r_fn w = (∑ i : Fin n, (w i).re ^ 2) + (∑ i : Fin n, (w i).im ^ 2) := by
  simp only [r_fn, normSqC, Complex.normSq_apply, sq, Finset.sum_add_distrib]

lemma Q_fn_re_eq (w : Fin n → ℂ) :
    (Q_fn w).re = (∑ i : Fin n, (w i).re ^ 2) - (∑ i : Fin n, (w i).im ^ 2) := by
  simp only [Q_fn, cdotC, Complex.re_sum, Complex.mul_re, sq, Finset.sum_sub_distrib]

lemma Q_fn_im_eq (w : Fin n → ℂ) :
    (Q_fn w).im = 2 * ∑ i : Fin n, (w i).re * (w i).im := by
  simp only [Q_fn, cdotC, Complex.im_sum, Complex.mul_im, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma L_sq_eq (w : Fin n → ℂ) :
    L_sq w = 2 * ∑ i : Fin n, ∑ j : Fin n, ((w i).re * (w j).im - (w j).re * (w i).im) ^ 2 := by
  rw [L_sq, r_fn_eq_re_im, Complex.normSq_apply, Q_fn_re_eq, Q_fn_im_eq]
  rw [← two_mul_sq_sum_sub_sum_mul_sq (fun i => (w i).re) (fun i => (w i).im)]
  ring

lemma L_sq_nonneg (w : Fin n → ℂ) : 0 ≤ L_sq w := by
  rw [L_sq_eq]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma L_fn_nonneg (w : Fin n → ℂ) : 0 ≤ L_fn w := Real.sqrt_nonneg _

lemma L_fn_sq (w : Fin n → ℂ) : L_fn w ^ 2 = L_sq w := Real.sq_sqrt (L_sq_nonneg w)

lemma normSq_Q_le_r_sq (w : Fin n → ℂ) : Complex.normSq (Q_fn w) ≤ r_fn w ^ 2 := by
  have h := L_sq_nonneg w
  rw [L_sq] at h
  linarith

lemma normSqC_le_rho (w : Fin n → ℂ) : normSqC w ≤ rho w := by
  rw [rho, r_fn]
  linarith [L_fn_nonneg w]

lemma rho_le_two_normSqC (w : Fin n → ℂ) : rho w ≤ 2 * normSqC w := by
  rw [rho, r_fn]
  have hLsq : L_fn w ^ 2 ≤ normSqC w ^ 2 := by
    rw [L_fn_sq, L_sq, r_fn]
    linarith [Complex.normSq_nonneg (Q_fn w)]
  have hL : L_fn w ≤ normSqC w := by
    calc
      L_fn w = Real.sqrt (L_fn w ^ 2) := (Real.sqrt_sq (L_fn_nonneg w)).symm
      _ ≤ Real.sqrt (normSqC w ^ 2) := Real.sqrt_le_sqrt hLsq
      _ = normSqC w := Real.sqrt_sq (normSqC_nonneg w)
  linarith

lemma L_sq_eq_zero_iff (w : Fin n → ℂ) : L_sq w = 0 ↔ IsRealRay w := by
  rw [L_sq_eq]
  constructor
  · intro h
    have hsum : ∑ i : Fin n, ∑ j : Fin n, ((w i).re * (w j).im - (w j).re * (w i).im) ^ 2 = 0 := by
      linarith
    have hij : ∀ i j : Fin n, (w i).re * (w j).im = (w j).re * (w i).im := by
      intro i j
      have hterm : ((w i).re * (w j).im - (w j).re * (w i).im) ^ 2 = 0 := by
        have hi := Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ((w a).re * (w b).im - (w b).re * (w a).im))
          |>.mp hsum i (Finset.mem_univ i)
        exact Finset.sum_eq_zero_iff_of_nonneg
          (fun b _ => sq_nonneg ((w i).re * (w b).im - (w b).re * (w i).im))
          |>.mp hi j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    by_cases hre : ∀ i : Fin n, (w i).re = 0
    · refine ⟨Complex.I, fun i => (w i).im, fun i => ?_⟩
      apply Complex.ext
      · simp [hre i]
      · simp
    · push Not at hre
      obtain ⟨i₀, hi₀⟩ := hre
      refine ⟨⟨1, (w i₀).im / (w i₀).re⟩, fun i => (w i).re, fun i => ?_⟩
      apply Complex.ext
      · simp
      · have hrel := hij i₀ i
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        field_simp [hi₀]
        linarith
  · rintro ⟨c, b, hw⟩
    have hterm : ∀ i j : Fin n, ((w i).re * (w j).im - (w j).re * (w i).im) ^ 2 = 0 := by
      intro i j
      have hwi := hw i
      have hwj := hw j
      have hre_i : (w i).re = c.re * b i := by simp [hwi]
      have him_i : (w i).im = c.im * b i := by simp [hwi]
      have hre_j : (w j).re = c.re * b j := by simp [hwj]
      have him_j : (w j).im = c.im * b j := by simp [hwj]
      rw [hre_i, him_i, hre_j, him_j]
      ring
    simp [hterm]

lemma L_fn_eq_zero_iff (w : Fin n → ℂ) : L_fn w = 0 ↔ IsRealRay w := by
  rw [L_fn, Real.sqrt_eq_zero (L_sq_nonneg w), L_sq_eq_zero_iff]

lemma L_fn_pos_of_not_isRealRay {w : Fin n → ℂ} (hw : ¬ IsRealRay w) : 0 < L_fn w :=
  lt_of_le_of_ne (L_fn_nonneg w) (Ne.symm (mt (L_fn_eq_zero_iff w).mp hw))

lemma r_fn_pos_of_not_isRealRay {w : Fin n → ℂ} (hw : ¬ IsRealRay w) : 0 < r_fn w := by
  by_contra hle
  push Not at hle
  have hr0 : r_fn w = 0 := le_antisymm hle (normSqC_nonneg w)
  have hw0 : w = 0 := (normSqC_eq_zero_iff w).mp hr0
  exact hw ⟨0, 0, fun i => by simp [hw0]⟩

lemma rho_pos_of_not_isRealRay {w : Fin n → ℂ} (hw : ¬ IsRealRay w) : 0 < rho w :=
  add_pos (r_fn_pos_of_not_isRealRay hw) (L_fn_pos_of_not_isRealRay hw)

end ExhaustionDefs

section LemmaDisc

variable {n : ℕ}

lemma cdotC_conj_self' (w : Fin n → ℂ) :
    (∑ i : Fin n, w i * star (w i)) = (r_fn w : ℂ) :=
  cdotC_conj_self w

lemma cdotC_conj_conj (w : Fin n → ℂ) :
    (∑ i : Fin n, star (w i) * star (w i)) = star (Q_fn w) := by
  simp only [Q_fn, cdotC, Complex.star_def, map_sum, map_mul]

lemma rho_sq_sub (w : Fin n → ℂ) :
    rho w ^ 2 - 2 * r_fn w * rho w + Complex.normSq (Q_fn w) = 0 := by
  have h1 : (rho w - r_fn w) ^ 2 = L_fn w ^ 2 := by rw [rho, add_sub_cancel_left]
  rw [L_fn_sq, L_sq] at h1
  linarith

lemma rho_sq_add_Q (w : Fin n → ℂ) :
    rho w ^ 2 + Complex.normSq (Q_fn w) = 2 * r_fn w * rho w := by
  linarith [rho_sq_sub w]

lemma rho_sq_sub_Q (w : Fin n → ℂ) :
    rho w ^ 2 - Complex.normSq (Q_fn w) = 2 * L_fn w * rho w := by
  have h1 : rho w ^ 2 - Complex.normSq (Q_fn w) =
      (r_fn w + L_fn w) ^ 2 - (r_fn w ^ 2 - L_fn w ^ 2) := by
    rw [rho, L_fn_sq, L_sq]; ring
  rw [h1]
  rw [rho]
  ring

lemma eta_null {w : Fin n → ℂ} (hw : ¬ IsRealRay w) :
    cdotC (eta_fn w) (eta_fn w) = 0 := by
  have hL : (L_fn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (L_fn_pos_of_not_isRealRay hw))
  have hL2 : (L_fn w : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hcalc : (L_fn w : ℂ) ^ 2 * cdotC (eta_fn w) (eta_fn w) = 0 := by
    have hdot : ∀ i : Fin n, eta_fn w i * eta_fn w i =
        ((rho w : ℂ) ^ 2 * (star (w i) * star (w i)) -
          2 * (rho w : ℂ) * star (Q_fn w) * (w i * star (w i)) +
          star (Q_fn w) ^ 2 * (w i * w i)) / (L_fn w : ℂ) ^ 2 := by
      intro i
      rw [eta_fn]
      field_simp [hL]
      ring
    simp only [cdotC, hdot]
    rw [sum_div_const]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [cdotC_conj_conj w, cdotC_conj_self' w]
    change (L_fn w : ℂ) ^ 2 *
        (((rho w : ℂ) ^ 2 * star (Q_fn w) - 2 * (rho w : ℂ) * star (Q_fn w) * (r_fn w : ℂ) +
          star (Q_fn w) ^ 2 * Q_fn w) / (L_fn w : ℂ) ^ 2) = 0
    have hmul : star (Q_fn w) * Q_fn w = (Complex.normSq (Q_fn w) : ℂ) := conj_mul_self _
    have hid : (rho w : ℂ) ^ 2 * star (Q_fn w) - 2 * (rho w : ℂ) * star (Q_fn w) * (r_fn w : ℂ) +
        star (Q_fn w) ^ 2 * Q_fn w =
        star (Q_fn w) * (((rho w ^ 2 - 2 * r_fn w * rho w + Complex.normSq (Q_fn w) : ℝ) : ℂ)) := by
      push_cast
      linear_combination star (Q_fn w) * hmul
    rw [hid, rho_sq_sub, Complex.ofReal_zero, mul_zero, zero_div, mul_zero]
  exact (mul_eq_zero.mp hcalc).resolve_left hL2

lemma w_decomp {w : Fin n → ℂ} (hw : ¬ IsRealRay w) (i : Fin n) :
    w i = star (eta_fn w i) / 2 + t_fn w * eta_fn w i := by
  have hL : (L_fn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (L_fn_pos_of_not_isRealRay hw))
  have hrho : (rho w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (rho_pos_of_not_isRealRay hw))
  have hsub : (rho w : ℂ) ^ 2 - star (Q_fn w) * Q_fn w = 2 * (L_fn w : ℂ) * (rho w : ℂ) := by
    rw [conj_mul_self]
    exact_mod_cast rho_sq_sub_Q w
  have heta_conj : star (eta_fn w i) =
      ((rho w : ℂ) * w i - Q_fn w * star (w i)) / (L_fn w : ℂ) := by
    simp only [eta_fn, star_div₀, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
    simp only [← Complex.star_def, star_star]
    ring
  rw [heta_conj, eta_fn, t_fn]
  have hid : w i * (↑(rho w) ^ 2 - star (Q_fn w) * Q_fn w) =
      w i * (2 * ↑(L_fn w) * ↑(rho w)) := congr_arg (fun z : ℂ => w i * z) hsub
  calc
    w i = w i * (2 * ↑(L_fn w) * ↑(rho w)) / (2 * ↑(L_fn w) * ↑(rho w)) := by
        field_simp [hL, hrho]
    _ = w i * (↑(rho w) ^ 2 - star (Q_fn w) * Q_fn w) / (2 * ↑(L_fn w) * ↑(rho w)) := by
        rw [hid]
    _ = ((↑(rho w) * w i - Q_fn w * star (w i)) / ↑(L_fn w)) / 2 +
          Q_fn w / (2 * ↑(rho w)) *
            ((↑(rho w) * star (w i) - star (Q_fn w) * w i) / ↑(L_fn w)) := by
        field_simp [hL, hrho]
        ring

lemma norm_t_lt_half {w : Fin n → ℂ} (hw : ¬ IsRealRay w) : ‖t_fn w‖ < 1 / 2 := by
  have hLpos : 0 < L_fn w := L_fn_pos_of_not_isRealRay hw
  have hrhopos : 0 < rho w := rho_pos_of_not_isRealRay hw
  have hQ_lt_r : ‖Q_fn w‖ < r_fn w := by
    have hL2 : L_fn w ^ 2 = r_fn w ^ 2 - Complex.normSq (Q_fn w) := by rw [L_fn_sq, L_sq]
    have hsq : ‖Q_fn w‖ ^ 2 < r_fn w ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [sq_pos_of_pos hLpos]
    have hr0 : 0 ≤ r_fn w := normSqC_nonneg w
    nlinarith [norm_nonneg (Q_fn w)]
  have hQ_lt_rho : ‖Q_fn w‖ < rho w := by rw [rho]; linarith
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [t_fn, norm_div, norm_mul, h2norm, Complex.norm_of_nonneg (le_of_lt hrhopos)]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma normSqC_eta {w : Fin n → ℂ} (hw : ¬ IsRealRay w) : normSqC (eta_fn w) = 2 * rho w := by
  have hLpos : 0 < L_fn w := L_fn_pos_of_not_isRealRay hw
  have hL : (L_fn w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hLpos)
  have hcomplex : (normSqC (eta_fn w) : ℂ) = ((2 * rho w : ℝ) : ℂ) := by
    rw [← cdotC_conj_self]
    have hterm : ∀ i : Fin n, eta_fn w i * star (eta_fn w i) =
        ((rho w : ℂ) ^ 2 * (w i * star (w i)) -
          (rho w : ℂ) * star (Q_fn w) * (w i * w i) -
          (rho w : ℂ) * Q_fn w * (star (w i) * star (w i)) +
          (Q_fn w * star (Q_fn w)) * (w i * star (w i))) / (L_fn w : ℂ) ^ 2 := by
      intro i
      have heta_conj : star (eta_fn w i) =
          ((rho w : ℂ) * w i - Q_fn w * star (w i)) / (L_fn w : ℂ) := by
        simp only [eta_fn, star_div₀, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
        simp only [← Complex.star_def, star_star]
        ring
      rw [heta_conj, eta_fn]
      field_simp [hL]
      ring
    simp only [cdotC, hterm]
    rw [sum_div_const]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [cdotC_conj_self' w, cdotC_conj_conj w]
    change ((rho w : ℂ) ^ 2 * (r_fn w : ℂ) -
        (rho w : ℂ) * star (Q_fn w) * Q_fn w -
        (rho w : ℂ) * Q_fn w * star (Q_fn w) +
        Q_fn w * star (Q_fn w) * (r_fn w : ℂ)) / (L_fn w : ℂ) ^ 2 = ((2 * rho w : ℝ) : ℂ)
    have hmul : Q_fn w * star (Q_fn w) = (Complex.normSq (Q_fn w) : ℂ) := mul_conj_self _
    have hmul' : star (Q_fn w) * Q_fn w = (Complex.normSq (Q_fn w) : ℂ) := conj_mul_self _
    have hnum : ((rho w : ℂ) ^ 2 * (r_fn w : ℂ) -
        (rho w : ℂ) * star (Q_fn w) * Q_fn w -
        (rho w : ℂ) * Q_fn w * star (Q_fn w) +
        Q_fn w * star (Q_fn w) * (r_fn w : ℂ)) =
        (((r_fn w * (rho w ^ 2 + Complex.normSq (Q_fn w)) - 2 * rho w * Complex.normSq (Q_fn w) : ℝ) : ℂ)) := by
      push_cast
      linear_combination -(rho w : ℂ) * hmul' - (rho w : ℂ) * hmul + (r_fn w : ℂ) * hmul
    rw [hnum]
    have hreal : r_fn w * (rho w ^ 2 + Complex.normSq (Q_fn w)) - 2 * rho w * Complex.normSq (Q_fn w) =
        2 * rho w * L_fn w ^ 2 := by
      rw [rho_sq_add_Q, L_fn_sq, L_sq]
      ring
    rw [hreal]
    push_cast
    field_simp [hL]
  exact Complex.ofReal_injective hcomplex

lemma w_disc_invariants {η : Fin n → ℂ} (hη : cdotC η η = 0) (τ : ℂ) :
    r_fn (w_disc η τ) = (1 / 4 + Complex.normSq τ) * normSqC η ∧
      Q_fn (w_disc η τ) = τ * (normSqC η : ℂ) ∧
      L_sq (w_disc η τ) = (1 / 4 - Complex.normSq τ) ^ 2 * normSqC η ^ 2 := by
  have hη_star : (∑ i : Fin n, star (η i) * star (η i)) = 0 := by
    have h : (∑ i : Fin n, star (η i) * star (η i)) = star (cdotC η η) := by
      simp only [cdotC, Complex.star_def, map_sum, map_mul]
    rw [h, hη, star_zero]
  have hr : r_fn (w_disc η τ) = (1 / 4 + Complex.normSq τ) * normSqC η := by
    have hcomplex : (r_fn (w_disc η τ) : ℂ) = (((1 / 4 + Complex.normSq τ) * normSqC η : ℝ) : ℂ) := by
      rw [r_fn, ← cdotC_conj_self]
      have hterm : ∀ i : Fin n, w_disc η τ i * star (w_disc η τ i) =
          (1 / 4 : ℂ) * (star (η i) * η i) +
            (star τ / 2) * (star (η i) * star (η i)) +
            (τ / 2) * (η i * η i) +
            (τ * star τ) * (η i * star (η i)) := by
        intro i
        simp only [w_disc, star_add, star_div₀, star_mul, Complex.star_def]
        simp only [← Complex.star_def, star_star, star_two_eq]
        ring
      simp only [cdotC, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, star (η i) * η i = (normSqC η : ℂ) := by
        simpa [cdotC, mul_comm] using cdotC_conj_self η
      have h3 : ∑ i : Fin n, η i * η i = 0 := hη
      have h4 : ∑ i : Fin n, η i * star (η i) = (normSqC η : ℂ) := by
        simpa [cdotC] using cdotC_conj_self η
      rw [h1, hη_star, h3, h4, mul_conj_self]
      push_cast
      ring
    exact Complex.ofReal_injective hcomplex
  have hQ : Q_fn (w_disc η τ) = τ * (normSqC η : ℂ) := by
    have hterm : ∀ i : Fin n, w_disc η τ i * w_disc η τ i =
        (1 / 4 : ℂ) * (star (η i) * star (η i)) +
          τ * (η i * star (η i)) +
          τ ^ 2 * (η i * η i) := by
      intro i
      simp only [w_disc]
      ring
    simp only [Q_fn, cdotC, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ i : Fin n, η i * η i = 0 := hη
    have h4 : ∑ i : Fin n, η i * star (η i) = (normSqC η : ℂ) := by
      simpa [cdotC] using cdotC_conj_self η
    rw [hη_star, h3, h4]
    ring
  have hL : L_sq (w_disc η τ) = (1 / 4 - Complex.normSq τ) ^ 2 * normSqC η ^ 2 := by
    rw [L_sq, hr, hQ, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  exact ⟨hr, hQ, hL⟩

lemma rho_on_disc {η : Fin n → ℂ} (hη : cdotC η η = 0) {τ : ℂ} (hτ : ‖τ‖ ≤ 1 / 2) :
    rho (w_disc η τ) = normSqC η / 2 := by
  obtain ⟨hr, _, hLsq⟩ := w_disc_invariants hη τ
  have hτ2 : Complex.normSq τ ≤ 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg τ]
  have hpos : 0 ≤ (1 / 4 - Complex.normSq τ) * normSqC η :=
    mul_nonneg (sub_nonneg.mpr hτ2) (normSqC_nonneg η)
  have hL : L_fn (w_disc η τ) = (1 / 4 - Complex.normSq τ) * normSqC η := by
    rw [L_fn, hLsq, ← mul_pow, Real.sqrt_sq hpos]
  rw [rho, hr, hL]
  ring

lemma disc_boundary_realRay {η : Fin n → ℂ} (hη : cdotC η η = 0) {τ : ℂ} (hτ : ‖τ‖ = 1 / 2) :
    IsRealRay (w_disc η τ) := by
  obtain ⟨_, _, hLsq⟩ := w_disc_invariants hη τ
  rw [← L_sq_eq_zero_iff, hLsq, Complex.normSq_eq_norm_sq, hτ]
  ring

lemma eta_on_disc {η : Fin n → ℂ} (hη : cdotC η η = 0) (hη0 : η ≠ 0) {τ : ℂ} (hτ : ‖τ‖ < 1 / 2) :
    ¬ IsRealRay (w_disc η τ) ∧ eta_fn (w_disc η τ) = η := by
  obtain ⟨_, hQ, hLsq⟩ := w_disc_invariants hη τ
  have hB : 0 < normSqC η := normSqC_pos_of_ne_zero hη0
  have hτ2 : Complex.normSq τ < 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg τ]
  have hLpos : 0 < (1 / 4 - Complex.normSq τ) * normSqC η :=
    mul_pos (sub_pos.mpr hτ2) hB
  have hL : L_fn (w_disc η τ) = (1 / 4 - Complex.normSq τ) * normSqC η := by
    rw [L_fn, hLsq, ← mul_pow, Real.sqrt_sq (le_of_lt hLpos)]
  have hLne : L_fn (w_disc η τ) ≠ 0 := ne_of_gt (by rw [hL]; exact hLpos)
  have hnot : ¬ IsRealRay (w_disc η τ) := by rwa [← L_fn_eq_zero_iff]
  refine ⟨hnot, ?_⟩
  funext i
  rw [eta_fn, rho_on_disc hη (le_of_lt hτ), hQ, hL]
  have hLC : (((1 / 4 - Complex.normSq τ) * normSqC η : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hLpos)
  have hwstar : star (w_disc η τ i) = η i / 2 + star τ * star (η i) := by
    simp only [w_disc, star_add, star_div₀, star_mul, Complex.star_def]
    simp only [← Complex.star_def, star_star, star_two_eq]
    ring
  rw [hwstar, w_disc]
  have hnum : ((normSqC η / 2 : ℝ) : ℂ) * (η i / 2 + star τ * star (η i)) -
      star (τ * (normSqC η : ℂ)) * (star (η i) / 2 + τ * η i) =
      (((1 / 4 - Complex.normSq τ) * normSqC η : ℝ) : ℂ) * η i := by
    have hmul : star τ * τ = (Complex.normSq τ : ℂ) := conj_mul_self τ
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    push_cast
    linear_combination -(normSqC η : ℂ) * η i * hmul
  rw [hnum]
  exact mul_div_cancel_left₀ _ hLC

end LemmaDisc

section QuadraticTaylor

variable {n : ℕ}

/-- Uniform quadratic Taylor remainder bound for `rho (w + δ)` on `{r_fn w ≤ R_bd, L_min ≤ L_fn w}`. -/
lemma rho_quad_taylor_bound (R_bd L_min : ℝ) (hR : 0 ≤ R_bd) (hL : 0 < L_min) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (w δ : Fin n → ℂ), r_fn w ≤ R_bd → L_min ≤ L_fn w → normSqC δ ≤ δ₀ ^ 2 →
        |rho (w + δ) - rho w - 2 * (cdotC (eta_fn w) δ).re| ≤ C * normSqC δ := by
  set C_L : ℝ := 12 * R_bd + 8 * Real.sqrt R_bd + 2
  set M_L : ℝ := 8 * R_bd * Real.sqrt R_bd + C_L
  have hCL_pos : 0 < C_L := by positivity
  have hML_pos : 0 < M_L := by positivity
  set δ₀ : ℝ := min 1 (L_min ^ 2 / (2 * M_L))
  set C : ℝ := 1 + C_L / (2 * L_min) + M_L ^ 2 / (2 * L_min ^ 3)
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos (sq_pos_of_pos hL) (mul_pos two_pos hML_pos))
  have hC_pos : 0 < C := by positivity
  refine ⟨δ₀, C, hδ₀_pos, hC_pos, fun w δ hwR hwL hδ => ?_⟩
  set D : ℝ := normSqC δ
  set sD : ℝ := Real.sqrt D
  have hD_nn : 0 ≤ D := normSqC_nonneg δ
  have hsD_nn : 0 ≤ sD := Real.sqrt_nonneg D
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD_nn
  have hsD_le_δ₀ : sD ≤ δ₀ := by
    calc
      sD ≤ Real.sqrt (δ₀ ^ 2) := Real.sqrt_le_sqrt hδ
      _ = δ₀ := Real.sqrt_sq (le_of_lt hδ₀_pos)
  have hsD_le_1 : sD ≤ 1 := hsD_le_δ₀.trans (min_le_left _ _)
  have hD_le_1 : D ≤ 1 := by nlinarith [hsD_sq, hsD_le_1]
  have hD_le_sD : D ≤ sD := by nlinarith [hsD_sq, hsD_le_1]
  have hw_sqrt : Real.sqrt (normSqC w) ≤ Real.sqrt R_bd := Real.sqrt_le_sqrt hwR
  have hw_star_norm : normSqC (fun i => star (w i)) = normSqC w := by
    simp only [normSqC, Complex.star_def, Complex.normSq_conj]
  have hQ_norm : ‖Q_fn w‖ ≤ R_bd := (norm_cdotC_self_le w).trans hwR
  have hre_star_w : |(cdotC (fun i => star (w i)) δ).re| ≤ Real.sqrt R_bd * sD := by
    calc
      |(cdotC (fun i => star (w i)) δ).re|
          ≤ Real.sqrt (normSqC (fun i => star (w i))) * sD := abs_re_cdotC_le _ δ
      _ = Real.sqrt (normSqC w) * sD := by rw [hw_star_norm]
      _ ≤ Real.sqrt R_bd * sD := mul_le_mul_of_nonneg_right hw_sqrt hsD_nn
  have hcdot_w_norm : ‖cdotC w δ‖ ≤ Real.sqrt R_bd * sD :=
    (norm_cdotC_le w δ).trans (mul_le_mul_of_nonneg_right hw_sqrt hsD_nn)
  have hcdot_δ_norm : ‖cdotC δ δ‖ ≤ D := norm_cdotC_self_le δ
  have hr_diff : r_fn (w + δ) - r_fn w =
      2 * (cdotC (fun i => star (w i)) δ).re + D := by
    have hterm : ∀ i : Fin n,
        Complex.normSq (w i + δ i) - Complex.normSq (w i) =
          2 * (star (w i) * δ i).re + Complex.normSq (δ i) := by
      intro i
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re]
      ring
    simp only [r_fn, D, normSqC, cdotC, Complex.re_sum, Pi.add_apply]
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hr_diff_abs : |r_fn (w + δ) - r_fn w| ≤ (2 * Real.sqrt R_bd + 1) * sD := by
    rw [hr_diff]
    calc
      |2 * (cdotC (fun i => star (w i)) δ).re + D|
          ≤ |2 * (cdotC (fun i => star (w i)) δ).re| + |D| := abs_add_le _ _
      _ = 2 * |(cdotC (fun i => star (w i)) δ).re| + D := by
          rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hD_nn]
      _ ≤ 2 * (Real.sqrt R_bd * sD) + sD := by linarith
      _ = (2 * Real.sqrt R_bd + 1) * sD := by ring
  have hr_diff_sq : (r_fn (w + δ) - r_fn w) ^ 2 ≤ (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D := by
    have hsq : (r_fn (w + δ) - r_fn w) ^ 2 ≤ ((2 * Real.sqrt R_bd + 1) * sD) ^ 2 := by
      rw [← sq_abs (r_fn (w + δ) - r_fn w)]
      exact pow_le_pow_left₀ (abs_nonneg _) hr_diff_abs 2
    calc
      (r_fn (w + δ) - r_fn w) ^ 2 ≤ (2 * Real.sqrt R_bd + 1) ^ 2 * sD ^ 2 := by
        linarith [show ((2 * Real.sqrt R_bd + 1) * sD) ^ 2 = (2 * Real.sqrt R_bd + 1) ^ 2 * sD ^ 2 by ring]
      _ = (4 * (Real.sqrt R_bd) ^ 2 + 4 * Real.sqrt R_bd + 1) * D := by rw [hsD_sq]; ring
      _ = (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D := by rw [Real.sq_sqrt hR]
  set dQ : ℂ := 2 * cdotC w δ + cdotC δ δ
  have hQ_diff : Q_fn (w + δ) = Q_fn w + dQ := by
    have hterm : ∀ i : Fin n, (w i + δ i) * (w i + δ i) =
        w i * w i + (2 * (w i * δ i) + δ i * δ i) := fun i => by ring
    simp only [Q_fn, dQ, cdotC, Pi.add_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdQ_norm : ‖dQ‖ ≤ (2 * Real.sqrt R_bd + 1) * sD := by
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    calc
      ‖2 * cdotC w δ + cdotC δ δ‖ ≤ ‖2 * cdotC w δ‖ + ‖cdotC δ δ‖ := norm_add_le _ _
      _ = 2 * ‖cdotC w δ‖ + ‖cdotC δ δ‖ := by rw [norm_mul, h2norm]
      _ ≤ 2 * (Real.sqrt R_bd * sD) + sD := by linarith
      _ = (2 * Real.sqrt R_bd + 1) * sD := by ring
  have hdQ_normSq : Complex.normSq dQ ≤ (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D := by
    rw [Complex.normSq_eq_norm_sq]
    have hsq : ‖dQ‖ ^ 2 ≤ ((2 * Real.sqrt R_bd + 1) * sD) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdQ_norm 2
    calc
      ‖dQ‖ ^ 2 ≤ (2 * Real.sqrt R_bd + 1) ^ 2 * sD ^ 2 := by
        linarith [show ((2 * Real.sqrt R_bd + 1) * sD) ^ 2 = (2 * Real.sqrt R_bd + 1) ^ 2 * sD ^ 2 by ring]
      _ = (4 * (Real.sqrt R_bd) ^ 2 + 4 * Real.sqrt R_bd + 1) * D := by rw [hsD_sq]; ring
      _ = (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D := by rw [Real.sq_sqrt hR]
  have hQ_normSq_diff : Complex.normSq (Q_fn (w + δ)) - Complex.normSq (Q_fn w) =
      4 * (cdotC (fun i => star (Q_fn w) * w i) δ).re +
        (2 * (star (Q_fn w) * cdotC δ δ).re + Complex.normSq dQ) := by
    rw [hQ_diff]
    have hcomp : Complex.normSq (Q_fn w + dQ) - Complex.normSq (Q_fn w) =
        2 * (star (Q_fn w) * dQ).re + Complex.normSq dQ := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.mul_re]
      ring
    have hlin : star (Q_fn w) * dQ =
        2 * cdotC (fun i => star (Q_fn w) * w i) δ + star (Q_fn w) * cdotC δ δ := by
      simp only [dQ, cdotC, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcomp, hlin, Complex.add_re]
    have hre2 : (2 * cdotC (fun i => star (Q_fn w) * w i) δ).re =
        2 * (cdotC (fun i => star (Q_fn w) * w i) δ).re := by simp
    rw [hre2]
    ring
  set lin_L : ℝ := 4 * (cdotC (fun i => (r_fn w : ℂ) * star (w i) - star (Q_fn w) * w i) δ).re
  set rem_L : ℝ :=
    (2 * r_fn w * D + (r_fn (w + δ) - r_fn w) ^ 2) -
      (2 * (star (Q_fn w) * cdotC δ δ).re + Complex.normSq dQ)
  have hlin_eq : lin_L =
      4 * r_fn w * (cdotC (fun i => star (w i)) δ).re -
        4 * (cdotC (fun i => star (Q_fn w) * w i) δ).re := by
    have hvec : cdotC (fun i => (r_fn w : ℂ) * star (w i) - star (Q_fn w) * w i) δ =
        (r_fn w : ℂ) * cdotC (fun i => star (w i)) δ - cdotC (fun i => star (Q_fn w) * w i) δ := by
      simp only [cdotC, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    rw [show lin_L = 4 * (cdotC (fun i => (r_fn w : ℂ) * star (w i) - star (Q_fn w) * w i) δ).re from rfl,
      hvec, Complex.sub_re]
    have hrre : ((r_fn w : ℂ) * cdotC (fun i => star (w i)) δ).re =
        r_fn w * (cdotC (fun i => star (w i)) δ).re := by simp
    rw [hrre]
    ring
  have hLsq_diff : L_sq (w + δ) - L_sq w = lin_L + rem_L := by
    have hr2 : r_fn (w + δ) ^ 2 - r_fn w ^ 2 =
        4 * r_fn w * (cdotC (fun i => star (w i)) δ).re +
          (2 * r_fn w * D + (r_fn (w + δ) - r_fn w) ^ 2) := by
      have hsq : r_fn (w + δ) ^ 2 - r_fn w ^ 2 =
          2 * r_fn w * (r_fn (w + δ) - r_fn w) + (r_fn (w + δ) - r_fn w) ^ 2 := by ring
      rw [hsq]
      nth_rw 1 [hr_diff]
      ring
    rw [L_sq, L_sq, hlin_eq]
    have hsub : (r_fn (w + δ) ^ 2 - Complex.normSq (Q_fn (w + δ))) -
        (r_fn w ^ 2 - Complex.normSq (Q_fn w)) =
        (r_fn (w + δ) ^ 2 - r_fn w ^ 2) -
          (Complex.normSq (Q_fn (w + δ)) - Complex.normSq (Q_fn w)) := by ring
    rw [hsub, hr2, hQ_normSq_diff]
    simp only [rem_L]
    ring
  have hrem_L_abs : |rem_L| ≤ C_L * D := by
    have hqdd : |2 * (star (Q_fn w) * cdotC δ δ).re| ≤ 2 * R_bd * D := by
      rw [abs_mul, abs_of_pos two_pos]
      have h1 : |(star (Q_fn w) * cdotC δ δ).re| ≤ ‖star (Q_fn w)‖ * ‖cdotC δ δ‖ := by
        simpa [norm_mul] using Complex.abs_re_le_norm (star (Q_fn w) * cdotC δ δ)
      rw [norm_star] at h1
      have h2 : ‖Q_fn w‖ * ‖cdotC δ δ‖ ≤ R_bd * D :=
        mul_le_mul hQ_norm hcdot_δ_norm (norm_nonneg _) hR
      linarith
    have hrwD : |2 * r_fn w * D| = 2 * r_fn w * D :=
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (normSqC_nonneg w)) hD_nn)
    have hrwD_le : 2 * r_fn w * D ≤ 2 * R_bd * D := by
      have : r_fn w ≤ R_bd := hwR
      gcongr
    calc
      |rem_L| ≤ |2 * r_fn w * D + (r_fn (w + δ) - r_fn w) ^ 2| +
            |2 * (star (Q_fn w) * cdotC δ δ).re + Complex.normSq dQ| := abs_sub _ _
      _ ≤ (|2 * r_fn w * D| + |(r_fn (w + δ) - r_fn w) ^ 2|) +
            (|2 * (star (Q_fn w) * cdotC δ δ).re| + |Complex.normSq dQ|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = (2 * r_fn w * D + (r_fn (w + δ) - r_fn w) ^ 2) +
            (|2 * (star (Q_fn w) * cdotC δ δ).re| + Complex.normSq dQ) := by
          rw [hrwD, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Complex.normSq_nonneg _)]
      _ ≤ (2 * R_bd * D + (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D) +
            (2 * R_bd * D + (4 * R_bd + 4 * Real.sqrt R_bd + 1) * D) := by linarith
      _ = C_L * D := by simp only [C_L]; ring
  have hlin_L_abs : |lin_L| ≤ 8 * R_bd * Real.sqrt R_bd * sD := by
    have hvec_re : lin_L = 4 * r_fn w * (cdotC (fun i => star (w i)) δ).re -
        4 * (star (Q_fn w) * cdotC w δ).re := by
      have hvec : cdotC (fun i => star (Q_fn w) * w i) δ = star (Q_fn w) * cdotC w δ := by
        simp only [cdotC, Finset.mul_sum, mul_assoc]
      rw [hlin_eq, hvec]
    have h1 : |4 * r_fn w * (cdotC (fun i => star (w i)) δ).re| ≤ 4 * R_bd * (Real.sqrt R_bd * sD) := by
      have h4r : 0 ≤ 4 * r_fn w := mul_nonneg (by norm_num) (normSqC_nonneg w)
      rw [abs_mul, abs_of_nonneg h4r]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hwR (by norm_num)) hre_star_w (abs_nonneg _)
        (by positivity)
    have h2 : |4 * (star (Q_fn w) * cdotC w δ).re| ≤ 4 * R_bd * (Real.sqrt R_bd * sD) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hq : |(star (Q_fn w) * cdotC w δ).re| ≤ ‖Q_fn w‖ * ‖cdotC w δ‖ := by
        simpa [norm_mul, norm_star] using Complex.abs_re_le_norm (star (Q_fn w) * cdotC w δ)
      have hq' : ‖Q_fn w‖ * ‖cdotC w δ‖ ≤ R_bd * (Real.sqrt R_bd * sD) :=
        mul_le_mul hQ_norm hcdot_w_norm (norm_nonneg _) hR
      linarith
    rw [hvec_re]
    exact (abs_sub _ _).trans (by linarith)
  have hLsq_abs : |L_sq (w + δ) - L_sq w| ≤ M_L * sD := by
    rw [hLsq_diff]
    calc
      |lin_L + rem_L| ≤ |lin_L| + |rem_L| := abs_add_le _ _
      _ ≤ 8 * R_bd * Real.sqrt R_bd * sD + C_L * D := add_le_add hlin_L_abs hrem_L_abs
      _ ≤ 8 * R_bd * Real.sqrt R_bd * sD + C_L * sD := by gcongr
      _ = M_L * sD := by simp only [M_L]; ring
  have hMLsD_le : M_L * sD ≤ L_min ^ 2 / 2 := by
    have hδ₀_le : δ₀ ≤ L_min ^ 2 / (2 * M_L) := min_le_right _ _
    have h1 : M_L * sD ≤ M_L * (L_min ^ 2 / (2 * M_L)) :=
      mul_le_mul_of_nonneg_left (hsD_le_δ₀.trans hδ₀_le) (le_of_lt hML_pos)
    calc
      M_L * sD ≤ M_L * (L_min ^ 2 / (2 * M_L)) := h1
      _ = L_min ^ 2 / 2 := by field_simp [ne_of_gt hML_pos]
  have hL_sum_ge : L_min ≤ L_fn (w + δ) + L_fn w := by
    linarith [L_fn_nonneg (w + δ), hwL]
  have hL_diff_abs : |L_fn (w + δ) - L_fn w| ≤ (M_L / L_min) * sD := by
    have hprod : (L_fn (w + δ) - L_fn w) * (L_fn (w + δ) + L_fn w) = L_sq (w + δ) - L_sq w := by
      rw [← L_fn_sq (w + δ), ← L_fn_sq w]; ring
    have hsum_pos : 0 < L_fn (w + δ) + L_fn w := lt_of_lt_of_le hL hL_sum_ge
    have hdiv : |L_fn (w + δ) - L_fn w| = |L_sq (w + δ) - L_sq w| / (L_fn (w + δ) + L_fn w) := by
      have h1 := congr_arg abs hprod
      rw [abs_mul, abs_of_pos hsum_pos] at h1
      exact eq_div_of_mul_eq (ne_of_gt hsum_pos) h1
    rw [hdiv, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hLsq_abs hL hL_sum_ge
  have hL_fn_pos : 0 < L_fn w := lt_of_lt_of_le hL hwL
  have hL_tay_err : |(L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w)| ≤
      (M_L ^ 2 / (2 * L_min ^ 3)) * D := by
    have hid : (L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w) =
        - ((L_fn (w + δ) - L_fn w) ^ 2) / (2 * L_fn w) := by
      have h1 : L_sq (w + δ) - L_sq w = (L_fn (w + δ) - L_fn w) * (L_fn (w + δ) + L_fn w) := by
        rw [← L_fn_sq (w + δ), ← L_fn_sq w]; ring
      rw [h1]
      field_simp [ne_of_gt hL_fn_pos]
      ring
    rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos two_pos hL_fn_pos)]
    have hsq_bound : (L_fn (w + δ) - L_fn w) ^ 2 ≤ (M_L ^ 2 / L_min ^ 2) * D := by
      have h1 : (L_fn (w + δ) - L_fn w) ^ 2 ≤ ((M_L / L_min) * sD) ^ 2 := by
        rw [← sq_abs (L_fn (w + δ) - L_fn w)]
        exact pow_le_pow_left₀ (abs_nonneg _) hL_diff_abs 2
      calc
        (L_fn (w + δ) - L_fn w) ^ 2 ≤ (M_L / L_min) ^ 2 * sD ^ 2 := by
          linarith [show ((M_L / L_min) * sD) ^ 2 = (M_L / L_min) ^ 2 * sD ^ 2 by ring]
        _ = (M_L ^ 2 / L_min ^ 2) * D := by rw [hsD_sq]; ring
    have hdiv_bound : (L_fn (w + δ) - L_fn w) ^ 2 / (2 * L_fn w) ≤
        ((M_L ^ 2 / L_min ^ 2) * D) / (2 * L_min) :=
      div_le_div₀ (by positivity) hsq_bound (by positivity) (by linarith)
    calc
      (L_fn (w + δ) - L_fn w) ^ 2 / (2 * L_fn w)
          ≤ ((M_L ^ 2 / L_min ^ 2) * D) / (2 * L_min) := hdiv_bound
      _ = (M_L ^ 2 / (2 * L_min ^ 3)) * D := by ring
  have heta_lin : 2 * (cdotC (fun i => star (w i)) δ).re + lin_L / (2 * L_fn w) =
      2 * (cdotC (eta_fn w) δ).re := by
    have heta_vec : cdotC (eta_fn w) δ =
        ((rho w : ℂ) * cdotC (fun i => star (w i)) δ - cdotC (fun i => star (Q_fn w) * w i) δ) /
          (L_fn w : ℂ) := by
      simp only [eta_fn, cdotC, div_mul_eq_mul_div]
      rw [sum_div_const]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    have hdiv_re : ∀ z : ℂ, (z / (L_fn w : ℂ)).re = z.re / L_fn w := fun z => Complex.div_ofReal_re z _
    rw [heta_vec, hdiv_re, Complex.sub_re]
    have hrre : ((rho w : ℂ) * cdotC (fun i => star (w i)) δ).re =
        rho w * (cdotC (fun i => star (w i)) δ).re := by simp
    rw [hrre, hlin_eq, rho]
    field_simp [ne_of_gt hL_fn_pos]
    ring
  have hsub_rho : rho (w + δ) - rho w = (r_fn (w + δ) - r_fn w) + (L_fn (w + δ) - L_fn w) := by
    simp only [rho]; ring
  have htotal : rho (w + δ) - rho w - 2 * (cdotC (eta_fn w) δ).re =
      D + rem_L / (2 * L_fn w) +
        ((L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w)) := by
    rw [hsub_rho, ← heta_lin, hr_diff, hLsq_diff]
    ring
  rw [htotal]
  have hrem_div : |rem_L / (2 * L_fn w)| ≤ (C_L / (2 * L_min)) * D := by
    rw [abs_div, abs_of_pos (mul_pos two_pos hL_fn_pos)]
    calc
      |rem_L| / (2 * L_fn w) ≤ (C_L * D) / (2 * L_min) :=
        div_le_div₀ (by positivity) hrem_L_abs (by positivity) (by linarith)
      _ = (C_L / (2 * L_min)) * D := by ring
  calc
    |D + rem_L / (2 * L_fn w) +
        ((L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w))|
        ≤ |D + rem_L / (2 * L_fn w)| +
            |(L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w)| := abs_add_le _ _
    _ ≤ (|D| + |rem_L / (2 * L_fn w)|) +
          |(L_fn (w + δ) - L_fn w) - (L_sq (w + δ) - L_sq w) / (2 * L_fn w)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ D + (C_L / (2 * L_min)) * D + (M_L ^ 2 / (2 * L_min ^ 3)) * D := by
        rw [abs_of_nonneg hD_nn]
        linarith
    _ = C * D := by simp only [C]; ring

/-- Auxiliary lower bound on `Re (η · (arc s - x))` near `0` at a minimum of `rho (· - a)`. -/
lemma contact_re_ge_of_disc_min {X : Set (Fin n → ℂ)} {x a : Fin n → ℂ}
    (hmin : ∀ y ∈ X, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a))
    {arc : ℂ → (Fin n → ℂ)} {lam : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) {M_δ : ℝ}
    (harc_X : ∀ᶠ s in 𝓝 (0 : ℂ), arc s ∈ X)
    (hlam_cont : ContinuousAt lam 0)
    (hlam0 : lam 0 = 0)
    (happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => arc s i - x i - lam s * eta_fn (x - a) i) ≤ M_δ * ‖s‖ ^ (2 * k)) :
    ∃ C_0 : ℝ, 0 ≤ C_0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      -C_0 * ‖s‖ ^ (2 * k) ≤ (cdotC (eta_fn (x - a)) (fun i => arc s i - x i)).re := by
  let w := x - a
  let η := eta_fn w
  let t := t_fn w
  let B := normSqC η
  have hη_null : cdotC η η = 0 := eta_null hw
  have hη_ne : η ≠ 0 := by
    intro h0
    have hB0 : B = 0 := by simp [B, h0, normSqC]
    have hBpos : 0 < B := by
      rw [show B = normSqC η from rfl, normSqC_eta hw]
      linarith [rho_pos_of_not_isRealRay hw]
    linarith
  have hB_pos : 0 < B := normSqC_pos_of_ne_zero hη_ne
  have ht_lt : ‖t‖ < 1 / 2 := norm_t_lt_half hw
  let t_max : ℝ := (‖t‖ + 1 / 2) / 2
  have ht_le_tmax : ‖t‖ < t_max := by dsimp [t_max]; linarith
  have htmax_lt : t_max < 1 / 2 := by dsimp [t_max]; linarith
  have htmax_sq : t_max ^ 2 < 1 / 4 := by nlinarith [norm_nonneg t]
  let R_bd : ℝ := (1 / 4 + t_max ^ 2) * B
  let L_min : ℝ := (1 / 4 - t_max ^ 2) * B
  have hR_nn : 0 ≤ R_bd := by positivity
  have hL_pos : 0 < L_min := mul_pos (sub_pos.mpr htmax_sq) hB_pos
  obtain ⟨δ₀, C_q, hδ₀_pos, hC_q_pos, hquad⟩ := rho_quad_taylor_bound (n := n) R_bd L_min hR_nn hL_pos
  let C_0 : ℝ := C_q * max M_δ 0 / 2
  have hC0_nn : 0 ≤ C_0 := by positivity
  refine ⟨C_0, hC0_nn, ?_⟩
  have hlam_small : ∀ᶠ s in 𝓝 (0 : ℂ), ‖lam s‖ ≤ t_max - ‖t‖ := by
    have hlt : t_max - ‖t‖ > 0 := sub_pos.mpr ht_le_tmax
    have hmet := Metric.tendsto_nhds.mp hlam_cont.tendsto (t_max - ‖t‖) hlt
    filter_upwards [hmet] with s hs
    simpa [hlam0, dist_zero_right] using le_of_lt hs
  have hδ_small : ∀ᶠ s in 𝓝 (0 : ℂ), max M_δ 0 * ‖s‖ ^ (2 * k) ≤ δ₀ ^ 2 := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 (δ₀ ^ 2 / (max M_δ 0 + 1)), by positivity, fun {s} hs => ?_⟩
    rw [dist_zero_right] at hs
    have hs1 : ‖s‖ ≤ 1 := le_of_lt (hs.trans_le (min_le_left _ _))
    have hs2 : ‖s‖ ≤ δ₀ ^ 2 / (max M_δ 0 + 1) := le_of_lt (hs.trans_le (min_le_right _ _))
    have hpow_le : ‖s‖ ^ (2 * k) ≤ ‖s‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg s) hs1 (by omega : 1 ≤ 2 * k)
    calc
      max M_δ 0 * ‖s‖ ^ (2 * k) ≤ max M_δ 0 * ‖s‖ :=
        mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)
      _ ≤ (max M_δ 0 + 1) * (δ₀ ^ 2 / (max M_δ 0 + 1)) :=
        mul_le_mul (by linarith) hs2 (norm_nonneg _) (by positivity)
      _ = δ₀ ^ 2 := mul_div_cancel₀ _ (by positivity)
  filter_upwards [harc_X, happrox, hlam_small, hδ_small] with s hsX hsapp hslam hsδ
  let τ := t + lam s
  let wτ := w_disc η τ
  let δ : Fin n → ℂ := fun i => arc s i - x i - lam s * η i
  have hτ_norm : ‖τ‖ ≤ t_max := by
    calc
      ‖t + lam s‖ ≤ ‖t‖ + ‖lam s‖ := norm_add_le _ _
      _ ≤ ‖t‖ + (t_max - ‖t‖) := add_le_add le_rfl hslam
      _ = t_max := by ring
  have hτ_lt : ‖τ‖ < 1 / 2 := hτ_norm.trans_lt htmax_lt
  have hw_plus : wτ + δ = arc s - a := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, wτ, w_disc, τ, δ]
    have hwi := w_decomp hw i
    change x i - a i = star (η i) / 2 + t * η i at hwi
    linear_combination -hwi
  obtain ⟨hrτ, _, hLτ_sq⟩ := w_disc_invariants hη_null τ
  have hτ_nsq : Complex.normSq τ ≤ t_max ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hτ_norm 2
  have hrτ_le : r_fn wτ ≤ R_bd := by
    rw [hrτ]
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
  have hLτ_ge : L_min ≤ L_fn wτ := by
    have hLτ_eq : L_fn wτ = (1 / 4 - Complex.normSq τ) * B := by
      rw [L_fn, hLτ_sq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr (by linarith)) (le_of_lt hB_pos))]
    rw [hLτ_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hB_pos)
  have hD_le : normSqC δ ≤ δ₀ ^ 2 := by
    calc
      normSqC δ ≤ M_δ * ‖s‖ ^ (2 * k) := hsapp
      _ ≤ max M_δ 0 * ‖s‖ ^ (2 * k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ δ₀ ^ 2 := hsδ
  have hbound := hquad wτ δ hrτ_le hLτ_ge hD_le
  rw [hw_plus, rho_on_disc hη_null (le_of_lt hτ_lt), (eta_on_disc hη_null hη_ne hτ_lt).2] at hbound
  have hrho_min : rho w ≤ rho (arc s - a) := hmin (arc s) hsX
  have hrho_disc : rho w = B / 2 := by
    have h1 := rho_on_disc hη_null (le_of_lt ht_lt)
    have hw_eq : w_disc η t = w := by
      funext i
      exact (w_decomp hw i).symm
    rwa [hw_eq] at h1
  have hcdot_eq : cdotC η δ = cdotC η (fun i => arc s i - x i) := by
    have hsub : δ = (fun i => arc s i - x i) - lam s • η := rfl
    rw [hsub]
    simp only [cdotC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hnull' : ∑ i : Fin n, η i * (lam s * η i) = 0 := by
      calc
        ∑ i : Fin n, η i * (lam s * η i) = lam s * ∑ i : Fin n, η i * η i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam s * cdotC η η := rfl
        _ = 0 := by rw [hη_null, mul_zero]
    rw [hnull', sub_zero]
  rw [hcdot_eq, ← hrho_disc] at hbound
  have hdiff_nn : 0 ≤ rho (arc s - a) - rho w := sub_nonneg.mpr hrho_min
  have habs := (abs_le.mp hbound).2
  have hrem_le : C_q * normSqC δ ≤ 2 * C_0 * ‖s‖ ^ (2 * k) := by
    calc
      C_q * normSqC δ ≤ C_q * (M_δ * ‖s‖ ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hsapp (le_of_lt hC_q_pos)
      _ ≤ C_q * (max M_δ 0 * ‖s‖ ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
          (le_of_lt hC_q_pos)
      _ = 2 * C_0 * ‖s‖ ^ (2 * k) := by dsimp [C_0]; ring
  linarith

/-- Ray-contradiction lemma for holomorphic functions with `Re h(s) ≥ -C₀ ‖s‖^(2k)`. -/
lemma ray_contradiction_of_re_ge {h : ℂ → ℂ} {k : ℕ} {C_0 : ℝ}
    (hC0_nn : 0 ≤ C_0) (hh0 : h 0 = 0) (h_hol : AnalyticAt ℂ h 0)
    (hre_ge : ∀ᶠ s in 𝓝 (0 : ℂ), -C_0 * ‖s‖ ^ (2 * k) ≤ (h s).re) :
    (2 * k : ℕ∞) ≤ analyticOrderAt h 0 := by
  by_contra hlt
  push Not at hlt
  have hne_top : analyticOrderAt h 0 ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
  obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hm_eq] at hlt
  have hm_lt : m < 2 * k := by exact_mod_cast hlt
  obtain ⟨g, hg_an, hg0, hg_fac⟩ := (h_hol.analyticOrderAt_eq_natCast.mp hm_eq.symm)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have h0_eq : h 0 = g 0 := by
      have := hg_fac.self_of_nhds
      simpa using this
    exact hg0 (h0_eq.symm.trans hh0)
  let u : ℂ := -star (g 0) / (‖g 0‖ : ℂ)
  have hg0_norm_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_of_nonneg (le_of_lt hg0_norm_pos),
      div_self (ne_of_gt hg0_norm_pos)]
  have hug0 : u * g 0 = -((‖g 0‖ : ℝ) : ℂ) := by
    have hmul : (starRingEnd ℂ) (g 0) * g 0 = (Complex.normSq (g 0) : ℂ) := by
      simpa [Complex.star_def] using conj_mul_self (g 0)
    have hsq : Complex.normSq (g 0) = ‖g 0‖ ^ 2 := Complex.normSq_eq_norm_sq _
    dsimp [u]
    rw [neg_div, neg_mul, div_mul_eq_mul_div, hmul, hsq]
    push_cast
    field_simp [ne_of_gt hg0_norm_pos]
  let θ : ℂ := Complex.exp (Complex.I * ((Complex.arg u / (m : ℝ) : ℝ) : ℂ))
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp [θ]
    rw [mul_comm Complex.I _]
    exact Complex.norm_exp_ofReal_mul_I _
  have hθ_pow : θ ^ m = u := by
    dsimp [θ]
    rw [← Complex.exp_nat_mul]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (m : ℂ) * (Complex.I * ((Complex.arg u / (m : ℝ) : ℝ) : ℂ)) =
        (Complex.arg u : ℂ) * Complex.I := by
      push_cast
      field_simp [hmC]
    rw [harg]
    have hmu := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at hmu
    exact hmu
  have hg_cont : ContinuousAt g 0 := hg_an.continuousAt
  have hg_near : ∀ᶠ s in 𝓝 (0 : ℂ), ‖g s - g 0‖ ≤ ‖g 0‖ / 2 := by
    have hmet := Metric.tendsto_nhds.mp hg_cont.tendsto (‖g 0‖ / 2) (by positivity)
    filter_upwards [hmet] with s hs
    simpa [dist_eq_norm] using le_of_lt hs
  have hcomb := hre_ge.and (hg_fac.and hg_near)
  rw [Metric.eventually_nhds_iff] at hcomb
  obtain ⟨r_nhd, hr_nhd_pos, hr_nhd⟩ := hcomb
  let ε : ℝ := min (r_nhd / 2) (min (1 / 2) ((‖g 0‖ / 2) / (C_0 + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
  have hε_lt_r : ε < r_nhd := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_1 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_C0 : ε ≤ (‖g 0‖ / 2) / (C_0 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℂ := (ε : ℂ) * θ
  have hs_norm : ‖s‖ = ε := by
    dsimp [s]
    rw [norm_mul, Complex.norm_of_nonneg (le_of_lt hε_pos), hθ_norm, mul_one]
  have hs_dist : dist s 0 < r_nhd := by simpa [dist_zero_right, hs_norm] using hε_lt_r
  obtain ⟨hs_re, hs_fac, hs_g⟩ := hr_nhd hs_dist
  have hsm : s ^ m * g s = ((ε ^ m : ℝ) : ℂ) * (u * g 0 + u * (g s - g 0)) := by
    dsimp [s]
    rw [mul_pow, hθ_pow, ← Complex.ofReal_pow]
    ring
  have hre_bound : (h s).re ≤ -(‖g 0‖ / 2) * ε ^ m := by
    have hs_eq : h s = s ^ m * g s := by simpa using hs_fac
    rw [hs_eq, hsm]
    have hre1 : (((ε ^ m : ℝ) : ℂ) * (u * g 0 + u * (g s - g 0))).re =
        ε ^ m * ((u * g 0).re + (u * (g s - g 0)).re) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_re]
    rw [hre1, hug0]
    have hre_ug0 : (-((‖g 0‖ : ℝ) : ℂ)).re = -‖g 0‖ := by simp
    have hre_rem : (u * (g s - g 0)).re ≤ ‖g 0‖ / 2 := by
      calc
        (u * (g s - g 0)).re ≤ ‖u * (g s - g 0)‖ := Complex.re_le_norm _
        _ = ‖u‖ * ‖g s - g 0‖ := norm_mul _ _
        _ ≤ 1 * (‖g 0‖ / 2) := by rw [hu_norm]; exact mul_le_mul_of_nonneg_left hs_g zero_le_one
        _ = ‖g 0‖ / 2 := one_mul _
    rw [hre_ug0]
    nlinarith [pow_pos hε_pos m]
  have hC0_lt : C_0 * ε ^ (2 * k) < (‖g 0‖ / 2) * ε ^ m := by
    have hpow_le : ε ^ (2 * k) ≤ ε ^ (m + 1) := by
      have hm1 : m + 1 ≤ 2 * k := hm_lt
      exact pow_le_pow_of_le_one (le_of_lt hε_pos) (by linarith) hm1
    have hC0_bound : C_0 * ε < ‖g 0‖ / 2 := by
      calc
        C_0 * ε ≤ C_0 * ((‖g 0‖ / 2) / (C_0 + 1)) := mul_le_mul_of_nonneg_left hε_le_C0 hC0_nn
        _ < (C_0 + 1) * ((‖g 0‖ / 2) / (C_0 + 1)) := by
          gcongr; linarith
        _ = ‖g 0‖ / 2 := mul_div_cancel₀ _ (by positivity)
    calc
      C_0 * ε ^ (2 * k) ≤ C_0 * ε ^ (m + 1) := mul_le_mul_of_nonneg_left hpow_le hC0_nn
      _ = (C_0 * ε) * ε ^ m := by rw [pow_succ]; ring
      _ < (‖g 0‖ / 2) * ε ^ m := mul_lt_mul_of_pos_right hC0_bound (pow_pos hε_pos m)
  rw [hs_norm] at hs_re
  linarith

/-- Order-of-contact implication (`eq:contact`) at a minimum of `rho (· - a)` off `IsRealRay`. -/
lemma contact_order_of_disc_min {X : Set (Fin n → ℂ)} {x a : Fin n → ℂ}
    (hmin : ∀ y ∈ X, rho (x - a) ≤ rho (y - a))
    (hw : ¬ IsRealRay (x - a))
    {arc : ℂ → (Fin n → ℂ)} {lam : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) {M_δ : ℝ}
    (harc_X : ∀ᶠ s in 𝓝 (0 : ℂ), arc s ∈ X)
    (harc0 : arc 0 = x)
    (hlam_cont : ContinuousAt lam 0)
    (hlam0 : lam 0 = 0)
    (happrox : ∀ᶠ s in 𝓝 (0 : ℂ),
      normSqC (fun i => arc s i - x i - lam s * eta_fn (x - a) i) ≤ M_δ * ‖s‖ ^ (2 * k))
    (h_hol : AnalyticAt ℂ (fun s => cdotC (eta_fn (x - a)) (fun i => arc s i - x i)) 0) :
    (2 * k : ℕ∞) ≤ analyticOrderAt (fun s => cdotC (eta_fn (x - a)) (fun i => arc s i - x i)) 0 := by
  obtain ⟨C_0, hC0_nn, hre_ge⟩ :=
    contact_re_ge_of_disc_min hmin hw hk harc_X hlam_cont hlam0 happrox
  have hh0 : cdotC (eta_fn (x - a)) (fun i => arc 0 i - x i) = 0 := by
    simp [harc0, cdotC]
  exact ray_contradiction_of_re_ge hC0_nn hh0 h_hol hre_ge

end QuadraticTaylor

end LewisContact
