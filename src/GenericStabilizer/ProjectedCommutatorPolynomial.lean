import GenericStabilizer.ProjectedCommutatorShell

namespace GenericStabilizer.ProjectedCommutatorShell
open scoped BigOperators
noncomputable section

theorem pow_le_one_add_succ (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    t^k ≤ 1+t^(k+1) := by
  by_cases h : t ≤ 1
  · have hh : t^k ≤ 1 := pow_le_one₀ ht h
    have hp := pow_nonneg ht (k+1)
    linarith
  · have h1 : 1 ≤ t := (lt_of_not_ge h).le
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg ht k) (sub_nonneg.mpr h1)]

theorem self_le_one_add_succ_pow (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    t ≤ 1+t^(k+1) := by
  by_cases h : t ≤ 1
  · have hp := pow_nonneg ht (k+1)
    linarith
  · have h1 : 1 ≤ t := (lt_of_not_ge h).le
    have hp : 1 ≤ t^k := one_le_pow₀ h1
    rw [pow_succ]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hp)]

def polynomialShellConstant (k : ℕ) (Cb v : ℝ) : ℝ :=
  Cb * Real.exp v * (k.factorial : ℝ) * (2/v)^k * (1+2/v)

theorem polynomialShellConstant_nonneg (k : ℕ) (Cb v : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) : 0 ≤ polynomialShellConstant k Cb v := by
  unfold polynomialShellConstant
  positivity

theorem shellBound_polynomial_le (k : ℕ) (Cb v t : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (ht : 0 < t) :
    shellBound k Cb v t 1 ≤ polynomialShellConstant k Cb v * (1+(1/t)^(k+1)) := by
  have he : 1/(t*v/2) = (2/v)*(1/t) := by field_simp
  have hden : (k.factorial : ℝ)/(t*v/2)^k =
      (k.factorial : ℝ)*(2/v)^k*(1/t)^k := by
    rw [div_eq_mul_inv, ← inv_pow, ← one_div, he, mul_pow]
    ring
  have ht0 : 0 ≤ 1/t := by positivity
  have ha0 : 0 ≤ 2/v := by positivity
  have hp := pow_le_one_add_succ (1/t) ht0 k
  have hq : (1/t)^(k+1) ≤ 1+(1/t)^(k+1) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hq ha0
  have hbase : 0 ≤ Cb * Real.exp v * (k.factorial : ℝ) * (2/v)^k := by positivity
  unfold shellBound polynomialShellConstant
  rw [one_mul, hden, he]
  calc
    _ = (Cb * Real.exp v * (k.factorial : ℝ) * (2/v)^k) *
        ((1/t)^k + (2/v)*(1/t)^(k+1)) := by rw [pow_succ]; ring
    _ ≤ (Cb * Real.exp v * (k.factorial : ℝ) * (2/v)^k) *
        ((1+(1/t)^(k+1)) + (2/v)*(1+(1/t)^(k+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hmul) hbase
    _ = _ := by ring

def improvedKernel (k : ℕ) (Cb v Delta t : ℝ) : ℝ :=
  12*(1/t+Delta*shellBound k Cb v t 1)

def improvedKernelConstant (k : ℕ) (Cb v Delta : ℝ) : ℝ :=
  12*(1+Delta*polynomialShellConstant k Cb v)

theorem improvedKernelConstant_pos (k : ℕ) (Cb v Delta : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hD : 0 ≤ Delta) :
    0 < improvedKernelConstant k Cb v Delta := by
  have h := polynomialShellConstant_nonneg k Cb v hCb hv
  unfold improvedKernelConstant
  positivity

theorem improvedKernel_nonneg (k : ℕ) (Cb v Delta t : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hD : 0 ≤ Delta) (ht : 0 < t) :
    0 ≤ improvedKernel k Cb v Delta t := by
  have h := shellBound_nonneg k Cb v t 1 hCb hv ht
  unfold improvedKernel
  positivity

theorem improvedKernel_polynomial_le (k : ℕ) (Cb v Delta t : ℝ)
    (hCb : 0 ≤ Cb) (hv : 0 < v) (hD : 0 ≤ Delta) (ht : 0 < t) :
    improvedKernel k Cb v Delta t ≤
      improvedKernelConstant k Cb v Delta * (1+(1/t)^(k+1)) := by
  have hs := mul_le_mul_of_nonneg_left (shellBound_polynomial_le k Cb v t hCb hv ht) hD
  have ht' := self_le_one_add_succ_pow (1/t) (by positivity) k
  unfold improvedKernel improvedKernelConstant
  have h := mul_le_mul_of_nonneg_left (add_le_add ht' hs) (by norm_num : (0:ℝ) ≤ 12)
  convert h using 1 <;> ring

end
end GenericStabilizer.ProjectedCommutatorShell
