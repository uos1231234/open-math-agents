import FormalConjectures.OEIS.«181076»

/-! Compute the fourth coefficient in A181076.
The inner series has zero constant coefficient, so its d-th power is divisible by X^d.
The zeroth power has zero fourth coefficient, leaving exponents one through four.
Adapted from the upstream proof for this coefficient. -/
open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {1,2,3,4}) ?_]
  · simp [pow_succ, coeff_mul, hannaLog]
    decide +kernel
  · rintro (_|_|_|_|_|d) <;> simp_all
    exact fun _ ↦ X_pow_dvd_iff.1 (by gcongr; exact X_dvd_iff.2 rfl) 4 (by simp)

