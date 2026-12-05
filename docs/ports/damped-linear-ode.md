# Damped linear ODE comparison

Decision: **keep** the existing comparisons. At Tau Ceti revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (tag `v4.36.0`), the survey compared derivative and regularity hypotheses and conclusions across `TauCeti/Analysis/ODE/ScalarComparison.lean`, `ScalarLinear.lean`, `Gronwall.lean`, and `Inhomogeneous.lean` with PercLib's integrating-factor results.

- `PercLib/Analysis/DrivenODE.lean`'s `normalized_increment_le_of_driving_bound` integrates a signed derivative bound against a measurable forcing term. Tau Ceti's `mul_exp_neg_integral_le_of_deriv_add_mul_nonneg` and `le_mul_exp_integral_of_deriv_le_mul` give homogeneous endpoint inequalities with a continuous coefficient and pointwise derivatives in the open interval. Subtracting the forcing primitive would require pointwise differentiability of that primitive. The present measurable forcing only gives an almost-everywhere derivative.
- `PercLib/Analysis/SignedDrivenODE.lean`'s `div_sub_div_eq_integral_of_ae_mul_deriv_eq` gives a weighted forcing integral with almost-everywhere hypotheses, and `PercLib/Analysis/MomentHierarchy.lean`'s `sub_le_of_ae_deriv_sub_le_rpow` gives a forced power comparison under almost-everywhere derivative bounds. Tau Ceti's `AbsolutelyContinuousOnInterval.eq_exp_smul_of_ae_hasDerivAt_smul` covers a homogeneous equation with constant coefficient. It does not supply the variable-coefficient forced identities or inequalities.
- `PercLib/Analysis/LinearODEAsymptotics.lean`'s `linearODE_core` and its corollaries treat inhomogeneous forcing and an integrable error on a half-line, with asymptotics at infinity. The Tau Ceti interval and norm comparisons do not give these asymptotics.

No Lean or tag changes.
