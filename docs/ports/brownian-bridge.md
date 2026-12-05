# Brownian bridge

Decision: **keep**. The pinned Tau Ceti revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (tag `v4.36.0`) contains Brownian motion and Gaussian conditioning results. The survey searched for endpoint pinning, a process obtained by subtracting the linear interpolation to the terminal value, and the bridge covariance `min(s,t) - st` on the unit interval. There is no Brownian bridge declaration to import.

The Brownian-motion files under `TauCeti/Probability/BrownianMotion/` treat properties of Brownian paths, increments, and stochastic integrals. `TauCeti/Probability/Distributions/Gaussian/Conditional/Basic.lean` treats finite-dimensional Gaussian conditioning. Neither provides a pinned path law. PercLib has no Brownian bridge declaration or bridge-dependent tag on the integration branch.

No Lean or tag changes.
