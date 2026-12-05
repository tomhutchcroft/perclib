# Cramér–Rao and Fisher information

Decision: **keep**. PercLib's `PercLib/Probability/FiniteExpectation.lean`, `Russo.lean`, and `VarianceTensorization.lean` differentiate expectations for product Bernoulli laws or bound their variance. The Cramér–Rao inequality and Fisher information for a parametrized finite law have no existing declaration to port. The separate finite-family task covers those statements.

At the pinned Tau Ceti revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (tag `v4.36.0`), the survey searched probability and information theory for parameter derivatives of densities or mass functions, squared scores integrated against a law, information inequalities, and information under pushforward. `TauCeti/Probability/Distributions/FisherSnedecor/Basic.lean` and the `VonMisesFisher` modules concern named distributions. The KL projection and change-of-reference theorems compare measures using relative entropy. They do not state the derivative–variance inequality or monotonicity of Fisher information.

No Lean or tag changes.
