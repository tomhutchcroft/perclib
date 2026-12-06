---
{
  "id": "variance-russo",
  "title": "Variance and elementary derivative bounds",
  "subtitle": "Finite-product tensorization and an integrated Russo bound",
  "kind": "theorem",
  "category": "Foundations",
  "summary": "An elementary variance inequality controls a finite increasing event by its pivotal coordinates and yields an odds comparison across parameters.",
  "context": [],
  "related": [
    "russo-formula",
    "harris-inequality",
    "product-model"
  ],
  "sourceIds": [
    "hutchcroft-book",
    "perclib-elementary-square",
    "perclib-train5-variance"
  ],
  "aliases": [
    "variance tensorization",
    "Bernoulli Poincare inequality",
    "elementary threshold bound",
    "odds comparison"
  ],
  "prototypeUses": [
    "russo-formula"
  ]
}
---

<p>For independent Bernoulli coordinates, the variance of an observable is bounded by the sum of the mean squared changes obtained by varying one coordinate at a time, weighted by the variance of each bit. For an increasing event, the change in its indicator records whether that coordinate is pivotal.</p>
<p>Putting this bound into <a href="/articles/russo-formula/">Russo’s formula</a> gives a differential inequality for the event probability. Its integral compares the odds of the event with the odds of a single open coordinate.</p>

## Definitions and setting {#section-setting}

<p>Let $E$ be finite, with independent Bernoulli bits $X_e$ and opening probabilities $q_e$. For an observable $f$, write $\Delta_e f(\omega)=f(\omega^{e,1})-f(\omega^{e,0})$, where $\omega^{e,i}$ sets coordinate $e$ to $i$. In the homogeneous law each $q_e$ equals $p$.</p>

## Statements {#section-statements}

<h3 id="section-variance">Variance tensorization</h3>
<a id="tag-R428" data-assertion="theorem" data-title="Variance tensorization for finite Bernoulli products"></a>
<p>For a finite set $E$ with independent Bernoulli profile $q\in[0,1]^E$ and any $f:\{0,1\}^E\to\mathbb R$,</p>
<div class="math-display">$$\operatorname{Var}_q(f)\leq\sum_{e\in E}q_e(1-q_e)\,\mathbb E_q[(\Delta_e f)^2],$$</div>
<p>where $\Delta_e f$ is the <a href="/tag/71GK/">forced-coordinate increment</a>. Probabilities zero and one are allowed. For an empty coordinate set both sides vanish.</p>

<h3 id="section-derivative">A derivative bound</h3>
<a id="tag-GI8Q" data-assertion="corollary" data-title="Elementary finite-event derivative inequality"></a>
<p>Let $E$ be finite, let $A\subseteq\{0,1\}^E$ be increasing, and let $F(p)=\mathbb P_p(A)$ under the homogeneous Bernoulli law. For $0&lt;p&lt;1$,</p>
<div class="math-display">$$p(1-p)F'(p)\geq F(p)(1-F(p)).$$</div>

<h3 id="section-odds">Integrated odds</h3>
<a id="tag-6ITM" data-assertion="corollary" data-title="Odds comparison for a nonconstant increasing finite event"></a>
<p>On a finite coordinate set $E$, let $A\subseteq\{0,1\}^E$ be increasing, nonempty and proper, and write $F(p)=\mathbb P_p(A)$ under homogeneous independent Bernoulli percolation. For $0&lt;a&lt;b&lt;1$,</p>
<div class="math-display">$$\frac{F(b)}{1-F(b)}\geq\frac{F(a)}{1-F(a)}\frac{b(1-a)}{a(1-b)}.$$</div>
<p>Equivalently, $F(p)/(1-F(p))$ divided by $p/(1-p)$ is nondecreasing on $(0,1)$. In particular, writing $u=F(a)$ gives</p>
<div class="math-display">$$F(b)\geq\frac{u\,b(1-a)}{u\,b(1-a)+(1-u)a(1-b)}.$$</div>

## Examples and non-examples {#section-examples}

<p>For a single coordinate the variance bound is an equality. If the event is that this coordinate is open, $F(p)=p$ and the odds bound is also an equality, even if the ambient product has other coordinates. For an arbitrary event, the squared increment of its indicator records a change in membership in either direction.</p>
<p>For a strict two-coordinate example, let $A$ be the event that both independent coordinates are open. Then $F(p)=p^2$, so the left and right sides of GI8Q are $2p^2(1-p)$ and $p^2(1-p^2)$. Their difference, left minus right, is $p^2(1-p)^2$, which is strictly positive for $0&lt;p&lt;1$ and zero at $p=0$ and $p=1$.</p>
<p>Both constant events satisfy the derivative inequality, with both sides zero. At $p=0$ and $p=1$, the polynomial extension also satisfies the displayed inequality with both sides zero; these endpoint identities cannot be divided by $p(1-p)$.</p>

## Idea of the proof {#section-idea}

<p>Average the observable over one coordinate and decompose the variance into the variance lost in this averaging and the variance of the remaining function. Jensen’s inequality controls the remaining coordinate increments. For an increasing indicator the squared increment is itself the pivotal indicator, so the derivative inequality becomes a bound on the derivative of the log odds.</p>

## Proof {#section-proof}

:::details Variance tensorization
<p>Induct on $|E|$. For $E=\varnothing$ both sides vanish. Otherwise choose $e\in E$ and write $g$ for the average of $f$ over coordinate $e$, regarded as a function of the remaining coordinates. The variance decomposition gives</p>
<div class="math-display">$$\operatorname{Var}_q(f)=q_e(1-q_e)\mathbb E_q[(\Delta_e f)^2]+\operatorname{Var}_{q|_{E\setminus\{e\}}}(g).$$</div>
<p>Apply the induction hypothesis to $g$. For each $i\ne e$, averaging over $e$ commutes with taking $\Delta_i$, so Jensen's inequality gives $(\Delta_i g)^2\leq\mathbb E_e[(\Delta_i f)^2]$. Integration over the other coordinates bounds its contribution by $q_i(1-q_i)\mathbb E_q[(\Delta_i f)^2]$. Summing proves the claim. All averages are finite sums, so degenerate coordinates cause no conditioning difficulty.</p>
<p>The scalar estimate behind the convexity step is elementary: for real $a,b$, $2ab\leq a^2+b^2$ because $(a-b)^2\geq0$. More precisely, for $t\in[0,1]$,</p>
<div class="math-display">$$ta^2+(1-t)b^2-(ta+(1-t)b)^2=t(1-t)(a-b)^2\geq0.$$</div>
<p>This proves the two-point Jensen inequality used when averaging a Bernoulli coordinate, including $t=0$ and $t=1$.</p>
:::

:::details Derivative bound for an increasing event
<p>Increasingness gives $(\Delta_e\mathbf1_A)^2=\Delta_e\mathbf1_A=\mathbf1_{\{e\text{ pivotal}\}}$. Apply variance tensorization to $\mathbf1_A$ and use the finite homogeneous Russo formula <a href="/tag/4IHK/">for increasing events</a> to identify the sum of pivotal probabilities with $F'(p)$.</p>
:::

:::details Integrated odds comparison
<p>Every configuration has positive probability for $0&lt;p&lt;1$. The assumptions on $A$ therefore imply $0&lt;F(p)&lt;1$. Divide the derivative inequality by $p(1-p)F(p)(1-F(p))$ to obtain</p>
<div class="math-display">$$\frac{d}{dp}\log\frac{F(p)}{1-F(p)}\geq\frac1{p(1-p)}=\frac{d}{dp}\log\frac p{1-p}.$$</div>
<p>Integration from $a$ to $b$ and exponentiation give the odds comparison; solving it for $F(b)$ gives the final expression.</p>
:::

## Consequences and applications {#section-scope}

<p>Tensorization sums the contribution of every coordinate. <a href="/articles/finite-transcripts/">Decision-tree bounds</a> can instead weight coordinates by how often an algorithm reveals them. A covariance bound of that form can be combined with the <a href="/articles/covariance-russo/">covariance form of Russo’s formula</a>.</p>

## Variants and generalisations {#section-polynomial}

:::details Coordinate averaging and the polynomial extension
<p>Write $\Phi_f(q)$ for the <a href="/tag/7WIO/">finite expectation polynomial</a> of $f$. For a coordinate $a$, put</p>
<div class="math-display">$$A_a f(\omega)=q_a f(\omega^{a,1})+(1-q_a)f(\omega^{a,0}).$$</div>
<p>For any real profile, finite coordinate pairing gives $\Phi_{A_a f}(q)=\Phi_f(q)$. Forcing twice at the same coordinate keeps the last prescribed value, while forcing distinct coordinates commutes. Consequently $\Delta_a A_a f=0$ and $\Delta_e A_a f=A_a\Delta_e f$ for $e\ne a$. These pointwise commutation facts do not need a finite index set; finiteness is used when forming $\Phi$.</p>
<p>If $E$ is finite and $\Delta_e f=0$ for every $e\notin S$, changing the coordinates outside $S$ one at a time shows that $f$ depends only on $S$. In particular, vanishing of every increment makes $f$ constant. The <a href="/tag/R428/">tensorization proof</a> may therefore induct on $S$ and sum only its coordinate contributions. At a valid probability profile, nonnegativity of the weights and the two-point square identity in the variance section justify each inequality.</p>
<p>Linearity, preservation of constants and</p>
<div class="math-display">$$\Phi_{f^2}(q)-\Phi_f(q)^2=\Phi_{(f-\Phi_f(q))^2}(q)$$</div>
<p>hold algebraically for every real profile. They do not imply nonnegativity outside the probability cube: for one coordinate with $q=2$ and $f=X$, the expression is $2-2^2=-2$. This separates the centered-square identity from the variance inequality.</p>
<p>For an increasing finite event, the homogeneous derivative identity is a polynomial identity on the real line. The bound $p(1-p)F'(p)\geq F(p)(1-F(p))$ holds on $[0,1]$. At an endpoint, the probability family restricted to $[0,1]$ has a one-sided derivative; the extension $p\mapsto F(\min\{\max\{p,0\},1\})$ need not be differentiable, as the one-coordinate opening probability at zero shows. The odds ratio additionally requires a nonempty proper event and interior parameters so that its denominators are positive.</p>
:::

## History and attribution {#section-history}

<p>Variance tensorization is the Efron–Stein inequality (Efron and Stein, 1981; Steele, 1986), specialised to Bernoulli coordinates. The derivative of the event probability is given by Russo’s formula (Russo, 1981; Margulis, 1974).</p>
