---
{
  "id": "covariance-russo",
  "title": "Russo's formula in covariance form",
  "subtitle": "Exact coefficients and conditional revealment bounds",
  "kind": "theorem",
  "category": "Foundations",
  "summary": "Coordinate covariances express finite-product derivatives; a supplied revealment inequality then yields a quantitative derivative lower bound.",
  "context": [],
  "related": [
    "russo-formula",
    "harris-inequality",
    "finite-transcripts"
  ],
  "sourceIds": [
    "hutchcroft-book",
    "perclib-train5-covariance-russo"
  ],
  "aliases": [
    "coordinate covariance",
    "Russo covariance formula",
    "revealment derivative bound"
  ],
  "prototypeUses": [
    "russo-formula"
  ]
}
---

<p>In a finite Bernoulli product space, <a href="/articles/russo-formula/">Russo’s formula</a> expresses the derivative of an expectation through coordinate increments. Each increment averaged over the other bits is proportional to the covariance of the observable with the corresponding coordinate. For bond probabilities $1-e^{-\beta J_e}$, the resulting coefficient is $J_e/(1-e^{-\beta J_e})$ on edges of positive weight.</p>
<p>For increasing events the covariances are nonnegative. A weighted bound on their sum can therefore yield a derivative lower bound, including when the weights come from <a href="/articles/finite-transcripts/">algorithmic revealment</a>.</p>

## Definitions and setting {#section-setting}

<p>The coordinates $E$ form a finite set and $X_e$ denotes the Bernoulli bit at $e$. Write $\omega^{e,i}$ for the configuration with coordinate $e$ forced to $i$ and $\Delta_e f=f(\omega^{e,1})-f(\omega^{e,0})$. For the intensity parametrisation, $q_\beta(e)=1-e^{-\beta J_e}$ with $J_e$ finite and nonnegative.</p>

## Statements {#section-statements}

<h3 id="section-coordinate">Coordinate covariances</h3>
<a id="tag-VVDC" data-assertion="proposition" data-title="Coordinate covariance identity"></a>
<p>Let $E$ be finite, let $X_e$ be independent Bernoulli coordinates with profile $q\in[0,1]^E$ and let $f:\{0,1\}^E\to\mathbb R$. For the <a href="/tag/71GK/">coordinate increment</a> $\Delta_e f$,</p>
<div class="math-display">$$\operatorname{Cov}_q(f,X_e)=q_e(1-q_e)\,\mathbb E_q[\Delta_e f].$$</div>
<p>This identity includes $q_e=0$ and $q_e=1$. In particular, the covariance is nonnegative when $f$ is increasing.</p>

<h3 id="section-intensity">Intensity coefficients</h3>
<a id="tag-DUYN" data-assertion="proposition" data-title="Exact covariance coefficients for finite intensity derivatives"></a>
<p>On a finite set $E$ of independent Bernoulli coordinates, put $q_\beta(e)=1-e^{-\beta J_e}$, where $0\leq J_e&lt;\infty$, and let $E_+=\{e:J_e&gt;0\}$. For $0&lt;\beta&lt;\infty$ and any real observable $f$ on the finite configuration space,</p>
<div class="math-display">$$\frac{d}{d\beta}\mathbb E_\beta[f]=\sum_{e\in E_+}c_\beta(e)\operatorname{Cov}_\beta(f,X_e),\qquad c_\beta(e)=\frac{J_e}{1-e^{-\beta J_e}}.$$</div>
<p>For $e\in E_+$ the coefficients satisfy</p>
<div class="math-display">$$c_\beta(e)\geq\frac1\beta,\qquad 0&lt;\frac{J_e}{e^{\beta J_e}-1}=e^{-\beta J_e}c_\beta(e)\leq c_\beta(e).$$</div>

<h3 id="section-revealment">From a covariance bound to a derivative</h3>
<a id="tag-8IGH" data-assertion="proposition" data-title="Conditional revealment-to-derivative conversion"></a>
<p>On a finite Bernoulli product space with $q_\beta(e)=1-e^{-\beta J_e}$ and finite nonnegative weights $J_e$, fix $\beta&gt;0$ and an increasing event $A$. Put $E_+=\{e:J_e&gt;0\}$ and $c_\beta(e)=J_e/q_\beta(e)$ on $E_+$. Suppose numbers $C\geq0$ and $0\leq\delta_e\leq1$ satisfy the inequality</p>
<div class="math-display">$$C\leq\sum_{e\in E}\delta_e\operatorname{Cov}_\beta(\mathbf1_A,X_e).$$</div>
<p>Write $F(\beta)=\mathbb P_\beta(A)$ and define</p>
<div class="math-display">$$R=\max_{e\in E_+}\frac{\delta_e}{c_\beta(e)},$$</div>
<p>with maximum zero when $E_+$ is empty. If $R&gt;0$, then $F'(\beta)\geq C/R$. If $R=0$, then $C=0$. In particular, if $0&lt;D\leq1$ and $\delta_e\leq D$ for every $e\in E_+$, then</p>
<div class="math-display">$$F'(\beta)\geq\frac{C}{\beta D}.$$</div>

## Examples and non-examples {#section-source}

<p>For an increasing event $A$, the coordinate increment of its indicator is the pivotal indicator. Its covariance with $X_e$ is therefore $q_e(1-q_e)$ times the pivotal probability.</p>
<p>For increasing $f$, every covariance is nonnegative. Replacing $c_\beta(e)$ by the smaller coefficient therefore gives a lower bound on the derivative. For fixed $\beta&gt;0$, the ratio of the smaller coefficient to the exact one is $e^{-\beta J_e}$, which tends to zero as $J_e\to\infty$.</p>
<p>The restriction $\beta&gt;0$ matters. At $\beta=0$ all coordinate covariances vanish, yet for one edge with weight $J&gt;0$ and $A=\{X_e=1\}$ the right derivative of $\mathbb P_\beta(A)$ is $J$. The <a href="/tag/IENL/">closed-pivotal formula</a> applies at the endpoint.</p>
<p>A monotonicity restriction matters in a covariance bound involving revealment and coordinate covariances: for a fair bit, taking both events to be $\{X=0\}$ makes their covariance $1/4$, whereas the covariance with $X$ is $-1/4$ and a tree deciding the event reveals the bit with probability one. Thus a bound of the event covariance by revealment times the coordinate covariance would read $1/4\leq-1/4$.</p>

<p>Let $f$ indicate that exactly one of two independent bits is open, and take $q_1=1/4$ and $q_2=3/4$. Forcing the first bit open changes $f$ by $1$ when the second bit is closed and by $-1$ when it is open. Thus $\mathbb E[\Delta_1 f]=-1/2$ and $\operatorname{Cov}(f,X_1)=-3/32$. Forcing the second bit gives $\mathbb E[\Delta_2 f]=1/2$ and $\operatorname{Cov}(f,X_2)=3/32$. The coordinate covariance identity keeps both signs for this observable.</p>

## Idea of the proof {#section-idea}

<p>Pair configurations that differ only at one coordinate to factor the covariance into the average increment and $q_e(1-q_e)$. The chain rule differentiates the Bernoulli probabilities in the intensity parameter and gives the exact coefficients. Nonnegative coordinate covariances then allow the largest ratio of observation weight to derivative coefficient to control the weighted sum.</p>

## Proof {#section-proof}

:::details Proof of coordinate covariances
<p>Average the two forced values of $f$ over the other coordinates, obtaining $a=\mathbb E_q[f(\omega^{e,1})]$ and $b=\mathbb E_q[f(\omega^{e,0})]$. Independence gives $\mathbb E_q[fX_e]=q_ea$ and $\mathbb E_q[f]=q_ea+(1-q_e)b$. Subtraction gives $q_e(1-q_e)(a-b)$, and $a-b=\mathbb E_q[\Delta_e f]$.</p>
:::

:::details Proof of intensity coefficients
<p>The <a href="/tag/7WIO/">finite-profile derivative formula</a> gives the summand $J_e e^{-\beta J_e}\mathbb E_\beta[\Delta_e f]$. For positive $J_e$, substitute the coordinate covariance identity and cancel $q_\beta(e)(1-q_\beta(e))$. A zero-weight coordinate is deterministically closed and contributes zero to the derivative and to the covariance; the sum runs over positive weights. Finally, $1-e^{-\beta J_e}\leq\beta J_e$ gives the first coefficient bound, and multiplying numerator and denominator by $e^{\beta J_e}$ gives the second.</p>
:::

:::details Proof of the derivative bound
<p>Zero-weight coordinates have zero covariance, and all remaining covariances are nonnegative. Hence</p>
<div class="math-display">$$C\leq\sum_{e\in E_+}\delta_e\operatorname{Cov}_\beta(\mathbf1_A,X_e)\leq R\sum_{e\in E_+}c_\beta(e)\operatorname{Cov}_\beta(\mathbf1_A,X_e)=RF'(\beta).$$</div>
<p>This proves both alternatives for $R$. Since $c_\beta(e)\geq1/\beta$, the bound $\delta_e\leq D$ also gives $C\leq\beta D F'(\beta)$ directly, including the case $R=0$.</p>
:::

## Consequences and applications {#section-applications}

<p>When the numbers $\delta_e$ are <a href="/articles/finite-transcripts/">revealment probabilities</a>, the derivative bound applies once the corresponding covariance inequality has been established for the events and algorithm.</p>

## Variants and generalisations {#section-polynomial}

<p>The pairing behind the <a href="/tag/VVDC/">coordinate covariance identity</a> is polynomial in the profile. With $\Phi_f$ denoting the finite expectation polynomial from <a href="/tag/7WIO/">the finite-profile derivative formula</a>, coordinate pairing gives</p>
<div class="math-display">$$\Phi_f(q)=q_e\Phi_{f(\omega^{e,1})}(q)+(1-q_e)\Phi_{f(\omega^{e,0})}(q),\qquad
\Phi_{X_e}(q)=q_e,$$</div>
<div class="math-display">$$\Phi_{fX_e}(q)-\Phi_f(q)\Phi_{X_e}(q)
=q_e(1-q_e)\Phi_{\Delta_e f}(q).$$</div>
<p>Here the subscripts involving forced configurations denote the corresponding functions of $\omega$. The pairing proof in the coordinate section uses only $q_e+(1-q_e)=1$, so these are polynomial identities on all of $\mathbb R^E$. They become expectation and covariance identities on $[0,1]^E$; positivity of the product weights, needed for nonnegative covariance of an increasing observable, is asserted only there.</p>

:::details The finite score and Fisher information
<p>Let $p_\theta(\omega)$ be a differentiable family of probability weights on a finite set, with $p_{\theta_0}(\omega)&gt;0$ at every outcome. The score is $S(\omega)=p'_{\theta_0}(\omega)/p_{\theta_0}(\omega)$. Differentiating the normalization gives $\mathbb E_{\theta_0}S=0$. For a fixed observable $f$, differentiation and centering give</p>
<div class="math-display">$$\left.\frac{d}{d\theta}\mathbb E_\theta f\right|_{\theta=\theta_0}=\operatorname{Cov}_{\theta_0}(f,S),\qquad
\left(\left.\frac{d}{d\theta}\mathbb E_\theta f\right|_{\theta=\theta_0}\right)^2\leq\operatorname{Var}_{\theta_0}(f)\,\mathbb E_{\theta_0}[S^2].$$</div>
<p>The inequality is Cauchy–Schwarz. For the intensity family above with $\beta&gt;0$, use the configuration space on $E_+$ since the other bits are deterministically closed. Differentiating the product weights gives $S_\beta=\sum_{e\in E_+}c_\beta(e)(X_e-q_\beta(e))$. This yields the <a href="/tag/DUYN/">covariance coefficients</a> directly. Independence gives the Fisher information</p>
<div class="math-display">$$\mathbb E_\beta[S_\beta^2]=\sum_{e\in E_+}c_\beta(e)^2q_\beta(e)(1-q_\beta(e))=\sum_{e\in E_+}\frac{J_e^2}{e^{\beta J_e}-1}.$$</div>
<p>If only a statistic $T$ is observed, the score of its law at a positive-mass value $t$ is the weighted mean of $S$ on the fibre $\{T=t\}$. Indeed, the derivative of the fibre mass is the sum of the derivatives of its weights. Cauchy–Schwarz on each fibre then shows that the expected square of the observed score is at most $\mathbb E[S^2]$. Values outside the image of $T$ have empty fibres and contribute zero. PercLib proves the finite score identities and both inequalities in <a href="https://github.com/tomhutchcroft/perclib/blob/b3f0ce10fdbf96a71536f20ab874e851bf2fbfa0/PercLib/Probability/CramerRao.lean">the finite-family Cramér–Rao module</a>.</p>
:::

## History and attribution {#section-history}

<p>The derivative formula is due to Russo (1981) and Margulis (1974). Revealment bounds on covariances go back to O’Donnell, Saks, Schramm and Servedio (2005); Duminil-Copin, Raoufi and Tassion (2019) used them to prove sharpness of phase transitions.</p>
