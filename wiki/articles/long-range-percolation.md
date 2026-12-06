---
{
  "id": "long-range-percolation",
  "title": "Long-range percolation",
  "subtitle": "Independent bonds at every distance",
  "kind": "model",
  "category": "Foundations",
  "summary": "A summable kernel gives each vertex finite expected degree even when bonds can span arbitrarily large distances.",
  "context": ["A countable vertex set $V$ and a symmetric finite nonnegative kernel $J$ on unordered pairs of distinct vertices.", "An intensity $\\beta\\geq0$."],
  "related": ["product-model", "displacement-kernels", "hierarchical-two-point", "directional-correlation-length"],
  "sourceIds": ["hutchcroft-hierarchical-2021"],
  "aliases": ["long-range bonds", "power-law percolation", "summable bond kernels"],
  "prototypeUses": []
}
---

<p>Long-range percolation is <a href="/articles/product-model/">independent bond percolation</a> in which a single open edge can connect vertices far apart. The bond kernel specifies how likely those individual edges are. Connection probabilities also include paths through intermediate vertices.</p>

## The intensity model {#section-intensity-model}

<p>In the <a href="/tag/A65C/">exponential intensity family</a>, independently open each edge $\{x,y\}$ with probability</p>
<div class="math-display">$$q_\beta(x,y)=1-\exp[-\beta J(x,y)].$$</div>
<p>On $\mathbb Z^d$ with $d\geq1$, a translation-invariant kernel is specified by an even function of the displacement. A standard example is $J(x,y)=c\|x-y\|_\infty^{-d-\alpha}$ for $c&gt;0$ and $\alpha&gt;0$. The <a href="/tag/B2ZL/">power-law row estimate</a> gives a finite sum $M=\sum_{y\ne0}J(0,y)$, although the kernel is positive at arbitrarily large separations. The bound $1-e^{-t}\leq t$ gives expected open degree at most $\beta M$. When $\beta M&lt;1$, the <a href="/tag/E771/">row-sum susceptibility estimate</a> bounds the expected cluster size by $(1-\beta M)^{-1}$.</p>

<a id="tag-VSZP" data-assertion="proposition" data-title="Small-intensity expansion of the expected open degree"></a>
<p>At a vertex $x$ with finite intensity row $M_x=\sum_{y\ne x}J(x,y)$, the expected open degree $D_x(\beta)$ satisfies</p>
<div class="math-display">$$0\leq \beta M_x-D_x(\beta)\leq \tfrac12\beta^2\sum_{y\ne x}J(x,y)^2.$$</div>
<p><em>Proof.</em> The expectation is the <a href="/articles/open-degree-laws/">sum of incident bond probabilities</a>. For $t\geq0$, integrate $0\leq1-e^{-s}\leq s$ from zero to $t$ to obtain $0\leq t-(1-e^{-t})\leq t^2/2$. Apply the bounds with $t=\beta J(x,y)$ and sum. The squared row is finite since each entry is at most $M_x$. In particular, $D_x(\beta)/\beta\to M_x$ as $\beta\downarrow0$.</p>

## Geometry and decay {#section-geometry-and-decay}

<p>The same product law can be defined on the <a href="/articles/hierarchical-lattice/">hierarchical lattice</a>, where distance is measured by the smallest nested block containing the two vertices. The <a href="/articles/hierarchical-two-point/">hierarchical two-point estimates</a> use that geometry to control the critical probability of connection, including connections restricted to a block.</p>
<p>In Euclidean long-range models, a direct open bond already gives $\mathbb P_\beta(x\leftrightarrow y)\geq q_\beta(x,y)$. For a power-law kernel and positive intensity this lower bound is polynomial in distance. In particular it forces the <a href="/tag/23RT/">directional exponential rate to vanish</a>, even in regimes where the row-sum bound gives finite expected cluster size.</p>
