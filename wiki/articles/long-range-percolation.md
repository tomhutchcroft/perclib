---
{
  "id": "long-range-percolation",
  "title": "Long-range percolation",
  "subtitle": "Independent bonds at every distance",
  "kind": "model",
  "category": "Foundations",
  "summary": "A summable kernel gives each vertex finite expected degree even when bonds can span arbitrarily large distances.",
  "context": ["A countable vertex set $V$ and a symmetric nonnegative kernel $J$ on unordered pairs of distinct vertices.", "An intensity $\\beta\\geq0$."],
  "related": ["product-model", "displacement-kernels", "hierarchical-two-point", "directional-correlation-length"],
  "sourceIds": ["hutchcroft-hierarchical-2021"],
  "aliases": ["long-range bonds", "power-law percolation", "summable bond kernels"],
  "prototypeUses": []
}
---

<p>Long-range percolation is <a href="/articles/product-model/">independent bond percolation</a> in which a single open edge can connect vertices far apart. The bond kernel specifies how likely those individual edges are. Connection probabilities also include paths through intermediate vertices.</p>

## The intensity model {#section-intensity-model}

<a id="tag-CZFK" data-assertion="definition" data-title="Independent long-range intensity model"></a>
<p>For each unordered pair of distinct vertices, independently open the edge $\{x,y\}$ with probability</p>
<div class="math-display">$$q_\beta(x,y)=1-\exp[-\beta J(x,y)].$$</div>
<p>On $\mathbb Z^d$, a translation-invariant kernel is specified by an even function of the displacement. A standard example is $J(x,y)=c\|x-y\|^{-d-\alpha}$ for $\alpha&gt;0$. The <a href="/tag/B2ZL/">power-law row estimate</a> gives a finite sum $M=\sum_{y\ne0}J(0,y)$, although the kernel is positive at arbitrarily large separations. The bound $1-e^{-t}\leq t$ gives expected open degree at most $\beta M$. When $\beta M&lt;1$, the <a href="/tag/E771/">row-sum susceptibility estimate</a> bounds the expected cluster size by $(1-\beta M)^{-1}$.</p>

## Geometry and decay {#section-geometry-and-decay}

<p>The same product law can be defined on the <a href="/articles/hierarchical-lattice/">hierarchical lattice</a>, where distance is measured by the smallest nested block containing the two vertices. The <a href="/articles/hierarchical-two-point/">hierarchical two-point estimates</a> use that geometry to control the critical probability of connection, including connections restricted to a block.</p>
<p>In Euclidean long-range models, a direct open bond already gives $\mathbb P_\beta(x\leftrightarrow y)\geq q_\beta(x,y)$. For a power-law kernel and positive intensity this lower bound is polynomial in distance. In particular it forces the <a href="/tag/23RT/">directional exponential rate to vanish</a>, even in regimes where the row-sum bound gives finite expected cluster size.</p>
