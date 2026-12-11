---
{
  "id": "susceptibility",
  "title": "Susceptibility",
  "subtitle": "The expected volume seen from a root",
  "kind": "concept",
  "category": "Observables",
  "summary": "Susceptibility connects an expected cluster volume to a spatial sum of connection probabilities.",
  "context": [
    "A countable vertex set and a specified percolation law.",
    "Cluster volume and expectation are allowed to be infinite."
  ],
  "related": [
    "subcritical-bound",
    "sharpness",
    "triangle-condition",
    "finite-random-graphs"
  ],
  "sourceIds": [
    "grimmett",
    "heydenreich-hofstad",
    "hutchcroft-book"
  ],
  "aliases": [
    "chi",
    "χ",
    "expected cluster size",
    "susceptibility identity",
    "tail sum",
    "truncated susceptibility"
  ],
  "prototypeUses": [
    "product-model",
    "connectivity"
  ]
}
---

<p>The <strong>susceptibility</strong> at a vertex is the expected size of its <a href="/articles/connectivity/">open cluster</a>. It is also the sum of the probabilities that the vertex is connected to each other vertex, and the sum of the tail probabilities of the cluster size. These identities express the same observable in spatial and volume terms, with infinite values allowed.</p>

<p>Susceptibility measures the growth of clusters towards the <a href="/articles/criticality/">critical point</a>. The <a href="/articles/subcritical-bound/">row-sum bound</a> and <a href="/articles/sharpness/">sharpness</a> give regimes in which it is finite, while the <a href="/articles/triangle-condition/">triangle condition</a> controls its divergence near criticality. On a finite graph, averaging over the root relates it to the squared component sizes.</p>

## Definitions and setting {#section-setting}

<p>Let $G=(V,E)$ be a graph with countable vertex set, equipped with a probability law on edge configurations for which connection events are measurable. Write $K_o$ for the <a href="/articles/connectivity/">open cluster</a> of a root $o\in V$, and $\tau(o,x)=\mathbb P(o\leftrightarrow x)$. Cluster sizes and their expectations take values in the extended nonnegative reals. For <a href="/articles/product-model/">independent bond percolation</a> with edge probabilities $q:E\to[0,1]$, write $\mathbb P_q$, $\mathbb E_q$ and $\tau_q$.</p>

## Statements {#section-definition}

<a id="tag-8DSI" data-assertion="definition" data-title="Susceptibility and the two-point sum identity"></a>
<p>For a probability law on edge configurations of a countable graph $G=(V,E)$, the susceptibility at $o\in V$ is</p>
<div class="math-display">$$\chi(o)=\mathbb E|K_o|=\sum_{x\in V}\mathbb P(o\leftrightarrow x)\in[1,\infty].$$</div>
<p>For the independent law with profile $q$, this is written $\chi_q(o)=\mathbb E_q|K_o|=\sum_{x\in V}\tau_q(o,x)$.</p>

<a id="tag-QXWF" data-assertion="proposition" data-title="Root independence under transitivity"></a>
<p>Let $G=(V,E)$ be a countable graph and let its percolation law be invariant under a group of automorphisms acting transitively on $V$. Then $\mathbb E|K_o|$ is independent of $o\in V$.</p>

<a id="section-tails"></a>
<a id="tag-CSY8" data-assertion="proposition" data-title="Tail-sum identity"></a>
<p>Let $X$ be a measurable random variable with values in $\{0,1,2,\ldots\}\cup\{\infty\}$. Then, as an equality of extended nonnegative reals,</p>
<div class="math-display">$$\mathbb E X=\sum_{n\ge1}\mathbb P(X\ge n).$$</div>
<p>In particular, for a percolation law on a countable graph, $\chi(o)=\sum_{n\ge1}\mathbb P(|K_o|\ge n)$.</p>

<a id="tag-INZI" data-assertion="proposition" data-title="Finite expectation implies almost-sure finiteness"></a>
<p>For a percolation law on a countable graph $G=(V,E)$ and a root $o\in V$, if $\chi(o)=\mathbb E|K_o|&lt;\infty$, then $|K_o|&lt;\infty$ almost surely.</p>

<a id="tag-EDWA" data-assertion="proposition" data-title="Monotonicity of susceptibility"></a>
<p>Let $G=(V,E)$ be a countable graph and let $q,q':E\to[0,1]$ satisfy $q(e)\le q'(e)$ for every $e\in E$. For independent bond percolation with these profiles, $\chi_q(o)\le\chi_{q'}(o)$ for every root $o\in V$.</p>

## Examples and non-examples {#section-examples}

<p><em>A singleton cluster.</em> If the root is isolated almost surely, its cluster size is one. Its susceptibility is therefore one; in the <a href="/tag/CSY8/">tail-sum identity</a>, the term at $n=1$ is one and all later terms vanish.</p>
<p><em>Nearest-neighbour percolation on the line.</em> On $\mathbb Z$, let nearest-neighbour edges be independently open with probability $p$. The origin is connected to a vertex at distance $k\ge1$ exactly when all $k$ edges between them are open, an event of probability $p^k$. There are two vertices at each such distance, so $\chi(p)=1+2\sum_{k\ge1}p^k=(1+p)/(1-p)$ for $0\le p&lt;1$. At $p=1$ every vertex is connected and the susceptibility is infinite.</p>
<p><em>Paths leaving a region.</em> Consider the three-vertex path $o-u-v$ with both edges open and the region $\Lambda=\{o,v\}$. The full cluster of $o$ meets $\Lambda$ in both vertices, while a path using only vertices of $\Lambda$ cannot leave $o$. This is the distinction between the <a href="#section-variants">restricted and intersection susceptibilities</a>.</p>
<p><em>Almost-sure finiteness and finite mean.</em> An almost surely finite nonnegative integer-valued random variable can have infinite expectation. The <a href="/articles/sharpness/">sharpness theorem</a>, which gives finite susceptibility throughout the subcritical phase under its homogeneity hypotheses, supplies a percolation-specific connection between the two notions.</p>

## Idea of the proofs {#section-idea}

<p>Both sum identities express a nonnegative random variable as a countable sum of indicators: indicators of connections for the spatial sum, and indicators of levels reached for the tail sum. Tonelli's theorem then exchanges summation and expectation. A law-preserving automorphism transports a cluster from one root to another, while the <a href="/articles/product-model/">monotone product coupling</a> includes each cluster for the smaller profile in the corresponding cluster for the larger one.</p>

## Proofs {#section-proof}

<p><em>Idea of the sum identities.</em> Count each vertex in the cluster once, or count each positive integer up to its size once. Nonnegativity permits both counts to be integrated even for an infinite cluster.</p>
:::details Proof of the spatial and tail-sum identities
<p>For every edge configuration,</p>
<div class="math-display">$$|K_o|=\sum_{x\in V}\mathbf1_{\{o\leftrightarrow x\}}.$$</div>
<p>Tonelli's theorem gives $\mathbb E|K_o|=\sum_{x\in V}\mathbb P(o\leftrightarrow x)$. The term $x=o$ is one, since the path of length zero connects $o$ to itself, giving the lower bound one.</p>
<p>Likewise, for every $k\in\{0,1,2,\ldots\}\cup\{\infty\}$, $k=\sum_{n\ge1}\mathbf1_{\{k\ge n\}}$: for finite $k$ exactly $k$ terms are one, and for $k=\infty$ every term is one. Apply this pointwise to $X$ and use Tonelli's theorem to obtain $\mathbb EX=\sum_{n\ge1}\mathbb P(X\ge n)$. Taking $X=|K_o|$ gives the cluster tail formula.</p>
:::

<p><em>Idea of root independence.</em> Transitivity supplies an automorphism taking either chosen root to the other. Invariance of the law then identifies the distributions of the two cluster sizes.</p>
:::details Proof of root independence
<p>Let $o,v\in V$ and choose a law-preserving automorphism $g$ with $g(o)=v$. An open path from $o$ to $x$ in $\omega$ maps to an open path from $v$ to $g(x)$ in $g\omega$, and applying $g^{-1}$ proves the converse. Thus $K_v(g\omega)=g(K_o(\omega))$ and $|K_v(g\omega)|=|K_o(\omega)|$. Since $g\omega$ and $\omega$ have the same distribution, their nonnegative expectations give $\mathbb E|K_v|=\mathbb E|K_o|$, including infinite values.</p>
<p>This expanded argument is original to this wiki; proof not independently checked.</p>
:::

<p><em>Idea of almost-sure finiteness.</em> A positive probability of an infinite cluster contributes that same positive lower bound to every term of the tail sum. The sum would then be infinite.</p>
:::details Proof that finite susceptibility implies almost-sure finiteness
<p>Set $a=\mathbb P(|K_o|=\infty)$. For every integer $n\ge1$, $\mathbb P(|K_o|\ge n)\ge a$. The <a href="/tag/CSY8/">tail-sum identity</a> therefore implies $\chi(o)\ge Na$ for every positive integer $N$. If $\chi(o)&lt;\infty$, letting $N\to\infty$ forces $a=0$.</p>
<p>This expanded argument is original to this wiki; proof not independently checked.</p>
:::

<p><em>Idea of monotonicity.</em> Use the same uniform random variable to decide the state of an edge at both profiles. Increasing its opening probability preserves every open path.</p>
:::details Proof of monotonicity
<p>Use the <a href="/tag/2ML7/">monotone product coupling</a>: let $(U_e)_{e\in E}$ be independent uniform random variables on $[0,1]$ and set $\omega_q=\{e:U_e\le q(e)\}$, $\omega_{q'}=\{e:U_e\le q'(e)\}$. These configurations have the required product laws and $\omega_q\subseteq\omega_{q'}$. Every open path in $\omega_q$ is open in $\omega_{q'}$, so $K_o(\omega_q)\subseteq K_o(\omega_{q'})$. Monotonicity of the nonnegative integral gives $\chi_q(o)\le\chi_{q'}(o)$.</p>
:::

## Consequences and applications {#section-uses}

<p>The <a href="/articles/subcritical-bound/">row-sum theorem</a> bounds susceptibility above when the total opening probability from each vertex is uniformly less than one. <a href="/articles/sharpness/">Sharpness</a> gives finiteness throughout the subcritical phase under its homogeneity hypotheses. The <a href="/articles/triangle-condition/">triangle condition</a> gives the order of divergence near criticality.</p>
<p>On a <a href="/articles/finite-random-graphs/">finite random graph</a>, susceptibility averaged over a uniformly chosen root is the expected sum of squared component sizes divided by the number of vertices. This is the <a href="/articles/cluster-partitions/">component-partition identity</a> relating rooted cluster sizes to the full collection of components.</p>

## Variants and generalisations {#section-variants}

<a id="tag-MTJT" data-assertion="definition" data-title="Truncated susceptibility"></a>
<p>For a percolation law $\mathbb P_q$ on a countable graph and a root $o$, the <strong>truncated susceptibility</strong> is $\mathbb E_q[|K_o|;|K_o|&lt;\infty]$, where the random variable inside the expectation is defined to be zero on infinite clusters. It measures the contribution of finite clusters in the <a href="/articles/criticality/">supercritical phase</a>.</p>

<a id="tag-BX1L" data-assertion="definition" data-title="Restricted and intersection susceptibilities"></a>
<p>For a percolation law $\mathbb P_q$ on a countable graph, a root $o$, and a region $\Lambda\subseteq V$ containing $o$, let $K_o^\Lambda$ be the <a href="/tag/OG96/">cluster formed using only edges with both endpoints in $\Lambda$</a>. The restricted and intersection susceptibilities are, respectively,</p>
<div class="math-display">$$\chi_q^\Lambda(o)=\mathbb E_q|K_o^\Lambda|,\qquad \widetilde\chi_q^\Lambda(o)=\mathbb E_q|K_o\cap\Lambda|.$$</div>
<p>The first counts connections made inside $\Lambda$; the second counts vertices in $\Lambda$ reached by paths in the whole graph. The <a href="#section-examples">three-vertex path</a> shows how a path through the complement can distinguish them.</p>

## History and attribution {#section-history}

<p>Susceptibility and its spatial and tail representations are standard observables in percolation theory, treated in the monographs of Grimmett [@grimmett] and of Heydenreich and van der Hofstad [@heydenreich-hofstad]. Parts of this exposition follow T. Hutchcroft, book in preparation.</p>

## References {#section-references}

<p>G. Grimmett, <em>Percolation</em>, second edition, Springer, 1999 [@grimmett]. M. Heydenreich and R. van der Hofstad, <em>Progress in High-Dimensional Percolation and Random Graphs</em>, Springer, 2017 [@heydenreich-hofstad]. T. Hutchcroft, book in preparation.</p>
