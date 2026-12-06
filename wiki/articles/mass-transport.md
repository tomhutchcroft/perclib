---
{
  "id": "mass-transport",
  "title": "Mass transport on countable groups",
  "subtitle": "Changing the root of an invariant sum",
  "kind": "method",
  "category": "Methods",
  "summary": "Diagonal invariance equates total outgoing and incoming mass on a group. For invariant random clusters this gives averaging identities on finite clusters and rules out equivariant choices of a single vertex in an infinite cluster.",
  "context": [],
  "related": [
    "product-symmetries",
    "connectivity",
    "susceptibility",
    "triangle-condition"
  ],
  "sourceIds": [
    "hutchcroft-book",
    "perclib-train5-mass-transport"
  ],
  "aliases": [
    "mass transport",
    "Cayley graph",
    "diagonal invariance",
    "unimodularity",
    "cluster averaging",
    "invariant representative"
  ],
  "prototypeUses": []
}
---

<p>The mass-transport principle equates the expected mass sent from a vertex with the expected mass received there. On a countable group, invariance under simultaneous left translation of sender and receiver gives the identity by reindexing the sum by group inversion.</p>

<p>For <a href="/articles/product-symmetries/">invariant random graphs</a>, mass transport identifies the mean at the identity with an average over its finite cluster. It also rules out an equivariant choice of a single representative of an infinite cluster.</p>

## Definitions and setting {#section-setting}

<p>A transport assigns a nonnegative quantity to each ordered pair of vertices. The group $\Gamma$ acts on its vertices by left multiplication, and $o$ denotes its identity. A deterministic transport is diagonally invariant if translating both vertices leaves its value unchanged. For a random transport, equivariance means that translating both vertices and the configuration together leaves the value unchanged.</p>

## Statements {#section-statements}

<h3 id="section-identity">Deterministic mass transport</h3>
<a id="tag-IHJ3" data-assertion="proposition" data-title="Mass-transport identity for a countable group"></a><p>Let $\Gamma$ be a countable group with identity $o$. Suppose $F:\Gamma\times\Gamma\to[0,\infty]$ is diagonally invariant:</p><div class="math-display">$$F(gx,gy)=F(x,y)\qquad(g,x,y\in\Gamma).$$</div><p>Then</p><div class="math-display">$$\sum_{x\in\Gamma}F(o,x)=\sum_{x\in\Gamma}F(x,o).$$</div>

<h3 id="section-random">Expected mass transport</h3>
<a id="tag-K5ZX" data-assertion="theorem" data-title="Expected incoming and outgoing mass under an invariant law"></a><p>Let a countable group $\Gamma$ with identity $o$ act measurably on a probability space $(\Omega,\mu)$, preserving $\mu$. For each $x,y\in\Gamma$, let $t(\cdot,x,y):\Omega\to[0,\infty]$ be measurable, and suppose</p><div class="math-display">$$t(g\omega,gx,gy)=t(\omega,x,y)\qquad(g,x,y\in\Gamma,\ \omega\in\Omega).$$</div><p>Then</p><div class="math-display">$$\mathbb E_\mu\sum_y t(\omega,o,y)=\mathbb E_\mu\sum_x t(\omega,x,o).$$</div>

<h3 id="section-finite">Averaging in finite clusters</h3>
<a id="tag-4SZ9" data-assertion="proposition" data-title="Finite-cluster averaging under an invariant law"></a><p>Let $\Gamma$ be a countable group with identity $o$ and an invariant random graph. Any auxiliary marks have an invariant joint law with the graph. Write $K_x$ for the cluster at $x$. Let $f(\omega,x)\in[0,\infty]$ be measurable and equivariant: $f(g\omega,gx)=f(\omega,x)$. Define two random variables to be zero when $K_o$ is infinite, and on the event that it is finite define them respectively as $f(\omega,o)$ and $|K_o|^{-1}\sum_{x\in K_o}f(\omega,x)$. These variables have the same expectation:</p><div class="math-display">$$\mathbb E\!\left[f(\omega,o);\ |K_o|&lt;\infty\right]=\mathbb E\!\left[\frac1{|K_o|}\sum_{x\in K_o}f(\omega,x);\ |K_o|&lt;\infty\right].$$</div><p>In particular, if a measurable equivariant rule selects exactly one vertex in each finite cluster, then</p><div class="math-display">$$\mathbb P(o\text{ is selected})=\mathbb E\!\left[\frac1{|K_o|};\ |K_o|&lt;\infty\right],$$</div><p>where the selection rule selects no vertices from infinite clusters.</p>

<h3 id="section-infinite">Representatives of infinite clusters</h3>
<a id="tag-O0TO" data-assertion="proposition" data-title="No equivariant single representative in infinite clusters"></a><p>Under an invariant random-graph-and-mark law on a countable group, let $R(\omega)\subseteq\Gamma$ be a measurable equivariant set that contains at most one vertex of each infinite cluster. Then almost surely $R$ contains no vertex of any infinite cluster. Consequently, if infinite clusters occur with positive probability, there is no such rule selecting exactly one vertex from each of them.</p>

## Examples and non-examples {#section-examples}

<p>On $\mathbb Z$, sending one unit from $x$ to $x+1$ gives incoming and outgoing mass one at every vertex. On a measure space of total mass two, both integrals of this deterministic transport equal two.</p>
<p>Independent continuous marks give an equivariant representative of each finite <a href="/articles/connectivity/">cluster</a> by selecting its least-marked vertex. The <a href="/tag/4SZ9/">finite-cluster formula</a> gives the density of these representatives. Selecting the least vertex in a fixed external enumeration is a rule whose equivariance must be checked separately.</p>

<p>For a <a href="/tag/SCGY/">transport on triples</a>, take nonnegative, finitely supported weights $a,b$ on $\mathbb Z$ and set $F(x_1,x_2,x_3)=a(x_2-x_1)b(x_3-x_2)$. With $x_1=0$, the two successive displacements $u=x_2-x_1$ and $v=x_3-x_2$ give the tuple $(0,u,u+v)$. With $x_2=0$, they give $(-u,0,v)$. In either sum every pair $(u,v)$ appears once and contributes $a(u)b(v)$, so both sums equal $(\sum_u a(u))(\sum_v b(v))$.</p>

## Idea of the proof {#section-idea}

<p>Translation by the inverse of the sender moves each incoming term to an outgoing term. For a random transport, taking expectations first gives a deterministic transport to which the reindexing applies. Inside a finite cluster, each vertex divides its mass evenly among the cluster members. For a proposed infinite-cluster representative, sending one unit per vertex gives infinite incoming mass at any selected vertex and at most one unit of outgoing mass.</p>

## Proof {#section-proof}

:::details Deterministic transport
<p>Translating by $x^{-1}$ gives $F(x,o)=F(o,x^{-1})$. Inversion is a bijection of the group, so reindexing the nonnegative sum proves the identity.</p>
:::

:::details Expected transport
<p>Invariance of the law makes $F(x,y)=\mathbb E_\mu t(\omega,x,y)$ diagonally invariant. Apply the preceding identity to $F$, then use Tonelli on both sides. The equality holds in $[0,\infty]$.</p>
:::

:::details Averaging over a finite cluster
<p>A vertex $x$ in a finite cluster sends mass $f(\omega,x)/|K_x|$ to each member of that cluster; every other transport value is zero. This is measurable and equivariant. Its outgoing mass at $o$ is the first variable, and its incoming mass is the second, since $K_x=K_o$ for $x\in K_o$. Apply expected mass transport. For the selection formula, use the indicator that $x$ is the selected vertex of its finite cluster. Its sum over such a cluster is one.</p>
:::

:::details Infinite-cluster representatives
<p>Each vertex in an infinite cluster that meets $R$ sends one unit of mass to the unique selected vertex of that cluster. Other vertices send nothing. The outgoing mass at any vertex is at most one. The incoming mass at $o$ is infinite if $o\in R$ lies in an infinite cluster, and zero otherwise. Expected mass transport forces the probability of the first event to be zero. The same holds at every vertex by invariance, and a countable union shows that there is almost surely no selected vertex in an infinite cluster anywhere.</p>
:::

## Consequences and applications {#section-applications}

<p>For the full bond configuration law, a sufficient hypothesis is $q_{\{gx,gy\}}=q_{\{x,y\}}$ for every $g,x,y$, including $x=y$. Left multiplication induces a bijection of unordered pairs, with inverse induced by $g^{-1}$; its image map on configurations is measurable and preserves the product law by the relabelling identity. Apply the <a href="/tag/X5NY/">measure-preserving-family theorem</a> to that map. The stronger requirement on diagonal coordinates is needed when a transport can read those coordinates. For a transport determined by the simple open graph, invariance of the off-diagonal profile suffices by <a href="/tag/6VY0/">vertex relabelling</a>.</p>

## Variants and generalisations {#section-measure-families}

<p>The <a href="/tag/IHJ3/">deterministic identity</a> holds on an arbitrary group when the nonnegative sum is defined as the supremum of its finite subsums. Inversion preserves the collection of these subsums. The following version for countable groups permits a family of measure-preserving maps.</p>

<a id="tag-X5NY" data-assertion="theorem" data-title="Mass transport for an arbitrary measure and a measure-preserving family"></a>
<p>Let $\Gamma$ be a countable group with identity $o$, let $(\Omega,\mathcal F,\mu)$ be a measure space, and for each $g\in\Gamma$ let $T_g:\Omega\to\Omega$ be measurable with $(T_g)_*\mu=\mu$. Suppose $t:\Omega\times\Gamma\times\Gamma\to[0,\infty]$ is measurable in $\omega$ for each pair $x,y$ and satisfies</p>
<div class="math-display">$$t(T_g\omega,gx,gy)=t(\omega,x,y)\qquad(\omega\in\Omega,\ g,x,y\in\Gamma).$$</div>
<p>Then</p>
<div class="math-display">$$\int\sum_y t(\omega,o,y)\,d\mu(\omega)
=\int\sum_x t(\omega,x,o)\,d\mu(\omega).$$</div>
<p>The measure is arbitrary. The displayed covariance and measure preservation are the hypotheses on the family $T_g$.</p>

:::details Proof for an arbitrary invariant measure
<p>Set $F(x,y)=\int t(\omega,x,y)\,d\mu(\omega)$. Preservation of $\mu$ and the assumed covariance give</p>
<div class="math-display">$$F(gx,gy)=\int t(T_g\omega,gx,gy)\,d\mu(\omega)=F(x,y).$$</div>
<p>Reindex the deterministic nonnegative sums by inversion, as above. Countable additivity of the nonnegative integral then gives</p>
<div class="math-display">$$\int\sum_y t(\omega,o,y)\,d\mu
=\sum_y F(o,y)=\sum_x F(x,o)
=\int\sum_x t(\omega,x,o)\,d\mu.$$</div>
<p>Measurability of each summand justifies these countable interchanges. An ordinary measure-preserving group action is a special case. The additive notation gives the same result, with $o=0$ and reindexing by $x\mapsto-x$.</p>
:::

<p>For general transitive graphs the corresponding principle uses unimodularity.</p>

## History and attribution {#section-history}

<p>The mass-transport principle was introduced into percolation by Häggström (1997) and developed for group-invariant percolation by Benjamini, Lyons, Peres and Schramm (1999).</p>
