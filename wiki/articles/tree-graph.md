---
{
  "id": "tree-graph",
  "title": "The three-point tree-graph inequality",
  "subtitle": "Splitting a connected triple at a branch point",
  "kind": "theorem",
  "category": "Inequalities",
  "summary": "A joint connection probability is bounded by a sum of products of three two-point functions, without transitivity or distinctness assumptions.",
  "context": [],
  "related": [
    "connectivity",
    "disjoint-occurrence",
    "susceptibility",
    "triangle-condition"
  ],
  "sourceIds": [
    "perclib-branch-point",
    "perclib-tree-graph-interface"
  ],
  "aliases": [
    "tree graph",
    "Aizenman Newman",
    "three point",
    "branch point"
  ],
  "prototypeUses": []
}
---

<p>The three-point tree-graph inequality of Aizenman and Newman (1984) bounds the probability that three specified vertices join the same <a href="/articles/connectivity/">open cluster</a> by a sum of products of three two-point connection probabilities. Each term corresponds to a possible branch vertex of an open tree joining the three vertices.</p>
<p>The estimate is used to bound <a href="/articles/multipoint-trees/">higher cluster moments</a>. It uses the <a href="/articles/bk-inequality/">BK inequality</a> on the three branches.</p>

## Definitions and setting {#section-setting}

<p>The bonds of a countable graph are independently open, with edge-dependent probabilities $q_e$. Write $u\leftrightarrow v$ for connection by a finite open path, allowing the empty path from a vertex to itself. The two-point function is $\tau(u,v)=\mathbb P_q(u\leftrightarrow v)$.</p>

## Statement {#section-bound}

<a id="tag-L82Q" data-assertion="theorem" data-title="Three-point tree-graph inequality"></a><p>On a countable vertex set $V$ with independent bond probabilities $q_e\in[0,1]$, let $\tau(u,v)=\mathbb P_q(u\leftrightarrow v)$ and count the length-zero path in connectivity. For all $x,y,z\in V$,</p><div class="math-display">$$\mathbb P_q(x\leftrightarrow y,\ x\leftrightarrow z)\leq\sum_{w\in V}\tau(x,w)\tau(w,y)\tau(w,z).$$</div><p>The sum is an extended nonnegative sum.</p>

## Examples and non-examples {#section-endpoints}

<p>If $y=x$, the left side of the inequality is $\tau(x,z)$, and the summand for $w=x$ already equals $\tau(x,z)$. If the graph has just two vertices joined with probability $t$ and $y=z$ is the vertex other than $x$, then the left side is $t$ and the right side is $t^2+t$.</p>

<p>On the three-vertex path $x$–$y$–$z$, let the bonds $xy$ and $yz$ open with probabilities $p$ and $q$. Connecting all three vertices requires both bonds, so the left side is $pq$. The summands at $w=x,y,z$ are $p^2q$, $pq$, and $pq^2$, respectively. Thus the bound is $pq(1+p+q)$, with the contribution from the branch vertex $y$ equal to the exact probability.</p>

## Idea of the proof {#section-idea}

<p>Choose a finite open tree joining the three vertices. Splitting it at its branch vertex gives three edge-disjoint open paths. For a fixed branch vertex, <a href="/tag/JRCI/">BK</a> bounds the probability of those disjoint connection witnesses by the product of their probabilities. Sum over the possible branch vertices.</p>

## Proof {#section-proof}

:::details Branch decomposition and probability bound
<p id="section-source-branch">When $x$ connects to both $y$ and $z$, the union of two finite open paths from $x$ to those vertices is a finite connected graph. Choose a spanning tree of that union. In the tree, the unique paths from $x$ to $y$ and from $x$ to $z$ agree up to a last common vertex $w$. After $w$ the paths have no edge in common, since a second meeting would make a cycle. The three paths from $x$ to $w$, from $w$ to $y$, and from $w$ to $z$ have pairwise disjoint edge sets. Any path whose endpoints coincide has empty edge set.</p>
<p>These edge sets are disjoint finite open witnesses for the three increasing connection events. By the <a href="/tag/AUUG/">repeated BK inequality</a>, the probability for a fixed $w$ is at most $\tau(x,w)\tau(w,y)\tau(w,z)$. The event of the three vertices being connected is contained in the union of these disjoint-occurrence events over $w\in V$. The countable union bound gives the displayed inequality.</p>
:::

## Consequences and applications {#section-applications}

<p>Summing the bound over $y,z$ bounds the second moment of the cluster size at $x$. For a transitive model of <a href="/articles/susceptibility/">susceptibility</a> $\chi$, each sum of a two-point function over an endpoint equals $\chi$, giving $\mathbb E_q|K_x|^2\leq\chi^3$.</p>

## Variants and generalisations {#section-variants}

<p>For more target vertices, the <a href="/articles/multipoint-trees/#section-branch-recursion">finite branch decomposition</a> splits a finite edge witness into disjoint parts joining the root to a branch vertex and joining that vertex to two nonempty groups of targets. Repeating the construction gives the multipoint tree-graph bounds.</p>

## History and attribution {#section-history}

<p>Tree-graph inequalities were introduced by Aizenman and Newman (1984), who used them to bound cluster-size moments in terms of the susceptibility and to derive mean-field critical behaviour under the triangle condition.</p>
