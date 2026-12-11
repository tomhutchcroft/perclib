---
{
  "id": "cluster-partitions",
  "title": "Cluster partitions and root averages",
  "subtitle": "Counting components once or once per vertex",
  "kind": "method",
  "category": "Foundations",
  "summary": "Clusters partition the vertices. Grouping root sums by components explains squared cluster sizes, size-biased sampling, and deterministic comparisons with the largest cluster in a window. Reciprocal cluster sizes count each component once, and opening a bond merges at most two components.",
  "context": [
    "A fixed open configuration on a vertex set $V$; no probability law is needed for the partition identities.",
    "$K(x)$ is the cluster containing $x$, including $x$ itself.",
    "Finite sets are explicitly required for finite sums and uniform sampling.",
    "The probabilistic window estimates assume independent bonds and a finite observation window; full clusters may be infinite."
  ],
  "related": [
    "connectivity",
    "susceptibility",
    "universal-tightness",
    "finite-random-graphs"
  ],
  "sourceIds": [
    "perclib-bond-interface",
    "perclib-susceptibility-interface",
    "perclib-cluster-partition",
    "perclib-cluster-count",
    "perclib-window-partition",
    "perclib-finite-volume-associations",
    "perclib-volume-tails",
    "hutchcroft-hierarchical-volumes-2022"
  ],
  "aliases": [
    "cluster partition",
    "connected components",
    "root average",
    "component moments",
    "size biased sampling",
    "component count",
    "reciprocal cluster size"
  ],
  "prototypeUses": []
}
---

<p>The <a href="/articles/connectivity/">open clusters</a> of a graph form a partition of its vertices. A sum over roots therefore counts each component once for every vertex it contains: the sum of root-cluster sizes is the sum of squared component sizes, while the sum of reciprocal root-cluster sizes counts components once. These identities relate <a href="/articles/susceptibility/">susceptibility</a>, component counts and <a href="/articles/size-biased-laws/">size-biased sampling</a>.</p>

<p>For a finite observation window, intersections with full clusters give the corresponding partition even when connecting paths leave the window. Under independent bonds, conditioning outside an explored cluster gives covariance, factorial-moment and concentration bounds for these observed blocks. The covariance bounds extend Hutchcroft's finite-block estimates (2022) [@hutchcroft-hierarchical-volumes-2022, Lemmas 4.6–4.7].</p>

## Definitions and setting {#section-setting}

<p>Fix a set $V$ and an open configuration $\omega$ of unordered vertex pairs. The associated simple graph uses the open pairs with distinct endpoints. Write $K_\omega(x)$ for the set of vertices reached from $x$ by finite open paths, including the path of length zero. This article also writes $K(x)$ or $K_x$ when the configuration is understood. The collection of distinct components is $\mathcal C$; on a finite vertex set its size is $\kappa$.</p>
<p>For a finite window $\Lambda\subseteq V$, the observed partition consists of the nonempty intersections $C\cap\Lambda$, $C\in\mathcal C$. Connections are taken in the full graph. A cluster in the graph induced by $\Lambda$ uses only edges with both endpoints in $\Lambda$.</p>
<p>The deterministic identities apply to the vertex sets specified in each statement. Measurability uses a countable vertex set and the product sigma-algebra on bond configurations. The probabilistic window estimates use <a href="/articles/product-model/">independent bonds</a>, with arbitrary edge probabilities. A power-sum subscript, such as $p$ or $q$ in $S_p$, denotes a moment order.</p>

## Statements {#section-statements}

<h3 id="section-open-pairs">Open pairs and the simple graph</h3>
<a id="tag-Q0D1" data-assertion="proposition" data-title="Open-graph monotonicity and the singleton-cluster convention"></a>
<p>Let $V$ be any vertex set and let $\omega$ be a set of unordered pairs, with repeated pairs allowed as coordinates. The associated simple graph joins $x$ and $y$ exactly when $x\ne y$ and $\{x,y\}\in\omega$. If $\omega\subseteq\omega'$, then every connection in $\omega$ is a connection in $\omega'$, and</p>
<div class="math-display">$$K_\omega(x)\subseteq K_{\omega'}(x).$$</div>
<p>Every cluster contains its root and therefore has extended volume at least one. If no pair of distinct vertices is open, then $K_\omega(x)=\{x\}$ for every $x$, whatever the diagonal coordinates. Conversely, one open pair of distinct vertices connects its endpoints.</p>

<h3 id="section-partition">Components as classes</h3>
<a id="tag-0N0J" data-assertion="proposition" data-title="Root clusters form a partition"></a><p>Fix an open configuration on an arbitrary vertex set $V$, and let $K(x)$ denote the set of vertices connected to $x$ by a finite open path. For any $x,y\in V$,</p><div class="math-display">$$K(x)=K(y)\quad\Longleftrightarrow\quad x\leftrightarrow y.$$</div><p>Any two root clusters are therefore either equal or disjoint, and the distinct clusters partition $V$.</p>

<h3 id="section-sums">Grouping a sum by components</h3>
<a id="tag-TUD2" data-assertion="theorem" data-title="Finite root sums equal size-weighted component sums"></a><p>Fix an open configuration on a finite vertex set $V$, write $K(x)$ for the cluster of $x$, and let $\mathcal C$ be its set of distinct open components. For every function $f:\mathbb N\to\mathbb R$,</p><div class="math-display">$$\sum_{x\in V}f(|K(x)|)=\sum_{C\in\mathcal C}|C|f(|C|).$$</div><p>In particular,</p><div class="math-display">$$\sum_{x\in V}|K(x)|=\sum_{C\in\mathcal C}|C|^2.$$</div><p>The same identities apply to the graph induced on a finite vertex domain, with its internal components and internal clusters.</p>

<h3 id="section-window">Observing clusters in a window</h3>
<a id="tag-RU6O" data-assertion="proposition" data-title="Window intersection moments and the largest observed cluster"></a><p>Fix an open configuration on an arbitrary vertex set $V$, and write $K(x)$ for its root cluster at $x$. Let $\Lambda\subseteq V$ be finite and nonempty. Form the finite partition</p><div class="math-display">$$\mathcal C_\Lambda=\{C\cap\Lambda:C\text{ is a full open component and }C\cap\Lambda\neq\varnothing\},$$</div><p>and let $M_\Lambda=\max_{D\in\mathcal C_\Lambda}|D|$. Then</p><div class="math-display">$$\sum_{x\in\Lambda}|K(x)\cap\Lambda|=\sum_{D\in\mathcal C_\Lambda}|D|^2,\qquad M_\Lambda^2\leq\sum_{x\in\Lambda}|K(x)\cap\Lambda|\leq M_\Lambda|\Lambda|.$$</div>

<h3 id="section-random-set">The cluster as a measurable random set</h3>
<a id="tag-GUHT" data-assertion="proposition" data-title="Cluster-set measurability and the extended connection-indicator sum"></a>
<p>On a countable vertex set, the map $\omega\mapsto K_\omega(x)$ is measurable from the bond configuration space to $2^V$, with the product sigma-algebra on each. Its extended volume $|K_\omega(x)|\in\mathbb N\cup\{\infty\}$ is measurable as well. The deterministic identity</p>
<div class="math-display">$$|K_\omega(x)|=\sum_{y\in V}\mathbf1_{\{x\leftrightarrow y\}}(\omega)$$</div>
<p>holds on an arbitrary vertex set, interpreting the nonnegative sum as the supremum of its finite subsums and every infinite cardinality as $\infty$.</p>

<h3 id="section-component-count">Counting each component once</h3>
<a id="tag-ZAIH" data-assertion="proposition" data-title="Reciprocal cluster sizes count components and give their expected number"></a>
<p>On a finite vertex set $V$, let $\kappa(\omega)$ be the number of distinct open components. Every component is nonempty, so $0\leq\kappa(\omega)\leq|V|$, with $\kappa(\omega)\geq1$ when $V$ is nonempty.</p>

<p>For every configuration on finite $V$,</p>
<div class="math-display">$$\kappa(\omega)=\sum_{x\in V}\frac1{|K_\omega(x)|}.$$</div>
<p>Consequently, under any probability law on these configurations,</p>
<div class="math-display">$$\mathbb E\kappa=\sum_{x\in V}\mathbb E\!\left[\frac1{|K(x)|}\right].$$</div>

<h3 id="section-component-insertion">Opening one bond</h3>
<a id="tag-NW8B" data-assertion="proposition" data-title="Opening a pair merges at most two components and larger profiles decrease expected component counts"></a>
<p>For a configuration $\omega$ on a finite vertex set $V$ and vertices $a,b\in V$, let $\kappa(\omega)$ be the number of distinct open components. Opening the pair $\{a,b\}$ decreases $\kappa$ by at most one. More precisely,</p>
<div class="math-display">$$\kappa(\omega\cup\{\{a,b\}\})=\kappa(\omega)-\mathbf1_{\{a\not\leftrightarrow b\text{ in }\omega\}}.$$</div>
<p>Thus $\omega\subseteq\omega'$ implies $\kappa(\omega')\leq\kappa(\omega)$. For Bernoulli product profiles $q\leq q'$ on the same finite vertex set,</p>
<div class="math-display">$$\mathbb E_{q'}\kappa\leq\mathbb E_q\kappa.$$</div>

<h3 id="section-cluster-covariance">Covariance comes from a common cluster</h3>
<a id="tag-25Z4" data-assertion="theorem" data-title="Distinct-cluster comparison and a diagonal covariance bound"></a>
<p>Consider independent bond percolation on a countable graph and a finite nonempty observation set $\Lambda$. Let $\mathscr C$ be the partition of $\Lambda$ by full clusters. For nonnegative increasing functions $F,G:[1,|\Lambda|]\to[0,\infty)$, put</p>
<div class="math-display">$$T_F=\sum_{A\in\mathscr C}|A|F(|A|),\qquad
T_G=\sum_{A\in\mathscr C}|A|G(|A|).$$</div>
<p>Then</p>
<div class="math-display">$$\mathbb E\sum_{\substack{A,B\in\mathscr C\\A\ne B}}|A||B|F(|A|)G(|B|)
\leq\mathbb E T_F\,\mathbb E T_G,$$</div>
<div class="math-display">$$0\leq\operatorname{Cov}(T_F,T_G)
\leq\mathbb E\sum_{A\in\mathscr C}|A|^2F(|A|)G(|A|).$$</div>
<p>The pair sum is ordered. In particular, with $S_p=\sum_A|A|^p$,</p>
<div class="math-display">$$0\leq\operatorname{Cov}(S_p,S_q)\leq\mathbb E S_{p+q}\qquad(p,q\geq1).$$</div>

<h3 id="section-large-cluster-counts">Counting large clusters in a finite window</h3>
<a id="tag-SPLO" data-assertion="theorem" data-title="Factorial moments and upper tails for the number and ordered sizes of large observed clusters"></a>
<p>Let independent bond percolation be given on a countable graph, and fix a finite observation set $\Lambda\subseteq V$. Partition $\Lambda$ by the full open clusters, writing $\mathscr C_\Lambda$ for the resulting nonempty blocks. Paths joining observed vertices may leave the window. Full clusters may be infinite.</p>
<p>For an integer $m\ge1$, put</p>
<div class="math-display">$$
N_m=\#\{A\in\mathscr C_\Lambda:|A|\ge m\},\qquad
\lambda_m=\frac1m\sum_{x\in\Lambda}\mathbb P(|K_x\cap\Lambda|\ge m).
$$</div>
<p>Write $(n)_r=n(n-1)\cdots(n-r+1)$ for $r\ge1$, with $(n)_0=1$.</p>

<p>For every integer $r\ge0$ and every $t\ge0$,</p>
<div class="math-display">$$
\mathbb E(N_m)_r\le\lambda_m^r,\qquad
\mathbb E(1+t)^{N_m}\le e^{\lambda_m t},
$$</div>
<p>where the zeroth powers equal one. In particular, for integers $r\ge1$,</p>
<div class="math-display">$$
\mathbb P(N_m\ge r)\le\min\left\{1,\frac{\lambda_m^r}{r!}\right\}.
$$</div>
<p>When $\lambda_m&gt;0$ and $r\ge\lambda_m$, the exponential bound also gives</p>
<div class="math-display">$$
\mathbb P(N_m\ge r)\le e^{-\lambda_m}\left(\frac{e\lambda_m}{r}\right)^r.
$$</div>
<p>If $\lambda_m=0$, then $N_m=0$ almost surely. Let $M_r(\Lambda)$ denote the $r$th largest block size, padded with zeros when there are fewer than $r$ blocks. If $\mathbb P(|K_x\cap\Lambda|\ge m)\le f(m)$ for every $x\in\Lambda$, then</p>
<div class="math-display">$$
\mathbb P(M_r(\Lambda)\ge m)
\le\min\left\{1,\frac{(|\Lambda|f(m)/m)^r}{r!}\right\}
\le\min\left\{1,\left(\frac{e|\Lambda|f(m)}{rm}\right)^r\right\}.
$$</div>

<h3 id="section-window-convex-comparison">Ordered discovery and convex comparison</h3>
<a id="tag-WR5S" data-assertion="theorem" data-title="Finite-window power sums are bounded in convex order by independent ordered-discovery contributions"></a>
<p>Consider independent bonds on a countable graph and a finite window $\Lambda=\{v_1,\ldots,v_n\}$. Fix a real $p\ge1$. For the partition $\mathscr C_\Lambda$ by full clusters, write $S_p=\sum_{A\in\mathscr C_\Lambda}|A|^p$. Assign each block to its first vertex in the chosen order:</p>
<div class="math-display">$$
Z_i=|K(v_i)\cap\Lambda|^p
\mathbf1_{\{K(v_i)\cap\{v_1,\ldots,v_{i-1}\}=\varnothing\}},
\qquad U_i=\sum_{j\le i}Z_j.
$$</div>
<p>Thus $U_n=S_p$, and $\sum_i Z_i^k=S_{kp}$ for every positive integer $k$. Each $Z_i$ takes values in $\{0,1,2^p,\ldots,n^p\}$.</p>

<p>Let $Z_1^*,\ldots,Z_n^*$ be independent variables with the respective marginal laws of $Z_1,\ldots,Z_n$. For every real-valued convex function $\varphi$ on $\mathbb R$,</p>
<div class="math-display">$$
\mathbb E\varphi(S_p)\le
\mathbb E\varphi\!\left(\sum_{i=1}^n Z_i^*\right).
$$</div>
<p>In particular, for every real $t$,</p>
<div class="math-display">$$
\log\mathbb E e^{t(S_p-\mathbb ES_p)}
\le \mathbb E\sum_{A\in\mathscr C_\Lambda}
       \bigl(e^{t|A|^p}-1-t|A|^p\bigr).
$$</div>
<p>These statements include the empty window, when all sums are zero. The independent variables depend on the order of the window; the displayed exponential bound does not.</p>

<h3 id="section-window-concentration">Concentration of observed power sums</h3>
<a id="tag-SARI" data-assertion="corollary" data-title="Gaussian lower tails and Bennett upper tails for finite-window cluster power sums"></a>
<p>Consider independent bonds on a countable graph and a finite observation window $\Lambda=\{v_1,\ldots,v_n\}$. For a real $p\ge1$, let $\mathscr C_\Lambda$ be the partition into nonempty full-cluster intersections, and put $S_p=\sum_{A\in\mathscr C_\Lambda}|A|^p$, $\mu=\mathbb ES_p$ and $v=\mathbb ES_{2p}$. Suppose $v&gt;0$, and choose a deterministic $b&gt;0$ such that $|A|^p\le b$ for every observed block almost surely; $b=n^p$ always works for a nonempty window. For every $u\ge0$,</p>
<div class="math-display">$$
\mathbb P(S_p\le\mu-u)\le\exp\!\left(-\frac{u^2}{2v}\right),
$$</div>
<div class="math-display">$$
\mathbb P(S_p\ge\mu+u)
\le\exp\!\left[-\frac{v}{b^2}
 h\!\left(\frac{bu}{v}\right)\right],
\qquad h(s)=(1+s)\log(1+s)-s.
$$</div>
<p>The simpler Bernstein bound also holds:</p>
<div class="math-display">$$
\mathbb P(S_p\ge\mu+u)
\le\exp\!\left[-\frac{u^2}{2(v+bu/3)}\right].
$$</div>
<p>Here $v=\mathbb ES_{2p}$ controls the exponential-moment bound. If $v=0$, the window is empty and $S_p=0$ deterministically; both deviation events have probability zero for $u&gt;0$.</p>

## Examples and non-examples {#section-examples}

<p><em>Singletons and one edge.</em> The empty configuration has singleton clusters. On two distinct vertices, opening their pair changes two singleton components into one component of size two; diagonal coordinates leave the simple graph unchanged.</p>
<p><em>Joining two components.</em> Suppose a five-vertex graph has open components of sizes two and three. Opening a bond between them forms one component of size five. The squared-size sum increases from $2^2+3^2=13$ to $5^2=25$: the six cross-component pairs contribute twelve new ordered connections. The average cluster size at a uniform root therefore increases by $12/5$. Meanwhile the sum of reciprocal root-cluster sizes decreases from $2(1/2)+3(1/3)=2$ to $5(1/5)=1$.</p>
<p><em>A path outside the window.</em> For an open path $x-z-y$ with $\Lambda=\{x,y\}$ and $z\notin\Lambda$, the full-cluster intersection is one block of size two, whereas the induced graph has two singleton components. The corresponding squared-size sums are four and two. This is the observation-window convention used by <a href="/articles/universal-tightness/">maximum-cluster tightness</a>.</p>
<p>On the same three-vertex path, suppose the two bonds are open independently with probabilities $r_1$ and $r_2$. The endpoints form one observed block with probability $r_1r_2$ and two singleton blocks with probability $1-r_1r_2$. The expected <a href="/tag/RU6O/">squared-size sum</a> and the expected largest observed size are therefore $2+2r_1r_2$ and $1+r_1r_2$, respectively. In the induced graph on the window these values are always $2$ and $1$.</p>
<p><em>An empty window.</em> Every root and block sum is zero, and the observed maximum is zero by convention. An empty finite graph likewise has no components.</p>
<p><em>Poisson comparison.</em> For a one-vertex window and $m=1$, the large-cluster count $N_m$ and the parameter $\lambda_m$ both equal one. A Poisson variable of mean one is zero with positive probability, so the generating-function bound in the <a href="#section-large-cluster-counts">large-cluster theorem</a> does not imply stochastic domination by that Poisson variable.</p>

## Idea of the proofs {#section-idea}

<p>The partition identities group vertices by their components, so each block contributes its size times the value assigned to one of its vertices. Under independent bonds, the edges outside a revealed cluster retain their product law. Removing that cluster decreases increasing observables, which gives the distinct-cluster and ordered-discovery comparisons used for the probabilistic bounds.</p>

## Proofs {#section-proofs}

<p><em>Idea.</em> An inclusion of configurations preserves each edge of an open path. The length-zero path accounts for the root, and a single open edge accounts for connection between distinct endpoints.</p>
:::details Proof: Open-graph monotonicity
<p>Inclusion of configurations preserves every adjacency and hence every finite open path. The length-zero path puts $x$ in its own cluster. With no open pair of distinct vertices, no path of positive length can take even its first step, so the only reachable vertex is $x$. An open pair with distinct endpoints supplies a path of length one.</p>
:::

<p><em>Idea.</em> Connectivity is an equivalence relation. Clusters are its equivalence classes, so they are equal or disjoint and cover the vertex set.</p>
:::details Proof: The cluster partition
<p>Connectivity by finite paths is an equivalence relation: the empty path gives reflexivity, reversing a path gives symmetry, and concatenation gives transitivity. Its equivalence class at $x$ is exactly $K(x)$. Equivalence classes are equal precisely when their representatives are equivalent, and otherwise are disjoint.</p>
:::

<p><em>Idea.</em> Group the vertices according to their component. A component of size $|C|$ repeats the value $f(|C|)$ exactly $|C|$ times.</p>
:::details Proof: Grouping root sums
<p>Partition the sum on the left according to the component containing $x$. On a component $C$, every summand equals $f(|C|)$, and there are $|C|$ such summands. Taking $f(n)=n$ gives the squared-size formula. Apply the same argument to the induced graph for the domain version. If $V$ is empty, both sums are empty and equal zero.</p>
:::

<p><em>Idea.</em> Intersect the component partition with the observation window. Grouping the resulting blocks gives the square sum, and comparison of each block size with the largest gives both bounds.</p>
:::details Proof: Window sums and the maximum
<p>Intersecting the full component partition with $\Lambda$ and discarding empty intersections gives a partition of $\Lambda$. Grouping the root sum by these classes proves the identity. One class has size $M_\Lambda$, so its square gives the lower bound. For the upper bound, use $|D|^2\leq M_\Lambda|D|$ and $\sum_D|D|=|\Lambda|$.</p>
:::

<p><em>Idea.</em> A coordinate of the cluster set records a connection event, which is a countable union of finite-path events. Its volume is the increasing limit of finite sums of these indicators.</p>
:::details Proof: Measurability of the cluster
<p>Membership at $y$ is a generating coordinate event of $2^V$, and its inverse image under the cluster map is the connection event $\{x\leftrightarrow y\}$. For a fixed finite vertex list, the event that consecutive vertices form an open walk is a finite intersection of coordinate cylinders, or the empty event if consecutive vertices coincide. Connection is the union over all finite lists with the specified endpoints. On a countable vertex set there are countably many such lists, so the connection event is measurable. This proves measurability of the random set.</p>
<p>For the identity, a finite cluster contributes exactly one for each of its vertices. An infinite cluster contains finite subsets of arbitrarily large size, so the supremum of finite subsums is infinite. When $V$ is countable, enumerate it by increasing finite sets. The corresponding indicator sums are measurable and increase to the extended volume. Equivalently, each volume threshold is a countable union of measurable finite-sum thresholds, proving measurability as an extended integer-valued variable.</p>
:::

<p><em>Idea.</em> Give each vertex weight equal to the reciprocal of its component size. Each component contributes one, and a finite sum can then be averaged under any probability law.</p>
:::details Proof: Reciprocal-size counting
<p>Apply the <a href="/tag/TUD2/">component grouping identity</a> with $f(n)=1/n$ for positive $n$ and any value at zero. Each component $C$ contributes $|C|/|C|=1$. The expectation identity follows by linearity of a finite sum. The configuration space is finite with its full sigma-algebra, so every real-valued function on it is measurable and bounded, hence integrable under any probability law.</p>
:::

<p><em>Idea.</em> A newly created connection crosses the inserted pair and joins its two old endpoint components. Applying this count change along the <a href="/articles/product-model/">monotone product coupling</a> gives the expectation comparison.</p>
:::details Proof: Opening one bond
<p>Consider inserting the pair $\{a,b\}$ into a fixed configuration, on an arbitrary vertex set. A connection created by this insertion has a finite simple path that uses the new pair once. Removing that pair leaves old paths to its two endpoints. Hence a new connection from $u$ to $v$ either existed already, or joins a vertex in $K_\omega(a)$ to one in $K_\omega(b)$. The two endpoint components are the only components that can merge.</p>
<p>If the endpoint components are distinct, the new bond joins them into one component and leaves every other component unchanged. If they coincide, the partition is unchanged. This proves the exact formula, including a loop or an already open pair. Adding the finitely many pairs of $\omega'\setminus\omega$ gives the configuration inequality.</p>
<p>Use the <a href="/tag/6B9V/">ordered product coupling</a> with independent uniform variables $U_e$, and declare $e$ open at profile $q$ when $U_e\leq q_e$. The configuration at $q$ is contained in that at $q'$ almost surely. Apply the deterministic inequality and take expectations; $\kappa\leq|V|$ ensures integrability.</p>
:::

<p><em>Idea.</em> Condition on the root cluster and use the independent product law on its complement. Removing that cluster decreases increasing observables of the remaining clusters; only equal-cluster terms remain in the upper covariance bound.</p>
:::details Proof: The distinct-cluster covariance bound
<p>First work on a finite graph. Write $a_x=|K(x)\cap\Lambda|$ for $x\in\Lambda$. The ordered distinct-cluster sum equals</p>
<div class="math-display">$$\sum_{x,y\in\Lambda}F(a_x)G(a_y)\mathbf1_{\{y\notin K(x)\}}.$$</div>
<p>Condition on the complete vertex set $K(x)=C$. This event is determined by edges inside $C$ and between $C$ and its complement: it requires internal connection to $x$ and closed boundary edges. Edges with both endpoints outside $C$ retain their independent product law. If $y\notin C$, its conditional cluster is therefore the cluster in the induced graph on $C^c$. Coupling with an independent full configuration by adding the omitted vertices and edges shows</p>
<div class="math-display">$$\mathbb E[G(a_y)\mid K(x)=C]\leq\mathbb E G(a_y)\qquad(y\notin C).$$</div>
<p>Only conditioning events of positive probability are used. Multiplying by the nonnegative $F(|C\cap\Lambda|)$, summing over $C$ and dropping the remaining indicator gives</p>
<div class="math-display">$$\mathbb E[F(a_x)G(a_y)\mathbf1_{\{y\notin K(x)\}}]
\leq\mathbb E F(a_x)\,\mathbb E G(a_y).$$</div>
<p>Summing over $x,y$ proves the distinct-cluster comparison. Both $T_F=\sum_{x\in\Lambda}F(a_x)$ and $T_G$ are increasing functions of the bonds, so the <a href="/articles/harris-inequality/">Harris inequality</a> gives nonnegative covariance. Separating the diagonal $A=B$ from $T_FT_G$ and applying the comparison to the other terms gives the upper bound. Taking $F(a)=a^{p-1}$ and $G(a)=a^{q-1}$ yields the power-sum assertion.</p>
<p>On a countable graph, exhaust the edges by finite sets while keeping $\Lambda$. The partition of the finite window eventually agrees with its full partition, by finite connection witnesses. All observables above are bounded by constants depending only on $|\Lambda|,F,G$, so bounded convergence passes the inequalities to the limit.</p>
:::

<p><em>Idea.</em> Count ordered root tuples in distinct large clusters. Every tuple of large blocks supplies at least $m^r$ root tuples, while the <a href="/tag/39JJ/">distinct-cluster product bound</a> controls their probabilities by products of marginals.</p>
:::details Proof: Factorial moments and large-cluster tails
<p>Count ordered $r$-tuples of observed roots that lie in distinct blocks of size at least $m$. Grouping the tuples by their blocks gives the pointwise identity</p>
<div class="math-display">$$
\sum_{(x_1,\ldots,x_r)\in\Lambda^r}
\mathbf1_{\{K_{x_i}\text{ pairwise distinct}\}}
\prod_{i=1}^r\mathbf1_{\{|K_{x_i}\cap\Lambda|\ge m\}}
=\sum_{\substack{A_1,\ldots,A_r\in\mathscr C_\Lambda\ \text{distinct}\\|A_i|\ge m\ \text{for all }i}}
\prod_{i=1}^r|A_i|
\ge m^r(N_m)_r.
$$</div>
<p>Each volume-threshold functional is increasing in the full cluster and has a Borel evaluation. Apply the <a href="/tag/39JJ/">distinct-cluster product bound</a> to every root tuple and sum. The resulting sum of products of marginal probabilities factors, giving</p>
<div class="math-display">$$
m^r\mathbb E(N_m)_r
\le\left(\sum_{x\in\Lambda}\mathbb P(|K_x\cap\Lambda|\ge m)\right)^r.
$$</div>
<p>This proves the factorial-moment bound, including the empty window; $r=0$ gives $1=1$. Since $N_m\le\lfloor|\Lambda|/m\rfloor$, the binomial expansion is finite. Thus</p>
<div class="math-display">$$
\mathbb E(1+t)^{N_m}
=\sum_{r\ge0}\frac{t^r}{r!}\mathbb E(N_m)_r
\le\sum_{r\ge0}\frac{(\lambda_m t)^r}{r!}
=e^{\lambda_m t}.
$$</div>
<p>On $N_m\ge r$, one has $(N_m)_r\ge r!$, which proves the first tail bound. Applying Markov to $(1+t)^{N_m}$ and taking $t=r/\lambda_m-1\ge0$ proves the exponential bound. The first moment handles $\lambda_m=0$. Finally, $\{M_r(\Lambda)\ge m\}=\{N_m\ge r\}$, and $r!\ge(r/e)^r$, giving the ordered-size estimates. Indeed, $\log(r!)=\sum_{j=1}^r\log j\ge\int_1^r\log x\,dx=r\log r-r+1\ge r\log r-r$.</p>
<p>This expansion of the factorial estimate is original to this wiki; proof not independently checked.</p>
:::

<p><em>Idea.</em> Assign each observed block to its first vertex. Conditioning on a later discovered block removes vertices and edges from the earlier discoveries, yielding a joint-tail comparison; nonnegative mixed differences of a convex function turn that comparison into convex order.</p>
:::details Proof: Ordered discovery and convex comparison
<p>First suppose only finitely many edges can be open. For $r&gt;0$, the event $Z_i\ge r$ is the disjoint union of events $K(v_i)=C$ for which $C$ avoids the earlier window vertices and $|C\cap\Lambda|^p\ge r$. Conditional on any such event of positive probability, the edges outside $C$ retain their independent laws. Moreover, $U_{i-1}$ is computed entirely from clusters in $C^c$.</p>
<p>Couple this exterior graph to an independent full graph by restoring the removed vertices and bonds. Restoring the vertices as isolated vertices leaves $U_{i-1}$ unchanged, since none is an earlier window vertex. Adding bonds can only increase $U_{i-1}$: merging a counted block with an uncounted block increases its observed size, and merging two counted blocks replaces $a^p+b^p$ by $(a+b)^p\ge a^p+b^p$. Hence, for every real $u$,</p>
<div class="math-display">$$
\mathbb P(U_{i-1}\ge u\mid K(v_i)=C)
\le \mathbb P(U_{i-1}\ge u).
$$</div>
<p>Summing over the possible $C$ gives</p>
<div class="math-display">$$
\mathbb P(U_{i-1}\ge u,Z_i\ge r)
\le \mathbb P(U_{i-1}\ge u)\mathbb P(Z_i\ge r).
\tag{1}
$$</div>
<p>For $r\le0$ this is equality. On a countable graph, exhaust the edge set by finite sets and set all remaining bonds to closed. For each configuration the resulting partition of $\Lambda$ eventually equals its full partition: every connected pair in the finite window has a finite open path, and finitely many such paths suffice for all pairs. Thus all the $Z_i$ and $U_i$ eventually agree with their full-graph values. Bounded convergence passes (1) to the limit, including thresholds at atoms of their laws.</p>
<p>The finite-valued comparison used in the <a href="/tag/I2YU/">fourth-moment argument</a> follows directly from (1). If $X,Y$ have ordered supports $x_0&lt;\cdots&lt;x_a$ and $y_0&lt;\cdots&lt;y_b$, the expansion of $\varphi(X+Y)$ by successive differences has two marginal terms and mixed terms with coefficients</p>
<div class="math-display">$$
\varphi(x_j+y_k)-\varphi(x_{j-1}+y_k)
-\varphi(x_j+y_{k-1})+\varphi(x_{j-1}+y_{k-1})\ge0.
$$</div>
<p>The inequality is convexity: the increment across an interval of fixed length increases when the interval is translated to the right. The corresponding mixed term is multiplied by $\mathbf1_{\{X\ge x_j,Y\ge y_k\}}$. The joint-tail bound therefore gives $\mathbb E\varphi(X+Y)\le\mathbb E\varphi(X+Y^*)$ when $Y^*$ is independent of $X$ with the law of $Y$.</p>
<p>Apply this with $X=U_{i-1}$ and $Y=Z_i$. Induction on $i$, using the convex function $x\mapsto\mathbb E\varphi(x+Z_i^*)$, replaces the remaining earlier sum by its independent counterpart. This proves the first assertion. All variables have finite support, so every expectation exists.</p>
<p>Take $\varphi(x)=e^{tx}$, which is convex for either sign of $t$. Independence and $\log a\le a-1$ for $a&gt;0$ give</p>
<div class="math-display">$$
\log\mathbb E e^{tS_p}
\le\sum_i\log\mathbb E e^{tZ_i}
\le\sum_i\mathbb E(e^{tZ_i}-1)
=\mathbb E\sum_{A\in\mathscr C_\Lambda}(e^{t|A|^p}-1).
$$</div>
<p>Subtract $t\mathbb ES_p=t\sum_i\mathbb EZ_i$ to obtain the centered bound.</p>
:::

<p><em>Idea.</em> Bound the exponential remainder in the <a href="/tag/WR5S/">ordered-discovery estimate</a> by a quadratic for a negative parameter and by a bounded-jump remainder for a positive parameter. Optimizing exponential Markov gives the Gaussian, Bennett and Bernstein estimates.</p>
:::details Proof: Concentration of observed power sums
<p>For $z\ge0$, $e^{-z}-1+z=\int_0^z(z-s)e^{-s}\,ds\le z^2/2$. Taking $z=t|A|^p$ with $t\ge0$ and applying the <a href="/tag/WR5S/">ordered-discovery exponential bound</a> gives</p>
<div class="math-display">$$
\log\mathbb E e^{-t(S_p-\mu)}\le vt^2/2.
$$</div>
<p>Exponential Markov with $t=u/v$ proves the lower-tail estimate. For $t\ge0$, $0\le y\le b$ and every integer $j\ge2$, $y^j\le y^2b^{j-2}$. Summing the nonnegative exponential series gives the first inequality below; taking $y=|A|^p$ in the ordered-discovery exponential bound gives the second:</p>
<div class="math-display">$$
e^{ty}-1-ty
\le\frac{y^2}{b^2}(e^{tb}-1-tb),
\qquad
\log\mathbb E e^{t(S_p-\mu)}
\le\frac{v}{b^2}(e^{tb}-1-tb).
$$</div>
<p>Exponential Markov with $t=b^{-1}\log(1+bu/v)$ gives the Bennett bound. For $0\le t&lt;3/b$, the factorial inequality $j!\ge2\,3^{j-2}$ holds at $j=2$ and passes from $j$ to $j+1$ by multiplication by $j+1\ge3$. Summing the resulting geometric series gives</p>
<div class="math-display">$$
\log\mathbb E e^{t(S_p-\mu)}
\le\frac{vt^2}{2(1-bt/3)}.
$$</div>
<p>Take $t=u/(v+bu/3)$ to obtain the Bernstein bound. The case $u=0$ in all three estimates is the probability bound one.</p>
<p>These expanded exponential-remainder calculations are original to this wiki; proof not independently checked.</p>
:::

## Consequences and applications {#section-consequences}

<h3 id="section-sampling">Choosing a uniform root</h3>
<p>The <a href="/tag/CY0D/">uniform-root component formula</a> gives the following sampling interpretation. Fix a configuration on a finite nonempty $V$, and choose a vertex $U$ uniformly from $V$. For each distinct component $C$,</p><div class="math-display">$$\mathbb P(K(U)=C\mid\omega)=\frac{|C|}{|V|},\qquad \mathbb E[|K(U)|\mid\omega]=\frac1{|V|}\sum_{C\in\mathcal C}|C|^2.$$</div><p>If instead a component is chosen uniformly from $\mathcal C$, its mean size is $|V|/|\mathcal C|$. The uniform-root component law is the size bias of this uniform-component law.</p>
<p><em>Idea.</em> Exactly the vertices of a component select that component. Weighting by the number of selecting vertices produces size bias.</p>
:::details Proof of the uniform-root formulas
<p>Exactly the vertices of $C$ select $C$, giving the first probability. Summing its product with $|C|$ gives the expectation. Under uniform-component sampling, the mean size is $\sum_C|C|/|\mathcal C|=|V|/|\mathcal C|$. Biasing its mass $1/|\mathcal C|$ by $|C|$ and normalizing by this mean gives $|C|/|V|$.</p>
:::
<p>For a random configuration and an independent uniform root, taking another expectation gives the <a href="/tag/XCGS/">averaged susceptibility identity</a></p><div class="math-display">$$\frac1{|V|}\sum_{x\in V}\mathbb E|K(x)|=\frac1{|V|}\mathbb E\!\left[\sum_{C\in\mathcal C}|C|^2\right].$$</div><p>Replacing the average over roots by one fixed root requires symmetry of the law.</p>

<p>For an independent uniform root $U$ on a finite nonempty $V$, the <a href="/tag/ZAIH/">component-count identity</a> gives $\mathbb E\kappa=|V|\mathbb E[1/|K(U)|]$. The <a href="/tag/TUD2/">first-power identity</a> instead gives the expected sum of squared component sizes.</p>

<h3 id="section-window-source">Expected window sums</h3>
<p>On a countable vertex set with independent bonds and a finite observation window,</p>
<div class="math-display">$$\sum_{x\in\Lambda}\mathbb E|K(x)\cap\Lambda|
=\mathbb E\sum_{D\in\mathcal C_\Lambda}|D|^2.$$</div>
<p><em>Idea.</em> Apply the deterministic partition identity to each configuration. Every sum is finite and every summand is bounded by the window size.</p>
:::details Proof of the expected window identity
<p>For $a\in\Lambda$, the equality $K(a)\cap\Lambda=K(x)\cap\Lambda$ holds exactly when $a\in K(x)$. Thus the fibre of the map $a\mapsto K(a)\cap\Lambda$ over a nonempty trace $D$ has $|D|$ elements. Grouping by these fibres gives $\sum_{x\in\Lambda}|K(x)\cap\Lambda|=\sum_D|D|^2$. The terms are measurable by the <a href="/tag/GUHT/">cluster measurability theorem</a>. Taking expectations proves the identity. Both sides are bounded by $|\Lambda|^2$, and the empty window gives zero.</p>
:::

<h3 id="section-volume-tails">Full-volume tails and the root contribution</h3>
<p>For independent bonds on countable $V$, write $N=|K_x|$. The <a href="/articles/susceptibility/">tail-sum and spatial identities</a> give</p>
<div class="math-display">$$\mathbb P_q(N=\infty)=\inf_{n\ge0}\mathbb P_q(N\ge n),\qquad
n\mathbb P_q(N\ge n)\le\chi_q(x)\quad(n\ge1),\qquad
1+\sum_{y\ne x}q_{xy}\le\chi_q(x).$$</div>
<p><em>Idea.</em> Finite volume thresholds decrease to the event of infinite volume. Each threshold contributes a lower bound on the volume, and each open neighbour contributes one vertex in addition to the root.</p>
:::details Proof of the volume-tail and degree bounds
<p>The events $\{N\ge n\}$ decrease to $\{N=\infty\}$, so continuity from above gives the infimum formula. The pointwise identity $N=\sum_{n\ge0}\mathbf1_{\{N\ge n+1\}}$ and Tonelli give the <a href="/tag/CSY8/">tail-sum identity</a>, whose first term is one. Integrating $n\mathbf1_{\{N\ge n\}}\le N$ gives the displayed Markov bound. If $\chi_q(x)$ is finite, the infimum is zero, proving <a href="/tag/INZI/">almost-sure finiteness</a>. If $\mathbb P_q(N=\infty)>0$, every positive-integer tail is at least this number, so their sum is infinite.</p>
<p>Let $D_x$ be the number of open neighbours of $x$. Every such neighbour belongs to $K_x$, and $x$ is a further vertex, so $1+D_x\le N$. The <a href="/tag/SZLN/">degree expectation identity</a> gives $\mathbb ED_x=\sum_{y\ne x}q_{xy}$ and hence the last bound. Equivalently, each open pair connects its distinct endpoints, so $q_{xy}\le\tau_q(x,y)$ for $y\ne x$; summing and retaining $\tau_q(x,x)=1$ gives the same inequality.</p>
:::
<p>The <a href="/tag/SA9P/">bounded-degree example with finite clusters and infinite susceptibility</a> illustrates the distinction between almost-sure finiteness and finite mean. For the all-open configuration on a countably infinite vertex set, the connection sum and susceptibility are both infinite.</p>

<h3 id="section-ordered-size-application">Ordered cluster sizes</h3>
<p>A uniform full-cluster tail bound $\mathbb P(|K_x|\ge m)\le A m^{-\alpha}$, with $A,\alpha>0$, gives</p>
<div class="math-display">$$\mathbb P(M_r(\Lambda)\ge m)\le\min\left\{1,\left(\frac{eA|\Lambda|}{r\,m^{1+\alpha}}\right)^r\right\}.$$</div>
<p><em>Idea.</em> An observed cluster has at most the size of its full cluster. Substitute this marginal tail bound into the large-cluster counting theorem.</p>
:::details Proof of the ordered-size consequence
<p>Since $|K_x\cap\Lambda|\le|K_x|$, the hypothesis implies $\mathbb P(|K_x\cap\Lambda|\ge m)\le A m^{-\alpha}$ for every observed root. Apply the <a href="/tag/SPLO/">ordered-size bound</a> with $f(m)=Am^{-\alpha}$ to obtain the formula.</p>
:::
<p>For the mean-field tail exponent $\alpha=1/2$, the bound has volume scale $(|\Lambda|/r)^{2/3}$.</p>

<h3 id="section-squared-mass-application">Concentration of squared mass</h3>
<p>For the observed squared mass, the <a href="/tag/SARI/">Gaussian lower-tail bound</a> reads</p>
<div class="math-display">$$\mathbb P\bigl(S_2\le(1-\varepsilon)\mathbb ES_2\bigr)
\le\exp\!\left[-\frac{\varepsilon^2(\mathbb ES_2)^2}{2\mathbb ES_4}\right]\qquad(\varepsilon\ge0).$$</div>
<p>This is the concentration theorem with $p=2$ and $u=\varepsilon\mathbb ES_2$. Along a sequence of nonempty windows with $\mathbb ES_4=o((\mathbb ES_2)^2)$, it gives an exponential bound in the ratio $(\mathbb ES_2)^2/\mathbb ES_4$ for each fixed positive relative lower deviation.</p>

## Variants and generalisations {#section-variants}

<a id="section-partition-associations"></a>
<p>The <a href="/tag/0N0J/">partition identity</a> and the deterministic part of the <a href="/tag/GUHT/">indicator-sum identity</a> hold on arbitrary vertex sets. A fixed finite open-walk event is measurable on any vertex set, and countability makes the union of these events defining connection measurable. The identities $\tau(x,x)=1$, $\tau(x,y)=\tau(y,x)$ and $0\le\tau(x,y)\le1$ also hold with outer probability on arbitrary vertex sets.</p>
<p>In a finite induced domain, the <a href="/tag/TUD2/">root-sum identity</a> uses the internal component sizes. The window formula uses full-cluster traces, as the <a href="#section-examples">three-vertex example</a> illustrates.</p>
<p>The <a href="/tag/NW8B/">expected component-count comparison</a> also holds when the two profiles are ordered only off the diagonal.</p>
<p><em>Idea.</em> Diagonal coordinates do not enter the simple graph. Erasing them makes the profiles ordered on every pair while preserving the component count.</p>
:::details Proof of the off-diagonal profile comparison
<p>Replace both diagonal profiles by zero. By <a href="/tag/LNKT/">diagonal erasure</a>, this leaves the laws of the open graphs and their component counts unchanged. The resulting profiles are ordered on every pair, so the <a href="/tag/NW8B/">product-profile comparison</a> applies.</p>
:::
<p>The <a href="/tag/WR5S/">ordered-discovery comparison</a> gives its exponential bound for both signs of the parameter. For $t\ge0$ it extends the <a href="/tag/1NYQ/">finite-graph exponential product estimate</a> to observation windows. The Bennett and Bernstein estimates require a deterministic bound on $|A|^p$; alternatively, the full exponential cluster sum can be estimated directly.</p>

## History and attribution {#section-history}

<p>The root and component formulas are finite partition identities. The distinct-cluster covariance bounds extend Hutchcroft's finite-block estimates (2022) [@hutchcroft-hierarchical-volumes-2022, Lemmas 4.6–4.7] by conditioning on an explored cluster and passing to finite observation windows in a countable graph.</p>
<p>The factorial-moment bounds for large-cluster counts are deductions from the distinct-cluster product inequality and the partition identity. The finite-window ordered-discovery comparison extends the argument used in the <a href="/tag/I2YU/">fourth-moment bound</a>; its exponential estimate and the Gaussian, Bennett and Bernstein consequences are additional deductions in this wiki.</p>

## References {#section-references}

<p>T. Hutchcroft, <em>Critical cluster volumes in hierarchical percolation</em> [@hutchcroft-hierarchical-volumes-2022].</p>
