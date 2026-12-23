# Proof: No Finite Non-Complete Chordal Graph Is Minimally $t$-Tough for $1 < t \le 2$

**Status:** `CANDIDATE_NEW` (kernel-verified in Lean 4 via `MinimallyToughChordal.lean` with 0 `sorry`, 0 warnings, and standard axioms `[propext, Classical.choice, Quot.sound]`, and constructively stress-tested via `src/verify.py` across chordal graphs with $1 < \tau(G) \le 2$; literature checked against `arXiv:2210.00383` [rev. Jul 2025] and `arXiv:2603.05100` [Mar 2026], both of which leave $t > 1$ open after Katona–Varga's $1/2 < t \le 1$).

---

## Theorem

> **Theorem 1.** Let $G = (V, E)$ be a finite, non-complete chordal graph and let $t \in \mathbb{R}$ satisfy $1 < t \le 2$. Then $G$ is **not** minimally $t$-tough.

Combining Theorem 1 with the theorem of Katona and Varga ($1/2 < t \le 1$) immediately yields:

> **Corollary 2.** No finite non-complete chordal graph is minimally $t$-tough for any $t \in (1/2, 2]$.

---

## Preliminaries

- For $S \subseteq V$, let $c(G - S)$ denote the number of connected components of $G - S$.
- $G$ is **$t$-tough** if $|S| \ge t \cdot c(G - S)$ for every vertex cut $S \subseteq V$ (i.e., whenever $c(G - S) > 1$).
- $G$ is **minimally $t$-tough** if $G$ is non-complete, has toughness $\tau(G) = t$, and for every edge $e \in E(G)$, $G - e$ is not $t$-tough.
- A graph $G$ is **chordal** if and only if it admits a **clique tree** $T$: a tree whose vertices are the maximal cliques of $G$, satisfying the *running intersection property*: for every $v \in V(G)$, the set $T_v := \{K \in V(T) : v \in K\}$ induces a connected subtree of $T$ (Gavril 1974; Blair & Peyton 1993).
- For any $v \in V(G)$, $N_G(v)$ and $N_G[v] = N_G(v) \cup \{v\}$ denote the open and closed neighborhoods of $v$ in $G$. Note that in any clique tree $T$, $N_G[v] = \bigcup_{K \in T_v} K$.

---

## Lemma 1 (Leaf-Separator Edge Isolation Lemma)

Let $G$ be a finite non-complete chordal graph with toughness $\tau(G) = t > 1$, and let $T$ be a clique tree of $G$. Let $L \in V(T)$ be a leaf of $T$ with unique neighbor $P \in V(T)$. Set
$$R_L := L \setminus P, \qquad S_L := L \cap P, \qquad r_L := |R_L| \ge 1.$$
Then $|S_L| \ge \lceil 2t \rceil \ge 3$. Moreover, if $e = vw$ is an edge with $v, w \in S_L$ ($v \neq w$) such that $G - e$ is not $t$-tough, then defining $C_0 := \{v, w\} \cup R_L$ and
$$U_{\mathrm{full}}(v, w) := \bigl\{z \in (N_G(v) \cup N_G(w)) \setminus C_0 : N_G[z] \subseteq N_G[v] \cup N_G[w]\bigr\},$$
we must have
$$|U_{\mathrm{full}}(v, w)| + r_L < t.$$

### Proof of Lemma 1

1. **Separator size:** Since $L$ and $P$ are distinct maximal cliques, $R_L = L \setminus P \neq \emptyset$ ($r_L \ge 1$) and $P \setminus L \neq \emptyset$. Because $L$ is a leaf of $T$ adjacent only to $P$, the running intersection property implies that $T_y = \{L\}$ for every $y \in R_L$, so $N_G[y] = L$ and $N_G(R_L) = S_L$. Thus deleting $S_L$ separates $R_L$ from $P \setminus L$, giving $c(G - S_L) \ge 2$. By $t$-toughness of $G$,
   $$|S_L| \ge t \cdot c(G - S_L) \ge 2t > 2 \implies |S_L| \ge \lceil 2t \rceil \ge 3.$$

2. **Witness cut $S_e$ and $k \ge 2$:** Since $G - e$ is not $t$-tough, there exists $S_e \subseteq V(G)$ such that $c((G - e) - S_e) > 1$ and $|S_e| < t \cdot c((G - e) - S_e)$. Because $G$ is $t$-tough, we must have $c((G - e) - S_e) > c(G - S_e)$. Deleting a single edge $e = vw$ increases the number of connected components by at most $1$, and only when $v, w \notin S_e$ and $e = vw$ is a bridge of $G - S_e$. Setting $k := c(G - S_e) \ge 1$, we have $c((G - e) - S_e) = k + 1$ and
   $$|S_e| < t(k + 1).$$
   Since $e = vw$ is a bridge of $G - S_e$, every common neighbor of $v$ and $w$ in $G$ lies in $S_e$ (otherwise $v - z - w$ is a path in $(G - e) - S_e$). Because $v, w \in L \cap P$, we have $(L \cup P) \setminus \{v, w\} \subseteq N_G(v) \cap N_G(w) \subseteq S_e$. Counting the three disjoint subsets $S_L \setminus \{v, w\}$, $L \setminus P$, and $P \setminus L$:
   $$|S_e| \ge (|S_L| - 2) + |L \setminus P| + |P \setminus L| \ge (|S_L| - 2) + 1 + 1 = |S_L| \ge 2t.$$
   Comparing with $|S_e| < t(k + 1)$ gives $2t < t(k + 1)$, hence $k \ge 2$.

3. **Removing $R_L$ and isolating $\{v, w\}$:** Let $C_1$ be the connected component of $G - S_e$ containing the bridge $e = vw$, and let $D_1, \dots, D_{k-1}$ be the remaining $k - 1 \ge 1$ connected components of $G - S_e$. Set $S' := S_e \setminus R_L$ (note $R_L \subseteq L \setminus \{v, w\} \subseteq S_e$). Every $y \in R_L$ has $N_G(y) = L \setminus \{y\} \subseteq S' \cup \{v, w\}$, so $y$ has no edges to $D_1 \cup \dots \cup D_{k-1}$ and is adjacent to $v, w \in C_1$. Hence $C_1 \cup R_L$ is a single connected component of $G - S'$ and $D_1, \dots, D_{k-1}$ remain unchanged, giving $c(G - S') = k \ge 2$.

   Let $C_{1v}$ and $C_{1w}$ be the two connected components of $C_1 - vw$ containing $v$ and $w$, respectively. Consider $S_v := S' \cup \{v\}$. Its size satisfies
   $$|S_v| = |S'| + 1 = |S_e| - r_L + 1 \le |S_e| < t(k + 1).$$
   If $C_{1v} \setminus \{v\} \neq \emptyset$, then in $G - S_v$:
   - $D_1, \dots, D_{k-1}$ are $k - 1$ separate components,
   - $C_{1w} \cup R_L$ is a connected component (since $w \in C_{1w}$ is adjacent to all of $R_L$, and $R_L$ has no neighbors in $C_{1v} \setminus \{v\}$ or $D_1 \cup \dots \cup D_{k-1}$), and
   - $C_{1v} \setminus \{v\}$ contributes at least one additional component (no edges to $C_{1w}$ since $vw$ is a bridge of $C_1$, and no edges to $R_L$ or $D_j$).

   Thus $c(G - S_v) \ge k + 1 > 1$ while $|S_v| < t(k + 1)$, contradicting that $G$ is $t$-tough. Therefore $C_{1v} = \{v\}$, and symmetrically $C_{1w} = \{w\}$. Consequently, $C_0 = \{v, w\} \cup R_L$ is a full connected component of $G - S'$, which implies
   $$N_G[v] \cup N_G[w] \subseteq S' \cup C_0.$$

4. **Removing $U_{\mathrm{full}}(v, w)$:** By definition, every $z \in U_{\mathrm{full}}(v, w)$ lies in $(N_G(v) \cup N_G(w)) \setminus C_0 \subseteq S'$ and satisfies $N_G[z] \subseteq N_G[v] \cup N_G[w] \subseteq S' \cup C_0$. Thus $z$ has no neighbors in $D_1 \cup \dots \cup D_{k-1}$ and is adjacent to $v$ or $w$ in $C_0$. Setting $S'' := S' \setminus U_{\mathrm{full}}(v, w) = S_e \setminus (R_L \cup U_{\mathrm{full}}(v, w))$, the components of $G - S''$ are precisely $C_0 \cup U_{\mathrm{full}}(v, w)$ and $D_1, \dots, D_{k-1}$, so $c(G - S'') = k \ge 2$. By $t$-toughness of $G$:
   $$t k \le |S''| = |S_e| - r_L - |U_{\mathrm{full}}(v, w)| < t(k + 1) - r_L - |U_{\mathrm{full}}(v, w)|,$$
   and rearranging yields $|U_{\mathrm{full}}(v, w)| + r_L < t$. $\blacksquare$

---

## Proof of Theorem 1

Suppose for contradiction that $G$ is a finite non-complete chordal graph that is minimally $t$-tough with $1 < t \le 2$.

Fix an arbitrary maximal clique $K_0$ of $G$, and among all clique trees of $G$ rooted at $K_0$, choose a clique tree $T$ minimizing the total depth $\sum_{K \in V(T)} \mathrm{depth}_T(K)$. Since $G$ is connected and non-complete, $|V(T)| \ge 2$.

### Case 1: $|V(T)| = 2$
Then $T$ consists of two maximal cliques $L_1, L_2$ joined by an edge, with $S = L_1 \cap L_2$. By Lemma 1, $|S| \ge 3$, $r_1 := |L_1 \setminus S| \ge 1$, and $r_2 := |L_2 \setminus S| \ge 1$. Pick any two distinct vertices $v, w \in S$. Every $z \in L_2 \setminus S$ satisfies $z \in N_G(v) \setminus (\{v, w\} \cup (L_1 \setminus S))$ and $N_G[z] = L_2 \subseteq N_G[v] \subseteq N_G[v] \cup N_G[w]$, so $L_2 \setminus S \subseteq U_{\mathrm{full}}(v, w)$. Lemma 1 gives
$$2 \le r_2 + r_1 \le |U_{\mathrm{full}}(v, w)| + r_1 < t \le 2,$$
a contradiction.

### Case 2: $|V(T)| \ge 3$
Let $L_1 \in V(T)$ be a leaf of $T$ of **maximum depth** ($\ge 1$), and let $P$ be the parent of $L_1$ in $T$. Because $L_1$ has maximum depth, **every child of $P$ in $T$ is a leaf of $T$**; denote the children of $P$ by $L_1, L_2, \dots, L_s$ ($s \ge 1$). Set $S_{L_1} := L_1 \cap P$ and $R_{L_1} := L_1 \setminus P$ ($r_1 := |R_{L_1}| \ge 1$). By Lemma 1, $|S_{L_1}| \ge 3$.

**Claim:** There exists a vertex $u_1 \in S_{L_1}$ such that $T_{u_1} \subseteq \{P, L_1, \dots, L_s\}$.

*Proof of Claim:*
- If $P = K_0$ (the root), then $V(T) = \{P, L_1, \dots, L_s\}$ already, so any $u_1 \in S_{L_1}$ satisfies the claim.
- If $P \neq K_0$, let $P_2$ be the parent of $P$ in $T$. We claim that $L_1 \cap P \not\subseteq P \cap P_2$. Indeed, if $L_1 \cap P \subseteq P \cap P_2$, let $T'$ be obtained from $T$ by deleting the edge $L_1 P$ and adding the edge $L_1 P_2$. For every vertex $a \in V(G)$:
  - if $a \notin L_1$, then $T'_a = T_a$ is connected;
  - if $a \in L_1 \setminus P$, then $T'_a = T_a = \{L_1\}$ is connected;
  - if $a \in L_1 \cap P$, then $a \in P \cap P_2$, so $P_2 \in T_a \setminus \{L_1\}$; removing $L_1 P$ leaves $T_a \setminus \{L_1\}$ connected and containing $P_2$, and adding $L_1 P_2$ reconnects $L_1$ to $P_2$, so $T'_a$ is connected.
  Thus $T'$ is a valid clique tree of $G$ rooted at $K_0$ with $\mathrm{depth}_{T'}(L_1) = \mathrm{depth}_T(L_1) - 1$ and all other depths unchanged, contradicting the minimality of $\sum_K \mathrm{depth}_T(K)$.

  Hence we may pick $u_1 \in (L_1 \cap P) \setminus P_2$. By the running intersection property, $T_{u_1}$ is a connected subtree of $T$ containing $P$ and avoiding $P_2$, so $T_{u_1} \subseteq \{P, L_1, \dots, L_s\}$. $\square$

Now consider two subcases for $u_1$:

- **Subcase 2a:** $u_1 \in L_i$ for some child leaf $L_i$ ($i \in \{2, \dots, s\}$) of $P$.
  Pick any $v \in S_{L_1} \setminus \{u_1\}$ (possible since $|S_{L_1}| \ge 3$), and consider the edge $e = u_1 v$ inside $S_{L_1}$. Let $R_{L_i} := L_i \setminus P$ ($r_i := |R_{L_i}| \ge 1$).
  - Because the path between $L_1$ and $L_i$ in $T$ passes through $P$, $L_1 \cap L_i \subseteq P$, so $R_{L_i}$ is disjoint from $C_0 = \{u_1, v\} \cup R_{L_1}$.
  - Since $u_1 \in L_i$, every $z \in R_{L_i}$ is adjacent to $u_1$.
  - Since $L_i$ is a leaf of $T$ adjacent only to $P$, every $z \in R_{L_i}$ satisfies $T_z = \{L_i\}$, so $N_G[z] = L_i \subseteq N_G[u_1] \subseteq N_G[u_1] \cup N_G[v]$.
  Therefore $R_{L_i} \subseteq U_{\mathrm{full}}(u_1, v)$. By Lemma 1,
  $$2 \le r_i + r_1 \le |U_{\mathrm{full}}(u_1, v)| + r_1 < t \le 2,$$
  a contradiction.

- **Subcase 2b:** $u_1 \notin L_i$ for all $i \in \{2, \dots, s\}$.
  Then $T_{u_1} = \{L_1, P\}$, so $N_G[u_1] = L_1 \cup P$. Since $|S_{L_1}| \ge 3$, pick two distinct vertices $v, w \in S_{L_1} \setminus \{u_1\}$, and consider the edge $e = vw$ inside $S_{L_1}$.
  - Clearly $u_1 \in S_{L_1} \setminus \{v, w\} \subseteq N_G(v) \setminus C_0$ (where $C_0 = \{v, w\} \cup R_{L_1}$).
  - Since $v \in L_1 \cap P$, we have $N_G[u_1] = L_1 \cup P \subseteq N_G[v] \subseteq N_G[v] \cup N_G[w]$.
  Therefore $u_1 \in U_{\mathrm{full}}(v, w)$. By Lemma 1,
  $$2 \le 1 + r_1 \le |U_{\mathrm{full}}(v, w)| + r_1 < t \le 2,$$
  a contradiction.

In all cases we reach a contradiction. Thus $G$ is not minimally $t$-tough. $\blacksquare$

---

## Sharpness of the Local Bound at $t = 5/2$

- **Why chordality is essential ($G_8$):** Let $G_8$ consist of two disjoint $K_4$'s $\{0,1,2,3\}$ and $\{4,5,6,7\}$ joined by the $3$-matching $\{14, 25, 36\}$. Then $G_8$ is non-chordal, minimally $3/2$-tough, and vertex $0$ is simplicial of degree $3$, yet **all three edges** of $N(0) = \{1,2,3\}$ are critical.
- **Why the local Subcase 2b threshold stops sharply at $t = 2$ ($G_{10}$):** Let $G_{10}$ be the $10$-vertex chordal graph with maximal cliques $L_1 = \{x_1, u_1, p_1, p_2, p_3, p_4\}$, $P = \{u_1, p_1, p_2, p_3, p_4, p_5\}$, $P_2 = \{p_1, p_2, p_3, p_4, p_5, q_1, q_2\}$, and $Q = \{z, p_3, p_4, p_5, q_1, q_2\}$. Then $\tau(G_{10}) = 5/2$, $T$ is the path $L_1 - P - P_2 - Q$ (reduced), $u_1 \in (L_1 \cap P) \setminus P_2$ is in Subcase 2b, and the Subcase 2b edge $e = p_1 p_2$ IS critical (witness $S_e = \{x_1, u_1, p_3, p_4, p_5, q_1, q_2\}$, $|S_e| = 7$, $c((G_{10} - e) - S_e) = 3$, $7/3 < 5/2$). (Of course $G_{10}$ is still not minimally $5/2$-tough because e.g. $p_3 p_4$ is redundant.)
