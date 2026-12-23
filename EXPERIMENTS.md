# Experiments Log — Minimally Tough Chordal Graphs (`arXiv:2603.05100`)

## 2026-12-21 — Initialization, Analytical Triage & Counterexample Probe

### 1. Analytical Lemmas
- **Simplicial Edge Isolation Lemma:** If $G$ is non-complete, chordal, minimally $t$-tough ($t > 1$), $u$ is simplicial, and $xy \subseteq N(u)$ has critical cutset $S$ in $G - xy$, then:
  - $u \in S$ and $N(u) \setminus \{x, y\} \subseteq S$.
  - Swapping $S_x = (S \setminus \{u\}) \cup \{x\}$ proves $|C_x| = 1$; symmetrically $|C_y| = 1$. Hence $N_G(x) \subseteq S \cup \{y\}$ and $N_G(y) \subseteq S \cup \{x\}$.
  - $c(G - S) \ge 2$ (otherwise $V(G) = S \cup \{x, y\}$ forces $|S| \ge |N(u)| \ge 2t$, contradiction).
  - Splitting $S = T \cup U$ (where $U$ has no neighbors in $C_3 \cup \dots \cup C_{k+1}$) gives $|T| \ge t k \implies |U| < t$.
- **Consequence (Domination Corollary):** $|\{w \in N(u) \setminus \{x, y\} : N(w) \subseteq N[x] \cup N[y]\}| < t - 1$. Immediately rules out all strongly chordal graphs (via a simple vertex) and all split graphs (via $(t+1)b_1 < 2t + 2 \implies b_1 \le 1$).
- **Obstruction to naive generalization:** The split graph $(K_9, I_6)$ (incidence graph of $K_{3,3}$) has $t = 3/2 > 1$ and violates 2-domination at every simplicial vertex (it fails minimal toughness only because $b_1 = 3 > 1$ puts $u, u_1', u_2' \in U$).

### 2. Computational Probe (`src/search_chordal.py`)
- 451 random PEO chordal graphs ($n = 6 \dots 11$, $t > 1$) + 285 clique-tree chordal graphs ($n = 8 \dots 12$, $t > 1$): **0 counterexamples**.
- Across 555 chordal graphs ($t > 1$): 8,525 separator edges inside $M(u) \subseteq N(u)$, 56 critical (33 true twins, 23 non-twins), **0** simplicial vertices had all edges of $M(u)$ or $N(u)$ critical.


## 2026-12-23 — Breakthrough: Complete Proof for All $1 < t \le 2$ (`CANDIDATE_NEW`)

### 1. Proof of Theorem 1 ($1 < t \le 2$)
- Strengthened the useless-set bound from $S_L$-only $U(v,w)$ to the **full** useless set $U_{\mathrm{full}}(v, w) = \{z \in (N_G(v) \cup N_G(w)) \setminus C_0 : N_G[z] \subseteq N_G[v] \cup N_G[w]\}$ (necessary because the 10-vertex split graph $S_{10}$ with $\tau = 3/2$ has $U(v, w) = \emptyset$ yet $|U_{\mathrm{full}}(v, w)| \ge 2$).
- Combined Lemma 1 with a **minimum-depth rooted clique tree** $T$: re-attaching any leaf $L$ with $L \cap P \subseteq P \cap P_2$ to $P_2$ strictly decreases $\sum \mathrm{depth}_T$ while preserving the running intersection property. At a deepest leaf $L_1$, this guarantees $u_1 \in (L_1 \cap P) \setminus P_2$ with $T_{u_1} \subseteq \{P, L_1, \dots, L_s\}$, forcing $|U_{\mathrm{full}}| + r_1 \ge 2$ in both Subcase 2a ($u_1 \in L_i$ for another leaf) and Subcase 2b ($T_{u_1} = \{L_1, P\}$), contradicting Lemma 1 for all $1 < t \le 2$.
- Full proof written in `PROOF.md`.

### 2. Independent Verification & Sharpness Examples
- Node.js constructive stress test: **3,044 / 3,044** chordal graphs with $1 < \tau(G) \le 2$ passed (`m=2`: 216, `2a`: 539, `2b`: 2,289), **0 failures**.
- Standalone zero-dependency Python verifier (`python src/verify.py`):
  - **750 / 750** chordal graphs with $1 < \tau(G) \le 2$ passed (`m=2`: 55, `2a`: 130, `2b`: 565).
  - Verified $G_8$ (non-chordal, $\tau = 3/2$, all 3 edges in $N(0)$ critical — chordality essential).
  - Verified $G_{10}$ (chordal, $\tau = 5/2$, Subcase 2b edge $(p_1, p_2)$ critical — $t \le 2$ is the exact sharp threshold of the local lemma).
  - Planted-bug negative self-test passed.
