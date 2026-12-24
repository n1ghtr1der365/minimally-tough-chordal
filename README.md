# Minimally Tough Chordal Graphs (`arXiv:2603.05100`)

**Status:** `CANDIDATE_NEW` — **Proved & Palomar-verified (`PALOMAR-2026-12-24-000048`, trust level `high`) for all $1 < t \le 2$** (extending Katona–Varga's $1/2 < t \le 1$ to **$1/2 < t \le 2$**; submitted to `google-deepmind/formal-conjectures` via PR `#11730`; full $t > 2$ remains open).

## Problem Statement

From [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/280e5a8/FormalConjectures/Arxiv/2603.05100/MinimallyToughChordal.lean) (`Arxiv.«2603.05100».no_minimally_tough_chordal_above_one`):

> No finite non-complete chordal graph is minimally $t$-tough for any $t > 1$.

References:
- C. Dallard, B. Fernández, G. Y. Katona, M. Milanič, K. Varga, *On minimally tough chordal graphs*, [arXiv:2210.00383](https://arxiv.org/abs/2210.00383) (rev. Jul 2025; Conjecture 1.2; proves split, strongly chordal, and universal-vertex cases; cites Katona–Varga for $1/2 < t \le 1$).
- J. P. Gollin, M. Milanič, L. Ogrin, *Minimal toughness in subclasses of weakly chordal graphs*, [arXiv:2603.05100](https://arxiv.org/abs/2603.05100) (Mar 2026).

## Main Result (`CANDIDATE_NEW`)

> **Theorem 1 ([`PROOF.md`](PROOF.md)):** No finite non-complete chordal graph is minimally $t$-tough for any $1 < t \le 2$.
>
> **Corollary 2:** Together with Katona–Varga ($1/2 < t \le 1$), no finite non-complete chordal graph is minimally $t$-tough for any $t \in (1/2, 2]$.

### Proof Idea & Sharpness
1. **Leaf-Separator Edge Isolation Lemma (Lemma 1):** For any leaf clique $L = R_L \sqcup S_L$ of a clique tree $T$ and any critical edge $e = vw$ inside $S_L$, $C_0 = \{v, w\} \cup R_L$ is a full component of $G - S'$ ($S' = S_e \setminus R_L$, $c(G - S') \ge 2$), forcing $|U_{\mathrm{full}}(v, w)| + |R_L| < t$, where $U_{\mathrm{full}}(v, w) = \{z \in (N_G(v) \cup N_G(w)) \setminus C_0 : N_G[z] \subseteq N_G[v] \cup N_G[w]\}$.
2. **Minimum-Depth Rooted Clique Tree:** Choosing a clique tree $T$ rooted at $K_0$ minimizing $\sum_K \mathrm{depth}_T(K)$ and taking a deepest leaf $L_1$ (with parent $P$, grandparent $P_2$) guarantees a vertex $u_1 \in (L_1 \cap P) \setminus P_2$ with $T_{u_1} \subseteq \{P, L_1, \dots, L_s\}$. Either $u_1$ lies in another child leaf $L_i$ (putting $R_{L_i} \subseteq U_{\mathrm{full}}(u_1, v)$) or $T_{u_1} = \{L_1, P\}$ (putting $u_1 \in U_{\mathrm{full}}(v, w)$). Both cases yield $|U_{\mathrm{full}}| + r_1 \ge 2 \ge t$, contradicting Lemma 1 for all $1 < t \le 2$.
3. **Sharpness:**
   - $G_8$ (non-chordal, $\tau = 3/2$) has a simplicial vertex $0$ with all 3 edges of $N(0)$ critical (chordality is essential).
   - $G_{10}$ (chordal, $\tau = 5/2$) has a critical Subcase 2b edge $(p_1, p_2)$ (proving $t \le 2$ is the exact sharp threshold of the local lemma).

## Verification

### 1. Lean 4 Kernel Verification (0 `sorry`, 0 warnings, standard axioms)

The theorem `Arxiv2603_05100.no_minimally_tough_chordal_above_one.variants.le_two` is formalized and kernel-checked in Lean 4 (`v4.35.0-rc2` + Mathlib):
- [`Challenge.lean`](Challenge.lean): Verbatim upstream definitions (`SimpleGraph.IsChordal`, `Mathoverflow210811.{numComponents, IsTough, HasToughness, IsMinimallyTough}`) and advertised theorem signature.
- [`MinimallyToughChordal.lean`](MinimallyToughChordal.lean): Self-contained proof (Dirac's chordal full-component lemma, the all-$t>1$ Leaf-Separator Edge Isolation Lemma, and the minimal non-clique component dichotomy for $1 < t \le 2$).
- [`Solution.lean`](Solution.lean): Re-exports `MinimallyToughChordal` with the exact declaration matching `Challenge.lean`.
- Verified axioms: `[propext, Classical.choice, Quot.sound]` only.

```bash
lake exe cache get
lake build MinimallyToughChordal Solution Challenge
```

### 2. Standalone Empirical Verifier

Run the standalone zero-dependency verifier (checks sharpness examples $G_8, G_{10}$, constructively tests Theorem 1 on 750 chordal graphs with $1 < \tau(G) \le 2$, and runs planted-bug negative self-tests):

```bash
python src/verify.py
```

## Pre-Flight & Literature Check Scope (2026-12-23)
- **Upstream `formal-conjectures` (`origin/main @ 280e5a8`):** Open, only creation PR `#9873` (merged 2026-12-19).
- **GitHub / Palomar:** 0 external repos/code hits; 0 Palomar entries.
- **arXiv:** Checked `arXiv:2210.00383` (rev. Jul 2025) and `arXiv:2603.05100` (Mar 2026); both leave all $t > 1$ open. Kept at `CANDIDATE_NEW` pending full-PDF audit of any unindexed 2025–2026 toughness preprints.
