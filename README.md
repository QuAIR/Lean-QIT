<h1 align="center"><a href="https://quairkit.com/Lean-QIT/"><img width="100%" src="https://raw.githubusercontent.com/QuAIR/Lean-QIT/gh-pages/decor/lean-qit.svg" alt="Lean-QIT - Quantum Information Theory"></a></h1>
<p align="center"><a href="https://github.com/QuAIR/Lean-QIT/actions/workflows/ci.yml"><img height="19" alt="Build" src="https://img.shields.io/github/actions/workflow/status/QuAIR/Lean-QIT/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="lean-toolchain"><img height="19" alt="Lean 4.37.1" src="https://img.shields.io/badge/Lean-4.37.1-315B88.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/2607.09632"><img height="19" alt="arXiv 2607.09632" src="https://img.shields.io/badge/arXiv-2607.09632-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img height="19" alt="Apache 2.0 license" src="https://img.shields.io/badge/Apache-2.0-58717e.svg?style=flat-square"></a></p>
<p align="center"><a href="https://quairkit.com/Lean-QIT/"><strong>Theorem catalog</strong></a> &middot; <a href="#quick-start">Quick start</a> &middot; <a href="#explore-the-library">Library</a> &middot; <a href="#cite-lean-qit">Cite</a></p>

**Lean-QIT** formalizes finite-dimensional quantum information theory in [Lean 4](https://lean-lang.org/) using [mathlib](https://github.com/leanprover-community/mathlib4). The catalog pairs mathematical statements with their Lean proofs. You can [trace a proof](https://quairkit.com/Lean-QIT/?view=dag) or import a theorem into your own project.

## Two classical bits for one qubit
[Teleportation](QIT/Protocols/Teleportation.lean) uses a shared Bell pair and two classical bits to transmit a qubit. Can we lower the cost per qubit by sending many at once if the error tends to zero as the block grows?

**Two bits are still optimal.** The [quantum reverse Shannon theorem](https://quairkit.com/Lean-QIT/theorems/quantum-reverse-shannon-theorem/) gives the minimum rate of forward classical communication needed to simulate a channel with shared entanglement and vanishing diamond-norm error. For the identity channel in dimension $d$, the rate in bits per use is

$$C_{\mathrm{QRST}}(\mathrm{id}_d) = 2\log_2 d.$$

For a qubit, $d=2$. Here `IsLeast` says that 2 belongs to the [set of achievable rates](QIT/Protocols/ReverseShannon/Rate/Attainment.lean) and that no smaller rate does.

```lean
import QIT
open QIT ReverseShannonCapacity

example : IsLeast
    (ReverseShannonRate.classicalCosts (Channel.idChannel (Fin 2))) 2 := by
  have h := classical_isLeast (Channel.idChannel (Fin 2))
  rw [cost_eq_information, idChannel_entaInformation] at h
  norm_num [log2_two] at h
  exact h
```

[Read the general proof](QIT/Protocols/ReverseShannon/Direct.lean) &middot; [Trace its dependencies](https://quairkit.com/Lean-QIT/?view=dag&focus=quantum-reverse-shannon-theorem)

## Quick start
To use `v0.3.0` with Lean and mathlib `v4.37.1`, add this dependency to your `lakefile.toml`.
```toml
[[require]]
name = "QIT"
git = "https://github.com/QuAIR/Lean-QIT.git"
rev = "v0.3.0"
```

Save the proof above as `Example.lean` in the project root. Run these commands to check it.
```sh
lake update QIT
lake exe cache get
lake build QIT
lake env lean Example.lean
```

The unreleased `main` branch uses Lean and mathlib `v4.37.1`. [See the changelog](CHANGELOG.md).

## Explore the library
Use [`import QIT`](QIT.lean) for the full library or import a specific module such as `QIT.Channels`.

- **Model a quantum system** with [states](QIT/States.lean), [channels](QIT/Channels.lean) and [measurements](QIT/Measurements.lean). Use [higher-order maps](QIT/HigherOrder.lean) to transform channels or describe networks with memory.
- **Distinguish two states** with [hypothesis tests](QIT/HypothesisTesting.lean). Bound the error using [information measures](QIT/Information.lean) and [one-shot methods](QIT/OneShot.lean).
- **Analyze communication rates** with [coding theorems](QIT/Coding.lean), [state transfer and channel simulation protocols](QIT/Protocols.lean) and [asymptotic estimates](QIT/Asymptotic.lean).
- **Study shared resources** through [entanglement](QIT/Entanglement.lean), [Bell inequalities](QIT/Nonlocality.lean) and [quantum key distribution](QIT/Security.lean).

**Open assumptions in quantum capacity.** [Fully quantum blowing-up](QIT/Coding/Quantum/BlowingUp.lean) assumes one-shot achievability. [Polynomial projector approximation](QIT/Coding/Quantum/PolyApprox.lean) assumes a scalar NOR approximation. The [exponential strong converse](QIT/Coding/Quantum/StrongConverse/Final.lean) requires both, with achievability at every positive blocklength, plus a weak converse. These hypotheses and the Lloyd-Shor-Devetak capacity formula remain open in Lean-QIT.

## Cite Lean-QIT
[Software citation](CITATION.cff) &middot; [Paper](https://arxiv.org/abs/2607.09632) ([BibTeX](https://arxiv.org/bibtex/2607.09632)) &middot; [References](REFERENCES.json) &middot; [Apache 2.0 license](LICENSE)
