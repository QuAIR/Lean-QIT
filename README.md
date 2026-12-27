<h1 align="center"><a href="https://quairkit.com/Lean-QIT/"><img width="100%" src="https://quairkit.com/Lean-QIT/decor/lean-qit.svg" alt="Lean-QIT - Quantum Information Theory"></a></h1>
<p align="center"><a href="https://github.com/QuAIR/Lean-QIT/actions/workflows/ci.yml"><img height="17" alt="Build" src="https://img.shields.io/github/actions/workflow/status/QuAIR/Lean-QIT/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="lean-toolchain"><img height="17" alt="Lean 4.37.1" src="https://img.shields.io/badge/Lean-4.37.1-315B88.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/2607.09632"><img height="17" alt="arXiv 2607.09632" src="https://img.shields.io/badge/arXiv-2607.09632-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img height="17" alt="Apache 2.0 license" src="https://img.shields.io/badge/Apache-2.0-58717e.svg?style=flat-square"></a></p>
<p align="center"><a href="https://quairkit.com/Lean-QIT/"><strong>Catalog</strong></a> &middot; <a href="#quick-start">Quick start</a> &middot; <a href="#explore-the-library">Library</a> &middot; <a href="#cite-lean-qit">Cite</a></p>

**Lean-QIT** formalizes finite-dimensional quantum information theory in [Lean 4](https://lean-lang.org/) using [mathlib](https://github.com/leanprover-community/mathlib4). The catalog pairs mathematical statements with their Lean proofs. You can [trace a proof](https://quairkit.com/Lean-QIT/?view=dag) or import a theorem into your own project.

## Two classical bits for one qubit
[Teleportation](QIT/Protocols/Teleportation.lean) uses a shared Bell pair and two classical bits to transmit a qubit. Can we lower the cost per qubit by sending many at once if the error tends to zero as the block grows?

**Two bits are still optimal.** The [quantum reverse Shannon theorem](https://quairkit.com/Lean-QIT/theorems/quantum-reverse-shannon-theorem/) gives the minimum classical communication rate for simulating a channel with shared entanglement and vanishing diamond-norm error. For the identity channel in dimension $d$, this is $2\log_2 d$ bits per use. For a qubit, `IsLeast` says that 2 is [achievable](QIT/Protocols/ReverseShannon/Rate/Attainment.lean) and no smaller rate is.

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
lake update QIT && lake exe cache get
lake build QIT && lake env lean Example.lean
```

The unreleased `main` branch uses Lean and mathlib `v4.37.1`. [See the changelog](CHANGELOG.md).

## Explore the library
[Core](QIT/Core.lean) uses finite types to label basis vectors. A `State A` carries a density matrix and proofs of positivity and unit trace. A `Channel A B` is a completely positive, trace-preserving map. Applying a channel `N` to `rho : State A` gives `N.applyState rho : State B`.

Use [`import QIT`](QIT.lean) for the full library or import a topic such as `QIT.Channels`. The modules below share the finite types from [Init](QIT/Init.lean) and the matrix and tensor tools in [Util](QIT/Util.lean).

| Topic | Where to start |
| --- | --- |
| States and observations | Purify and compare states in [States](QIT/States.lean), represent ensembles as classical-quantum states in [Classical](QIT/Classical.lean) and model POVMs and instruments in [Measurements](QIT/Measurements.lean). |
| Channels and networks | Use Stinespring dilations and the diamond norm in [Channels](QIT/Channels.lean). Model transformations of channels and networks with memory using superchannels, combs and testers in [HigherOrder](QIT/HigherOrder.lean). |
| Entropy and discrimination | Find von Neumann entropy, mutual information and divergences in [Information](QIT/Information.lean). Relate divergences to binary testing errors in [HypothesisTesting](QIT/HypothesisTesting.lean). |
| One use and many copies | Start with smooth entropies and decoupling in [OneShot](QIT/OneShot.lean). Use typicality and equipartition in [Asymptotic](QIT/Asymptotic.lean) or exploit permutation invariance with de Finetti reductions in [Symmetry](QIT/Symmetry.lean). |
| Communication | Study compression and channel capacities in [Coding](QIT/Coding.lean). Follow teleportation, state merging, state splitting and channel simulation in [Protocols](QIT/Protocols.lean). |
| Quantum correlations | Study separability, partial transpose and majorization in [Entanglement](QIT/Entanglement.lean). Explore Bell inequalities and self-testing in [Nonlocality](QIT/Nonlocality.lean). |
| Secret keys | Find randomness extraction bounds, security definitions for key distillation and a model of BB84 in [Security](QIT/Security.lean). |

**Open assumptions in quantum capacity.** [Fully quantum blowing-up](QIT/Coding/Quantum/BlowingUp.lean) assumes one-shot achievability. [Polynomial projector approximation](QIT/Coding/Quantum/PolyApprox.lean) assumes a scalar NOR approximation. The [exponential strong converse](QIT/Coding/Quantum/StrongConverse/Final.lean) requires both, with achievability at every positive blocklength, plus a weak converse. These hypotheses and the Lloyd-Shor-Devetak capacity formula remain open in Lean-QIT.

## Cite Lean-QIT
[Software citation](CITATION.cff) &middot; [Paper](https://arxiv.org/abs/2607.09632) ([BibTeX](https://arxiv.org/bibtex/2607.09632)) &middot; [References](REFERENCES.json) &middot; [Apache 2.0 license](LICENSE)
