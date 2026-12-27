/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Information.Entropy.Log2Lemmas
public import QIT.Protocols.ReverseShannon.Basic
public import QIT.Protocols.ReverseShannon.Rate.Diagonal

/-!
# Attaining the limiting rate with varying registers

The optimizer for each block can choose its own transcript, local workspaces and shared resource.
The diagonal argument selects entire circuits, so the concrete registers and their instances
are selected at the same stage as the error and communication bounds.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonRate

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A physical one-shot simulation with a trivial auxiliary quantum wire. -/
structure ClassicalSimulation (N : Channel a b) where
  x : Type
  tA : Type
  tB : Type
  ea : Type
  eb : Type
  pa : Type
  pb : Type
  [fx : Fintype x]
  [ftA : Fintype tA]
  [dtA : DecidableEq tA]
  [ftB : Fintype tB]
  [dtB : DecidableEq tB]
  [fea : Fintype ea]
  [dea : DecidableEq ea]
  [feb : Fintype eb]
  [deb : DecidableEq eb]
  [fpa : Fintype pa]
  [dpa : DecidableEq pa]
  [npa : Nonempty pa]
  [fpb : Fintype pb]
  [dpb : DecidableEq pb]
  protocol : ReverseShannonOneShotProtocol N x PUnit.{1} tA tB ea eb pa pb

attribute [instance] ClassicalSimulation.fx ClassicalSimulation.ftA ClassicalSimulation.dtA
  ClassicalSimulation.ftB ClassicalSimulation.dtB ClassicalSimulation.fea ClassicalSimulation.dea
  ClassicalSimulation.feb ClassicalSimulation.deb ClassicalSimulation.fpa ClassicalSimulation.dpa
  ClassicalSimulation.npa ClassicalSimulation.fpb ClassicalSimulation.dpb

variable [Nonempty a] {N : Channel a b}

/-- Actual classical costs of vanishing-error simulations. Each block uses only
a classical transcript and the one-point quantum register. The same sequence
determines both the full diamond error and the normalized transcript cost. -/
def classicalCosts (N : Channel a b) : Set EReal :=
  {c | ∃ W : (n : ℕ) → ClassicalSimulation (N.tensorPower n),
    Tendsto (fun n ↦ (W n).protocol.diamondError) atTop (𝓝 0) ∧
    limsup (fun n ↦ (((W n).protocol.classicalCommunicationCost / (n : ℝ) : ℝ) :
      EReal)) atTop = c}

/-- A purely classical sequence is also admissible when a vanishing auxiliary
quantum rate is allowed. -/
theorem achievable_of_classicalCost_le {c r : EReal}
    (hc : c ∈ classicalCosts N) (hcost : c ≤ r) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} r := by
  obtain ⟨W, herr, rfl⟩ := hc
  refine ⟨fun n ↦ (W n).x, fun n ↦ (W n).fx,
    fun _ ↦ PUnit, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun n ↦ (W n).tA, fun n ↦ (W n).ftA, fun n ↦ (W n).dtA,
    fun n ↦ (W n).tB, fun n ↦ (W n).ftB, fun n ↦ (W n).dtB,
    fun n ↦ (W n).ea, fun n ↦ (W n).fea, fun n ↦ (W n).dea,
    fun n ↦ (W n).eb, fun n ↦ (W n).feb, fun n ↦ (W n).deb,
    fun n ↦ (W n).pa, fun n ↦ (W n).fpa, fun n ↦ (W n).dpa, fun n ↦ (W n).npa,
    fun n ↦ (W n).pb, fun n ↦ (W n).fpb, fun n ↦ (W n).dpb,
    ⟨fun n ↦ (W n).protocol, herr⟩, ?_, ?_⟩
  · unfold ReverseShannonSimulationSequence.classicalCommunicationLimsup
    apply le_trans _ hcost
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [ReverseShannonSimulationSequence.classicalCommunicationCostAt,
      ite_eq_right hn.ne', ReverseShannonOneShotProtocol.classicalCommunicationCost, le_refl]
  · simp [ReverseShannonSimulationSequence.quantumCommunicationLimsup,
      ReverseShannonSimulationSequence.quantumCommunicationCostAt, log2_one, limsup_const]

/-- Realize an asymptotic bound by the actual dependent family of one-shot circuits. -/
theorem achievable_of_classicalSimulations (W : (n : ℕ) → ClassicalSimulation (N.tensorPower n))
    {C : ℝ} (herr : Tendsto (fun n ↦ (W n).protocol.diamondError) atTop (𝓝 0))
    (hcost : limsup (fun n ↦ (((W n).protocol.classicalCommunicationCost / (n : ℝ) : ℝ) :
      EReal)) atTop ≤ C) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} C :=
  achievable_of_classicalCost_le ⟨W, herr, rfl⟩ hcost

/-- Uniform bounds for each positive tolerance yield *one* vanishing-error sequence.
The prefix circuit is used only below the first admissible threshold. -/
theorem classicalCost_of_eventually_simulable {C : ℝ}
    (initial : (n : ℕ) → ClassicalSimulation (N.tensorPower n))
    (h : ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ᶠ n : ℕ in atTop,
      ∃ W : ClassicalSimulation (N.tensorPower n),
        W.protocol.diamondError ≤ β ∧
        W.protocol.classicalCommunicationCost / (n : ℝ) ≤ C + β) :
    ∃ c ∈ classicalCosts N, c ≤ (C : EReal) := by
  classical
  let tol : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have ht : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := fun j ↦ eventually_atTop.1 (h (tol j) (by unfold tol; positivity)
    (by unfold tol; rw [div_le_iff₀ (by positivity)]; simp))
  choose M hM using hs
  let ε := fun n ↦ tol (diagStage M n)
  have hε : Tendsto ε atTop (𝓝 0) := ht.comp (tendsto_diagStage_atTop M)
  have hex : ∀ n, ∃ W : ClassicalSimulation (N.tensorPower n), M (diagStage M n) ≤ n →
      W.protocol.diamondError ≤ ε n ∧
      W.protocol.classicalCommunicationCost / (n : ℝ) ≤ C + ε n := by
    intro n
    by_cases hn : M (diagStage M n) ≤ n
    · obtain ⟨W, hW⟩ := hM _ n hn
      exact ⟨W, fun _ ↦ hW⟩
    · exact ⟨initial n, fun hle ↦ (hn hle).elim⟩
  choose W hW using hex
  have hbounds := (eventually_diagStage_admissible M).mono hW
  refine ⟨_, ⟨W, ?_, rfl⟩, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
      (Eventually.of_forall fun n ↦ (W n).protocol.diamondError_nonneg)
      (hbounds.mono fun _ hn ↦ hn.1)
  · have ht' : Tendsto (fun n ↦ ((C + ε n : ℝ) : EReal)) atTop (𝓝 (C : EReal)) :=
      EReal.tendsto_coe.mpr (by simpa using hε.const_add C)
    rw [← ht'.limsup_eq]
    exact limsup_le_limsup (hbounds.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.2)

/-- The diagonal classical sequence also achieves the rate in the model
with a vanishing auxiliary quantum rate. -/
theorem achievable_of_eventually_simulable {C : ℝ}
    (initial : (n : ℕ) → ClassicalSimulation (N.tensorPower n))
    (h : ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ᶠ n : ℕ in atTop,
      ∃ W : ClassicalSimulation (N.tensorPower n),
        W.protocol.diamondError ≤ β ∧
        W.protocol.classicalCommunicationCost / (n : ℝ) ≤ C + β) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} C := by
  obtain ⟨_, hc, hle⟩ := classicalCost_of_eventually_simulable initial h
  exact achievable_of_classicalCost_le hc hle

end

end QIT.ReverseShannonRate
