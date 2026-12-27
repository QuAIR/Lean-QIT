/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.ReverseShannon.InputTeleportation
public import QIT.Protocols.ReverseShannon.Rate.Diagonal

/-!
# Attainment of the operational reverse Shannon cost

The feasible rate set in [BertaChristandlRenner2009Qrst, QRST_v18.tex:583-605]
has a least element. The diagonal choice below keeps both communication registers:
the normalized auxiliary quantum cost and the full diamond error must vanish along
the same sequence. This argument does not need a single-letter cost formula.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QIT.ReverseShannonCapacity

open ReverseShannonRate

noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]

/-- Pass to the endpoint of achievable classical rates while keeping the auxiliary
quantum rate zero, even when none of the sequences has a trivial quantum wire. -/
theorem achievable_of_positive_slack (N : Channel a b) {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0}
      ((c + ε : ℝ) : EReal)) :
    N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} c := by
  classical
  let tol : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have ht (j : ℕ) : 0 < tol j := by unfold tol; positivity
  have hs := fun j ↦ h (tol j / 2) (half_pos (ht j))
  unfold Channel.IsReverseShannonAchievableRate at hs
  choose x fx q fq dq tA fA dA tB fB dB ea fea dea eb feb deb pa fpa dpa npa pb fpb dpb
    S hcl hq using hs
  have bounds (j : ℕ) : ∀ᶠ n : ℕ in atTop,
      ((S j).protocol n).diamondError ≤ tol j ∧
      ((S j).classicalCommunicationCostAt n : EReal) ≤ ((c + tol j : ℝ) : EReal) ∧
      ((S j).quantumCommunicationCostAt n : EReal) ≤ (tol j : EReal) := by
    have hc : (S j).classicalCommunicationLimsup < ((c + tol j : ℝ) : EReal) :=
      (hcl j).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith [ht j]))
    have hw : (S j).quantumCommunicationLimsup < (tol j : EReal) :=
      (hq j).trans_lt (by exact_mod_cast ht j)
    unfold ReverseShannonSimulationSequence.classicalCommunicationLimsup at hc
    unfold ReverseShannonSimulationSequence.quantumCommunicationLimsup at hw
    filter_upwards [(S j).error_tendsto_zero.eventually (gt_mem_nhds (ht j)),
      eventually_lt_of_limsup_lt hc, eventually_lt_of_limsup_lt hw] with n he h1 h2
    exact ⟨le_of_lt he, h1.le, h2.le⟩
  choose M hM using fun j ↦ eventually_atTop.mp (bounds j)
  let i := diagStage M
  have hb := (eventually_diagStage_admissible M).mono fun n hn ↦ hM (i n) n hn
  have htend : Tendsto (fun n ↦ tol (i n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_diagStage_atTop M)
  have herr : Tendsto (fun n ↦ ((S (i n)).protocol n).diamondError) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ ((S (i n)).protocol n).diamondError_nonneg)
      (hb.mono fun _ hn ↦ hn.1)
  refine ⟨fun n ↦ x (i n) n, fun n ↦ fx (i n) n,
    fun n ↦ q (i n) n, fun n ↦ fq (i n) n, fun n ↦ dq (i n) n,
    fun n ↦ tA (i n) n, fun n ↦ fA (i n) n, fun n ↦ dA (i n) n,
    fun n ↦ tB (i n) n, fun n ↦ fB (i n) n, fun n ↦ dB (i n) n,
    fun n ↦ ea (i n) n, fun n ↦ fea (i n) n, fun n ↦ dea (i n) n,
    fun n ↦ eb (i n) n, fun n ↦ feb (i n) n, fun n ↦ deb (i n) n,
    fun n ↦ pa (i n) n, fun n ↦ fpa (i n) n, fun n ↦ dpa (i n) n, fun n ↦ npa (i n) n,
    fun n ↦ pb (i n) n, fun n ↦ fpb (i n) n, fun n ↦ dpb (i n) n,
    ⟨fun n ↦ (S (i n)).protocol n, herr⟩, ?_, ?_⟩
  · have hl : Tendsto (fun n ↦ ((c + tol (i n) : ℝ) : EReal)) atTop (𝓝 (c : EReal)) :=
      EReal.tendsto_coe.mpr (by simpa using htend.const_add c)
    exact (limsup_le_limsup (hb.mono fun _ hn ↦ hn.2.1)).trans hl.limsup_eq.le
  · have hl : Tendsto (fun n ↦ (tol (i n) : EReal)) atTop (𝓝 (0 : EReal)) := by
      simpa using EReal.tendsto_coe.mpr htend
    exact (limsup_le_limsup (hb.mono fun _ hn ↦ hn.2.2)).trans hl.limsup_eq.le

/-- Finite bounds on the infimum without any splitting hypothesis. -/
theorem cost_bounds (N : Channel a b) :
    N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} ∈
      Set.Icc (0 : EReal) ((2 * log2 (Fintype.card a : ℝ) : ℝ) : EReal) :=
  ⟨le_sInf (fun _ hr ↦ achievable_rate_nonneg N hr), cost_le_inputTeleportation N⟩

/-- The infimum is achieved by a single sequence of bona fide simulation protocols. -/
theorem cost_isLeast (N : Channel a b) :
    IsLeast {r | N.IsReverseShannonAchievableRate.{0,0,0,0,0,0,0,0,0,0} r}
      N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0} := by
  refine ⟨?_, fun _ hr ↦ sInf_le hr⟩
  let c := N.reverseShannonClassicalCost.{0,0,0,0,0,0,0,0,0,0}
  have hc : (c.toReal : EReal) = c :=
    EReal.coe_toReal ((cost_bounds N).2.trans_lt (EReal.coe_lt_top _)).ne
      (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (cost_bounds N).1).ne'
  change N.IsReverseShannonAchievableRate c
  rw [← hc]
  apply achievable_of_positive_slack N
  intro ε hε
  have hlt : c < ((c.toReal + ε : ℝ) : EReal) :=
    hc ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right c.toReal hε)
  unfold c Channel.reverseShannonClassicalCost at hlt
  obtain ⟨r, hr, hle⟩ := sInf_lt_iff.mp hlt
  exact achievable_of_achievable_of_le N hr hle.le

end

end QIT.ReverseShannonCapacity
