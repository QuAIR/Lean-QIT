/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QIT.Protocols.StateSplitting.Smoothing
public import QIT.Channels.CoIsometry
public import QIT.Protocols.StateSplitting.CoreCircuitIdentity

/-!
# Changing Alice's kept register

An encoder can enlarge the source before Alice's operation. A local decoder on the
kept output can be performed immediately after that operation, before the message is
sent. These transformations leave the message, shared state and Bob's operation intact.
-/

@[expose] public section

namespace QIT.SplittingLocalProtocol

open QIT.SubnormalizedState QIT.SplittingSmoothing

noncomputable section

variable {a k ap q tA tB ea eb pa pb r : Type}
variable [Fintype a] [DecidableEq a] [Fintype k] [DecidableEq k]
variable [Fintype ap] [DecidableEq ap] [Fintype q] [DecidableEq q]
variable [Fintype tA] [DecidableEq tA] [Fintype tB] [DecidableEq tB]
variable [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
variable [Fintype pa] [DecidableEq pa] [Nonempty pa] [Fintype pb] [DecidableEq pb]
variable [Fintype r] [DecidableEq r]

private theorem local_maps_commute (B : MatrixMap q ap) (D : MatrixMap k a)
    (M : CMatrix (Prod q k)) (x y : ap) (i j : a) :
    B (fun u v ↦ D (fun s t ↦ M (u, s) (v, t)) i j) x y =
      D (fun s t ↦ B (fun u v ↦ M (u, s) (v, t)) x y) i j := by
  have h : MatrixMap.kron B (Channel.idChannel a).map
      (MatrixMap.kron (Channel.idChannel q).map D M) =
      MatrixMap.kron (Channel.idChannel ap).map D
        (MatrixMap.kron B (Channel.idChannel k).map M) := by
    rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general]
    have h₁ : B.comp (Channel.idChannel q).map = (Channel.idChannel ap).map.comp B := by
      ext X s t
      simp only [LinearMap.comp_apply, idChannel_map_apply]
    have h₂ : (Channel.idChannel a).map.comp D = D.comp (Channel.idChannel k).map := by
      ext X s t
      simp only [LinearMap.comp_apply, idChannel_map_apply]
    rw [h₁, h₂]
  have e := congrFun (congrFun h (x, i)) (y, j)
  simp only [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_left_apply_slice] at e
  exact e

/-- Bob's operation commutes with applying a decoder on the kept register, even before
the two local workspaces are discarded. -/
theorem bobRealizationCore_decode (B : Channel (Prod q eb) (Prod ap tB))
    (D : Channel k a) (M : CMatrix (Prod (Prod (Prod k q) tA) eb)) :
    (bobRealizationCore (tA := tA) a B).map
        ((Channel.reindex (stateSplittingBobRegroupEquiv a q tA eb)).map
          ((((D.prod (Channel.idChannel q)).prod (Channel.idChannel tA)).prod
            (Channel.idChannel eb)).map M)) =
      (D.prod (Channel.idChannel ap)).map
        ((bobRealizationCore (tA := tA) k B).map
          ((Channel.reindex (stateSplittingBobRegroupEquiv k q tA eb)).map M)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  let Z (z : Prod tB tA) : CMatrix (Prod (Prod q eb) k) := fun u v ↦
    M (((u.2, u.1.1), z.2), u.1.2) (((v.2, v.1.1), z.2), v.1.2)
  let F (z : Prod tB tA) : CMatrix k := fun s t ↦
    B.map (fun u v ↦ Z z (u, s) (v, t)) (x, z.1) (y, z.1)
  have hsum : (fun s t ↦ ∑ z, F z s t) = (∑ z, F z : CMatrix k) := by
    ext s t
    simp only [Matrix.sum_apply]
  have hD (u v : Prod (Prod (Prod a q) tA) eb) :
      MatrixMap.kron (MatrixMap.kron (MatrixMap.kron D.map (Channel.idChannel q).map)
          (Channel.idChannel tA).map) (Channel.idChannel eb).map M u v =
        D.map (fun s t ↦ M (((s,u.1.1.2),u.1.2),u.2) (((t,v.1.1.2),v.1.2),v.2))
          u.1.1.1 v.1.1.1 := by
    refine (MatrixMap.kron_idChannel_apply_slice _ M u v).trans ?_
    refine (MatrixMap.kron_idChannel_apply_slice _ (fun x y ↦ M (x, u.2) (y, v.2))
      u.1 v.1).trans ?_
    exact MatrixMap.kron_idChannel_apply_slice D.map
      (fun x y ↦ M ((x, u.1.2), u.2) ((y, v.1.2), v.2)) u.1.1 v.1.1
  simp only [bobRealizationCore, Channel.comp, Channel.prod, Channel.traceOutLeft,
    MatrixMap.partialTraceA, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    partialTraceA, Channel.reindex_map_submatrix, Matrix.submatrix_apply,
    stateSplittingFinalEquiv, stateSplittingBobRegroupEquiv, Equiv.coe_fn_symm_mk,
    MatrixMap.kron_idChannel_apply_slice B.map, MatrixMap.kron_idChannel_apply_slice D.map, hD]
  change (∑ z : Prod tB tA, B.map
    (fun u v ↦ D.map (fun s t ↦ Z z (u, s) (v, t)) i j) (x, z.1) (y, z.1)) =
      D.map (fun s t ↦ ∑ z, F z s t) i j
  rw [hsum, map_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun z _ ↦
    local_maps_commute B.map D.map (Z z) (x, z.1) (y, z.1) i j

variable [Nonempty a] [Nonempty k]
variable {φ : PureVector (Prod (Prod k ap) r)} {t : ℝ}
variable (P : StateSplittingProtocol k ap r q tA tB ea eb pa pb φ t)
variable (ψ : PureVector (Prod (Prod a ap) r)) (E : Channel (Prod a ap) (Prod k ap))
variable (D : Channel k a)

/-- Encode the input and decode the kept output entirely on Alice's side. -/
def transportProtocol : StateSplittingProtocol a ap r q tA tB ea eb pa pb ψ t :=
  coreProtocol P.resource ψ t P.weight_nonneg P.weight_le_one
    (((D.prod (Channel.idChannel q)).prod (Channel.idChannel tA)).comp
      (P.aliceOperation.comp (E.prod (Channel.idChannel ea)))) P.bobOperation

/-- A local change of the kept register is free. -/
theorem transportProtocol_cost :
    (transportProtocol P ψ E D).quantumCommunicationCost = P.quantumCommunicationCost := rfl

/-- The induced map is the original circuit sandwiched between the two local maps. -/
theorem transportProtocol_map :
    aliceInducedMap (transportProtocol P ψ E D) =
      (D.prod (Channel.idChannel ap)).map.comp ((aliceInducedMap P).comp E.map) := by
  apply LinearMap.ext
  intro X
  rw [aliceInducedMap_eq_circuit, aliceInducedMap_eq_circuit]
  let J := (D.prod (Channel.idChannel q)).prod (Channel.idChannel tA)
  let I := E.prod (Channel.idChannel ea)
  have hcomp {u v w : Type} [Fintype u] [DecidableEq u] [Fintype v] [DecidableEq v]
      [Fintype w] [DecidableEq w] (F : Channel v w) (G : Channel u v) (Z : CMatrix (Prod u eb)) :
      ((F.comp G).prod (Channel.idChannel eb)).map Z =
        (F.prod (Channel.idChannel eb)).map ((G.prod (Channel.idChannel eb)).map Z) := by
    change MatrixMap.kron (F.map.comp G.map) _ _ = MatrixMap.kron _ _ (MatrixMap.kron _ _ _)
    rw [MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]
  simp only [LinearMap.comp_apply, transportProtocol, coreProtocol_aliceOperation,
    coreProtocol_bobOperation, coreProtocol_resource]
  rw [hcomp J (P.aliceOperation.comp I), hcomp P.aliceOperation I,
    bobRealizationCore_decode]
  have h := DFunLike.congr_fun
    (attachPurifiedResource_comp_prod_prod_map E P.resource.resourceState (ea := ea)) X
  simp only [LinearMap.comp_apply] at h
  unfold I
  rw [h]

/-- A lossless local embedding with a left inverse preserves the splitting guarantee. -/
theorem transportProtocol_error_le
    (hE : (E.prod (Channel.idChannel r)).applyState ψ.state = φ.state)
    (hD : ∀ X, (D.prod (Channel.idChannel ap)).map (E.map X) = X) :
    (transportProtocol P ψ E D).purifiedError ≤ P.purifiedError := by
  let Q := transportProtocol P ψ E D
  let J := D.prod (Channel.idChannel ap)
  let F := J.prod (Channel.idChannel r)
  have hsource : MatrixMap.kron E.map (Channel.idChannel r).map Q.sourceState.matrix =
      P.sourceState.matrix := by
    have h : MatrixMap.kron E.map (Channel.idChannel r).map ψ.state.matrix =
        φ.state.matrix := congrArg State.matrix hE
    rw [sourceState_eq, sourceState_eq, ofStateScale_matrix, ofStateScale_matrix,
      LinearMap.map_smul_of_tower, h]
  have hout : Q.outputState =
      P.outputState.applyTraceNonincreasingCP F.map F.traceNonincreasingCP_map := by
    apply SubnormalizedState.ext
    rw [outputState_eq_apply_aliceInducedMap, outputState_eq_apply_aliceInducedMap P]
    simp only [applyTraceNonincreasingCP_matrix]
    change MatrixMap.kron (aliceInducedMap (transportProtocol P ψ E D)) _ _ =
      MatrixMap.kron J.map (Channel.idChannel r).map _
    rw [transportProtocol_map, ← hsource, MatrixMap.kron_comp_apply_general (aliceInducedMap P),
      idChannel_map_comp_self, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]
  have htarget : Q.targetState =
      P.targetState.applyTraceNonincreasingCP F.map F.traceNonincreasingCP_map := by
    apply SubnormalizedState.ext
    change Q.sourceState.matrix = MatrixMap.kron J.map (Channel.idChannel r).map P.sourceState.matrix
    rw [← hsource, MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]
    ext i j
    rw [MatrixMap.kron_idChannel_apply_slice]
    exact (congrFun (congrFun (hD
      (fun x y ↦ Q.sourceState.matrix (x, i.2) (y, j.2))) i.1) j.1).symm
  change Q.outputState.purifiedDistance Q.targetState ≤ _
  rw [hout, htarget]
  exact purifiedDistance_mono_traceNonincreasingCP _ _ _ _

open CorePackaging

omit [Nonempty a] in
/-- The padding used to purify a smooth marginal is an isometry on the kept system. -/
theorem padding_applyState :
    ((((Channel.ofReferenceIsometry (ReferenceIsometry.sumInr (ABHat ap r) a)).prod
      (Channel.idChannel ap)).prod (Channel.idChannel r))).applyState ψ.state =
      (qrstPaddedOriginalPure ψ).state := by
  rw [ofReferenceIsometry_prod_id, ofReferenceIsometry_prod_id,
    ofReferenceIsometry_applyState, applyToPureVector_prod_id2]
  apply congrArg PureVector.state
  apply PureVector.amp_ext
  rintro ⟨⟨i, j⟩, l⟩
  simp only [qrstPaddedOriginalPure, PureVector.reindex_amp, ReferenceIsometry.applyPureVector_amp,
    ReferenceIsometry.applyPureVectorRight_amp, ReferenceIsometry.applyAmp,
    ReferenceIsometry.applyAmpRight]
  rfl

/-- Remove the padding, with the very same transmitted register and error bound. -/
theorem canSplit_of_padded {η cost : ℝ} {d : WithTop ℝ}
    (h : CanSplit (qrstPaddedOriginalPure ψ) t η cost d) : CanSplit ψ t η cost d := by
  let V := ReferenceIsometry.sumInr (ABHat ap r) a
  let I := (Channel.ofReferenceIsometry V).prod (Channel.idChannel ap)
  let i₀ : a := Classical.choice inferInstance
  let L := Channel.coIsometry V i₀
  have hLI (X : CMatrix (Prod a ap)) : (L.prod (Channel.idChannel ap)).map (I.map X) = X := by
    change MatrixMap.kron L.map _ (MatrixMap.kron (Channel.ofReferenceIsometry V).map
      (Channel.idChannel ap).map X) = X
    rw [MatrixMap.kron_comp_apply_general, idChannel_map_comp_self]
    have hcomp : L.map.comp (Channel.ofReferenceIsometry V).map = (Channel.idChannel a).map := by
      apply LinearMap.ext
      intro Y
      rw [LinearMap.comp_apply, Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply,
        Channel.coIsometry_apply_range, idChannel_map_apply]
    rw [hcomp]
    ext i j
    exact (MatrixMap.kron_idChannel_apply_slice _ X i j).trans
      (congrFun (congrFun (idChannel_map_apply
        (fun x y ↦ X (x, i.2) (y, j.2))) i.1) j.1)
  obtain ⟨wire, hwire, hc⟩ := h
  refine ⟨wire, ?_, hc⟩
  cases hwire with
  | intro W he ha =>
    exact .intro (transportProtocol W ψ I L)
      ((transportProtocol_error_le W ψ I L (padding_applyState ψ) hLI).trans he) ha

end

end QIT.SplittingLocalProtocol
