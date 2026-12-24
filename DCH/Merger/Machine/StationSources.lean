module

public import DCH.Merger.Machine.StationPaste
public import DCH.Merger.Machine.SourceFaceStation
import Mathlib.Tactic

/-! Build a direct station pointer on every stationary source shell and selected guard in a single pass. The index is the position of the pointed-to record in the stationary tape. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

variable {xs : List Cell} {sel : Point → ℕ} {u w : Cell} {heap : Storage}
  {d : Bool} {src : Bool → List Cell} {proposal : Proposal} {pt : Point}

structure Seeds where
  guard : ℕ → Option StationSeed
  source : ℕ → Option ℕ

def Seeds.empty : Seeds := ⟨fun _ => none,fun _ => none⟩

def buildSeeds : ℕ → List Cell → List ℕ → TimeM ℕ Seeds
  | i,c::cs,j::js => do
    TimeM.tick 20
    let tail ← buildSeeds (i+1) cs js
    pure ⟨Function.update tail.guard j (some ⟨c.point,i,true⟩),
      Function.update tail.source c.addr (some i)⟩
  | _,_,_ => do
    TimeM.tick 1
    pure Seeds.empty

structure Seeds.Valid (index : Seeds) (xs : List Cell) (S : Finset Point) (sel : Point → ℕ) : Prop where
  chosen : ∀p∈upperVertices S,∃v,index.guard (sel p)=some v ∧ Fits S v (.inl p)
  edge : ∀u w,Sweep.SourceEdge xs u w → ∃i,∃h : i<(UpperChain S).length,
    index.source u.addr=some i ∧ edgeAt (UpperChain S) i h=⟨u.point,w.point⟩

theorem build_seeds_time (i : ℕ) (xs : List Cell) (ids : List ℕ) (size : xs.length=ids.length) :
    (buildSeeds i xs ids).time=20*xs.length+1 := by
  induction xs generalizing ids i with
  | nil => cases ids <;> rfl
  | cons u xs ih =>
    cases ids with
    | nil => cases size
    | cons j ids =>
      simp only [buildSeeds,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,
        ih _ _ (Nat.succ.inj size)]
      omega

theorem build_seeds_at {ids : List ℕ} (start : ℕ) (nd : (xs.map Cell.addr).Nodup) (guards : ids.Nodup)
    (size : xs.length=ids.length) (i : ℕ) (hi : i<xs.length) :
    let data := (buildSeeds start xs ids).ret
    data.source xs[i].addr=some (start+i) ∧
      data.guard (ids[i]'(by omega))=some ⟨xs[i].point,start+i,true⟩ := by
  induction xs generalizing ids start i with
  | nil => cases hi
  | cons c xs ih =>
    cases ids with
    | nil => cases size
    | cons j ids =>
      obtain ⟨diff,more⟩ := List.nodup_cons.mp nd
      obtain ⟨off,rest⟩ := List.nodup_cons.mp guards
      have same := Nat.succ.inj size
      cases i with
      | zero => simp [buildSeeds,TimeM.ret_bind]
      | succ i =>
        have b : i<xs.length := Nat.lt_of_succ_lt_succ hi
        have e : xs[i].addr≠c.addr := fun eq => diff (eq ▸ List.mem_map_of_mem (List.getElem_mem b))
        have p : ids[i]'(by omega)≠j := fun eq => off (eq ▸ List.getElem_mem _)
        simp only [buildSeeds,TimeM.ret_bind,TimeM.ret_pure,List.getElem_cons_succ,Function.update_of_ne e,
          Function.update_of_ne p,show start+(i+1)=start+1+i by omega]
        exact ih _ more rest same _ b

end Stations

end DCH.Merger.Physical.PaperReplace
