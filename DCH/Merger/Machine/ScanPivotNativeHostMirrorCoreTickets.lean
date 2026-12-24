module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreResolve
import Mathlib.Tactic

/-! Carry the active shortcut pointer through the owner comparisons with exactly the cutOwners branch trace. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

open FingerTree.Code.Flow
namespace Plan

variable {id : Map} {ls : List Label} {rs : Entries} {cost : ℕ} {u : Storage}

abbrev Tickets := List (MarkedVertex × Option ℕ)
def owners : List (CutGuard × ℕ) → List Point → Tickets × ℕ
  | _,[] => ([],0)
  | [],p::ps =>
    let tail := owners [] ps
    ((⟨p,none⟩,none)::tail.1,tail.2+1)
  | (k,i)::ks,p::ps =>
    if p.1<k.lo then
      let tail := owners ((k,i)::ks) ps
      ((⟨p,none⟩,none)::tail.1,tail.2+1)
    else if k.hi<p.1 then
      let tail := owners ks (p::ps)
      (tail.1,tail.2+2)
    else
      let tail := owners ((k,i)::ks) ps
      let o := if k.cut.height p.1<p.2 then some (k.cut,i) else none
      ((⟨p,o.map Prod.fst⟩,o.map Prod.snd)::tail.1,tail.2+3)
termination_by ks ps => ks.length+ps.length

def taggedGuards (id : Map) (gs : List CutGuard) := gs.map (fun g => (g,id (.guard g.cut)))
def tickets (id : Map) (ms : List MarkedVertex) : Tickets :=
  ms.map (fun v => (v,v.owner.map (id ∘ Label.guard)))

theorem owners_spec (id : Map) (gs : List CutGuard) (ps : List Point) :
    owners (taggedGuards id gs) ps=(tickets id (cutOwners gs ps).1,(cutOwners gs ps).2) := by
  match gs,ps with
  | _,[] => rw [owners,cutOwners];rfl
  | [],p::ps =>
    have rec_ := owners_spec id [] ps
    simp only [taggedGuards,List.map_nil] at rec_
    rw [show taggedGuards id []=[] from rfl,owners,cutOwners,rec_]
    rfl
  | g::gs,p::ps =>
    have step := owners_spec id (g::gs) ps
    have skip := owners_spec id gs (p::ps)
    rw [show taggedGuards id (g::gs)=(g,id (.guard g.cut))::taggedGuards id gs from rfl] at step ⊢
    rw [owners,cutOwners]
    split
    · rw [step];rfl
    split
    · rw [skip]
    rw [step]
    by_cases e : g.cut.height p.1<p.2 <;> simp only [e,ite_true,ite_false] <;> rfl
termination_by gs.length+ps.length

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
