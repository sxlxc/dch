module

public import DCH.Unified.Merger.PhysMergerImpl.SharedSplice
public import DCH.Unified.Merger.PhysMergerImpl.Locate
public import DCH.Unified.Merger.MergerReplaceCycle.Shared
import all DCH.Unified.Merger.MergerReplaceCycle.Shared
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Source
open MergerReplace.Splice
open MergerReplaceCycle.Shared

variable {a b : Cut} {h f : Rows 10}

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {L : List Point} {ads : List ℕ}

theorem prefixCode_runs {s : Mem} (rep : Resident d dir I loc phi h)
    (edit : LegalReplace I side p L) (shared : p ∈ I.side (!side))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (stored : DirStored10 d f (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    ∃ t, (prefixCode side).Runs s t
        (7*(I.left.length+I.right.length)+46*L.length+90) (s.size+2*L.length) ∧
      t.reg 9 = .ptr dir ∧ Spliced d I loc side p L h f t := by
  obtain ⟨u,a,b,i,go,hu,x,y,z,root,ports,pair,l,r⟩ :=
    Source.locatePair_runs rep edit.exposed edit.present shared heap top cur
  obtain ⟨t,c,g,fresh,xs,run,root',post⟩ :=
    sharedSplice_runs rep edit shared pair (hu.trans heap) sep ports stored (x.trans cur) (y.symm ▸ pkt)
  rw [l,r] at run
  have right := MergerReplaceCycle.Shared.branch_runs (side:=!side) (next:=MergerReplaceCycle.Shared.routine side _)
    ports.right root run
  have both := MergerReplaceCycle.Shared.branch_runs (side:=side) (next:=fun i => branch (!side) 12 (MergerReplaceCycle.Shared.routine side i))
    ports.left root right
  have sz := go.output_size
  exact ⟨t,(Routine.seq_runs 8 go both).mono (by omega) (by omega),
    root'.trans (z.trans top),a,b,c,g,fresh,xs,pair,post⟩


end Source

end DCH.Unified.Merger.PhysMergerImpl
