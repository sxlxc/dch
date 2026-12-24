module

public import DCH.Unified.Merger.GuardWindowBridge.Expose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open PhysMergerWindow
open Arena (back front Thread)

def spliceHullArcRoutine : CertRefine.Program := .seq 8 Arc.expose Hull.publish

variable {d : Directory} {I : Inputs} {side : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace side p L

/-- The source splice has already disposed of the removed occurrence.
The old guard links may still point into the gap. Neither is followed.
The only new rows are the exported packet, one per reported point. -/
theorem spliceHullArcRoutine_runs {s : Mem} {old loc : LocatorTable}
    {pre post : List Point} {l r : Word}
    (edit : LegalReplace I side p L) (cut : I.visible = pre ++ p :: post)
    (a : Arc.Routes d J loc s.heap) (inj : Set.InjOn d.base (↑(J).points : Set Point))
    (stable : ∀ x ∈ I.visible, x ∈ (J).visible → loc.locate x = old.locate x)
    (ls : Thread (Hull.links s.heap) .nil (pre.map old.locate) l)
    (rs : Thread (Hull.links s.heap) r ((Hull.suffixFor J p post).map old.locate) .nil)
    (prev : s.reg 10 = back (pre.map old.locate) .nil)
    (port : s.reg 12 = front ((Hull.suffixFor J p post).map old.locate) .nil)
    (endp : Hull.suffixFor J p post = [] → s.reg 0 = back ((J).visible.map loc.locate) .nil) :
    ∃ t g packet ads next, spliceHullArcRoutine.Runs s t (63*(I.report J).length+46)
        (s.size+2*(I.report J).length) ∧ t.heap = g ∪ packet ∧
      g.Disjoint packet ∧ g.keys = s.heap.keys ∧ packet.keys = ads.toFinset ∧
      ads.Nodup ∧ ads.length = (I.report J).length ∧
      ReportPacket10 d t.heap next (t.reg 0) (I.report J) ads ∧ next.Valid J ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → next.locate q = old.locate q) ∧
      Update.Shells d g next J ∧ DirectLinks.DLL g 8 9 .nil ((J).visible.map next.locate) ∧
      ∀ i, ∀ j : Fin 10, j.val < 8 → DirectLinks.fieldAt g i j = DirectLinks.fieldAt s.heap i j := by
  have left : pre ⊆ I.visible := cut.symm ▸ List.subset_append_left ..
  have right : Hull.suffixFor J p post ⊆ I.visible := by
    rw [cut,Hull.suffixFor]
    split
    · exact List.subset_append_right ..
    exact fun _ m => List.mem_append_right _ (.tail _ m)
  obtain ⟨u,go,top,x,y,change,arc⟩ := Arc.expose_runs a (Hull.order edit cut) left right stable
    ls rs prev port endp
  obtain ⟨t,g,out,ads,run,h,_,_,sep,keys,nd,len,_,pkt,v,k,sh,dll,e⟩ :=
    Hull.publish_runs (s:=u) (frame:=∅) arc inj (by simp)
      (fun _ _ m => (Finmap.notMem_empty m).elim) (x.trans prev) top (y.trans port)
  rw [Finmap.union_empty] at h
  exact ⟨t,g,out,ads,_,(Routine.seq_runs 8 go run).mono (by omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size _)),
    h,sep,e.keys.trans change.keys,keys,nd,len,pkt,v,k,sh,dll,
    fun i j lt => (e.low i j lt).trans (change.low i j lt)⟩

end DCH.Unified.Merger.GuardWindowBridge
