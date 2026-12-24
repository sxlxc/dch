module

public import DCH.Merger.Machine.SoloGeometry
public import DCH.Merger.Machine.RetireSource
import Mathlib.Tactic

/-! Complete machine execution for an edit removing its coordinate when
the other source is empty. The real caller output is consumed and freed,
and the persistent source is ready for the next call. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloRemoved
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open Publish (Allocated)

abbrev phase (d : Bool) := Link.thenCode (SourceSplice.text_ d) (instruction retireCode) (entry retireCode 0)
abbrev text_ (d : Bool) := Link.thenCode (phase d) (instruction RangeOutput.blocks) (entry RangeOutput.blocks 0)
abbrev start (d : Bool) := Link.left (Fintype.card (Pos RangeOutput.blocks))
  (Link.left (Fintype.card (Pos retireCode)) (SourceSplice.start d))
abbrev program (d : Bool) := standard (text_ d) (start d)

theorem report_links {h : Storage} {root pre xs post} (s : Thread h root (pre++xs++post)) :
    Links h 8 (xs.map Cell.addr).reverse (ptr (lastAddr pre)) := by
  have full : Links h 8 ((root::(post.map Cell.addr).reverse)++(xs.map Cell.addr).reverse++(pre.map Cell.addr).reverse) .nil := by
    simpa [List.reverse_append,List.append_assoc] using s.backward
  rw [List.append_assoc,links_append] at full
  have := ((links_append ..).mp full.2).1
  simpa only [reverseLast] using this

theorem boundary_apart {h : Storage} {root pre xs post} (s : Thread h root (pre++xs++post)) :
    ∀ i∈(xs.map Cell.addr).reverse, Word.ptr i≠ptr (lastAddr pre) := by
  intro i hi
  cases e : lastAddr pre with
  | none => simp [ptr]
  | some a =>
    have mem := lastAddr_mem e
    have nd := (List.nodup_cons.mp s.unique).2
    rw [List.map_append,List.map_append] at nd
    have diff := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 a mem i (List.mem_reverse.mp hi)
    simpa [ptr] using diff.symm

theorem run (d : Bool) (m : Memory) (root : ℕ) (pre post xs : List Cell) (old : Cell)
    (src : Thread m.heap root (pre++old::post)) (packet : Chain m.heap 1 xs)
    (apart : (xs.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr))
    (gone : old.point∉(pre++xs++post).map Cell.point)
    (pointer : m.regs 0=.ptr old.addr) (arg : m.regs 1=head xs) (hdr : m.regs 9=.ptr root) :
    ∃ r : CallResult (program d).machine.State,
      (program d).evaluates ⟨start d,m.regs,m.heap⟩ r ∧ r.output=xs.map Cell.addr ∧
      Thread r.state.heap root (pre++xs++post) ∧ r.state.reg 9=.ptr root ∧
      r.time≤14*xs.length+30 ∧ r.peak≤m.heap.keys.card+xs.length ∧ r.state.heap.keys.card+2=m.heap.keys.card := by
  have neighbor := src.neighbors
  have left : (lastAddr pre).getD root∈m.heap.keys := maybeLive src (fun i hi => by
    rw [List.map_append]; exact List.mem_append_left _ (lastAddr_mem hi))
  have right : (headAddr post).getD root∈m.heap.keys := maybeLive src (fun i hi => by
    rw [List.map_append,List.map_cons]; exact List.mem_append_right _ (.tail _ (headAddr_mem hi)))
  obtain ⟨n,splice,change⟩ := SourceSplice.run d m root old.addr _ _ xs pointer arg hdr neighbor.1 neighbor.2 packet left right
  have oldIn : old∈pre++old::post := List.mem_append_right _ List.mem_cons_self
  have live := change.payload src packet old (SourceSplice.Chain.hasPayload src.cells oldIn)
  have new_ := src.replace packet apart change
  have neq : root≠old.addr := fun eq => (List.nodup_cons.mp src.unique).1 (eq ▸ List.mem_map_of_mem (f:=Cell.addr) oldIn)
  have safe := new_.retire live neq gone
  have freed := retire_run n old live change.removed
  let t := afterRetire n old
  have guard : t.regs 3=ptr (lastAddr pre) := by simpa [t,afterRetire,Function.update] using change.predecessor
  have pos : t.regs 0=nextAt (xs.map Cell.addr).reverse (ptr (lastAddr pre)) := by
    simpa [t,afterRetire,Function.update,nextAt_rev] using change.last
  have zero : t.regs 2=.nil := by simp [t,afterRetire]
  obtain ⟨u,ids,publish,transferred,nodes,keep⟩ := RangeOutput.run (code:=text_ d) (start:=start d) _ _ t.heap
    (report_links safe) (boundary_apart safe) t [] [] .nil (zero ▸ Nodes.nil) pos guard
  have haltSplice : SourceSplice.text_ d (SourceSplice.final_ d)=.halt := by
    rw [SourceSplice.final_,SourceSplice.text_,Link.right_code]
    have stop := halt SourceSplice.blocks (b:=9) rfl rfl n
    change instruction SourceSplice.blocks (entry SourceSplice.blocks 9)=.halt at stop
    rw [stop]; rfl
  have mid := Link.sequence_runs (entry retireCode 0) splice freed haltSplice rfl rfl rfl
  have haltMid : phase d (Link.right _ (entry retireCode 1))=.halt := by
    rw [phase,Link.right_code]
    have stop := halt retireCode (b:=1) rfl rfl t
    change instruction retireCode (entry retireCode 1)=.halt at stop
    rw [stop]; rfl
  have whole := Link.sequence_runs (entry RangeOutput.blocks 0) mid publish haltMid rfl rfl rfl
  let last := Link.liftState (text_ d) (Link.right _) (RangeOutput.At 2 u)
  have haltLast : (program d).machine.code last.pc=.halt := by
    change text_ d (Link.right _ (entry RangeOutput.blocks 2))=.halt
    rw [text_,Link.right_code]
    have stop := halt RangeOutput.blocks (b:=2) rfl rfl u
    change instruction RangeOutput.blocks (entry RangeOutput.blocks 2)=.halt at stop
    rw [stop]; rfl
  have size := retired_size live
  have cs : t.heap.keys.card+2=m.heap.keys.card := by simpa [t,afterRetire,change.keys] using size
  have bound : Trace (program d).machine ⟨start d,m.regs,m.heap⟩ last (14*xs.length+30) (m.heap.keys.card+xs.length) := by
    apply whole.weaken
    · simp only [List.length_reverse,List.length_map]; omega
    · change max (max (max (max m.heap.keys.card n.heap.keys.card) n.heap.keys.card) t.heap.keys.card)
        (t.heap.keys.card+(xs.map Cell.addr).reverse.length)≤_
      rw [change.keys,List.length_reverse,List.length_map]; omega
  obtain ⟨c,time,peak⟩ := bound.call haltLast
  let res : CallResult (program d).machine.State := ⟨{last with heap:=t.heap},xs.map Cell.addr,c.time,c.space⟩
  refine ⟨res,⟨last,c,⟨ids,by change Nodes (program d) u.heap (u.regs 2) ids (xs.map Cell.addr); simpa only [List.reverse_reverse,List.append_nil] using nodes,transferred.nodup,?_⟩,rfl,rfl⟩,rfl,safe,?_,time,peak,cs⟩
  · change {last with heap:=t.heap}={last with heap:=ids.foldl _ u.heap}
    rw [transferred.erase]
  · change u.regs 9=.ptr root
    rw [keep]
    simpa [t,afterRetire,Function.update] using change.header

end DCH.Merger.Physical.SoloRemoved
