module

public import DCH.JoinDelete.ExtractorLiving
import Mathlib.Tactic

/-! Return an owned packet and retain the stored merger on the physical heap. Account for every allocated shell. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

open Merger.Physical.BridgeCode (ops Script Atom assign load)
open ExtractorMove (Code)

/-- The returned packet adds exactly one cell for each answer.
The header and the removed occurrence belong to the retained heap. -/
theorem packet_size {d : Physical.Directory} (m : ExtractorMove.Mem) (node : ℕ) (pre post xs : List Cell) (v : Cell)
    (physical : Thread m.heap node (pre++xs++post)) (bases : ∀ c∈xs,c.base=d.base c.point)
    (root : m.reg 12=.ptr node) (right : m.reg 10=ptr (headAddr post))
    (stored : FingerTree.Code.read m.heap node 7=some (.ptr v.addr))
    (previous : FingerTree.Code.read m.heap v.addr 8=some (ptr (lastAddr pre))) :
    ∃ n, returnPacket.Runs m n (8*xs.length+18) (m.size+xs.length) ∧
      Packet d n.heap (xs.map Cell.point) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ Extends m.heap n.heap ∧ n.reg 12=.ptr node ∧ PacketCopy.FreshPacket d m.heap n.heap (xs.map Cell.point) (n.reg 0) ∧
      n.size=m.size+xs.length := by
  obtain ⟨hdr,hl,record⟩ := fetch stored
  obtain ⟨row,lk,pred⟩ := fetch previous
  let z := ((m.put 15 (.ptr v.addr)).put 1 (ptr (lastAddr pre))).put 3 .nil
  let addr := (headAddr post).getD node
  let w := z.put 9 (.ptr addr)
  have args : copyArgs.exec m=some w := by
    cases eq : headAddr post <;> simp [copyArgs,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,z,w,
      addr,hl,record,lk,pred,root,right,eq,ptr,Store.put,Function.update]
  obtain ⟨k,_,copy,allocated,_,packet,_,fresh⟩ := PacketCopy.from_thread_owned (Store.base (K:=6) w) d node pre xs post physical
    bases (by simp [w,addr,Store.base,Store.put]) (by simp [w,z,Store.base,Store.put,Function.update])
  let u := k.extend (Store.extra (R:=10) (K:=6) w)
  have out := PacketCopy.program.bank_runs (Store.extra (R:=10) (K:=6) w) copy
  rw [Store.extend_base] at out
  let n := u.put 2 (.ptr v.addr)
  have ret : oldSlot.exec u=some n := rfl
  have size : u.size≤m.size+xs.length := copy.output_size
  refine ⟨n,(Routine.seq_runs 0 (copyArgs.sound 0 args).1 (Routine.seq_runs 0 out (oldSlot.sound 0 ret).1)).mono ?_ ?_,?_,
    by simp [n,Store.put],(fun _ _ ok => allocated.lookup ok),root,?fresh,?size⟩
  case size =>
    obtain ⟨cells,alloc,_,_,points,_⟩ := fresh
    have length := congrArg List.length points
    change k.heap.keys.card=m.heap.keys.card+xs.length
    rw [alloc.size,List.length_map];simp only [List.length_map] at length;rw [length];rfl
  case fresh =>
    change PacketCopy.FreshPacket d m.heap k.heap _ (n.reg 0)
    rw [show n.reg 0=k.reg 0 from by simp [n,Store.put,Function.update];rfl];exact fresh
  · change 9+1+(8*xs.length+6+1+1)≤_;omega
  · change max m.size (max (m.size+xs.length) u.size)≤_;omega
  · change Packet d k.heap _ (n.reg 0)
    rw [show n.reg 0=k.reg 0 from by simp [n,Store.put,Function.update];rfl];exact packet

theorem mode_size {d : Physical.Directory} (send : Bool) (m : Mem) (node : ℕ) (pre post xs : List Cell) (v : Cell)
    (physical : Thread m.heap node (pre++xs++post)) (bases : ∀ c∈xs,c.base=d.base c.point)
    (root : m.reg 12=.ptr node) (right : m.reg 10=ptr (headAddr post))
    (stored : FingerTree.Code.read m.heap node 7=some (.ptr v.addr))
    (previous : FingerTree.Code.read m.heap v.addr 8=some (ptr (lastAddr pre))) :
    ∃ n,(returnMode send).Runs m n (8*xs.length+18) (if send then m.size+xs.length else m.size) ∧
      (send=true → Packet d n.heap (xs.map Cell.point) (n.reg 0)) ∧ n.reg 2=.ptr v.addr ∧ Extends m.heap n.heap ∧ n.reg 12=.ptr node ∧
      (send=true → PacketCopy.FreshPacket d m.heap n.heap (xs.map Cell.point) (n.reg 0)) ∧
      n.size=(if send then m.size+xs.length else m.size) := by
  cases send with
  | true =>
    obtain ⟨n,go,packet,ret,ext,where_,fresh,exactSize⟩ := packet_size m node pre post xs v physical bases root right stored previous
    exact ⟨n,go,fun _ => packet,ret,ext,where_,fun _ => fresh,exactSize⟩
  | false =>
    obtain ⟨row,lk,slot⟩ := fetch stored
    have set_ : (load 12 7 2 : Code).exec m=some (m.put 2 (.ptr v.addr)) := by simp [load,Script.exec,Atom.exec,root,lk,slot]
    exact ⟨_,((load 12 7 2 : Code).sound 0 set_).1.mono (by change 1≤_;omega) le_rfl,by simp,by simp [Store.put],
      fun _ _ yes => yes,root,by simp,rfl⟩


theorem extend_paired (cache : Paired D dir h s I loc) (ext : Extends h k) :
    Paired D dir k s I loc := by
  obtain ⟨ok,l,r,A,B,stored⟩ := cache
  exact ⟨ok,l,r,A,B,Init.Stored_copy stored ext⟩

variable {a b : TraversalState Cache} {step : PhysicalStep Cache} {E : Routine 16 9} {send : Bool}

/-- Finish a published interval, with an exact allocation count whether
or not this call must send a separate packet to the parent. -/
theorem finish_living (send : Bool)
    (done_ : PublishedAt step D live root pre post pivot a b m)
    (order : UpperChain a.store=pre.map Cell.point++pivot.point::post.map Cell.point)
    (cache : Paired D dir m.heap s I loc) (outside : External m.heap dir I root)
    (ok : ∀q∈newlyVisible a.store b.store,live q=true) :
    let L := newlyVisible a.store b.store
    ∃n,(finishMode send E).Runs m n (36*L.length+36) (if send then m.size+L.length else m.size) ∧
      n.size=(if send then m.size+L.length else m.size) ∧
      (∃v d g,CleanRun step live b L [] b L.reverse v d g) ∧
      Paired D dir n.heap s I loc ∧ (send=true → Packet D n.heap L (n.reg 0)) ∧
      n.reg 2=.ptr pivot.addr ∧ n.reg 12=.ptr root ∧
      ∃k,k.keys.card=m.size ∧ (∀i f,f≠6 → f≠7 → FingerTree.Code.read k i f=FingerTree.Code.read m.heap i f) ∧
         Extends k n.heap ∧ Paired D dir k s I loc ∧ Active D root pre post pivot k b ∧
        (send=true → PacketCopy.FreshPacket D k n.heap L (n.reg 0)) := by
  dsimp only
  obtain ⟨u,put,sz,held,after,_,span_,guard_,target,kept⟩ := stow done_ order cache outside
  have sorted := done_.removed.splice order
  obtain ⟨j,t,scan,budget,heap,right,node,trace⟩ :=
    scan_living (E:=E) (step:=step) u b sorted ok span_ guard_ target
  rw [←heap] at held after kept
  obtain ⟨cells,level,points,bases⟩ := held.segment
  have eq : cells.map Cell.point=newlyVisible a.store b.store := by
    rw [List.map_append,List.map_append,sorted] at points
    exact List.append_cancel_left (List.append_cancel_right points)
  obtain ⟨n,ret,packet,slot,ext,site,fresh,size⟩ :=
    mode_size send j root pre post cells pivot level bases node right held.pivot held.predecessor
  have length : cells.length=(newlyVisible a.store b.store).length := by simpa using congrArg List.length eq
  have sizeJ : j.size=m.size := (congrArg (fun h : Storage => h.keys.card) heap).trans sz
  rw [eq] at packet fresh
  rw [sizeJ,length] at size
  refine ⟨n,(Routine.seq_runs 0 put (Routine.seq_runs 0 scan ret)).mono ?_ ?_,size,trace,extend_paired after ext,
    packet,slot,site,j.heap,sizeJ,kept,ext,after,held,fresh⟩
  · omega
  · rw [sz,sizeJ,length];split <;> omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
