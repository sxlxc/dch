module

public import DCH.JoinDelete.ExtractorDecrement
public import DCH.JoinDelete.Reclaim
import Mathlib.Tactic

/-! The promotion subroutine keeps the caller's register bank intact. It decrements the lower leaf count, splices the selected occurrence, and releases it in place. -/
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

namespace Promote
open Merger.Physical.BridgeCode (Script Atom)
open ExtractorMove (View)
variable {node owner cap root : ℕ} {xs pre post outer : List Cell} {x : Cell} {m : Local}
  {live : Point → Bool} {X : Finset Point} {a b : TraversalState Cache} {k : Storage}

structure Leaf (D : Physical.Directory) (h : Storage) (node : ℕ) (xs : List Cell) : Prop where
  thread : Thread h node xs
  count : FingerTree.Code.read h node 2=some (.scalar xs.length)
  points : xs.map Cell.point=UpperChain (xs.map Cell.point).toFinset
  bases : ∀c∈xs,c.base=D.base c.point
  index : ∀c∈xs,FingerTree.Code.read h c.base 6=some (.ptr c.addr)

def decrement : Script 10 9 := BridgeCode.ops [.read 1 2 3,.assignment (.constant 1 4),
    .assignment (.arithmetic .sub 3 4 3),.write 1 2 3]

def program : Routine 10 9 := .seq 0 (decrement.code 0) (.seq 0 LeafRemove.program (Reclaim.release 6))

theorem decrement_runs {len : ℕ}
    (arg : m.reg 1=.ptr owner)
    (count : FingerTree.Code.read m.heap owner 2=some (.scalar (len+1 : ℕ))) :
    ∃ j,(decrement.code 0).Runs m j 8 m.size ∧ j.size=m.size ∧
      j.reg 0=m.reg 0 ∧ j.reg 1=m.reg 1 ∧ j.reg 2=m.reg 2 ∧
      Preserves m.heap j.heap 2 ∧ FingerTree.Code.read j.heap owner 2=some (.scalar len) ∧
      ∀i,i≠owner → j.heap.lookup i=m.heap.lookup i := by
  obtain ⟨row,lk,old⟩ := fetch count
  let reg := ((m.put 3 (.scalar (len+1 : ℕ))).put 4 (.scalar 1)).put 3 (.scalar len)
  let j : Local := ⟨reg.reg,m.heap.insert owner (Function.update row 2 (.scalar len))⟩
  have ev : decrement.exec m=some j := by
    simp [decrement,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      arg,lk,old,j,reg,Store.put,Function.update]
  have kept : Preserves m.heap j.heap 2 := .edit lk ..
  exact ⟨j,(decrement.sound 0 ev).1,congrArg Finset.card kept.1.symm,rfl,rfl,rfl,kept,
    by simp [FingerTree.Code.read,j],fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩

private theorem free (m : Local) (i : Fin 10) (a : ℕ) (arg : m.reg i=.ptr a) (live : a∈m.heap.keys) :
    (Reclaim.release i).Runs m {m with heap:=m.heap.erase a} 1 m.size := by
  have st : (Reclaim.release i).machine.step ((Reclaim.release i).state (Reclaim.release i).first m)=some ((Reclaim.release i).state (1 : Fin 2) {m with heap:=m.heap.erase a}) := by
    simp [Reclaim.release,Routine.machine,Routine.state,PointerMachine.step,arg,Finmap.mem_keys.mp live]
  refine ⟨(1 : Fin 2),rfl,(Flow.Trace.step st (.refl _)).weaken le_rfl ?_⟩
  change max m.heap.keys.card (m.heap.erase a).keys.card≤m.heap.keys.card
  rw [Finmap.keys_erase]; simp [Finset.card_erase_le]


theorem run (stored : Leaf D m.heap node (pre++x::post))
    (arg : m.reg 0=.ptr x.base) (root : m.reg 1=.ptr node) :
    ∃n,program.Runs m n 39 m.size ∧ n.size+1=m.size ∧
      Leaf D n.heap node (pre++post) ∧
      (∀ i∉node::(pre++x::post).map Cell.addr,n.heap.lookup i=m.heap.lookup i) ∧
      (∀ c,Base m.heap c → n.heap.lookup c.base=m.heap.lookup c.base) ∧
      FingerTree.Code.read n.heap node 0=FingerTree.Code.read m.heap node 0 ∧
      ∀q∈pre++post,∀f,f≠1 → f≠2 → f≠8 →
        FingerTree.Code.read n.heap q.addr f=FingerTree.Code.read m.heap q.addr f := by
  let len := (pre++post).length
  have prev : (pre++x::post).length=len+1 := by simp [len];omega
  have count := stored.count
  rw [prev] at count
  obtain ⟨j,dec,size,base,at_,_,fr,counter,fixed⟩ := decrement_runs root count
  have src := stored.thread
  have thread : Thread j.heap node (pre++x::post) :=
    ⟨src.forward.copy fun i _ => fr.2 i 1 (by decide),
     src.backward.copy fun i _ => fr.2 i 8 (by decide),src.unique,
     fr.chain (by decide) (by decide) (by decide) src.cells⟩
  have here : x∈pre++x::post := by simp
  have index := (fr.2 _ 6 (by decide)).trans (stored.index x here)
  obtain ⟨u,go,old,after,_,fields,away,keys⟩ :=
    LeafRemove.remove_framed j thread (base.trans arg) (at_.trans root) index
  have live : x.addr∈u.heap.keys := by
    rw [keys];exact thread.cells.live _ (List.mem_map_of_mem here)
  let n : Local := {u with heap:=u.heap.erase x.addr}
  have released : (Reclaim.release 6).Runs u n 1 u.size := free u 6 x.addr old live
  have sizeU : u.size=m.size := (congrArg Finset.card keys).trans size
  have keep i (hi : i∉node::(pre++x::post).map Cell.addr) : n.heap.lookup i=m.heap.lookup i := by
    have ne : i≠x.addr := fun eq => hi (.tail _ (eq.symm ▸ List.mem_map_of_mem here))
    have diff : i≠node := fun eq => hi (List.mem_cons.mpr (.inl eq))
    exact (Finmap.lookup_erase_ne ne).trans ((lookup_congr (away i hi)).trans (fixed i diff))
  have point (q : Cell) (hq : Base m.heap q) : n.heap.lookup q.base=m.heap.lookup q.base := by
    apply keep
    intro bad
    rcases List.mem_cons.mp bad with same|shell
    · obtain ⟨row,lk,_,y⟩ := hq
      have pointer := src.forward.1
      rw [←same] at pointer
      cases pre <;> simp [FingerTree.Code.read,lk,y,nextAt] at pointer
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp shell
    exact base_not_shell hq (Chain.hasPayload src.cells hc) eq.symm
  have rest (q) (hq : q∈pre++post) : q∈pre++x::post := by
    simp only [List.mem_append,List.mem_cons] at *;tauto
  have notNode : node≠x.addr := fun eq =>
    (List.nodup_cons.mp src.unique).1 (eq.symm ▸ List.mem_map_of_mem here)
  have fresh : x.addr∉(pre++post).map Cell.addr := by
    have nd := (List.nodup_cons.mp src.unique).2
    rw [List.map_append,List.map_cons] at nd
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    rw [List.map_append,List.mem_append]
    exact not_or.mpr ⟨fun mem => apart _ mem _ List.mem_cons_self rfl,(List.nodup_cons.mp tail).1⟩
  have oldOrder : pre.map Cell.point++x.point::post.map Cell.point=
      UpperChain (pre.map Cell.point++x.point::post.map Cell.point).toFinset := by
    simpa using stored.points
  refine ⟨n,(Routine.seq_runs 0 dec (Routine.seq_runs 0 go released)).mono le_rfl ?_,?_,
    ⟨after.erase _ notNode ?_ ?_,?_,?_,fun q hq => stored.bases _ (rest _ hq),?_⟩,keep,point,?_,?_⟩
  · rw [size,sizeU,max_self,max_self]
  · change (u.heap.erase x.addr).keys.card+1=m.size
    rw [Finmap.keys_erase,Finset.card_erase_add_one live];exact sizeU
  · exact fun q hq eq => fresh (eq ▸ List.mem_map_of_mem hq)
  · exact fun q hq => base_not_shell (Chain.hasPayload src.cells (rest _ hq)).2 (Chain.hasPayload src.cells here)
  · simpa only [n,FingerTree.Code.read,Finmap.lookup_erase_ne notNode] using
      (fields node 2 (by decide) (by decide)).trans counter
  · simpa only [List.map_append] using (LeafRemove.erase_geometry _ _ _ (fun _ => true) oldOrder).2
  · intro q hq
    rw [FingerTree.Code.read,point q (Chain.hasPayload src.cells (rest _ hq)).2]
    exact stored.index _ (rest _ hq)
  · simpa only [n,FingerTree.Code.read,Finmap.lookup_erase_ne notNode] using
      (fields node 0 (by decide) (by decide)).trans (fr.2 _ _ (by decide))
  · intro q hq f not1 not2 not8
    have ne : q.addr≠x.addr := fun e => fresh (e ▸ List.mem_map_of_mem hq)
    simpa only [n,FingerTree.Code.read,Finmap.lookup_erase_ne ne] using
      (fields q.addr f not1 not8).trans (fr.2 q.addr f not2)

end Promote

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
