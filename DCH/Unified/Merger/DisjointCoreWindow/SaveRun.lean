module
public import DCH.Unified.Merger.DisjointCoreWindow.SaveBatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp DCH.Merger.Physical

def initTape : Step 35 10 := .seqList [
  .read 1 5 16,.read 0 5 17,.read 2 5 18,.clear 19,.clear 5]

def saveDamaged := Step.seq initTape (saveBatch ports)

structure Snapshot (x : Data) (p : Params) (lo v hi : Loc) (g : Heap) (head : Word) : Prop where
  listing : ∃ es, SavedTape g head es ∧
    ∃ os : List OwnerRec, os.Nodup ∧ os.toFinset = damageOwners x lo v hi ∧
      es.map cells = os.flatMap (pairCommands p lo v hi)

variable {x : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable} {p : Params}
  {I J : Inputs} {K : Finset Point} {u : Name} {s : Wide} {lo hi : Loc}
  {a : Anchors} {b : Bool} {pkt root : Word}

theorem initTape_exec (live : LiveGraph x r h g tab) (sp : Split s.heap g f)
    (args : PortsReady a pkt root s) (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ t, initTape.exec s = some t ∧ TapeArgs lo a.pivot hi t ∧ t.heap = s.heap ∧
      t.reg 19 = .nil ∧ (∀ i, t.reg (ownerPort i) = s.reg (ownerPort i)) ∧
      (∀ k : Fin 35, 20 ≤ k.val → t.reg k = s.reg k) := by
  obtain ⟨_,_,span⟩ := n.span
  have row (v) (m : v ∈ x.lane b) : ∃ z, s.heap.lookup v.addr = some z ∧ z 5 = .ptr v.node := by
    obtain ⟨z,lk,_,_,field⟩ := links_at live.graph m
    exact ⟨_,sp.read (live.placed.loc _ (List.mem_toFinset.mpr (inAll m)) _ lk),
      (Function.update_of_ne (by decide : (5 : Fin 10) ≠ 6) ..).trans field⟩
  obtain ⟨_,l,e⟩ := row lo (by simp [span])
  obtain ⟨_,c,d⟩ := row a.pivot (by simp [span])
  obtain ⟨_,w,q⟩ := row hi (by simp [span])
  let t := ((((s.put 16 (.ptr a.pivot.node)).put 17 (.ptr lo.node)).put 18
    (.ptr hi.node)).put 19 .nil).put 5 .nil
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,?_⟩
  · simp +decide [initTape,Step.seqList,Step.exec,Store.put,t,args.left,args.center,args.right,
      n.lo,n.hi,l,c,w,e,d,q]
  · intro i;fin_cases i <;> rfl
  intro k m
  simp [t,Store.put,show k ≠ 5 by omega,show k ≠ 16 by omega,show k ≠ 17 by omega,
    show k ≠ 18 by omega,show k ≠ 19 by omega]

theorem commands_len (p : Params) (lo v hi : Loc) (os : List OwnerRec) :
    (os.flatMap (pairCommands p lo v hi)).length ≤ 2 * os.length := by
  have le (a : Arc) : (nontrivialArc a).length ≤ 1 := by unfold nontrivialArc;split <;> simp
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.flatMap_cons,List.length_append,pairCommands,List.length_append,List.length_cons]
    have := le (command p lo v hi o false)
    have := le (command p lo v hi o true)
    omega

theorem saveDamaged_runs (live : LiveGraph x r h g tab) (l : Logical x I K u)
    (pad : TieBookWrapper.Padded I J) (c : Certificate p J x) (sp : Split s.heap g f)
    (args : PortsReady a pkt root s) (n : DisjointCoreFront.Neighbors x b a lo hi)
    (data : DamageRead x lo a.pivot hi s) :
    ∃ t saved, (saveDamaged.toRoutine 5).Runs s t 307 (s.size+12) ∧
      Split t.heap saved s.heap ∧ Snapshot x p lo a.pivot hi saved (t.reg 19) ∧
      TapeArgs lo a.pivot hi t ∧ (∀ k : Fin 35, 20 ≤ k.val → t.reg k = s.reg k) := by
  obtain ⟨v,start,ready,hp,nil,portsEq,keep⟩ := initTape_exec live sp args n
  have part : Split v.heap g f := by rw [hp];exact sp
  have headers (j : Fin 6) : OwnerHeader x (v.reg (ownerPort j)) (v.reg (headerPort j)) := by
    rw [portsEq,keep _ (by simp [headerPort];omega)];exact data.headers j
  obtain ⟨t,os,go,same,st,nd,exactSet⟩ := saveBatch_exec (js:=ports) live l part ready nil
    (fun j _ => headers j) (fun _ m => retarget_ordered live.graph pad c n m)
  have ev : saveDamaged.exec s = some t := by rw [saveDamaged,Step.exec,start];exact go
  have run := (Step.sound _ 5 ev).1
  rw [saveDamaged,Step.cost,Step.allocs,batch_price.1,batch_price.2] at run
  have words : ownerWords v ports = ownerWords s ports := List.map_congr_left fun j _ => portsEq j
  have eq : os.toFinset = damageOwners x lo a.pivot hi := by
    ext o
    rw [List.mem_toFinset,exactSet,words,port_mem,← data.exactSet,Finset.mem_filter,List.mem_toFinset]
  rw [hp] at st
  obtain ⟨saved,es,split,listing,keys,unique,cmds⟩ := st
  have bound := damageOwners_card live.graph l lo a.pivot hi
  rw [← eq,List.toFinset_card_of_nodup nd] at bound
  have cap := commands_len p lo a.pivot hi os
  rw [← cmds,List.length_map] at cap
  exact ⟨t,saved,run,split,⟨es,⟨listing,keys,unique,by omega⟩,os,nd,eq,cmds⟩,ready.move same,
    fun k m => (same k (.inr ⟨by omega,by omega⟩)).trans (keep k m)⟩

end DCH.Unified.Merger.DisjointCoreWindow
