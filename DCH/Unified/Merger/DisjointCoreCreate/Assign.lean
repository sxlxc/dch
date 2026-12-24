module
public import DCH.Unified.Merger.DisjointCoreCreate.Site
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split)
namespace Bridge

def assignArgs : Step 35 10 := .seqList [.copy 24 1,.copy 25 2,.copy 26 3,.copy 27 4]
def assign : Routine 35 10 := .seq 9 (assignArgs.toRoutine 9) (localCall addOwner)

variable {s : Wide} {p q a b : Loc} {z : SiteData} {w : Word} {h : Heap}

theorem assign_runs (heap : s.heap = h.insert z.addr (siteRow z .nil w))
    (site : s.reg 0 = .ptr z.addr) (empty : z.owner = none)
    (P : s.reg 24 = .ptr p.node) (Q : s.reg 25 = .ptr q.node)
    (A : s.reg 26 = .ptr a.node) (B : s.reg 27 = .ptr b.node) :
    ∃ t i, let o : OwnerRec := ⟨i,p,q,a,b⟩
      assign.Runs s t 25 (s.size+1) ∧ i ∉ s.heap ∧ t.reg 0 = .ptr z.addr ∧
      Split t.heap (single i (ownerRow o z.addr))
        (h.insert z.addr (siteRow (z.assign o) .nil w)) := by
  let y := (((s.put 1 (s.reg 24)).put 2 (s.reg 25)).put 3 (s.reg 26)).put 4 (s.reg 27)
  have go : (assignArgs.toRoutine 9).Runs s y 7 s.size := (Step.sound _ _ rfl).1
  have cur : (bottom y).reg 0 = .ptr z.addr := site
  have eq : (bottom y).heap = h.insert z.addr (siteRow z .nil w) := heap
  obtain ⟨m,i,run,fr,ptr,_,part,_⟩ := addOwner_runs (s:=bottom y) cur
    (by rw [eq];exact Finmap.lookup_insert _) empty p q a b P Q A B
  obtain ⟨t,call,out,_⟩ := local_runs run
  subst m
  rw [eq,Finmap.insert_insert] at part
  exact ⟨_,i,(Routine.seq_runs 9 go call).mono le_rfl (max_le (by omega) le_rfl),
    fr,ptr.trans cur,part⟩

def attach (side : Bool) : Routine 35 10 := .seq 9 (openSite side) assign

def paired (lo hi : BoundRec) (side : Bool) (i : ℕ) (o : OwnerRec) :=
  ((vacant lo hi side).freshAt i).assign o

theorem attach_runs {lo hi : BoundRec} {next_ : Option ℕ} (side : Bool) (data : Nodes s p q a b)
    (head : SiteHead s.heap (optPtr next_)) (cur : s.reg 22 = optPtr next_)
    (L : s.reg 23 = .ptr lo.addr) (H : s.reg 0 = .ptr hi.addr) :
    ∃ t i j, let o : OwnerRec := ⟨j,p,q,a,b⟩
      let z := paired lo hi side i o
      (attach side).Runs s t 62 (s.size+2) ∧ i ∉ s.heap ∧ j ≠ i ∧ j ∉ s.heap ∧
      t.reg 0 = .ptr i ∧ Split t.heap (single j (ownerRow o i))
        ((updField s.heap next_ 0 (.ptr i)).insert i (siteRow z .nil (optPtr next_))) := by
  obtain ⟨y,i,go,fr,site,hp,P,Q,A,B⟩ := openSite_runs side data head cur L H
  obtain ⟨t,j,run,fresh,ptr,part⟩ := assign_runs (s:=y) (z:=(vacant lo hi side).freshAt i)
    (p:=p) (q:=q) (a:=a) (b:=b) hp site rfl P Q A B
  rw [hp,Finmap.mem_insert,not_or] at fresh
  have nj : j ∉ s.heap := by
    have e := fresh.2
    rwa [← Finmap.mem_keys,updField_keys,Finmap.mem_keys] at e
  have sz := go.output_size
  exact ⟨t,i,j,(Routine.seq_runs 9 go run).mono le_rfl (by omega),fr,fresh.1,nj,ptr,part⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
