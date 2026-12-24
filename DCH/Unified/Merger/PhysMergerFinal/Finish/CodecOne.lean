module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSlots
import Mathlib.Tactic

/-! A single conditional contact search, including the empty slot and the caller register interface. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

variable {w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_}
variable {s : Device}
abbrev qnil := Banks.right 16 Queue.R Queue.null

def resetSearch := Routine.seq (entryPort 8) (rClear qnil) resolve

theorem Prepared.reset_runs
    (w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_)
    (mem : o ∈ DisjointCoreFront.owners x)
    (inc : Contains done_ s.heap) (ptr : s.reg (entryPort 0) = .ptr o.addr) :
    ∃ v k, resetSearch.Runs s v (k+317) (s.size+3) ∧ v.heap = s.heap ∧
      Contact y J G o (v.reg (entryPort 1)) (v.reg (entryPort 2)) k (Measured s.heap J.points) := by
  let z := s.put qnil .nil
  have reg : z.reg (entryPort 0) = .ptr o.addr := by
    simp [z,Store.put,show entryPort 0 ≠ qnil by decide,ptr]
  have nil : z.reg qnil = .nil := by simp [z,Store.put]
  obtain ⟨v,k,go,hp,found⟩ := w.search (m:=z.base (R:=16) (K:=Queue.R))
    (bank:=z.extra (R:=16) (K:=Queue.R)) mem inc reg nil
  rw [Store.extend_base] at go
  change resolve.Runs _ _ _ (s.size+3) at go
  exact ⟨_,_,(Routine.seq_runs _ (rClear_runs s qnil) go).mono (by omega) (by omega),hp,found⟩

def query (d : Bool) := Banks.feed (Routine.skip 7 10) resetSearch (ownerSlot d) (entryPort 0)

def keepAnswer (d : Bool) : Routine WSlate 10 :=
  .seq (aux 6) (rCopy (ask (entryPort 1)) (aux (west d)))
    (rCopy (ask (entryPort 2)) (aux (east d)))

def one (d : Bool) :=
  ifEq (aux (ownerSlot d)) (aux 6) (Routine.skip WSlate 10) (.seq (aux 6) (query d) (keepAnswer d))

def Saved (x y : Data) (J : Inputs) (G : Finset Point) (v : Loc) (d : Bool)
    (reg : Fin WSlate → Word) (k : ℕ) (verify : Event → Prop := fun _ => True) : Prop :=
  (reg (aux (ownerSlot d)) = .nil ∧ byContact x v d = ∅ ∧ k = 0) ∨
  ∃ o, reg (aux (ownerSlot d)) = .ptr o.addr ∧ byContact x v d = {o} ∧
    Contact y J G o (reg (aux (west d))) (reg (aux (east d))) k verify

theorem Saved.drop {reg : Fin WSlate → Word} {verify : Event → Prop}
    (old : Saved x y J G v d reg k verify) : Saved x y J G v d reg k := by
  rcases old with nil|⟨o,ptr,one,⟨l,r,src,dst,item,ans,q,now,hit,found,left,right,cost,_⟩⟩
  · exact .inl nil
  exact .inr ⟨o,ptr,one,⟨l,r,src,dst,item,ans,q,now,hit,found,left,right,cost,trivial⟩⟩

variable {s : Slate}

theorem Prepared.one_runs
    (w : Prepared root I J K G u b p pkt h g x y a lo hi vs done_)
    (inc : Contains done_ s.heap)
    (nil : s.reg (aux 6) = .nil)
    (slot : Slot x a.pivot d (s.reg (aux (ownerSlot d)))) :
    ∃ v k, (one d).Runs s v (k+325) (s.size+3) ∧ v.heap = s.heap ∧
      Saved x y J G a.pivot d v.reg k (Measured s.heap J.points) ∧
      ∀ i, i ≠ west d → i ≠ east d → v.reg (aux i) = s.reg (aux i) := by
  rcases slot with ⟨none,empty⟩|⟨o,ptr,single⟩
  · have test : (Comparison.equal (aux (ownerSlot d)) (aux 6)).target s = some true := by
      simp [Comparison.target,nil,none]
    have go := Routine.branch_runs (P:=Routine.skip WSlate 10)
      (Q:=.seq (aux 6) (query d) (keepAnswer d)) test (Routine.skip_runs s)
    exact ⟨s,0,go.mono (by decide) (by omega),rfl,.inl ⟨none,empty,rfl⟩,fun _ _ _ => rfl⟩
  have test : (Comparison.equal (aux (ownerSlot d)) (aux 6)).target s = some false := by
    simp [Comparison.target,nil,ptr]
  have mem : o ∈ byContact x a.pivot d := by rw [single];simp
  let l := s.base (R:=7) (K:=WDevice)
  let r := s.extra (R:=7) (K:=WDevice)
  let z : Device := (⟨r,s.heap⟩ : Device).put (entryPort 0) (l.reg (ownerSlot d))
  have pos : z.reg (entryPort 0) = .ptr o.addr := by
    simp only [z,Store.put,Function.update_self]
    exact ptr
  obtain ⟨v,k,run,hp,found⟩ := w.reset_runs (s:=z)
    (List.mem_toFinset.mp (Finset.mem_filter.mp mem).1) inc pos
  have go := Banks.feed_runs (b:=r) (ownerSlot d) (entryPort 0) (Routine.skip_runs l) run
  rw [show Banks.store l.reg r l.heap = s from Store.extend_base _] at go
  let t := Banks.store l.reg v.reg v.heap
  let m := t.put (aux (west d)) (t.reg (ask (entryPort 1)))
  let n := m.put (aux (east d)) (m.reg (ask (entryPort 2)))
  have copy := Routine.seq_runs (aux 6) (rCopy_runs t (ask (entryPort 1)) (aux (west d)))
    (rCopy_runs m (ask (entryPort 2)) (aux (east d)))
  have go' := Routine.seq_runs (aux 6) go copy
  have full := Routine.branch_runs (P:=Routine.skip WSlate 10)
    (Q:=.seq (aux 6) (query d) (keepAnswer d)) test go'
  have early : l.size = s.size := rfl
  have st : z.size = s.size := rfl
  have sz : m.size = t.size := rfl
  have end_ : t.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have keep (i : Fin 7) (ne : i ≠ west d) (ne' : i ≠ east d) :
      n.reg (aux i) = s.reg (aux i) := by
    have dis (i j : Fin 7) (q : i ≠ j) : aux i ≠ aux j := Fin.castAdd_injective _ _ |>.ne q
    simp only [n,m,Store.put,Function.update_of_ne (dis _ _ ne),Function.update_of_ne (dis _ _ ne')]
    exact Banks.left_reg l.reg v.reg v.heap i
  refine ⟨n,k,full.mono (by omega) (by omega),hp,.inr ⟨o,?_,single,?_⟩,keep⟩
  · exact (keep _ (by cases d <;> decide) (by cases d <;> decide)).trans ptr
  have left : n.reg (aux (west d)) = v.reg (entryPort 1) := by
    simp only [n,m,Store.put,Function.update_of_ne
      (show aux (west d) ≠ aux (east d) by cases d <;> decide),Function.update_self]
    exact Banks.right_reg ..
  have right : n.reg (aux (east d)) = v.reg (entryPort 2) := by
    simp only [n,m,Store.put,Function.update_self,Function.update_of_ne
      (show ask (entryPort 2) ≠ aux (west d) by cases d <;> decide)]
    exact Banks.right_reg ..
  rw [left,right];exact found

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
