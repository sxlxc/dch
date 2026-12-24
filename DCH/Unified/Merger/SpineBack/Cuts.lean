module
public import DCH.Unified.Merger.SpineCore.PinDecoded
public import DCH.Unified.Merger.SpineBack.Owners
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Ends

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

variable {vs pre post : List Loc} {s : Mem}

theorem laneUnique (graph : Graph x r base) (b : Bool) : ((x.lane b).map Loc.addr).Nodup := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have all := nd.2.1.1.1.1
  rw [Data.all,List.map_append,List.nodup_append] at all
  cases b
  · exact all.1
  exact all.2.1

def cutCode : Code := repeatWhileNeq 1 0 8 (Ends.visit.toRoutine 8)
def cutStop (vs : List Loc) := optPtr (vs.map Loc.addr).getLast?
def cutArgs (vs : List Loc) : Fin 16 → Word :=
  ![cutStop vs,first vs,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

theorem cutRun (live : ViewGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cut : x.lane d = pre ++ (vs ++ post))
    (plain : ∀ v ∈ vs, ¬scalarTag g v.addr)
    (cur : s.reg 1 = first vs) (stop : s.reg 0 = cutStop vs) (nil : s.reg 8 = .nil) :
    ∃ t, cutCode.Runs s t (32*vs.length+1) s.size ∧ Split t.heap (sweep h vs) f ∧
      Mask g (sweep h vs) (schedule x) := by
  induction vs generalizing pre s h with
  | nil => exact ⟨s,whileNeq_done (cur.trans stop.symm),sp,mask⟩
  | cons a vs ih =>
    cases vs with
    | nil =>
      have halt : s.reg 1 = s.reg 0 := cur.trans stop.symm
      exact ⟨s,(whileNeq_done halt).mono (by simp) le_rfl,sp,mask⟩
    | cons b vs =>
      change s.reg 1 = .ptr a.addr at cur
      have nd := laneUnique live.graph d
      rw [cut,List.map_append,List.map_append] at nd
      have off := (List.nodup_cons.mp (List.nodup_append.mp
        (List.nodup_append.mp nd).2.1).1).1
      have same : s.reg 0 = cutStop (b::vs) := by simp [stop,cutStop]
      have ne : s.reg 1 ≠ s.reg 0 := by
        rw [cur,same,cutStop]
        cases eq : ((b::vs).map Loc.addr).getLast? with
        | none => simp [optPtr]
        | some i =>
          intro e
          exact off ((show i = a.addr from (Word.ptr.inj e).symm) ▸ List.mem_of_getLast? eq)
      have cut' : x.lane d = (pre++[a]) ++ ((b::vs) ++ post) := by simpa using cut
      obtain ⟨_,lk,nxt,l,c⟩ := readAt live mask sp (pre:=pre) (a:=a) (vs:=b::(vs++post)) cut
        (plain _ List.mem_cons_self)
      obtain ⟨_,rd,_,u,w⟩ := readAt live mask sp (pre:=pre++[a]) (a:=b) (vs:=vs++post) cut'
        (plain _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have ma : a ∈ x.all := inAll (b:=d) (by simp [cut])
      have mb : b ∈ x.all := inAll (b:=d) (by simp [cut])
      obtain ⟨y,ev,heap,now,empty,save,_⟩ := visit_exec (b:=b) cur nil lk nxt l c rd u w
        (active mask sp (validView live ma)) (active mask sp (validView live mb))
      have one := (FingerTree24Mut.Step.sound visit 8 ev).1.mono (show visit.cost ≤ 30 by decide)
        (show s.size + visit.allocs ≤ s.size from le_rfl)
      obtain ⟨out,m⟩ := pairView live ma mb mask sp
      rw [←heap] at out
      obtain ⟨t,more,final,res⟩ := ih m out cut' (fun _ n => plain _ (List.mem_cons_of_mem _ n)) now (save.trans same) empty
      exact ⟨t,(whileNeq_step ne one more).mono (by simp only [List.length_cons];omega)
        (by have := one.output_size;omega),final,res⟩

end DCH.Unified.Merger.SpineBack
