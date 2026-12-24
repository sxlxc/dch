module
public import DCH.Unified.Merger.SpineCore.CutStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
variable {x : Data} {g h base f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {v a b : Loc} {s : Mem} {pre vs : List Loc}

def first (vs : List Loc) := front (vs.map Loc.addr)

theorem read (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (cut : x.lane d = pre ++ a::vs) :
    ∃ row, s.heap.lookup a.addr = some row ∧ row 1 = first vs ∧
      row 7 = optPtr a.shortcut ∧ row 2 = .ptr a.cache := by
  have lt : pre.length < (x.lane d).length := by simp [cut]
  have eq : (x.lane d)[pre.length] = a := by simp [cut]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have m : a ∈ x.all := inAll (b:=d) (by simp [cut])
  refine ⟨_,sp.read (Extract.loc_read_mask live mask m
    (live.placed.loc a (List.mem_toFinset.mpr m) _ lk)),?_,rfl,rfl⟩
  change next ((x.lane d).map Loc.addr) pre.length = _
  rw [next,cut,List.map_append,List.getElem?_append_right (by simp)]
  simp [first,front,List.head?_eq_getElem?]

theorem run_steps (live : LiveGraph x r base g tab) (vs : List Loc) (cut : x.lane d = pre ++ vs)
    (s : Mem) (h : Heap) (mask : Mask g h (schedule x)) (sp : Split s.heap h f)
    (cur : s.reg 1 = first vs) (nil : s.reg 8 = .nil) :
    ∃ t, run.Runs s t (32*vs.length+1) s.size ∧ Split t.heap (sweep h vs) f ∧
      Mask g (sweep h vs) (schedule x) ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  induction vs generalizing pre s h with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),sp,mask,rfl,rfl⟩
  | cons a vs ih =>
    change s.reg 1 = .ptr a.addr at cur
    obtain ⟨_,lk,nxt,l,c⟩ := read live mask sp cut
    have ne : s.reg 1 ≠ s.reg 8 := by simp [cur,nil]
    cases vs with
    | nil =>
      let t := (s.put 2 .nil).put 1 .nil
      have ev : visit.exec s = some t := by
        change _ = Word.nil at nxt
        simp +decide [visit,Step.exec,cur,lk,nxt,Store.put,nil,t]
      have one := (Step.sound visit 8 ev).1.mono (show visit.cost ≤ 30 by decide)
        (show s.size + visit.allocs ≤ s.size from le_rfl)
      have end_ : t.reg 1 = t.reg 8 := nil.symm
      exact ⟨_,(whileNeq_step ne one (whileNeq_done end_)).mono le_rfl
        (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),sp,mask,rfl,rfl⟩
    | cons b vs =>
      have cut' : x.lane d = (pre++[a]) ++ b::vs := by simpa using cut
      obtain ⟨_,rd,_,u,w⟩ := read live mask sp cut'
      have ma : a ∈ x.all := inAll (b:=d) (by simp [cut])
      have mb : b ∈ x.all := inAll (b:=d) (by simp [cut])
      obtain ⟨y,ev,heap,now,empty,tape,root⟩ := visit_exec (b:=b) cur nil lk nxt l c rd u w
        (active mask sp (valid live ma)) (active mask sp (valid live mb))
      have one := (Step.sound visit 8 ev).1.mono (show visit.cost ≤ 30 by decide)
        (show s.size + visit.allocs ≤ s.size from le_rfl)
      obtain ⟨out,m⟩ := pair live ma mb mask sp
      rw [←heap] at out
      obtain ⟨t,more,final,post,p,q⟩ := ih cut' y _ m out now empty
      have sz := one.output_size
      exact ⟨t,(whileNeq_step ne one more).mono (by simp only [List.length_cons];omega)
        (by omega),final,post,p.trans tape,q.trans root⟩

end Ends

end DCH.Unified.Merger.SpineCore.Init
