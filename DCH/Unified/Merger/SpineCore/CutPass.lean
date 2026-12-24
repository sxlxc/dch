module
public import DCH.Unified.Merger.SpineCore.CutLoop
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
variable {x : Data} {g h base f : Heap} {r i : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Cut} {s : Mem}

def start (d : Bool) : Micro := .seq (.clear 8) (.read 9 (if d then 1 else 0) 1)
def pass (d : Bool) : Code := .seq 8 ((start d).toRoutine 8) run
def both : Code := .seq 8 (pass false) (pass true)

def cuts (x : Data) := (x.cuts false ++ x.cuts true).map Cut.addr

theorem off (graph : Graph x r base) (d : Bool) (absent : i ∉ cuts x) :
    (sweep h (x.lane d)).lookup i = h.lookup i := by
  apply sweep_off
  intro v m e
  obtain ⟨k,mk,rfl⟩ := target graph m e
  exact absent (List.mem_map_of_mem (Cut.both mk))

theorem disjoint (graph : Graph x r base) (m : c ∈ x.cuts false) :
    (sweep h (x.lane true)).lookup c.addr = h.lookup c.addr := by
  apply sweep_off
  intro v mv e
  obtain ⟨k,mk,addr⟩ := target graph mv e
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.1
  have un := (Cut.addr_sub _).nodup nd
  rw [List.map_append] at un
  exact (List.nodup_append.mp un).2.2 _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem mk) addr.symm

theorem reserved (graph : Graph x r base) :
    r ∉ cuts x ∧ ∀ i ∈ x.both.flatMap SiteData.ids, i ∉ cuts x := by
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  have dis := (List.nodup_append.mp nd).2.2
  exact ⟨fun n => root (List.mem_append_left _ (List.mem_append_right _ ((Cut.addr_sub _).subset n))),
    fun _ m n => dis _ (List.mem_append_right _ ((Cut.addr_sub _).subset n)) _ m rfl⟩

theorem pass_runs (d : Bool) (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (top : s.reg 9 = .ptr r) (hdr : h.lookup r = some (headerRow x)) :
    ∃ t, (pass d).Runs s t (32*(x.lane d).length+5) s.size ∧ Split t.heap (sweep h (x.lane d)) f ∧
      Mask g (sweep h (x.lane d)) (schedule x) ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = .ptr r ∧
      (sweep h (x.lane d)).lookup r = some (headerRow x) := by
  let y := (s.put 8 .nil).put 1 (first (x.lane d))
  have ev : (start d).exec s = some y := by
    cases d <;> simp +decide [start,Step.exec,Store.put,y,top,sp.read hdr] <;> rfl
  obtain ⟨t,go,out,m,p,q⟩ := run_steps live (x.lane d) (pre:=[]) rfl y h mask sp rfl rfl
  refine ⟨t,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono ?_
    (max_le le_rfl le_rfl),out,m,p,q.trans top,(off live.graph d (reserved live.graph).1).trans hdr⟩
  change 3 + 1 + _ ≤ _
  omega

theorem both_runs (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (top : s.reg 9 = .ptr r) (hdr : h.lookup r = some (headerRow x))
    {J : Inputs} {K : Finset Point} {u : Name} (logic : Logical x J K u) :
    ∃ t k, both.Runs s t (32*x.all.length+11) s.size ∧ Split t.heap k f ∧
      Mask g k (schedule x) ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = .ptr r ∧
      k.lookup r = some (headerRow x) ∧ CutEndpoints x k ∧
      ∀ i, i ∉ cuts x → k.lookup i = h.lookup i := by
  obtain ⟨y,one,part,mid,p,q,hd⟩ := pass_runs false live mask sp top hdr
  obtain ⟨t,two,out,m,u,v,ht⟩ := pass_runs true live mid part q hd
  refine ⟨_,_,(Routine.seq_runs 8 one two).mono (by rw [Data.all,List.length_append];omega)
    (max_le le_rfl one.output_size),out,m,u.trans p,v,ht,?_,
    fun _ e => (off live.graph true e).trans (off live.graph false e)⟩
  intro b c mc
  cases b
  · simp only [disjoint live.graph mc]
    exact result live logic mask mc
  exact result live logic mid mc

end Ends

end DCH.Unified.Merger.SpineCore.Init
