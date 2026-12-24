module
public import DCH.Unified.Merger.DisjointCore.PlaceLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

def start (b : Bool) : Micro := .seq (.clear 8) (.read 9 (if b then 1 else 0) 0)
def both (loop : TieBookWrapper.Code) := Routine.seq 8 ((start false).toRoutine 8)
  (.seq 8 loop (.seq 8 ((start true).toRoutine 8) loop))

theorem header (graph : Graph x root h) (sub : ∀ w ∈ vs, w ∈ x.all)
    (a : Placement h g vs tab) : g.lookup root = some (headerRow x) := by
  have nd := (List.nodup_cons.mp graph.unique).1
  refine (a.keep _ (Finmap.mem_of_lookup_eq_some graph.header) ?_).trans graph.header
  intro w n
  have m := sub w n
  constructor <;> intro e <;> apply nd <;>
    simp only [List.mem_append,List.mem_map] <;> grind

theorem start_runs (b : Bool) (graph : Graph x root h) (sub : ∀ w ∈ vs, w ∈ x.all)
    (a : Placement h g vs tab) (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) :
    ∃ t, ((start b).toRoutine 8).Runs s t 3 s.size ∧ Split t.heap g f ∧
      t.reg 0 = first (x.lane b) ∧ t.reg 8 = .nil ∧ t.reg 9 = .ptr root ∧ t.reg 15 = s.reg 15 := by
  let t := (s.put 8 .nil).put 0 (first (x.lane b))
  have ev : (start b).exec s = some t := by
    cases b <;> simp +decide [start,Step.exec,t,Store.put,cur,sp.read (header graph sub a)] <;> rfl
  exact ⟨t,(Step.sound _ _ ev).1,sp,rfl,rfl,cur,rfl⟩

theorem distinct (graph : Graph x root h) : (x.lane false).Nodup ∧ (x.lane true).Nodup ∧
    List.Disjoint (x.lane false) (x.lane true) := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  obtain ⟨l,r,d⟩ := List.nodup_append.mp (List.Nodup.of_map _ nd.2.1.1.1.1)
  exact ⟨l,r,fun _ m n => d _ m _ n rfl⟩

theorem create (graph : Graph x root h) (sp : Split s.heap h f) (cur : s.reg 9 = .ptr root) :
    ∃ t k u, (both build).Runs s t (15*x.all.length+11) (s.size+x.all.length) ∧
      Split t.heap k f ∧ Placement h k x.all.toFinset u ∧ Blank x.all.toFinset u ∧
      t.reg 9 = .ptr root ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨l,r,d⟩ := distinct graph
  have a := empty h (fun _ => .blank 0)
  obtain ⟨y,one,p,head,nil,top,save⟩ := start_runs false graph (by simp) a sp cur
  obtain ⟨z,k,u,two,q,b,bl,kept⟩ := build_runs (xs:=x.lane false) graph (path (graph.lanes false) (ys:=[]) rfl)
    (fun _ m => inAll m) l (by simp) (by simp) a (by simp [Blank]) p head nil
  rw [Finset.union_empty] at b bl
  have sub : ∀ w ∈ (x.lane false).toFinset, w ∈ x.all := fun _ m => inAll (List.mem_toFinset.mp m)
  obtain ⟨w,three,j,hd,zero,rt,sv⟩ := start_runs true graph sub b q (kept.2.1.trans top)
  obtain ⟨t,g',u',four,part,layout,clean,ok⟩ := build_runs (xs:=x.lane true) graph
    (path (graph.lanes true) (ys:=[]) rfl) (fun _ m => inAll m) r
    (fun _ n k => d (List.mem_toFinset.mp k) n) sub b bl j hd zero
  have sz := one.output_size
  have sz' := two.output_size
  have sz'' := three.output_size
  rw [Data.all,List.length_append,List.toFinset_append,Finset.union_comm]
  exact ⟨_,_,_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),part,layout,clean,ok.2.1.trans rt,ok.2.2.trans (sv.trans (kept.2.2.trans save))⟩

theorem retire (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) :
    ∃ t, (both release).Runs s t (19*x.all.length+11) s.size ∧
      Split t.heap h f ∧ t.reg 9 = .ptr root := by
  obtain ⟨l,r,d⟩ := distinct graph
  obtain ⟨y,one,p,head,nil,top,_⟩ := start_runs false graph (by simp) a sp cur
  rw [Data.all,List.toFinset_append] at a
  have sub : ∀ w ∈ (x.lane true).toFinset, w ∈ x.all := fun _ m => inAll (List.mem_toFinset.mp m)
  obtain ⟨z,k,two,q,b,kept⟩ := release_runs (xs:=x.lane false) graph (path (graph.lanes false) (ys:=[]) rfl)
    (fun _ m => inAll m) l (fun _ n k => d n (List.mem_toFinset.mp k)) sub a p head nil
  obtain ⟨w,three,j,hd,zero,rt,_⟩ := start_runs true graph sub b q (kept.2.1.trans top)
  obtain ⟨t,g',four,part,layout,ok⟩ := release_runs (xs:=x.lane true) (vs:=∅) graph
    (path (graph.lanes true) (ys:=[]) rfl) (fun _ m => inAll m) r (by simp) (by simp)
    (by rw [Finset.union_empty];exact b) j hd zero
  have sz := one.output_size
  have sz' := two.output_size
  have sz'' := three.output_size
  rw [Data.all,List.length_append]
  rw [layout.restore] at part
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),part,ok.2.1.trans rt⟩

end DCH.Unified.Merger.DisjointCore.Placement
