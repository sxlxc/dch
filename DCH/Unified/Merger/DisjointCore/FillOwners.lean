module
public import DCH.Unified.Merger.DisjointCore.OwnerExact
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

open DisjointCoreFront

def beginScan (b : Bool) : Micro := .read 9 (if b then 5 else 4) 0
def fill := Routine.seq 8 ((beginScan false).toRoutine 8) (.seq 8 scan
  (.seq 8 ((beginScan true).toRoutine 8) scan))

theorem begin_runs (b : Bool) (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) :
    ∃ t, ((beginScan b).toRoutine 8).Runs s t 1 s.size ∧ Split t.heap g f ∧
      t.reg 0 = cursor (x.archive b) ∧ preserved s t := by
  let t := s.put 0 (cursor (x.archive b))
  have ev : (beginScan b).exec s = some t := by
    cases b <;> simp [beginScan,Step.exec,t,cur,sp.read (header graph (by simp) a)] <;> rfl
  exact ⟨t,(Step.sound _ _ ev).1,sp,rfl,rfl,rfl,rfl⟩

theorem fill_runs (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) (nil : s.reg 8 = .nil) :
    ∃ t k, fill.Runs s t (38*x.both.length+7) s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset ((owners x).foldl IncidentTable.assign tab) ∧ preserved s t := by
  obtain ⟨y,one,p,hd,save⟩ := begin_runs false graph a sp cur
  obtain ⟨z,k,two,q,b,kept⟩ := scan_runs (os:=x.archive false) graph a p
    (b:=false) (ys:=[]) rfl hd (save.1.trans nil)
  have ok := save.trans kept
  obtain ⟨w,three,j,top,keep⟩ := begin_runs true graph b q (ok.2.1.trans cur)
  obtain ⟨t,g',four,part,layout,done_⟩ := scan_runs (os:=x.archive true) graph b j
    (b:=true) (ys:=[]) rfl top ((ok.trans keep).1.trans nil)
  have sz := one.output_size
  have sz' := two.output_size
  have sz'' := three.output_size
  rw [owners,Data.both,List.filterMap_append,List.foldl_append,List.length_append]
  exact ⟨_,_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),part,layout,(ok.trans keep).trans done_⟩

def populate : TieBookWrapper.Code := .seq 8 (rCopy 0 15)
  (.seq 8 (both build) (.seq 8 (rClear 8) (.seq 8 fill (rCopy 15 0))))

theorem populate_runs (graph : Graph x root h) (sp : Split s.heap h f)
    (cur : s.reg 9 = .ptr root) :
    ∃ t g' k u, populate.Runs s t (15*x.all.length+38*x.both.length+25) (s.size+x.all.length) ∧
      Split t.heap g' f ∧ Placement h k x.all.toFinset u ∧ Blank x.all.toFinset u ∧
      Placement h g' x.all.toFinset ((owners x).foldl IncidentTable.assign u) ∧
      t.reg 9 = .ptr root ∧ t.reg 0 = s.reg 0 := by
  let y := s.put 15 (s.reg 0)
  obtain ⟨z,k,u,go,p,b,bl,top,save⟩ := create (s:=y) graph sp cur
  let w := z.put 8 .nil
  obtain ⟨t,j,run,part,layout,keep⟩ := fill_runs (s:=w) graph b p top rfl
  have sz : z.size ≤ s.size+x.all.length := go.output_size
  have sz' : t.size ≤ z.size := run.output_size
  have sy : y.size = s.size := rfl
  have sw : w.size = z.size := rfl
  refine ⟨_,_,_,_,(Routine.seq_runs 8 (rCopy_runs s 0 15) (Routine.seq_runs 8 go
    (Routine.seq_runs 8 (rClear_runs z 8) (Routine.seq_runs 8 run (rCopy_runs t 15 0))))).mono
    (by omega) (by omega),part,b,bl,layout,keep.2.1.trans top,keep.2.2.trans save⟩

end DCH.Unified.Merger.DisjointCore.Placement
