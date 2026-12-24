module
public import DCH.Unified.Merger.DisjointCore.Live
public import DCH.Unified.Merger.DisjointCore.HitScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Origins
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open DisjointCoreFront
def populate : TieBookWrapper.Code := .seq 8 Placement.populate
  (.seq 8 (rCopy 0 15) (.seq 8 (rClear 8) (.seq 8 fill (.seq 8 Hits.fill (rCopy 15 0)))))

theorem populate_runs {I H u} (graph : Graph x root h) (logic : Logical x I H u)
    (initial : Hits.Seed x)
    (sp : Split s.heap h f) (cur : s.reg 9 = .ptr root) :
    ∃ t g' tab, populate.Runs s t (15*x.all.length+152*x.both.length+48) (s.size+x.all.length) ∧
      Split t.heap g' f ∧ LiveGraph x root h g' tab ∧
      t.reg 9 = .ptr root ∧ t.reg 0 = s.reg 0 := by
  obtain ⟨y,k,g,tb,go,p,a,bl,b,top,save⟩ := Placement.populate_runs graph sp cur
  let w := (y.put 15 (y.reg 0)).put 8 .nil
  obtain ⟨t,j,run,part,layout,keep⟩ := fill_runs (s:=w) graph b p top rfl
  have sz := go.output_size
  have sz' : t.size ≤ y.size := run.output_size
  have sw : w.size = y.size := rfl
  have sy : (y.put 15 (y.reg 0)).size = y.size := rfl
  have origins := exact_origins graph logic bl
  obtain ⟨z,l,scan,out,placed,held⟩ := Hits.fill_runs graph initial layout
    (fun _ m => blank_after_origins bl _ m) part (keep.2.1.trans top) keep.1
  have sz'' := scan.output_size
  have size : z.size ≤ t.size := sz''
  refine ⟨_,_,_,(Routine.seq_runs 8 go (Routine.seq_runs 8 (rCopy_runs y 0 15)
    (Routine.seq_runs 8 (rClear_runs (y.put 15 (y.reg 0)) 8)
      (Routine.seq_runs 8 run (Routine.seq_runs 8 scan (rCopy_runs z 15 0)))))).mono
    (by omega) (by omega),out,⟨graph,placed,?_,?_,Hits.indexed initial _⟩,
      held.2.1.trans (keep.2.1.trans top),held.2.2.trans (keep.2.2.trans save)⟩
  · intro v m
    rw [Hits.table,ite_eq_left m]
    have o := owners_same x.both (Placement.slots_exact graph logic a bl m)
    exact ⟨o.left,o.right,o.before,o.after⟩
  intro v m b i
  rw [Hits.table,ite_eq_left m]
  exact origins v m b i

end DCH.Unified.Merger.DisjointCore.Origins
