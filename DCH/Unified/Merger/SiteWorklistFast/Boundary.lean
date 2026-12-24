module
public import DCH.Unified.Merger.SiteWorklistFast.Commit
public import DCH.Unified.Merger.SiteWorklistFast.Stack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

def rayStepRoutine (back : Bool) := seq (embed (pop.toRoutine 33))
  (seq (SiteWorklist.Ray.establishCode back) (embed (push.toRoutine 33)))

theorem rayStepRoutine_runs {base : Rows 10} {s : Memory} {x : Site} {xs ys : List Site}
    {e : SiteWorklist.Ray.Exit} (st : Stacks base (view s) (x::xs) ys) (store : e.Stored base x) :
    ∃ t, (rayStepRoutine e.back).Runs s t (SiteWorklist.Ray.fee*e.charge+67) s.size ∧
      Stacks base (view t) (e.update x::xs) ys ∧ t.size ≤ s.size := by
  obtain ⟨nil,g,out,rep⟩ := st
  obtain ⟨u,a,f,run,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
  obtain ⟨m,start,em⟩ := embed_runs (s:=s) run
  subst u
  have inc : Seed.Contains base m.heap := by
    intro i r lk
    have read := tail.includes i r (out.includes i r lk)
    change (view m).heap.lookup _ = _
    rw [h,Finmap.lookup_union_right (fun p => d i p (Finmap.mem_of_lookup_eq_some read)),read]
  obtain ⟨v,scan,heap,prepared,z,keep⟩ := SiteWorklist.Ray.establish_runs ld (store.mono inc)
  have own : Owns (e.update x) a := by cases b : e.back <;> simp [SiteWorklist.Ray.Exit.update,b];all_goals exact one
  have rest : FastWorklistRep g (e.update x).cell.nextSite xs f := by
    rw [ld.next] at tail
    cases b : e.back <;> simpa [SiteWorklist.Ray.Exit.update,b] using tail
  have hv : (view v).heap = a ∪ f := heap.trans h
  obtain ⟨y,go,after,k⟩ := push_runs prepared hv d own rest
  obtain ⟨t,fin,eq⟩ := embed_runs (s:=v) go
  subst y
  have sz₀ : (view s).size = s.size := rfl
  have sz₁ : (view m).size = m.size := rfl
  have sz₂ : (view v).size = m.size := congrArg (fun f : Rows 10 => f.keys.card) heap
  refine ⟨t,(Routine.seq_runs (bank 33) start (Routine.seq_runs (bank 33) scan fin)).mono
    (by omega) (by omega),⟨?_,g,?_,after⟩,?_⟩
  · rw [k 33 (by decide) (by decide),z,n,nil]
  · rw [k 34 (by decide) (by decide),keep,o];exact out
  have hsize : t.size ≤ (view v).size+1 := fin.output_size
  omega

end DCH.Unified.Merger.SiteWorklistFast
