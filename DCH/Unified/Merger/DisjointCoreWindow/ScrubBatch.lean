module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubVisit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath

namespace Scrubbing

variable {s : State} {h f : Heap} {kind : KindAt} {dest : Targets} {qs : List Job}

theorem batch_exec (sp : Split s.heap h f) (nil : s.reg 0 = .nil)
    (input : ∀ q ∈ qs, Ready s h kind dest q) :
    ∃ t g, (batch qs).exec s = some t ∧ Split t.heap g f ∧ Effect s t h g kind dest qs := by
  induction qs generalizing s h with
  | nil =>
    exact ⟨s,h,rfl,sp,fun _ _ _ => rfl,rfl,fun _ _ => rfl,fun i r lk => by simp [lk]⟩
  | cons q qs ih =>
    obtain ⟨v,k,one,part,stage⟩ := visit_exec sp nil (input q List.mem_cons_self)
    obtain ⟨t,g,two,out,last⟩ := ih part ((stage.regs 0 (by decide) (by decide)).trans nil)
      (fun j m => (input j (.tail _ m)).move stage)
    exact ⟨t,g,by rw [batch,Step.exec,one,Option.bind_some,two],out,stage.cons last⟩

theorem follow_cost (js : List (Fin 10)) :
    (follow js).cost = 4*js.length ∧ (follow js).allocs = 0 := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    simp only [follow,Step.cost,Step.allocs,ih.1,ih.2,List.length_cons]
    omega

theorem batch_cost (short : ∀ q ∈ qs, q.path.length ≤ 6) :
    (batch qs).cost ≤ 281*qs.length ∧ (batch qs).allocs = 0 := by
  induction qs with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨cost,room⟩ := ih (fun j m => short j (.tail _ m))
    have len := short _ List.mem_cons_self
    obtain ⟨size,space⟩ := scrub_price q.cut
    rw [batch,Step.cost,Step.allocs,visit]
    simp only [Step.cost,Step.allocs,space,room,(follow_cost _).1,(follow_cost _).2,List.length_cons]
    split_ifs at size <;> omega

def run : Step 124 10 := .seq (.clear 0) (batch jobs)

theorem price : run.cost ≤ 54797 ∧ run.allocs = 0 := by
  have sizes (ps : List Port) :
      (ps.flatMap fun p => ends p 2 ++ ends p 3).length = 6 * ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      rfl
  have len : jobs.length = 195 := by rw [jobs,List.length_append,sizes];rfl
  have short : ∀ q ∈ jobs, q.path.length ≤ 6 := by
    intro q m
    rcases List.mem_append.mp m with base | sites
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at base
      rcases base with rfl|rfl|rfl <;> decide
    obtain ⟨p,_,m⟩ := List.mem_flatMap.mp sites
    simp only [ends,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;> simp
  obtain ⟨work,size⟩ := batch_cost short
  rw [len] at work
  rw [run,Step.cost,Step.allocs,size]
  exact ⟨Nat.add_le_add_left work _,rfl⟩

theorem run_exec (sp : Split s.heap h f) (input : ∀ q ∈ jobs, Ready s h kind dest q) :
    ∃ t g, run.exec s = some t ∧ Split t.heap g f ∧ Effect (s.put 0 .nil) t h g kind dest jobs := by
  have ready (q) (m : q ∈ jobs) : Ready (s.put 0 .nil) h kind dest q := by
    have a := input q m
    have ne : q.port ≠ 0 := by
      have hi := a.high
      intro eq;rw [eq] at hi;contradiction
    exact ⟨a.high,by simp [Store.put,ne];exact a.path,a.target⟩
  rw [run,Step.exec,Step.exec,Option.bind_some]
  exact batch_exec (s:=s.put 0 .nil) sp rfl ready

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
