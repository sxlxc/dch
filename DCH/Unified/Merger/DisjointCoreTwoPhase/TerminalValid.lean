module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EmptyDrain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch Fusion DCH.Unified.JoinDelete
namespace Phase
variable {s t : State} {z : SiteData} {p q l r w : Word} {b : Phase.Queue}

private theorem terminal_registers {u : State} (pop : Popped (ready s w) u z p q l r w)
    (data : LocalInput (ready s w) u z p q l r w .terminal) :
    ∃ v k, finishTerminal.Runs u v k (s.size+1) ∧
      saved v (arg 9) = .nil ∧ v.reg (port 0) = w := by
  cases data with
  | terminal input tail nil emp items =>
    obtain ⟨v,one,keep,_⟩ := terminalRoutine_runs input (pop.handle.trans nil) emp items
    let j := v.put (slot (Emit.source 3)) (v.reg (port 3))
    let a := j.put (port 0) (j.reg (slot (arg 8)))
    let b := a.put (slot (arg 3)) (a.reg (slot anchor))
    have two := rCopy_runs v (port 3) (slot (Emit.source 3))
    have three := rCopy_runs j (slot (arg 8)) (port 0)
    have last := rCopy_runs a (slot anchor) (slot (arg 3))
    have go := Routine.seq_runs (port 27)
      (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)) last
    have sz : u.size ≤ s.size := pop.size
    have sz' : v.size ≤ u.size+1 := one.output_size
    have zero : saved v (arg 9) = .nil := (congrFun keep _).trans input.nil
    have next : saved v (arg 8) = w := (congrFun keep _).trans tail
    refine ⟨b,_,go.mono le_rfl ?_,?_,?_⟩
    · have : a.size = v.size := rfl
      have : j.size = v.size := rfl
      omega
    · simp (disch := first | exact apart _ _ | apply slots_ne; decide) only
        [b,a,j,reg_saved,Store.put,Function.update_of_ne]
      exact zero
    simp (disch := first | exact separate _ _ | apply slots_ne; decide) only
      [b,a,j,Store.put,Function.update_of_ne,Function.update_self]
    exact next

theorem terminal_body (tag : action z = .terminal) (ptr : s.reg (port 0) = .ptr z.addr)
    (data : SiteReady (ready s w) z p q l r w) :
    ∃ t k, body.Runs s t k (s.size+1) ∧ saved t (arg 9) = .nil ∧ t.reg (port 0) = w := by
  obtain ⟨_,lo⟩ := data.lo
  obtain ⟨_,hi⟩ := data.hi
  obtain ⟨u,one,keep,hp,cur,tail,fl,root,code⟩ := popAndClassifyRoutine_runs data.cur data.site lo hi
  have popped : Popped (ready s w) u z p q l r w :=
    ⟨hp,keep,cur,tail,fl,root,code,one.output_size⟩
  obtain ⟨v,pop,call⟩ := route_runs branch Dispatch.tags popped (by simp [tag,Dispatch.tags])
  have local_ := data.localData v pop
  rw [tag] at local_ call
  obtain ⟨t,_,go,zero,head⟩ := terminal_registers pop local_
  have step := Routine.seq_runs (port 27) one (call (Nat.le_succ _) go)
  have run := Routine.seq_runs (port 27) (prepare_runs ptr data.site).1 step
  exact ⟨t,_,run.mono le_rfl (by change max s.size (max s.size (s.size+1)) ≤ _;omega),zero,head⟩

private theorem terminal_cases (tag : action z = .terminal)
    (ptr : s.reg (port 0) = .ptr z.addr) (data : SiteReady (ready s .nil) z p q l r .nil)
    (h : Reach s [z] t b) :
    (t = s ∧ b = input [z]) ∨
    (b.todo = [] ∧ b.tested = 0 ∧ b.picked = 0 ∧ t.size ≤ s.size+1 ∧
      saved t (arg 9) = .nil ∧ t.reg (port 0) = .nil) := by
  obtain ⟨v,_,go,zero,head⟩ := terminal_body tag ptr data
  induction h with
  | base => exact .inl ⟨rfl,rfl⟩
  | @step a c u y p' q' l' r' w' tail done tested picked sites spent k _ _ _ out run ih =>
    rcases ih with ⟨rfl,e⟩|⟨e,_⟩
    · cases e
      have eq := same_result run go
      subst c
      rw [tag] at out
      cases out
      exact .inr ⟨by rw [next,tag];rfl,rfl,by rw [next,tag];rfl,go.output_size,zero,head⟩
    cases e

theorem valid_terminal (tag : action z = .terminal) (ptr : s.reg (port 0) = .ptr z.addr)
    (zero : saved s (arg 9) = .nil) (data : SiteReady (ready s .nil) z p q l r .nil) :
    Valid s [z] (s.size+1) 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t b h
    rcases terminal_cases tag ptr data h with ⟨rfl,_⟩|⟨_,_,_,_,nil,_⟩ <;> assumption
  · intro t b h
    rcases terminal_cases tag ptr data h with ⟨rfl,rfl⟩|⟨_,a,b,sz,_⟩
    · exact ⟨Nat.le_succ _,le_rfl,le_rfl⟩
    exact ⟨sz,a.le,b.le⟩
  · intro t _ _ _ h
    rcases terminal_cases tag ptr data h with ⟨_,e⟩|⟨_,_,_,_,_,head⟩
    · cases e
    exact head
  intro t y tail done a b h
  rcases terminal_cases tag ptr data h with ⟨rfl,e⟩|⟨e,_⟩
  · cases e
    exact ⟨by rw [tag];exact le_rfl,ptr,_,_,_,_,_,data.site,data⟩
  cases e

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
