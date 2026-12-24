module
public import DCH.Unified.Merger.DisjointCoreWindow.TraceEnds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open DCH.JoinDelete.Physical (Directory)
namespace Scrubbing

structure Loaded (x : Data) (s : State) : Prop where
  sites : ∀ p ∈ sitePorts, s.reg p = .nil ∨ ∃ z ∈ x.both, s.reg p = .ptr z.addr
  guards : ∀ p ∈ ([45,46,47] : List Port), ∃ v ∈ x.all, s.reg p = optPtr v.shortcut

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {d : Bool} {p : Point} {h g k f : Heap} {s : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {base tab : IncidentTable}
  {dead : Finset ℕ} {state : State}

theorem loaded (stage : OwnerStage D r I K u cost d p pkt h f x a lo hi s) :
    Loaded x (windowBank s) := by
  obtain ⟨_,_,_,_,prep,_⟩ := stage.history
  obtain ⟨t,read,eq⟩ := stage.readback.2
  have side := anchor_lane prep.near
  constructor
  · intro i m
    rcases port_input stage i m with nil|⟨j,mj,rd⟩
    · exact .inl nil
    rw [both_eq] at mj
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp mj
    exact .inr ⟨z,n,rd⟩
  intro i m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨lo,inAll (side (by simp)),(congrFun eq 10).trans read.neighborhood.left.1⟩
  · exact ⟨a.pivot,inAll (side (by simp)),(congrFun eq 11).trans read.neighborhood.center.1⟩
  exact ⟨hi,inAll (side (by simp)),(congrFun eq 12).trans read.neighborhood.right.1⟩

theorem all_paths (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (input : Loaded x state) (nil : state.reg 4 = .nil) :
    ∃ dest, ∀ q ∈ jobs, Ready state k (tag x tab) dest q := by
  have valid (q : Job) (m : q ∈ jobs) : 5 ≤ q.port.val ∧
      ∃ w, Trace k (tag x tab) (state.reg q.port) q.path q.cut w := by
    rcases List.mem_append.mp m with guard|site
    · have atGuard (i : Port) (n : i ∈ ([45,46,47] : List Port)) :
          ∃ w, Trace k (tag x tab) (state.reg i) [] true w := by
        obtain ⟨v,mv,e⟩ := input.guards i n
        rw [e]
        exact ⟨_,.done _,linked_target live log mv⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at guard
      rcases guard with rfl|rfl|rfl
      · exact ⟨by decide,atGuard 45 (by simp)⟩
      · exact ⟨by decide,atGuard 46 (by simp)⟩
      exact ⟨by decide,atGuard 47 (by simp)⟩
    obtain ⟨i,mi,n⟩ := List.mem_flatMap.mp site
    obtain ⟨high,entry⟩ : ∃ high, q ∈ ends i (field high) :=
      (List.mem_append.mp n).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    have safe := ports_safe i mi
    have port : q.port = i := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at entry
      rcases entry with rfl|rfl|rfl <;> rfl
    rw [port]
    refine ⟨safe,?_⟩
    rcases input.sites i mi with e|⟨z,mz,e⟩
    · rw [e];exact ⟨_,Trace.empty⟩
    rw [e]
    have rows := trace_end live log mz high
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at entry
    rcases entry with rfl|rfl|rfl
    · exact ⟨_,rows.origin⟩
    · exact ⟨_,rows.segment⟩
    exact ⟨_,rows.shortcut⟩
  let dest : Targets := fun q => if m : q ∈ jobs then (valid q m).2.choose else .nil
  refine ⟨dest,fun q m => ⟨(valid q m).1,?_,?_⟩⟩
  · rw [nil,show dest q = _ from dite_eq_left m]
    exact (valid q m).2.choose_spec.path
  rw [show dest q = _ from dite_eq_left m]
  exact (valid q m).2.choose_spec.target

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
