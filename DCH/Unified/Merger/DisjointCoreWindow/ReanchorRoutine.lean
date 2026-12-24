module
public import DCH.Unified.Merger.DisjointCoreWindow.ReanchorGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Reanchor

open FingerTree24Mut (Step)

open Overlay TreeSplitter

variable {S V T U : Finset Point} {K H : Finset Shortcut} {τ : Params} {high : Bool}
  {e : SiteEnd S V K} {b : BoundRec} {v : Loc} {l old : Line}
  {h f : Heap} {s : Store R_win 10} {stop : Word} {lost : Bool}

def routine : Routine R_win 10 := (patch.toRoutine 8).bank spare

structure Ready (s : Store R_win 10) (h f : Heap) (b : BoundRec) (old : Line)
    (stop : Word) (v : Loc) (l : Line) (lost : Bool) : Prop where
  split : Split s.heap h f
  regs : Ports (windowBank s) b v l lost
  line : b.line = some old
  addr : l.addr = old.addr
  diff : b.addr ≠ l.addr
  rd : h.lookup b.addr = some (boundRow b stop)
  ln : h.lookup l.addr = some (lineRow old)
  cache : ∃ row, s.heap.lookup v.cache = some row ∧ row 6 = .ptr v.addr

theorem routine_runs (ready : Ready s h f b old stop v l lost) :
    ∃ t g, routine.Runs s t 24 s.size ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      g.lookup b.addr = some (boundRow (revised b lost v l) stop) ∧
      g.lookup l.addr = some (lineRow l) ∧
      ∀ i, i ≠ b.addr → i ≠ l.addr → g.lookup i = h.lookup i := by
  obtain ⟨y,ev,hp⟩ := patch_exec ready.regs ready.line ready.addr ready.diff
    (ready.split.read ready.rd) (ready.split.read ready.ln) ready.cache
  have go : (patch.toRoutine 8).Runs (windowBank s) y 24 s.size := (Step.sound _ _ ev).1
  let ext := s.extra (R:=124) (K:=spare)
  have call := (patch.toRoutine 8).bank_runs ext go
  rw [show (windowBank s).extend ext = s from Store.extend_base _] at call
  have m := Finmap.mem_of_lookup_eq_some ready.rd
  have n := Finmap.mem_of_lookup_eq_some ready.ln
  refine ⟨_,patched h b lost v l stop,call,?_,?_,Finmap.lookup_insert _,
    (Finmap.lookup_insert_of_ne _ ready.diff.symm).trans (Finmap.lookup_insert _),?_⟩
  · change Split y.heap _ _
    rw [hp]
    exact (ready.split.insert (ready.split.sep _ n) _).insert (ready.split.sep _ m) _
  · simp only [patched,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr m),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr n)]
  intro i west east
  rw [patched,Finmap.lookup_insert_of_ne _ west,Finmap.lookup_insert_of_ne _ east]

theorem fresh_runs {lo hi : ℝ} (array : ColumnArray (UpperChain U))
    (model : RoofSite S T U H lo hi) (range : e.point.1 ∈ Set.Icc lo hi)
    (valid : array.Valid e.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K)
    (prev : b.matches τ high e)
    (test : lost = decide ((array.vertical e.point.1).2 < e.point.2))
    (ready : Ready s h f b old stop v l lost)
    (hit : ∀ u : Updated T U H e, u.current.inversions = lost.toNat → Contact τ high b v old l u) :
    ∃ t g, ∃ u : Updated T U H e, routine.Runs s t 24 s.size ∧ Split t.heap g f ∧
      g.keys = h.keys ∧ g.lookup b.addr = some (boundRow (revised b lost v l) stop) ∧
      g.lookup l.addr = some (lineRow l) ∧ Aligned τ high (revised b lost v l) u ∧
      ∀ i, i ≠ b.addr → i ≠ l.addr → g.lookup i = h.lookup i := by
  obtain ⟨u,inv⟩ := Updated.fresh e array model range valid shrink
  have eq : u.current.inversions = lost.toNat := by
    rw [test,inv];split <;> rename_i h <;> simp [h]
  obtain ⟨t,g,run,part,sz,rd,ln,away⟩ := routine_runs ready
  exact ⟨t,g,u,run,part,sz,rd,ln,changed prev ready.line (hit u eq) eq,away⟩

end Reanchor
end DCH.Unified.Merger.DisjointCoreWindow
