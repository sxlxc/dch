module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchEffect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open Start.Ticket (caption atEnd Eligible Captured)
open TieBookWrapper (Row)
variable {s t : Bank} {v : Saved} {g h f : Heap} {i : ℕ} {d : Bool} {j : Fin 6} {x : Data}

variable {dest : Map} {ps : List Key} {p : Key}

structure Ready (h : Heap) (v : Saved) (dest : Map) : Prop where
  path : ∀ p, enabled v p → route h v p.2 (dest p)
  live : ∀ p, enabled v p → dest p ∈ h
  clear : ∀ p q, enabled v p → enabled v q → v (caption p.2 0) ≠ .ptr (dest q)

theorem Ready.keep (a : Ready h v dest) (effect : Effect h g v dest ps) : Ready g v dest := by
  refine ⟨?_,fun p e => Finmap.mem_keys.mp (effect.keys.symm ▸ Finmap.mem_keys.mpr (a.live p e)),a.clear⟩
  intro p e
  obtain ⟨_,_,_,_,addr,lk,tab,rd,target⟩ := a.path p e
  obtain ⟨_,new,eq⟩ := effect.record rd
  refine ⟨_,_,_,_,addr,(effect.off _ ?_).trans lk,tab,new,(eq 2 (by decide) (by decide)).trans target⟩
  rintro ⟨q,_,hq,rfl⟩
  exact a.clear p q e hq addr

def command (p : Key) : Code := decideEntry p.1 p.2 (write p.2) (.skip _ _)
def scan : List Key → Code
  | [] => .skip _ _
  | p::ps => .seq tmp (command p) (scan ps)

theorem command_runs (p : Key) (ready : Ready h v dest) (sp : Split s.heap h f)
    (eq : log s = v) :
    ∃ t g, (command p).Runs s t 13 s.size ∧ log t = v ∧ Split t.heap g f ∧
      Effect h g v dest [p] := by
  have test : Eligible (journal s) p.1 p.2 ↔ enabled v p := by rw [journal,eq];rfl
  by_cases yes : enabled v p
  · obtain ⟨t,run,same,split⟩ := write_runs sp eq (ready.path _ yes) (ready.live _ yes)
    refine ⟨_,_,decideEntry_runs (k:=7) _ _ le_rfl ?_,same,split,updated yes (ready.live _ yes)⟩
    rw [ite_eq_left (test.mpr yes)]
    exact run
  refine ⟨s,h,decideEntry_runs (k:=7) _ _ le_rfl ?_,eq,sp,idle h ?_⟩
  · rw [ite_eq_right (mt test.mp yes)]
    exact (Routine.skip_runs s).mono (by decide) le_rfl
  rintro i ⟨q,m,e,_⟩
  exact yes ((List.mem_singleton.mp m) ▸ e)

theorem scan_runs (ps : List Key) (ready : Ready h v dest) (sp : Split s.heap h f)
    (eq : log s = v) :
    ∃ t g, (scan ps).Runs s t (14*ps.length+1) s.size ∧ Split t.heap g f ∧
      Effect h g v dest ps := by
  induction ps generalizing s h with
  | nil => exact ⟨_,_,(Routine.skip_runs s).mono (Nat.zero_le _) le_rfl,sp,idle h (by simp [hit])⟩
  | cons p ps ih =>
    obtain ⟨u,_,first,same,split,head⟩ := command_runs p ready sp eq
    obtain ⟨t,_,second,sep,tail⟩ := ih (ready.keep head) split same
    exact ⟨_,_,(Routine.seq_runs tmp first second).mono (by simp;omega)
      (max_le le_rfl first.output_size),sep,head.join tail⟩

def keys : List Key :=
  (List.finRange 6).map (Prod.mk false) ++ (List.finRange 6).map (Prod.mk true)

theorem mem (p : Key) : p ∈ keys := by
  rcases p with ⟨d,j⟩
  cases d <;> simp [keys]

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
