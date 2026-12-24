module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Wire
import all DCH.Unified.Merger.DisjointCoreBack.Pipeline
import Mathlib.Tactic

/-! Return both physical registers to the caller of the classified
edit routine. The middle routine controls every unused scratch word. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open WireToBack
open Start.Probe (TableWidth)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev extra (N : ℕ) := WireToBackWidth + N
abbrev width (N : ℕ) := TableWidth + extra N
abbrev State (N : ℕ) := Store (width N) 10
abbrev Code (N : ℕ) := Routine (width N) 10

def arg (N : ℕ) (i : Fin 140) : Fin (width N) := Fin.castAdd (extra N) (Start.editArg i)
def ports (N : ℕ) : Fin WireToBackWidth ↪ Fin (width N) :=
  ⟨fun i => Banks.right TableWidth _ (Fin.castAdd N i),fun _ _ eq =>
    Fin.castAdd_inj.mp ((Banks.right _ _).injective eq)⟩

def bank {N : ℕ} (s : State N) := RegisterMap.gather (ports N) s

def finish (N : ℕ) (flip : Bool) (action : Repair.Suite) : Code N :=
  .seq (arg N 19) (RegisterMap.program (Repair.wire flip action) (ports N))
    (.seq (arg N 19)
      (rCopy (ports N ⟨0,by have := WireToBack.room;omega⟩) (arg N 0))
      (rCopy (ports N ⟨9,by have := WireToBack.room;omega⟩) (arg N 9)))

theorem finish_runs {action : Repair.Suite} {N : ℕ} {flip : Bool} {s : State N} {t : Store WireToBackWidth 10}
    {n peak : ℕ} (run : (Repair.wire flip action).Runs (bank s) t n peak) :
    ∃ z, (finish N flip action).Runs s z (n+4) peak ∧ z.heap = t.heap ∧
      z.reg (arg N 0) = t.reg ⟨0,by have := WireToBack.room;omega⟩ ∧
      z.reg (arg N 9) = t.reg ⟨9,by have := WireToBack.room;omega⟩ := by
  let a : Fin WireToBackWidth := ⟨0,by have := WireToBack.room;omega⟩
  let b : Fin WireToBackWidth := ⟨9,by have := WireToBack.room;omega⟩
  let u := RegisterMap.store (ports N) s.reg t
  let y := u.put (arg N 0) (u.reg (ports N a))
  have first := RegisterMap.runs _ (ports N) s.reg run
  rw [bank, RegisterMap.store_gather] at first
  have copy := rCopy_runs u (ports N a) (arg N 0)
  have last := rCopy_runs y (ports N b) (arg N 9)
  have su : u.size ≤ peak := first.output_size
  have sy : y.size ≤ peak := su
  have ne : arg N 9 ≠ arg N 0 := by
    intro e
    have bad := congrArg Fin.val e
    change 9 = 0 at bad
    contradiction
  have diff : ports N b ≠ arg N 0 := by
    intro e
    have bad := congrArg Fin.val e
    change TableWidth + 9 = 0 at bad
    omega
  have pair := DisjointCoreBack.copies u (c:=ports N a) ne diff
  exact ⟨_,(Routine.seq_runs (arg N 19) first (Routine.seq_runs (arg N 19) copy last)).mono
    (by omega) (max_le le_rfl (max_le su sy)),rfl,
    pair.1.trans (RegisterMap.inside ..),pair.2.trans (RegisterMap.inside ..)⟩

variable {P : Invariant} {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k front phase : ℕ} {h f : Heap} {w : SpineBack.Window} {s out : Start.Memory}
  {job : Start.Work root I J K G u side flip q L h f s out}

theorem WireInput.finishPending {action : Repair.Suite} {N A work : ℕ} {m : State N}
    (a : WireInput P d k A work job (bank m) action)
    (past : TipHistory job.x I K)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (entry : m.size ≤ A*(volume I+L.length)+f.keys.card) :
    ∃ t u' k' h' n, (Finish.finish N flip action).Runs m t (n+4)
      (space A * (volume I+L.length)+f.keys.card) ∧
      t.reg (arg N 9) = .ptr root ∧ (∃ x masks, Codec.Pending P d root J G u' k' h' x masks ∧ MaskData job x masks) ∧
      Output flip d I J G q u' t.heap h' f (t.reg (arg N 0)) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      work+n+k' ≤ k+time A (C_back+P.pricing.rate)*units I J L := by
  obtain ⟨b,v,k',h',n,go,top,rep,ret,stable,paid⟩ := a.runsPending past edit dir entry
  obtain ⟨t,run,heap,ptr,rootAt⟩ := finish_runs go
  exact ⟨t,v,k',h',n,run,rootAt.trans top,rep,by rw [ptr,heap];exact ret,stable,paid⟩

theorem WireInput.finish {action : Repair.Suite} {N A work : ℕ} {m : State N}
    (a : WireInput P d k A work job (bank m) action)
    {prior : ℕ} (ready : StrongReady P d root I K u prior h)
    (edit : PerturbedEdit I K side q L J G flip)
    (dir : DirStored10 d f (I.points ∪ L.toFinset))
    (entry : m.size ≤ A*(volume I+L.length)+f.keys.card) :
    ∃ t u' k' h' n, (Finish.finish N flip action).Runs m t (n+4)
      (space A * (volume I+L.length)+f.keys.card) ∧
      t.reg (arg N 9) = .ptr root ∧ Funded P d root J G u' k' h' ∧
      Output flip d I J G q u' t.heap h' f (t.reg (arg N 0)) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      work+n+k' ≤ k+time A (C_back+P.pricing.rate)*units I J L := by
  obtain ⟨b,v,k',h',n,go,top,rep,ret,stable,paid⟩ := a.runs ready edit dir entry
  obtain ⟨t,run,heap,ptr,rootAt⟩ := finish_runs go
  exact ⟨t,v,k',h',n,run,rootAt.trans top,rep,by rw [ptr,heap];exact ret,stable,paid⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
