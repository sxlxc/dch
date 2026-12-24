module

public import DCH.Hull.ChartSlotGroveSwap
import Mathlib.Tactic

/-! The rank allocator changes only the designated controller rows. The full hierarchy of both children remains usable after the commit. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Lift
open Wire (workspace workspace_frame workspace_shield)
variable {m z : Rows 6}

theorem At.commit (old : At d H S i A) (off : i∉m.keys)
    (change : FrameChange m z H K) (safe : Shield H K) : At d K S i A := by
  have live := Merger.Physical.SharedHandle.Retained.read_live old.count
  have same := (change.away i live off).2
  obtain ⟨chain,fixed⟩ := safe.chain old.thread.cells
  have rd (j) (hj : j∈i::A.map Merger.Physical.Cell.addr) (f : Fin 9) :
      FingerTree.Code.read K j f=FingerTree.Code.read H j f := by
    have eq : K.lookup j=H.lookup j :=
      (List.mem_cons.mp hj).elim (fun e => e.symm ▸ same) (fixed j)
    rw [FingerTree.Code.read,FingerTree.Code.read,eq]
  exact ⟨⟨old.thread.forward.copy (fun _ hi => rd _ hi _),
    old.thread.backward.copy (fun _ hi => rd _ (by simpa using hi) _),old.thread.unique,chain⟩,
    ⟨chain,old.hull.points,old.hull.handles⟩,
    (rd i List.mem_cons_self _).trans old.count,safe.vertical.paths old.vertical⟩

theorem Family.commit (tree : Family hs m.keys ∅ d H l node X)
    (rank : Over m H) (change : FrameChange m z H K) (safe : Shield H K) :
    Family hs z.keys ∅ d K l node X := by
  induction tree generalizing K with
  | tip live mem _ =>
    refine .tip (live.commit mem.away change safe) ⟨mem.unit,mem.small,?_,?_,?_,?_,by simp⟩ (Finset.empty_subset _)
    · intro x hx
      have eq := (safe.chain live.thread.cells).2 _ (List.mem_map_of_mem hx)
      rw [FingerTree.Code.read,eq];exact mem.bottom _ hx
    · exact (change.away _ (Merger.Physical.SharedHandle.Retained.read_live live.count) mem.away).1
    · intro x hx
      exact (change.away _ (live.thread.cells.live _ (List.mem_map_of_mem hx)) (mem.detached _ hx)).1
    · intro i hi
      obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
      obtain ⟨_,hit,_⟩ := change.tracks.lookup rd
      exact Finmap.mem_of_lookup_eq_some hit
  | branch points size balanced fork left _ apart live index ih₁ ih₂ =>
    have prior := partial_rank rank fork.extends_ left.controller
    have old := workspace_frame fork.extends_ change
    have held := workspace_shield fork.extends_ safe z
    have free : _ := fun h => fork.fresh_ _ (fork.header List.mem_cons_self) (left.controller h)
    exact .branch points size balanced (fork.ranked prior (fun _ _ => id) change safe) (ih₁ prior old held)
      (ih₂ prior old held) apart (live.commit free change safe) index

theorem Rooted.commit (old : Rooted hs m.keys d H w l)
    (rank : Over m H) (change : FrameChange m z H K) (safe : Shield H K) :
    Rooted hs z.keys d K w l := by
  obtain ⟨live,i,A,ptr,tree⟩ := old
  exact ⟨live,i,A,ptr,tree.commit rank change safe⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
