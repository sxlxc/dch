module

public import DCH.Hull.ChartSlotGroveStrike
public import DCH.Hull.ChartSlotGroveExternal
import Mathlib.Tactic

/-! The exact execution of the terminal pair preserves every row allocated by its pending callers. -/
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


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open Merger.Physical.SharedHandle.Retained (read_live)

namespace Destination

variable (e : Destination hs ranks d p K)

theorem foreign (off : i∉e.heap.keys) :
    Descent.Protected K [i] e.scene.x.addr 2 ∧ i≠d.base p := by
  have lower := e.scene.pair.extends_.trans e.more
  have absent {a : ℕ} (inside : a∈e.heap.keys) : a∉[i] :=
    fun mem => off (List.mem_singleton.mp mem ▸ inside)
  obtain ⟨z,rd⟩ := e.scene.top_level.baseRow
  have cell := e.terminal.origin.1
  have top := e.terminal.origin.2
  obtain ⟨_,count⟩ := top.count
  exact ⟨.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop)
      (absent (read_live e.scene.mid_level.level))
      (.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle)
        (absent (read_live (Merger.Physical.SourceSplice.Extends.read e.scene.pair.extends_ cell.level)))
        (.done (Merger.Physical.SourceSplice.Extends.read lower cell.level)
          (absent (read_live (Merger.Physical.SourceSplice.Extends.read e.scene.pair.extends_ count))))),
    fun eq => off (eq.symm ▸ read_live rd)⟩

theorem Complete.fresh (done_ : e.Complete s t L) (hi : i∈K.keys) (off : i∉e.heap.keys) :
    L.lookup i=K.lookup i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  obtain ⟨safe,ne⟩ := e.foreign off
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
  have away : i∉(expand e.scene.pair e.more).issued.ownedRows :=
    fun hit => off (e.scene.pair.owned_live _ hit)
  have same (f : Fin 9) : FingerTree.Code.read L i f=some (row f) := by
    have prior : FingerTree.Code.read K i f=some (row f) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩
    rw [snd.external e.scene.other_side i hi away]
    by_cases diff : f=6
    · subst f
      obtain ⟨_,_,_,_,change,installed,out,_⟩ := sent.result
      have term := installed.bottom
      rw [out.updated,Descent.unlink_read term.origin.1 (Descent.Vertical.bottom term)]
      simpa [ne] using (change.same i 6 (by decide)).trans prior
    exact (sent.protected_ safe _ List.mem_cons_self f diff).trans prior
  obtain ⟨u,lk,_⟩ := Option.map_eq_some_iff.mp (same 0)
  have eq : u=row := by
    funext f
    exact Option.some.inj ((show FingerTree.Code.read L i f=some (u f) from
      Option.map_eq_some_iff.mpr ⟨_,lk,rfl⟩).symm.trans (same f))
  exact lk.trans (by rw [eq,rd])

end Destination

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
