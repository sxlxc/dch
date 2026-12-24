module

public import DCH.Hull.ChartSlotGrovePersistence
public import DCH.Hull.ChartSlotGroveSwap
public import DCH.Hull.ChartSlotSoloSubframe
import Mathlib.Tactic

/-! A ranked descent only writes back links on occurrences. The terminal deletion may unlink the deleted base in field six, leaving all six projected rank fields intact. -/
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

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

open JoinDelete.Physical.JoinFork (extends_mem)

theorem Family.not_rank (tree : Family hs ranks pool d H l node X) (hx : x∈X) : x.addr∉ranks := by
  cases tree with
  | tip _ mem _ => exact mem.detached _ hx
  | branch _ _ _ fork lhs _ _ _ _ =>
    exact fun hit => fork.fresh_ _ (fork.upper (List.mem_map_of_mem hx)) (lhs.controller hit)

theorem Layer.not_owned (v : Layer hs ranks d p H) (hi : i∈ranks) :
    i∉v.pair.issued.ownedRows :=
  fun hit => v.pair.fresh_ _ hit (v.lhs.controller hi)

theorem Reached.rank (path : Reached hs ranks d p K H node x n J w e S)
    (hi : i∈ranks) : K.lookup i=J.lookup i := by
  induction path with
  | halt => rfl
  | push v _ more _ _ _ ih =>
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (v.lhs.controller hi)
    exact ih.trans ((v.below more _ _ rd).trans ((v.pair.extends_.trans more) _ _ rd).symm)

namespace Destination
variable (e : Destination hs ranks d p K)

theorem rank_free (hi : i∈ranks) : Descent.Protected K [i] e.scene.x.addr 2 := by
  have middle : e.scene.y.addr∉[i] := fun mem =>
    e.scene.not_owned hi (List.mem_singleton.mp mem ▸ e.scene.pair.lower (List.mem_map_of_mem e.scene.middle))
  have cell : e.scene.z.addr∉[i] := fun mem =>
    e.scene.selected_tree.not_rank e.scene.selected ((List.mem_singleton.mp mem).symm ▸ hi)
  have leaf : e.scene.nodeOf∉[i] := fun mem =>
    e.scene.selected_tree.detached ((List.mem_singleton.mp mem).symm ▸ hi)
  exact .next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop) middle
    (.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle) cell
      (.done (Merger.Physical.SourceSplice.Extends.read (e.scene.pair.extends_.trans e.more)
        e.terminal.origin.1.level) leaf))

theorem Complete.keys (done_ : e.Complete s t L) : K.keys ⊆ L.keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := done_.result.path.records
  exact snd.grows e.scene.other_side

theorem Complete.rank (done_ : e.Complete s t L) (hi : i∈ranks) (f : Fin 9) (ne : f≠6) :
    FingerTree.Code.read L i f=FingerTree.Code.read K i f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  have live := extends_mem (e.scene.pair.extends_.trans e.more) (e.scene.lhs.controller hi)
  have away : i∉(expand e.scene.pair e.more).issued.ownedRows := e.scene.not_owned hi
  rw [snd.external e.scene.other_side i live away]
  exact sent.protected_ (e.rank_free hi) _ List.mem_cons_self f ne

end Destination

theorem Replaced.keys (out : Replaced hs ranks d p H node x n s t L e S) : H.keys ⊆ L.keys := by
  obtain ⟨_,done_⟩ := out.run
  rw [←out.links.keys]
  exact done_.keys e

theorem Replaced.rank (out : Replaced hs ranks d p H node x n s t L e S) (hi : i∈ranks)
    (f : Fin 9) (ne : f≠6) :
    FingerTree.Code.read L i f=FingerTree.Code.read H i f := by
  obtain ⟨_,done_⟩ := out.run
  rw [done_.rank e hi f ne,FingerTree.Code.read,out.trace.rank hi]
  rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
