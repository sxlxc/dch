module

public import DCH.Hull.ChartSlotGrovePortalOutside
import Mathlib.Tactic

/-! A point outside the selected pair is absent from all writes during descent, including the two links and the terminal leaf header. -/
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

open Prepare (OutsideTree HeaderFields TaggedRow chain_payload)
open Merger.Physical (Base)
open JoinDelete.Physical.JoinFork (extends_mem)
variable {pt : Point}

theorem Reached.miss (path : Reached hs ranks d p K H node x n J w e S)
    (orig : Extends H D) (tag : TaggedRow D i pt) (miss : pt≠p) : K.lookup i=J.lookup i := by
  induction path with
  | halt => rfl
  | push v _ _ _ _ _ ih =>
    have top : i≠v.x.addr := by
      rintro rfl
      exact miss ((tag.occ orig v.top v.pair.parent.level.cells v.top_level.level).trans v.px)
    have mid : i≠v.y.addr := by
      rintro rfl
      exact miss ((tag.occ orig v.middle v.pair.lowerLevel.level.cells v.mid_level.level).trans v.py)
    have away {a} (ne : i≠a) (Z : Rows 9) (word : Word) :
        (setField Z a 4 word).lookup i=Z.lookup i := by
      unfold setField
      split
      · rfl
      · exact Finmap.lookup_insert_of_ne _ ne
    rw [ih (v.pair.extends_.trans orig),Layer.stack,away mid,away top]

theorem Destination.safe (e : Destination hs ranks d p K) (orig : Extends e.heap D)
    (tag : TaggedRow D i pt) (miss : pt≠p) :
    Descent.Protected K [i] e.scene.x.addr 2 := by
  have before := e.scene.pair.extends_.trans orig
  have ne : i≠e.scene.z.addr := by
    rintro rfl
    exact miss ((tag.occ before e.scene.selected e.scene.selected_tree.current.thread.cells
      e.terminal.origin.1.level).trans e.scene.pz)
  have mid : i≠e.scene.y.addr := by
    rintro rfl
    exact miss ((tag.occ orig e.scene.middle e.scene.pair.lowerLevel.level.cells
      e.scene.mid_level.level).trans e.scene.py)
  have last : i≠e.scene.nodeOf := by
    rintro rfl
    have terminal_ := e.terminal
    cases terminal_ with
    | leaf here top end_ =>
      rcases tag with ⟨_,ptr,_⟩|⟨_,j,ptr,cell⟩
      · cases Option.some.inj (ptr.symm.trans (Merger.Physical.SourceSplice.Extends.read before end_.empty))
      have eq := Word.ptr.inj (Option.some.inj (ptr.symm.trans
        (Merger.Physical.SourceSplice.Extends.read before end_.first)))
      rw [eq] at cell
      exact miss ((cell.unique ((chain_payload e.scene.selected_tree.current.thread.cells
        e.scene.selected).more before)).trans e.scene.pz)
  exact .next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop)
    (fun m => mid (List.mem_singleton.mp m).symm)
    (.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle)
      (fun m => ne (List.mem_singleton.mp m).symm)
      (.done (Merger.Physical.SourceSplice.Extends.read (e.scene.pair.extends_.trans e.more)
        e.terminal.origin.1.level) (fun m => last (List.mem_singleton.mp m).symm)))

theorem Replaced.untouched (call : Replaced hs ranks d p H node x n s t L e S)
    (blank : HeaderFields e.scene) : OutsideTree H L e.scene.lines := by
  obtain ⟨a,done_⟩ := call.run
  refine ⟨call.keys,fun _ h => Merger.Physical.SharedHandle.base_copy h
    (call.trace.coordinates done_ h),?_⟩
  intro q away i tag f ne
  have miss : q≠p := fun eq => away
    (eq.symm ▸ upperVertices_subset _ (mem_upperChain.mp e.scene.hit))
  have avoid := call.trace.miss (Extends.refl _) tag miss
  have live : i∈K.keys := by rw [call.links.keys];exact tag.live
  have outside : i∉(expand e.scene.pair e.more).issued.ownedRows :=
    fun hi => away (tag.owned blank call.trace.enclosed hi)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  have free := e.safe call.trace.enclosed tag miss
  exact (snd.external e.scene.other_side i live outside f).trans
    ((sent.protected_ free _ List.mem_cons_self f ne).trans
      (congrArg (Option.map (fun u : Fin 9 → Word => u f)) avoid))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
