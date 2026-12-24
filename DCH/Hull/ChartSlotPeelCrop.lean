module

public import DCH.Hull.ChartSlotPeelReserved
public import DCH.Hull.ChartSlotGroveTrim
import Mathlib.Tactic

/-! Project the family of a hidden remainder away from the newly reserved payload rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

variable {leaf : ℕ} {bs : List Bill}

open JoinDelete.Physical.JoinFork (extends_mem)
open Lift (trim trim_keys trim_lookup)
variable {pool : Finset ℕ}
namespace Reserved

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
variable {ids : List ℕ} {base child root : ℕ}

def Shells (H : Rows 9) (ids : List ℕ) :=
  ∀i∈ids,∃a,FingerTree.Code.read H i 0=some (.ptr a)

theorem Shells.back (shells : Shells J ids) (more : Extends H J)
    (keep : ids.toFinset⊆H.keys) : Shells H ids := by
  intro i hi
  obtain ⟨a,hit⟩ := shells i hi
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (keep (List.mem_toFinset.mpr hi))
  rw [FingerTree.Code.read,more _ _ rd] at hit
  exact ⟨a,by simpa only [FingerTree.Code.read,rd] using hit⟩

theorem Shells.safe (shells : Shells H ids) {q : ℝ}
    (word : FingerTree.Code.read H i 0=some (.scalar q)) : i∉ids := by
  intro h
  obtain ⟨_,hit⟩ := shells _ h
  cases Option.some.inj (word.symm.trans hit)

theorem rd (free : i∉ids) (f : Fin 9) :
    FingerTree.Code.read (clearedRows H ids) i f=FingerTree.Code.read H i f := by
  rw [FingerTree.Code.read,clearedRows_lookup,ite_eq_right free]
  rfl

def project (pair : Wire.Mounted H J d S T A B i j child leaf root)
    (old : Shells J ids) (hold : ids.toFinset⊆H.keys) :
    Wire.Mounted (clearedRows H ids) (clearedRows J ids) d S T A B i j child leaf root := by
  refine ⟨pair.before,pair.after_,pair.issued,clear_more pair.extends_,?_,?_,?_⟩
  · intro a hi hit
    rw [clearedRows_keys] at hit
    exact pair.fresh_ _ hi (Finset.mem_sdiff.mp hit).1
  · intro a hi
    have free : a∉ids := fun h => pair.fresh_ _ hi (hold (List.mem_toFinset.mpr h))
    rw [clearedRows_lookup,ite_eq_right free];exact pair.read _ hi
  · intro a x y left right
    obtain ⟨u,v⟩ := pair.coords _ _ _ left right
    exact ⟨(rd (old.safe u) _).trans u,(rd (old.safe u) _).trans v⟩

theorem here (shells : Shells H ids) (free : i∉ids) (hit : Occurrence H base node i) :
    Occurrence (clearedRows H ids) base node i := by
  obtain ⟨⟨x,xs⟩,ptr,⟨w,next,arm⟩,top⟩ := hit
  exact ⟨⟨x,(rd (shells.safe xs) _).trans xs⟩,(rd free _).trans ptr,
    ⟨_,(rd free _).trans next,arm⟩,(rd free _).trans top⟩

theorem tip (shells : Shells H ids) (old : At d H S node X) (free : node∉ids)
    (below : ∀x∈X,x.addr∉ids) (bot : ∀x∈X,FingerTree.Code.read H x.addr 5=some .nil) :
    At d (clearedRows H ids) S node X := by
  have same (i) (hi : i∈node::X.map Cell.addr) (f : Fin 9) :
      FingerTree.Code.read (clearedRows H ids) i f=FingerTree.Code.read H i f := by
    apply rd
    rcases List.mem_cons.mp hi with rfl|h
    · exact free
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact below _ hx
  have body : Merger.Physical.Chain (clearedRows H ids) 1 X := by
    apply Merger.Physical.SourceSplice.build_chain _
      ((Merger.Physical.SourceSplice.chain_fields old.thread.cells).copy
        (fun i hi => same _ (.tail _ hi) 1))
    intro y hy
    obtain ⟨ptr,r,lk,x,z⟩ := Chain.hasPayload old.thread.cells hy
    have left : FingerTree.Code.read H y.base 0=some (.scalar y.point.1) :=
      Option.map_eq_some_iff.mpr ⟨_,lk,x⟩
    exact ⟨(rd (below _ hy) _).trans ptr,r,
      by rw [clearedRows_lookup,ite_eq_right (shells.safe left),lk],x,z⟩
  refine ⟨⟨old.thread.forward.copy (fun i hi => same _ hi 1),
    old.thread.backward.copy (fun i hi => same _ (by simpa using hi) 8),
    old.thread.unique,body⟩,⟨body,old.hull.points,old.hull.handles⟩,
    (rd free _).trans old.count,?_⟩
  intro x hx
  obtain ⟨n,path⟩ := old.vertical x hx
  cases path with
  | push _ _ step _ _ => cases Option.some.inj ((bot x hx).symm.trans step)
  | leaf at_ _ last =>
    have loc := here shells (below _ hx) at_
    have header := rd (H:=H) free
    have current := rd (H:=H) (below _ hx)
    exact ⟨0,.leaf loc
      ⟨⟨_,_,(header 1).trans last.first,loc⟩,⟨_,(header 2).trans old.count⟩⟩
      ⟨(current 5).trans last.end_,(current 1).trans last.next,(current 8).trans last.prev,
        (header 1).trans last.first,(header 8).trans last.last,(header 2).trans last.one,
        (header 0).trans last.empty⟩⟩

theorem crop (tree : Family hs (ranks∪ids.toFinset) ∅ d H l node X)
    (shells : Shells H ids) (sep : Disjoint ranks ids.toFinset) :
    Family hs ranks ∅ d (clearedRows H ids) l node X := by
  induction tree with
  | tip live mem _ =>
    have lower (i) (hi : i∉ranks∪ids.toFinset) : i∉ranks ∧ i∉ids :=
      ⟨fun h => hi (Finset.mem_union_left _ h),
        fun h => hi (Finset.mem_union_right _ (List.mem_toFinset.mpr h))⟩
    have old := lower _ mem.away
    have slots_ := fun x hx => lower _ (mem.detached x hx)
    refine .tip (tip shells live old.2 (fun x hx => (slots_ x hx).2) mem.bottom)
      ⟨mem.unit,mem.small,fun x hx => (rd (slots_ x hx).2 _).trans (mem.bottom x hx),
        old.1,fun x hx => (slots_ x hx).1,?_,by simp⟩ (Finset.empty_subset _)
    rw [clearedRows_keys]
    exact fun _ hi => Finset.mem_sdiff.mpr
      ⟨mem.controller (Finset.mem_union_left _ hi),Finset.disjoint_left.mp sep hi⟩
  | branch points size balanced fork left _ apart _ index ih₁ ih₂ =>
    have held := Finset.Subset.trans Finset.subset_union_right left.controller
    have prior := shells.back fork.extends_ held
    let fresh := project fork shells held
    have a := ih₁ prior
    have b := ih₂ prior
    have lc := a.current
    have rc := b.current
    exact .branch points size balanced fresh a b apart
      ⟨fresh.parent.level,fresh.currentImage.upperHull,
        Option.map_eq_some_iff.mpr ⟨_,fresh.parent.data,rfl⟩,
        Prepare.Operand.Index.paths fresh lc.hull rc.hull lc.vertical rc.vertical⟩ index
end Reserved

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
