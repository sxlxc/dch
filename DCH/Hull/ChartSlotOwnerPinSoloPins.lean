module

public import DCH.Hull.ChartSlotOwnerPinSoloSlice
import Mathlib.Tactic

/-! Pin every new occurrence at the very same owner slot and retain all surviving pins, including those of unrelated ranks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

theorem Slice.labels (sl : Slice big at_ t K left xs ys q) :
    (left++xs++ys).map Merger.Physical.Cell.point =
      chain (v.erase p big live).ret (Slot.target v p live) := by
  obtain ⟨current,eq⟩ := sl.now
  rw [←eq]
  exact current.hull.points

theorem Slice.alive (sl : Slice big at_ t K left xs ys q)
    {x : Merger.Physical.Cell} (in_ : x∈xs) :
    x.point∈chain (v.erase p big live).ret (Slot.target v p live) := by
  rw [←sl.labels]
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ in_))

theorem Slice.distinct (sl : Slice big at_ t K left xs ys q) :
    ((left++xs++ys).map Merger.Physical.Cell.point).Nodup := by
  rw [sl.labels]
  exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))

theorem Slice.unchanged (sl : Slice big at_ t K left xs ys q)
    (fr : Context at_ T₀) (grow : Extends T₀ K)
    (old : Pins v db g book m H d)
    {u : Route (epochHeight j)} (hu : u∈(v.erase p big live).ret.data.frame.epoch.head.ranks.flatten)
    (current : Root d K ((v.erase p big live).ret.data.frame.epoch.head.blocks.get u).lines
      (content m db u).block)
    (x : Merger.Physical.Cell) (hx : x∈current.cells) (off : x∉xs) :
    ∃row,book.lookup (g x.point)=some row ∧ row 0=.ptr (db.addr u) ∧ row 1=.ptr x.addr := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  rw [ranks] at hu
  by_cases eq : u=Slot.target v p live
  · subst u
    obtain ⟨before,old_⟩ := sl.was
    obtain ⟨after_,new_⟩ := sl.now
    rw [same_root current after_ rfl rfl,new_] at hx
    apply old _ hu before x
    rw [old_]
    simp only [List.mem_append,List.mem_cons] at hx ⊢;tauto
  obtain ⟨_,⟨other⟩⟩ := fr.other u hu eq
  have preserved := old u hu (other.move fr.old (e:=d) (fun _ _ => rfl))
  have labels := congrArg (fun b : Block rep => UpperChain b.lines) (others u eq)
  have cells := same_root current (other.move grow (e:=d) (fun _ _ => rfl)) rfl labels
  exact preserved _ (cells ▸ hx)

theorem Slice.pins (sl : Slice big at_ t K left xs ys q)
    (fr : Context at_ T₀) (grow : Extends T₀ K)
    (old : Pins v db g book m H d)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (write : Planted g xs (t.reg 8) book next) :
    Pins (v.erase p big live).ret db g next m K d := by
  obtain ⟨ranks,_,_⟩ := erase_order v p big live
  have selected : Slot.target v p live∈(v.erase p big live).ret.data.frame.epoch.head.ranks.flatten :=
    by rw [ranks];exact Slot.target_active v p live
  intro u hu current x hx
  have point : x.point∈chain (v.erase p big live).ret u := by
    unfold chain;rw [←current.hull.points];exact List.mem_map_of_mem hx
  by_cases hit : g x.point∈(xs.map Merger.Physical.Cell.point).map g
  · obtain ⟨_,mem,addr⟩ := List.mem_map.mp hit
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    have visible := sl.alive hy
    have same : y.point=x.point := dir.distinct (member visible) (member point) addr
    have eq := unique selected hu (same ▸ visible) point
    subst u
    obtain ⟨after_,new_⟩ := sl.now
    rw [same_root current after_ rfl rfl,new_] at hx
    have here : y∈left++xs++ys := List.mem_append_left _ (List.mem_append_right _ hy)
    have exact_ : y=x := List.inj_on_of_nodup_map sl.distinct here hx same
    subst y
    obtain ⟨row,_,now⟩ := write.set x hy
    rw [sl.slot] at now
    exact ⟨_,now,rfl,rfl⟩
  · rw [write.outside _ hit]
    exact sl.unchanged fr grow old hu current x hx (fun h => hit
      (List.mem_map_of_mem (List.mem_map_of_mem h)))

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
