module

public import DCH.Hull.ChartSlotOwnerPinPrice
import Mathlib.Tactic

/-! The two terminal cases share one release and credit calculation. Their exact journal and preserved occurrence pins are included in the result. -/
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

variable {t : Desk} {z k : Rows 6} {K : Rows 9} {mate' : ℕ → ℕ}
  {fb : Fallback} {big : 256≤j} {live : p∈v.data.live}

theorem dormant_subset (keep : Survives H K) (S : Finset Point) (p : Point) :
    dormant H d S ⊆ dormant K d (S.erase p) := by
  intro i hi
  obtain ⟨_,b,node,old,off⟩ := Finset.mem_filter.mp hi
  have now := keep b node i old
  obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp now.payload
  exact Finset.mem_filter.mpr ⟨Finmap.mem_of_lookup_eq_some rd,_,_,now,
    fun q hq => off q (Finset.mem_of_mem_erase hq)⟩

structure Returned (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (c : Config) (fb : Fallback)
    (d : JoinDelete.Physical.Directory) (g : Point → ℕ) (book frame w z : Rows 6)
    (H K : Rows 9) (mate : ℕ → ℕ) (t : Desk) : Prop where
  queue : ReadyQueue c z fb (t.reg 19) (Journal.emitErase v p big live).journal.ret
  heap : t.heap=z ∪ (book ∪ frame)
  free : z.Disjoint (book ∪ frame)
  reused : let b := (v.erase p big live).ret
           ∃k mate', Lift.Layout c b d db ids t k z K mate' (some fb) ∧
            Pins b db g book k K d ∧ Spared H w mate K z mate'
  stable : Survives H K
  simple : Visible v p live → rankZero v p live

theorem Returned.prepaid (res : Returned v p big live db ids c fb d g book frame w z H K mate t)
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (cap : t.size ≤ s.size + 5) :
    reserve z K d (v.erase p big live).ret.data.live ≤ reserve w H d v.data.live + 5 := by
  rw [private_size eq dis,private_size res.heap res.free] at cap
  have bound := Finset.card_le_card (dormant_subset (d:=d) res.stable v.data.live p)
  rw [erased_live]
  unfold reserve
  omega

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
