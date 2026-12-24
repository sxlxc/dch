module

public import DCH.Hull.ChartSlotOwnerPinSoloPrior
import Mathlib.Tactic

/-! Build the retirement stack before the first splice. Its entries are fresh outside all packed rows and remain valid after the two-level edit. -/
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

open Buckets.Packet (LineStack)
variable {u : Desk} {z k : Rows 6} {nextMate : ℕ → ℕ}

def keepStack : Note := assign (.copy 0 34)
def collect : Code37 := .seq 0 (saveRanks.code 0)
  (.seq 0 (oldSource.code 0) (.seq 0 (Writer.gone.bank 21)
    (.seq 0 (keepStack.code 0) (returnRanks.code 0))))

theorem union_grow (ext : Preserves w k) (dis : k.Disjoint frame) :
    Preserves (w ∪ frame) (k ∪ frame) := by
  intro i row rd
  by_cases mem : i∈w
  · rw [Finmap.lookup_union_left mem] at rd
    have hit := ext _ _ rd
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]
  rw [Finmap.lookup_union_right mem] at rd
  rw [Finmap.union_comm_of_disjoint dis,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]

theorem protected_stack (keep : Kept H w mate K z nextMate) :
    Preserves (fixedRows H w mate) (fixedRows K z nextMate) := by
  intro i row rd
  rw [fixedRows,Buckets.PairPage.mask_lookup] at rd ⊢
  have off : i∉packedRows H mate := by intro h;rw [ite_eq_left h] at rd;cases rd
  rw [ite_eq_right off] at rd
  obtain ⟨eq,live⟩ := keep.spare i (Finmap.mem_of_lookup_eq_some rd) (avoid_packed.mp off)
  rw [ite_eq_right (avoid_packed.mpr live),eq,rd]

set_option maxRecDepth 4096 in
theorem collect_runs (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p) (seen : Visible v p live) :
    let ps := prior v p live
    ∃t k,collect.Runs s t (35*ps.length+53) (s.size+ps.length) ∧
      t.heap=k ∪ (book ∪ frame) ∧ k.Disjoint (book ∪ frame) ∧ Preserves w k ∧
      Lift.Layout c v d db ids t m k H mate (some fb) ∧
      t.reg 33=incidence c p ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      LineStack c (fixedRows H k mate) (t.reg 34) (ps.map c.tag).reverse := by
  obtain ⟨a,read_,heap,rel,stored,line,src⟩ := old_source s ok (Layout.opened eq dis apart)
    old origin arg seen
  obtain ⟨_,_,state⟩ := ok.ranks
  have release : Release w (a.reg 15) := rel.symm ▸ ok.ranks.release
  obtain ⟨b,k,run,room,ext,_,stack⟩ :=
    Writer.gone_runs (a.base (R:=16) (K:=21)) (frame:=book ∪ frame)
      ⟨heap.trans eq,dis,release,packed_live state.start.data.heap⟩ src
  let u : Desk := b.extend (a.extra (R:=16) (K:=21))
  let t := u.put 34 (u.reg 0)
  have saved : Shelved s t :=
    ⟨stored.level,stored.root,stored.lo,stored.hi,stored.rel,stored.top,stored.bottom⟩
  have bank := Writer.gone.bank_runs (a.extra (R:=16) (K:=21)) run
  rw [Store.extend_base] at bank
  have after_ : (keepStack.code 0).Runs u t 1 u.size :=
    (keepStack.sound 0 (show keepStack.exec u=some t from rfl)).1
  have full := Routine.seq_runs 0 (shelved s).1 (Routine.seq_runs 0 read_
    (Routine.seq_runs 0 bank (Routine.seq_runs 0 after_ (restored t))))
  have size : a.size=s.size := congrArg (fun x : Rows 6 => x.keys.card) heap
  have cap : u.size≤a.size+(prior v p live).length := bank.output_size
  refine ⟨restoredRanks t,k,full.mono (by omega) ?_,room.heap,room.apart,ext,
    extend_layout ok ext room.release saved.saved saved.top saved.bottom,line.trans arg,
    saved.top,saved.bottom,stack⟩
  change max s.size (max s.size (max (a.size+_) (max u.size u.size)))≤_
  omega

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
