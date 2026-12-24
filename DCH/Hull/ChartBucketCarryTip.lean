module

public import DCH.Hull.ChartBucketSeekBound
public import DCH.Hull.ChartBucketAnchor
import Mathlib.Tactic

/-! Lift an actual published parent into the operand for a higher
page. The ordinary descriptor and historical slot are determined by
the concrete heap, independently of the child type in the lower page. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

abbrev Element := Item ℕ
def Low (h : Rows 4) (r i : ℕ) :=
  ∃b s,HierarchySeekMachine.Held h r 1 (.ptr b) ∧
    HierarchySeekMachine.Held h b 3 (.ptr s) ∧ HierarchySeekMachine.Held h s 2 (.ptr i)
def slot (h : Rows 4) (r : ℕ) := Classical.epsilon (Low h r)

def Tip (fb : Row) (tag : Point→ℕ) (h : Rows 4) (d : ℕ) (z : Element) :=
  Ref id h (.tip z) d ∧ Bounds id (slot h) fb tag h z

variable {fb : Row} {tag : Point→ℕ} {h k : Rows 4} {r d i : ℕ} {z : Element}

theorem field_unique {a f w v} (x : HierarchySeekMachine.Held h a f w)
    (y : HierarchySeekMachine.Held h a f v) : w=v := by
  obtain ⟨u,rd,eq⟩ := x
  obtain ⟨b,hit,ve⟩ := y
  obtain rfl := Option.some.inj (rd.symm.trans hit)
  exact eq.symm.trans ve

theorem low_eq (loc : Low h r i) : slot h r=i := by
  obtain ⟨b,s,one,two,three⟩ := loc
  obtain ⟨q,u,x,y,z⟩ := Classical.epsilon_spec (p:=Low h r) ⟨i,b,s,one,two,three⟩
  obtain rfl := Word.ptr.inj (field_unique one x)
  obtain rfl := Word.ptr.inj (field_unique two y)
  exact Word.ptr.inj (field_unique z three)

theorem to_slot {f : ℕ→ℕ} (old : Bounds id f fb tag h z) : Bounds id (slot h) fb tag h z := by
  refine old.changeSlot ?_
  obtain ⟨b,s,_,one,two,three,_⟩ := old.get
  exact (low_eq ⟨b,s,one,two,three⟩).symm

theorem Tip.mono (old : Tip fb tag h d z) (keep : Kept h k) : Tip fb tag k d z :=
  ⟨old.1.mono keep,to_slot (old.2.mono keep)⟩

theorem fromResident {α : Type} {s : Sentinels.Symbolic.RecordKeys.Store α} {u : Rows 6} {a v n ord nav l}
    (res : NavigationRepack.Resident u r d a v n ord nav)
    (good : Bounds id (fun _ : ℕ => l) fb tag (Arena.project u) (PageResidentMachine.item r s.dir)) :
    Tip fb tag (Arena.project u) d (PageResidentMachine.item r s.dir) := by
  obtain ⟨p,rd,eq⟩ := res.tip.field
  have link : HierarchySeekMachine.Held (Arena.project u) r 3 (.ptr d) :=
    ⟨_,LeafPage.data (NavigationSpliceRepack.localKept _ ord _ _ rd),eq⟩
  obtain ⟨b,i,hit,read,ref⟩ := good.indexed _ List.mem_cons_self
  obtain rfl := Word.ptr.inj (field_unique link ⟨b,hit,read⟩)
  exact ⟨ref,to_slot good⟩

theorem ofPublished {α : Type} {child flags : α→ℕ} {s : Sentinels.Symbolic.RecordKeys.Store α}
    {u : Rows 6} {a v n ord nav w}
    (pub : Published child flags fb tag u r d a v n ord nav s w) :
    Tip fb tag (Arena.project u) d (PageResidentMachine.item r s.dir) := by
  obtain ⟨_,_,_,_,_,_,bound,_⟩ := pub.directory
  exact fromResident (s:=s) pub.resident bound

def location (page : ℕ→ℕ) (k : ℕ) (z : Sentinels.Symbolic.Tree k) :=
  page (Sentinels.Symbolic.self k z).addr
def key (c : Config) (page : ℕ→ℕ) (k : ℕ) (z : Sentinels.Symbolic.Tree k) : Element :=
  Item.named c.tag (location page k) (Sentinels.Symbolic.entry k z)
def datum (c : Config) (r : ℕ) (k : ℕ) (z : Sentinels.Symbolic.Store (Sentinels.Symbolic.Tree k)) : Element :=
  ⟨r,Key.named c.tag z.dir.low,Key.named c.tag z.dir.high⟩

theorem datum_eq {α : Type} (c : Config) (r k) (z : Sentinels.Symbolic.Store (Sentinels.Symbolic.Tree k))
    (f : Sentinels.Symbolic.Tree k→α) :
    PageResidentMachine.item r (Sentinels.Symbolic.RecordKeys.Store.named c.tag f z).dir=datum c r k z := by
  simp [PageResidentMachine.item,datum,Sentinels.Symbolic.RecordKeys.Store.named]

theorem key_node (c : Config) (page : ℕ→ℕ) (k j) (z : Sentinels.Symbolic.Store (Sentinels.Symbolic.Tree k)) :
    key c page (k+1) (j,z)=datum c (page j) k z := rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
