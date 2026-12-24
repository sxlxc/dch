module

public import DCH.Hull.ChartBucketGrow
import Mathlib.Tactic

/-! A new resident has zero stored credit. Its slot and four registration
rows add a constant to the space bound independently of the size of the
chart. No previous address enters the mutable area except the two rows
that the allocator reserved for the resident and its header. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Enrol
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open BucketMemory.Native (storage overhead capacity)
open Incremental.ResidentBase (Image emptyImage)
open ResidentFleet (region assets)
open scoped Classical

variable {c : Config} {m : Fleet} {h k : Rows 6} {epoch : Epoch} {u r a : ℕ} {d : Book}
variable {row : Fin 6→Word} {db : DB}

theorem Added.free (add : Added c u r h k db d row) (v : Vacant c m h r a)
    (root : Word) {i} (live : i∈h.keys) (notPage : i≠r) (notHeader : i≠a) (out : i∉c.area m) :
    i∉(expand c d u r root).area (extend m r a) := by
  obtain ⟨F,_,clear,_,used⟩ := add.storage
  change i∉region (insert r c.pages) (extend m r a)∪BucketMemory.Native.storage d
  rw [v.region',used]
  simp only [Config.area,BucketMemory.Native.area,Finset.mem_union,Finset.mem_insert] at out ⊢
  have free := Finset.disjoint_left.mp clear live
  tauto

theorem Vacant.capacity' (v : Vacant c m h r a) :
    capacity (insert r c.pages) (extend m r a)=capacity c.pages m+2 := by
  have same : capacity c.pages (extend m r a)=capacity c.pages m := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [ResidentCommands.summary,extend,Function.update_of_ne (fun (eq : i=r) => v.new (eq ▸ hi))]
  unfold capacity ResidentCommands.capacity at same ⊢
  rw [Finset.sum_insert v.new,same]
  simp [ResidentCommands.summary,extend,start,Image.points,emptyImage,Nat.add_comm]

theorem Added.space (add : Added c u r h k db d row) (v : Vacant c m h r a) (root : Word) :
    (expand c d u r root).space k (extend m r a)≤c.space h m+6 := by
  obtain ⟨F,four,_,keys,used⟩ := add.storage
  have smaller : k.keys\(expand c d u r root).area (extend m r a)⊆h.keys\c.area m := by
    intro i hi
    change i∈k.keys\(region (insert r c.pages) (extend m r a)∪BucketMemory.Native.storage d) at hi
    rw [keys,v.region',used] at hi
    simp only [Config.area,BucketMemory.Native.area,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert] at hi ⊢
    tauto
  have cnt := Finset.card_le_card smaller
  have cost : (BucketMemory.Native.storage d).card≤(BucketMemory.Native.storage c.registry).card+4 := by
    rw [used,←four];exact Finset.card_union_le ..
  change (k.keys\(expand c d u r root).area (extend m r a)).card+(BucketMemory.Native.storage d).card+
    capacity (insert r c.pages) (extend m r a)≤(h.keys\c.area m).card+(BucketMemory.Native.storage c.registry).card+capacity c.pages m+6
  rw [v.capacity']
  omega

theorem Vacant.assets' (v : Vacant c m h r a) :
    assets (insert r c.pages) (extend m r a)=assets c.pages m := by
  have same : assets c.pages (extend m r a)=assets c.pages m := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [extend,Function.update_of_ne (fun (eq : i=r) => v.new (eq ▸ hi))]
  unfold assets at same ⊢
  rw [Finset.sum_insert v.new,same]
  simp [extend,start,Image.credit,Image.points,emptyImage]

theorem Added.potential (add : Added c u r h k epoch.db d row) (old : At c h m epoch)
    (v : Vacant c m h r a) (unused : ¬c.active u) (root : Word) :
    (expand c d u r root).potential (extend m r a) epoch=c.potential m epoch := by
  have heads : (expand c d u r root).heads=insert u c.heads := by
    ext i
    simp only [Config.mem_heads,Finset.mem_insert]
    exact add.head_iff _
  have eq := (dormant old unused).2.2
  have miss : u∉c.heads := fun hit => unused (Config.mem_heads.mp hit)
  have same : (expand c d u r root).assets (extend m r a)=c.assets m := v.assets'
  unfold Config.potential BucketMemory.bad
  rw [heads,Finset.sum_insert miss,eq,zero_add,same]
  rfl

end DCH.Primal.Physical.ChartIndex.Buckets.Enrol
