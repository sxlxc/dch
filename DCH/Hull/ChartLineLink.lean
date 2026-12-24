module

public import DCH.Hull.ChartLineCell
import Mathlib.Tactic

/-! Install the origin pointer in the ticket. This updates only field four of that one old row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


def linked (h m : Rows 6) (a : ℕ) (v : Record) :=
  m.insert a (Function.update v 4 (.ptr (fresh h)))

theorem New.link (add : New c h m d db i p) (old : Registry.Native.At c.registry c.extra h db)
    (unused : ¬ c.line i) (rd : h.lookup a=some v) (away : a∉storage c.registry) :
    Change c (attach c d i) h (linked h m a v) db a i p := by
  have live : a∈h.keys := Finmap.mem_of_lookup_eq_some rd
  have prior : m.lookup a=some v := (add.same live).trans rd
  have ne : fresh h≠a := fun eq => fresh_free h (eq.symm ▸ live)
  obtain ⟨F,num,apart,keys,space⟩ := add.storage
  have outside (l) (hl : l∈(blank h).keys) (miss : l∉storage c.registry) : l∉storage d := by
    rw [space];exact mt Finset.mem_union.mp (not_or.mpr ⟨miss,Finset.disjoint_left.mp apart hl⟩)
  have keep (l) (hl : l∈h.keys) := outside l
    (by rw [blank_keys];exact Finset.mem_insert_of_mem hl)
  have ext := keep a live away
  have free := outside (fresh h) (by rw [blank_keys];exact Finset.mem_insert_self ..)
    (fun m => fresh_free h (BucketMemory.Native.storage_live old m))
  have total : (linked h m a v).keys=insert (fresh h) h.keys∪F := by
    rw [linked,addKey,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some prior),keys,blank_keys]
  have on_ : Ref.line i∈d.nodes.live := by rw [add.live];exact Finset.mem_insert_self ..
  have desc : d.nodes.address (.line i)≠a :=
    fun eq => ext (eq ▸ (show d.nodes.address (.line i)∈storage d from loc_mem _ on_ none))
  obtain ⟨head,here,back,x,y⟩ := add.head
  refine ⟨?_,add.closed,?_,fun _ hu => add.old _ hu,add.live,keep,rfl,⟨on_,_,fresh h,_,head,Finmap.lookup_insert _,
    rfl,(Finmap.lookup_insert_of_ne _ ne).trans add.back,rfl,free,
    (Finmap.lookup_insert_of_ne _ desc).trans here,back,x,y⟩,?_,?_,?_,?_,.inr ⟨d,rfl,unused,head,(Finmap.lookup_insert_of_ne _ desc).trans here,back⟩⟩
  · apply add.registry.mono
    intro j r hr
    exact Finmap.lookup_insert_of_ne _ (fun eq => ext (eq ▸ loc_mem _ hr _))
  · intro j hj
    refine ⟨?_,add.old _ hj⟩
    change Ref.line j∈d.nodes.live
    rw [add.live];exact Finset.mem_insert_of_mem hj
  · intro l hl other
    exact (Finmap.lookup_insert_of_ne _ other).trans (add.same hl)
  · intro w read
    cases Option.some.inj (rd.symm.trans read)
    exact ⟨_,Finmap.lookup_insert _,fun j hj => Function.update_of_ne hj ..⟩
  · rw [total]
    exact (Finset.subset_insert ..).trans Finset.subset_union_left
  · rw [total]
    have a := Finset.card_union_le (insert (fresh h) h.keys) F
    rw [Finset.card_insert_of_notMem (fresh_free h)] at a
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
