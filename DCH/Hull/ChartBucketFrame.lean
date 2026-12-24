module

public import DCH.Hull.ChartBucketPayload
import Mathlib.Tactic

/-! The packet temporarily extends the read-only archive. All three
kinds of records used by the key comparator have a scalar in field zero.
Consequently no historical key can rely on a temporary list link. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Payload
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic.RecordKeys.PageKeyMachine (PointAt KeyAt CutAt)
open BucketMemory.Native.Historical (SideAt)
open Batch (Cell Edits)
open scoped Classical

variable {c : Config} {fb : Row} {q base h view : Rows 6} {ids : List ℕ} {epoch : Epoch} {m : Fleet}

theorem Temp.free (ok : Temp base q h view ids) (old : At c base m epoch) :
    Disjoint ids.toFinset (c.area m) := ok.physical.fresh.symm.mono_right old.joint.live

theorem Temp.space (ok : Temp base q h view ids) (old : At c base m epoch) :
    c.space h m=c.space base m+ids.length := by
  have eq : h.keys\c.area m=(base.keys\c.area m)∪ids.toFinset := by
    ext i
    have away (hi : i∈ids.toFinset) := Finset.disjoint_left.mp (ok.free old) hi
    rw [ok.physical.keys];simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  have sep : Disjoint (base.keys\c.area m) ids.toFinset := ok.physical.fresh.mono_left Finset.sdiff_subset
  unfold Config.space BucketMemory.Native.overhead
  rw [eq,Finset.card_union_of_disjoint sep,List.toFinset_card_of_nodup ok.unique]
  unfold Config.area
  omega

theorem Temp.routing (ok : Temp base q h view ids) (old : At c base m epoch) :
    Routing c h m epoch := by
  obtain ⟨rows,tree,keep,out⟩ := old.routing.rows
  refine ⟨⟨rows,tree,?_,out⟩,old.routing.active⟩
  intro i row rd
  have live : i∈base.keys := by
    simpa using (show i∈(Arena.project base).keys from Finmap.mem_of_lookup_eq_some (keep _ _ rd))
  rw [Arena.project_lookup,ok.physical.frame _ live,←Arena.project_lookup]
  exact keep _ _ rd

theorem Temp.extend (ok : Temp base q h view ids) (a : Archive c base m epoch q fb) :
    Archive c h m epoch view fb := by
  have old := a.index
  refine ⟨⟨ok.routing old,old.joint.mono (fun j hj => ok.physical.frame j (old.joint.live hj)),
    old.aligned,old.valid,old.distinct,old.bound⟩,a.dense,a.fallback,ok.reads,?_,
    fun j hj => (a.endpoints j hj).mono ok.archive.base,?_⟩
  · rw [ok.archive.keys,Finset.disjoint_union_left]
    exact ⟨a.apart,ok.free old⟩
  · intro j hj
    obtain ⟨row,s,aux,l,r,rd,to_,rk,lo,hi,x,y⟩ := a.limits j hj
    exact ⟨row,s,aux,l,r,ok.physical.base _ _ rd,to_,ok.archive.base _ _ rk,lo,hi,
      x.mono ok.archive.base,y.mono ok.archive.base⟩

def NoScalar (v : Rows 6) (ls : List ℕ) := ∀i∈ls,∀row,v.lookup i=some row → ∀x,row 0≠.scalar x

theorem Built.noScalar {g chunk xs} (b : Built c fb base q h view chunk g ids xs)
    (ptr : ∀x,chunk 0≠.scalar x) : NoScalar view (ids++[g]) := by
  intro i hi row rd x
  rcases List.mem_append.mp hi with present | last
  · exact b.plain i present _ rd x
  · obtain rfl := List.mem_singleton.mp last
    rw [b.group_] at rd
    obtain rfl := Option.some.inj rd
    exact ptr x

theorem scalar_lookup (ok : Added q view ids) (plain : NoScalar view ids)
    {i row x} (rd : (Arena.project view).lookup i=some row) (tagged : row 0=.scalar x) :
    (Arena.project q).lookup i=some row := by
  have live : i∈view.keys := by
    rw [←Arena.project_keys (F:=4) view]
    exact Finmap.mem_of_lookup_eq_some rd
  rw [ok.keys] at live
  rcases Finset.mem_union.mp live with yes | no
  · rw [Arena.project_lookup,←ok.frame _ yes,←Arena.project_lookup];exact rd
  · rw [Arena.project_lookup] at rd
    obtain ⟨full,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
    exact (plain i (List.mem_toFinset.mp no) full hit x tagged).elim

theorem side_only (ok : Added q view ids) (plain : NoScalar view ids) {tag a cut}
    (side : SideAt fb tag view a cut) : SideAt fb tag q a cut := by
  have pt {j z} (hit : PointAt (Arena.project view) j z) : PointAt (Arena.project q) j z := by
    obtain ⟨r,rd,x,y,e⟩ := hit
    exact ⟨r,scalar_lookup ok plain rd x,x,y,e⟩
  have key {j z} (hit : KeyAt (Arena.project view) fb j z) : KeyAt (Arena.project q) fb j z := by
    obtain ⟨l,r,rd,left,right⟩ := hit
    exact ⟨l,r,scalar_lookup ok plain rd rfl,pt left,pt right⟩
  obtain ⟨⟨l,r,aux,rd,left,right⟩,valid⟩ := side
  exact ⟨⟨l,r,aux,scalar_lookup ok plain rd rfl,key left,key right⟩,valid⟩

theorem tree (c : Config) (epoch : Epoch) (xs : Edits) :
    (Batch.result c epoch xs).tree=epoch.tree := by
  induction xs generalizing epoch with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,d⟩ := x
    exact ih (Write.result c epoch i d)

end DCH.Primal.Physical.ChartIndex.Buckets.Payload
