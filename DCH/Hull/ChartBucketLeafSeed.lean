module

public import DCH.Hull.ChartBucketLeafCells
import Mathlib.Tactic

/-! Account for the new leaf, header and immutable key data in the
existing archive before enrollment. Allocation preserves all old rows
including the caller's pending commands. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic.RecordKeys.HierarchySeekMachine (Held)
open Registry.Native (Mem addKey)
open BucketMemory.Native.Historical (Preserves SideAt)
open Incremental.ResidentBase (Image Stored emptyImage)
open scoped Classical

abbrev Record := Sentinels.Symbolic.RecordKeys.Row

variable {c : Config} {m : Fleet} {h k q : Rows 6} {epoch : Epoch} {l e a r i : ℕ}
variable {v : Row} {fb : Record} {tag : Point→ℕ} {x : Key}

def payloadRows (q : Rows 6) (v : Row) (l e : ℕ) := (q.insert l (cut v)).insert e (side l)

theorem data {j v} (read : h.lookup j=some v) :
    (Arena.project (F:=4) h).lookup j=some (Arena.dataFields v) := by
  rw [Arena.project_lookup,read];rfl

theorem lift_archive (old : Archive c h m epoch q fb) (keep : Preserves h k) :
    Archive c k m epoch q fb := by
  obtain ⟨p,dir,kept,free⟩ := old.index.routing.rows
  have same (i) (hi : i∈c.area m) : k.lookup i=h.lookup i := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (old.index.joint.live hi)
    exact (keep _ _ rd).trans rd.symm
  refine ⟨⟨⟨⟨p,dir,?_,free⟩,old.index.routing.active⟩,old.index.joint.mono same,
    old.index.aligned,old.index.valid,old.index.distinct,old.index.bound⟩,
    old.dense,old.fallback,fun j z rd => keep _ _ (old.reads j z rd),old.apart,old.endpoints,?_⟩
  · intro j z rd
    have hit := kept _ _ rd
    rw [Arena.project_lookup] at hit
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact data (keep _ _ read)
  · intro j live
    obtain ⟨base,b,t,p,n,hd,rest⟩ := old.limits j live
    exact ⟨_,_,_,_,_,keep _ _ hd,rest⟩

theorem Made.vacant (made : Made h k v l e a r) (old : At c h m epoch) :
    Enrol.Vacant c m k r a := by
  have ne := made.apart
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  refine ⟨⟨⟨_,made.node,rfl,rfl⟩,⟨_,made.heap,rfl,rfl,rfl,?_⟩,Stored.empty _,Ne.symm ne.2.2.1,
    by simp,by simp,?_⟩,?_,?_⟩
  · simp [header]
  · simp [Image.points,emptyImage]
  · exact fun hi => made.fresh _ (by simp) (old.joint.live hi)
  · exact fun hi => made.fresh _ (by simp) (old.joint.live hi)

theorem Made.cost (made : Made h k v l e a r) (c : Config) (m : Fleet) :
    c.space k m≤c.space h m+4 := by
  have cover : k.keys\c.area m⊆insert r (insert a (insert e (insert l (h.keys\c.area m)))) := by
    rw [made.live];intro j hj
    simp only [Finset.mem_sdiff,Finset.mem_insert] at hj ⊢;tauto
  have bound := Finset.card_le_card cover
  have one := Finset.card_insert_le l (h.keys\c.area m)
  have two := Finset.card_insert_le e (insert l (h.keys\c.area m))
  have three := Finset.card_insert_le a (insert e (insert l (h.keys\c.area m)))
  have four := Finset.card_insert_le r (insert a (insert e (insert l (h.keys\c.area m))))
  unfold Config.space BucketMemory.Native.overhead
  unfold Config.area at bound one two three four
  omega

theorem Made.extra (made : Made h k v l e a r) (old : Archive c h m epoch q fb) :
    Preserves q (payloadRows q v l e) ∧ Preserves (payloadRows q v l e) k ∧
    Disjoint (payloadRows q v l e).keys (c.area m) ∧
    r∉(payloadRows q v l e).keys ∧ a∉(payloadRows q v l e).keys := by
  have ne := made.apart
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  have miss (j) (hj : j∈[l,e,a,r]) : j∉q.keys := fun hit => made.fresh j hj (Payload.kept old.reads hit)
  have kept : Preserves q (payloadRows q v l e) := by
    intro j z rd
    have aux (i) (hi : i∈[l,e,a,r]) : j≠i := fun eq => miss _ hi (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    exact (Finmap.lookup_insert_of_ne _ (aux e (by simp))).trans
      ((Finmap.lookup_insert_of_ne _ (aux l (by simp))).trans rd)
  have keys : (payloadRows q v l e).keys=insert e (insert l q.keys) := by rw [payloadRows,addKey,addKey]
  refine ⟨kept,?_,?_,?_,?_⟩
  · intro j z rd
    by_cases je : j=e
    · subst j;rw [payloadRows,Finmap.lookup_insert] at rd;exact made.limits.trans rd
    by_cases jl : j=l
    · subst j;rw [payloadRows,Finmap.lookup_insert_of_ne _ je,Finmap.lookup_insert] at rd;exact made.clone.trans rd
    rw [payloadRows,Finmap.lookup_insert_of_ne _ je,Finmap.lookup_insert_of_ne _ jl] at rd
    exact made.earlier _ _ (old.reads _ _ rd)
  · rw [keys]
    apply Finset.disjoint_left.mpr
    intro j hj hit
    rcases Finset.mem_insert.mp hj with eq|mem
    · subst j;exact made.fresh _ (by simp) (old.index.joint.live hit)
    rcases Finset.mem_insert.mp mem with eq|mem
    · subst j;exact made.fresh _ (by simp) (old.index.joint.live hit)
    exact Finset.disjoint_left.mp old.apart mem hit
  · rw [keys];simp [Ne.symm ne.1.2.2,Ne.symm ne.2.1.2,miss r (by simp)]
  · rw [keys];simp [Ne.symm ne.1.2.1,Ne.symm ne.2.1.1,miss a (by simp)]

theorem clone_correct (arg : SideAt fb tag q i (.key x)) (rd : q.lookup i=some v)
    (keep : Preserves q h) (cell : h.lookup l=some (cut v)) :
    SideAt fb tag h l (.key x) ∧ Held (Arena.project h) l 3 .nil := by
  obtain ⟨b',d',w',hit,key1,key2⟩ := (arg.mono keep).1
  rw [data (keep _ _ rd)] at hit
  have eq := Option.some.inj hit
  have copy : Arena.dataFields (F:=4) (cut v)=BTree.Addressed.DirectoryMachine.row
      ((Arena.dataFields (F:=4) v) 0) ((Arena.dataFields (F:=4) v) 1) ((Arena.dataFields (F:=4) v) 2) .nil := by
    funext j;fin_cases j <;> rfl
  rw [eq] at copy
  exact ⟨⟨⟨b',d',.nil,(data cell).trans (congrArg some copy),key1,key2⟩,arg.2⟩,_,data cell,rfl⟩

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
