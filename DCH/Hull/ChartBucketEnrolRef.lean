module

public import DCH.Hull.ChartBucketIndex
import Mathlib.Tactic

/-! Register a descriptor for either a resident page or an input line. Track the four fresh cells and the two coordinates carried by the descriptor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Enrol
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open Registry.Native hiding At
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom)
open scoped Classical

theorem storage_iff (d : Registry.Native.Directory) (i : ℕ) :
    i∈storage d ↔ ∃k r,r∈d.nodes.live ∧ loc d k r=i := by
  constructor
  · intro hit
    rcases Finset.mem_union.mp hit with desc|lanes
    · exact ⟨none,Finset.mem_image.mp desc⟩
    have any (k : Lane) (mem : i∈d.area k) :
        ∃j r,r∈d.nodes.live ∧ loc d j r=i := ⟨some k,Finset.mem_image.mp mem⟩
    rcases Finset.mem_union.mp lanes with ac|se
    · rcases Finset.mem_union.mp ac with a|c;exact any .actual a;exact any .canonical c
    · exact any .settled se
  · rintro ⟨k,r,hr,rfl⟩
    exact loc_mem _ hr _

structure Extended (c : Config) (u : Ref) (r : ℕ) (h k : Rows 6) (db : Registry.State) (d : Registry.Native.Directory)
    (row : Fin 6→Word) (x y : Word) : Prop where
  registry : Registry.Native.At d (moreExtra c.extra u) k db
  closed : Closed d db
  live : d.nodes.live=insert u c.registry.nodes.live
  old : ∀v∈c.registry.nodes.live,d.nodes.address v=c.registry.nodes.address v
  head : ∃v,k.lookup (d.nodes.address u)=some v ∧ v 3=.ptr r ∧ v 4=x ∧ v 5=y
  back : k.lookup r=some (Function.update row 4 (.ptr (d.nodes.address u)))
  same : ∀i∈h.keys,i≠r → k.lookup i=h.lookup i
  storage : ∃F : Finset ℕ,F.card=4 ∧ Disjoint h.keys F ∧ k.keys=h.keys∪F ∧
    BucketMemory.Native.storage d=BucketMemory.Native.storage c.registry∪F

variable {c : Config} {u : Ref} {r : ℕ} {db : Registry.State}

theorem register_ref (s : Registry.Native.Mem) (v : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Closed c.registry db) (unused : u∉c.registry.nodes.live) (free : r∉storage c.registry)
    (row : Fin 6→Word) (read : s.heap.lookup r=some row) (ptr : s.reg 0=.ptr r) :
    ∃t d,(register (isHead u)).Runs s t 51 (s.size+4) ∧ Extended c u r s.heap t.heap db d row (s.reg 1) (s.reg 2) ∧
      t.reg 0=.ptr r := by
  obtain ⟨b,a,f,alloc,built,descriptor,kept⟩ := allocation_runs s u r ptr
  let d := extendedDirectory c.registry u (index a f) (built.fresh_for v) built.injective
  have address (j x) : loc d j x=if x=u then index a f j else loc c.registry j x := by
    cases j <;> exact Function.update_apply ..
  have first : d.nodes.address u=a := (address none _).trans (by simp [index])
  have old (j x) (hx : x∈c.registry.nodes.live) : loc d j x=loc c.registry j x := by
    rw [address,ite_eq_right (fun (eq : x=u) => (unused (show u∈c.registry.nodes.live from eq ▸ hx)).elim)]
  obtain ⟨after_,bounded⟩ := built.enrol v closed unused
  have live := Finmap.mem_of_lookup_eq_some read
  have page := (built.unchanged _ live).trans read
  let t : Registry.Native.Mem := ⟨b.reg,b.heap.insert r (Function.update row 4 (.ptr a))⟩
  have exec : (Script.atom (.write 0 4 3) : Registry.Native.Code).exec b=some t := by
    simp [Script.exec,Atom.exec,t,kept,ptr,page,descriptor]
  have all_ := Routine.seq_runs 13 alloc ((Script.atom (.write 0 4 3) : Registry.Native.Code).sound 13 exec).1
  have no (j) : index a f j≠r := fun eq => built.unused _ (active a f j) (eq ▸ live)
  have registered : Registry.Native.At d (moreExtra c.extra u) t.heap db := by
    apply after_.mono
    intro j x hx
    change x∈insert u c.registry.nodes.live at hx
    apply Finmap.lookup_insert_of_ne
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x;rw [address];simpa using no j
    · rw [old _ _ mem];exact fun eq => free (eq ▸ loc_mem _ mem _)
  obtain ⟨hdr,rd,fields⟩ := built.header
  let F := (addresses a (lanes f)).toFinset
  refine ⟨t,d,all_.mono (by decide) (max_le le_rfl alloc.output_size),
    ⟨registered,bounded,rfl,old none,⟨hdr,?_,fields.1,fields.2.1,fields.2.2.1⟩,?_,?_,F,?_,?_,?_,?_⟩,kept.trans ptr⟩
  · rw [first];exact (Finmap.lookup_insert_of_ne _ (show a≠r from no none)).trans rd
  · rw [first];exact Finmap.lookup_insert _
  · exact fun i hi ne => (Finmap.lookup_insert_of_ne _ ne).trans (built.unchanged i hi)
  · exact List.toFinset_card_of_nodup built.distinct
  · exact Finset.disjoint_right.mpr fun i hi => built.unused _ (List.mem_toFinset.mp hi)
  · change (b.heap.insert r _).keys=_
    rw [addKey,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some page),built.keys]
  · ext i
    have loc_le (j) : loc d j u=index a f j := by rw [address];simp
    have allF : i∈F ↔ ∃j,index a f j=i := by
      constructor
      · intro hi
        simp only [F,List.mem_toFinset,addresses,lanes,List.map_cons,List.map_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl
        · exact ⟨none,rfl⟩
        · exact ⟨some .settled,rfl⟩
        · exact ⟨some .canonical,rfl⟩
        · exact ⟨some .actual,rfl⟩
      · rintro ⟨j,rfl⟩;exact List.mem_toFinset.mpr (active _ _ _)
    rw [storage_iff,Finset.mem_union,storage_iff,allF]
    constructor
    · rintro ⟨j,x,hx,rfl⟩
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x;exact Or.inr ⟨j,(loc_le _).symm⟩
      · exact Or.inl ⟨j,x,mem,(old _ _ mem).symm⟩
    · rintro (⟨j,x,hx,rfl⟩|⟨j,rfl⟩)
      · exact ⟨j,x,Finset.mem_insert_of_mem hx,old _ _ hx⟩
      · exact ⟨j,_,Finset.mem_insert_self ..,loc_le _⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Enrol
