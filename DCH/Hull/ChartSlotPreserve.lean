module

public import DCH.Hull.ChartSlotTagged
import Mathlib.Tactic

/-! Frame rules for growing the header table and pushing the selected
slot. They inspect only the issued rows. Payload changes at fields
two through four are also permitted. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open scoped Classical

variable {h g : ℕ} {t : Mem} {m k : Rows 6}
  {free : List (Route h)} {ids js : List ℕ} {bs : Buckets (Route h)}
  {r : Route h} {d : Table h} {stack count : Word}

theorem Pool.stable (stored : Pool d m stack count free)
    (same : ∀r,d.Known r → ∀row,m.lookup (d.addr r)=some row →
      ∃v,k.lookup (d.addr r)=some v ∧ v 0=row 0 ∧ v 1=row 1) :
    Pool d k stack count free := by
  obtain ⟨valid,n,rs,order,known,chain,head⟩ := stored
  refine ⟨⟨valid.bound,?_⟩,n,rs,order,known,?_,head⟩
  · intro z hz
    obtain ⟨row,rd,serial_⟩ := valid.read _ hz
    obtain ⟨v,hit,_,number⟩ := same _ hz row rd
    exact ⟨v,hit,number.trans serial_⟩
  · clear order head
    induction rs with
    | nil => trivial
    | cons z rs ih =>
      obtain ⟨⟨row,rd,next⟩,tail⟩ := chain
      obtain ⟨v,hit,link,_⟩ := same _ (known _ (.head _)) row rd
      exact ⟨⟨v,hit,link.trans next⟩,ih (fun _ mem => known _ (.tail _ mem)) tail⟩

theorem Pool.move (stored : Pool d m stack count free)
    (same : ∀r,d.Known r → k.lookup (d.addr r)=m.lookup (d.addr r)) :
    Pool d k stack count free :=
  stored.stable (fun _ known row rd => ⟨row,(same _ known).trans rd,rfl,rfl⟩)

theorem Pool.patch (stored : Pool d m stack count free) (known : d.Known r)
    (notFree : r∉free) (change : Patch m k (.ptr (d.addr r))) :
    Pool d k stack count free := by
  obtain ⟨table,n,rs,order,all_,chain,head⟩ := stored
  refine ⟨change.valid table,n,rs,order,all_,chain.mono ?_,head⟩
  intro i hi
  apply change.outside
  intro eq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  have same : r=z := table.inj known (all_ _ hz) (Word.ptr.inj eq)
  apply notFree
  rw [same,←order]
  exact List.mem_append_left _ hz

theorem Separated.grow (sep : Separated d ids) (tab : d.Valid m)
    (span : ∀ i∈js,i∈ids ∨ i∉m) : Separated d js := by
  intro i hi z hz
  rcases span _ hi with old|fresh
  · exact sep _ old _ hz
  · exact fun eq => fresh (eq.symm ▸ tab.mem hz)

theorem Ready.active (ok : Ready d m t ids bs g r free) :
    r∉free ∧ d.addr r∈m ∧ d.addr r∉(plan g bs).first.map d.addr ∧
      d.addr r∉(plan g bs).tail.flatten.map d.addr := by
  have distinct := ok.distinct
  have unique := ok.unique
  rw [flatten_finish] at distinct unique
  rw [List.map_cons,List.map_append] at unique
  obtain ⟨miss,_⟩ := List.nodup_cons.mp unique
  exact ⟨fun hit => (List.nodup_append.mp distinct).2.2 _ (.head _) r hit rfl,
    ok.pool.table.mem ok.known,fun hit => miss (List.mem_append_left _ hit),
    fun hit => miss (List.mem_append_right _ hit)⟩

theorem Ready.bound (ok : Ready d m t ids bs g r free) :
    ((plan g bs).finish r).flatten.length≤d.next := by
  have sub : (((plan g bs).finish r).flatten.map d.addr).toFinset⊆d.cells := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨z,?_,rfl⟩
    apply ((List.take_prefix _ _).mem_iff_idxOf_lt_length z).mpr
    rw [List.length_take,routes_len,min_eq_left ok.pool.table.bound]
    exact ok.names _ hz
  have bound := Finset.card_le_card sub
  rw [ok.pool.table.space.1,List.toFinset_card_of_nodup ok.unique,List.length_map] at bound
  exact bound

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
