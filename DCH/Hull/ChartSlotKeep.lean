module

public import DCH.Hull.ChartSlotResult
import Mathlib.Tactic

/-! Project the observed effects of the allocation. All active
slots keep their addresses. Only a retired link may change. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open scoped Classical

variable {h : ℕ} {d e : Table h} {xs ys zs : List (Route h)} {r : Route h}
  {m k : Rows 6} {t : Mem} {old count stack : Word}

theorem Pool.patches (stored : Pool d m stack count xs) (all_ : d.All ys)
    (nd : (ys++xs).Nodup) (change : Patches m k (ys.map d.addr)) :
    Pool d k stack count xs := by
  obtain ⟨valid,num,rs,eq,issued,chain,head⟩ := stored
  refine ⟨change.valid valid,num,rs,eq,issued,chain.mono ?_,head⟩
  intro i hit
  apply change.outside
  intro mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
  obtain ⟨v,hv,same⟩ := List.mem_map.mp mem
  exact (List.nodup_append.mp nd).2.2 _ hv _
    (eq ▸ (show r∈d.Rest rs from List.mem_append_left _ hr))
    (valid.inj (all_ _ hv) (issued _ hr) same)

namespace Allocated

variable (ok : Allocated d m old ys r xs e k t)
include ok

theorem pool : Pool e k (t.reg 0) (t.reg 1) xs := by
  obtain ⟨_,_,issued⟩ := ok.patched
  exact issued.pool

theorem more : d.Extends e := by
  obtain ⟨_,_,issued⟩ := ok.patched
  exact issued.more

theorem known : e.Known r := by
  obtain ⟨_,_,issued⟩ := ok.patched
  exact issued.known

theorem output : t.reg 5=.ptr (e.addr r) ∧ t.reg 6=.scalar (serial r) ∧
    ∃row,k.lookup (e.addr r)=some row ∧ row 1=t.reg 6 := by
  obtain ⟨v,rd,code⟩ := ok.pool.table.read _ ok.known
  obtain ⟨_,_,issued⟩ := ok.patched
  exact ⟨issued.slot,issued.number,v,rd,code.trans issued.number.symm⟩

theorem release (before : Release m old) : Release k (t.reg 2) := by
  obtain ⟨_,change,issued⟩ := ok.patched
  have patch : Patches m _ (ys.map d.addr) := change.batch (fun _ => last_mem)
  have ready := patch.release before
  rcases issued.shape with ⟨_,rfl,eq,_⟩|⟨_,free,_,rfl,eq,_⟩ <;> rw [eq]
  · exact ready
  · exact ready.prepend free

theorem kept {i : ℕ} {row : Row} (read_ : m.lookup i=some row) :
    ∃v,k.lookup i=some v ∧ ∀ f : Fin 6,f≠0 → v f=row f := by
  obtain ⟨w,change,issued⟩ := ok.patched
  obtain ⟨v,rd,agree⟩ := change.kept _ _ read_
  rcases issued.shape with ⟨_,rfl,_⟩|⟨a,free,_,rfl,_⟩
  · exact ⟨v,rd,agree⟩
  · have ne : i≠a := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans rd,agree⟩

theorem outside {i : ℕ} (live : i∈m) (miss : last d.addr ys≠.ptr i) :
    k.lookup i=m.lookup i := by
  obtain ⟨w,change,issued⟩ := ok.patched
  have kept := change.outside i miss
  rcases issued.shape with ⟨_,rfl,_⟩|⟨a,free,_,rfl,_⟩
  · exact kept
  · have mem : i∈w.keys := change.keys.symm ▸ (show i∈m.keys from live)
    exact (Finmap.lookup_insert_of_ne _ (fun eq : i=a => free (eq ▸ mem))).trans kept

theorem chain (all_ : d.All zs) (original : Chain d.addr m zs)
    (dis : List.Disjoint (zs.map d.addr) (ys.map d.addr)) : Chain e.addr k zs := by
  refine Chain.rename (addr:=d.addr) ?_ (fun _ mem => ok.more.held _ (all_ _ mem))
  apply original.mono
  intro i mem
  obtain ⟨_,rd⟩ := original.lookup mem
  exact ok.outside (Finmap.mem_of_lookup_eq_some rd) (fun eq => dis mem (last_mem eq))

theorem cardinality : k.keys.card+d.next=m.keys.card+e.next := by
  obtain ⟨w,change,issued⟩ := ok.patched
  rw [←change.keys]
  rcases issued.shape with ⟨rfl,rfl,_⟩|⟨i,free,rfl,rfl,_⟩
  · rfl
  · have eq : (w.insert i (blank d.next old)).keys=insert i w.keys := by
      ext; simp [Finmap.mem_keys]
    rw [eq,Finset.card_insert_of_notMem free]
    change _=w.keys.card+(d.next+1)
    omega

end Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
