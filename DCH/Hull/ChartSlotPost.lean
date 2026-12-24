module

public import DCH.Hull.ChartSlotCarry
import Mathlib.Tactic

/-! The batch walk and allocator together preserve the rank
headers and the active slot lists which are outside the full prefix. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open scoped Classical

variable {h g : ℕ} {s t : Mem} {m k : Rows 6}
  {xs ys zs : List (Route h)} {ids : List ℕ} {bs : Buckets (Route h)}
  {r : Route h} {d e : Table h} {old : Word}

def Separated (d : Table h) (ids : List ℕ) : Prop :=
  ∀ i∈ids,∀ z,d.Known z → i≠d.addr z

theorem Separated.disjoint (apart : Separated d ids) (all_ : d.All xs) :
    List.Disjoint ids (xs.map d.addr) := by
  intro i hi hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
  exact apart _ hi _ (all_ _ hr) rfl

namespace Result
variable (ok : Result d m old ys r xs e k t)
include ok

theorem pool : Pool e k (t.reg 0) (t.reg 1) xs := by
  obtain ⟨_,_,issued⟩ := ok.update
  exact issued.pool

theorem more : d.Extends e := by
  obtain ⟨_,_,issued⟩ := ok.update
  exact issued.more

theorem known : e.Known r := by
  obtain ⟨_,_,issued⟩ := ok.update
  exact issued.known

theorem output : t.reg 5=.ptr (e.addr r) ∧ t.reg 6=.scalar (serial r) ∧
    ∃row,k.lookup (e.addr r)=some row ∧ row 1=t.reg 6 := by
  obtain ⟨_,_,issued⟩ := ok.update
  exact issued.output

theorem ends : t.reg 3=first d.addr ys ∧ t.reg 4=last d.addr ys := by
  obtain ⟨_,_,issued⟩ := ok.update
  exact ⟨issued.head,issued.tail⟩

theorem release (before : Release m old) : Release k (t.reg 2) := by
  obtain ⟨_,change,issued⟩ := ok.update
  exact issued.release (change.release before)

theorem cardinality : k.keys.card+d.next=m.keys.card+e.next := by
  obtain ⟨_,change,issued⟩ := ok.update
  rw [←change.keys]
  exact issued.cardinality

theorem kept {i : ℕ} {row : Row} (read_ : m.lookup i=some row) :
    ∃v,k.lookup i=some v ∧ ∀ f : Fin 6,f≠0 → v f=row f := by
  obtain ⟨_,change,issued⟩ := ok.update
  obtain ⟨u,rd,same⟩ := change.kept _ _ read_
  obtain ⟨v,hit,held⟩ := issued.kept rd
  exact ⟨v,hit,fun f ne => (held f ne).trans (same f ne)⟩

theorem outside {i : ℕ} (live : i∈m) (miss : i∉ys.map d.addr) :
    k.lookup i=m.lookup i := by
  obtain ⟨w,change,issued⟩ := ok.update
  have mem : i∈w.keys := change.keys.symm ▸ (show i∈m.keys from live)
  exact (issued.outside mem (fun eq => miss (last_mem eq))).trans (change.outside i miss)

theorem chain (all_ : d.All zs) (original : Chain d.addr m zs)
    (dis : List.Disjoint (zs.map d.addr) (ys.map d.addr)) : Chain e.addr k zs := by
  refine Chain.rename (addr:=d.addr) ?_ (fun _ mem => ok.more.held _ (all_ _ mem))
  apply original.mono
  intro i mem
  obtain ⟨_,rd⟩ := original.lookup mem
  exact ok.outside (Finmap.mem_of_lookup_eq_some rd) (dis mem)

theorem away {i : ℕ} (live : i∈m) (outside_ : ∀ z,d.Known z → i≠d.addr z) :
    ∀ z,e.Known z → i≠e.addr z := by
  obtain ⟨w,change,alloc⟩ := ok.update
  obtain ⟨v,patch,issued⟩ := alloc.patched
  have mem : i∈v.keys := by rw [patch.keys,change.keys];exact live
  rcases issued.shape with ⟨rfl,_⟩|⟨a,free,rfl,_,_,hit⟩
  · exact outside_
  intro z hz
  change serial z<d.next+1 at hz
  by_cases eq : z=r
  · subst z
    change i≠Function.update d.addr r a r
    rw [Function.update_self]
    exact fun e => free (e ▸ mem)
  · have known_ : d.Known z := lt_of_le_of_ne (Nat.le_of_lt_succ hz)
      (fun e => eq (serial_inj (e.trans hit.symm)))
    rw [(Table.extend_old hit a).held z known_]
    exact outside_ z known_

theorem separated (live : ∀ i∈ids,i∈m) (old_ : Separated d ids) : Separated e ids :=
  fun i mem => ok.away (live i mem) (old_ i mem)

theorem headers (tab : Blocks.Table d.addr m ids bs) (known_ : d.All bs.flatten)
    (dis : List.Disjoint ids (ys.map d.addr)) : Blocks.Table e.addr k ids bs := by
  induction tab with
  | empty => exact .empty
  | @cons i b ids bs hdr _ ih =>
    obtain ⟨row,rd,hd,tl,sz,link⟩ := hdr
    have eq := ok.outside (Finmap.mem_of_lookup_eq_some rd) (dis (List.mem_cons_self))
    have same : ∀ z∈b,e.addr z=d.addr z := fun _ mem =>
      ok.more.held _ (known_ _ (List.mem_flatten.mpr ⟨b,.head _,mem⟩))
    refine .cons ⟨row,eq.trans rd,hd.trans (first_congr same).symm,
      tl.trans (last_congr same).symm,sz,link⟩ (ih ?_ (fun _ hit => dis (.tail _ hit)))
    intro z hz
    exact known_ z (List.mem_append_right _ hz)

end Result

theorem Ranked.headers (rank : Ranked d m ids bs xs)
    (ok : Result d m old (plan g bs).retired r zs e k t) :
    Blocks.Table e.addr k ids bs := by
  apply ok.headers rank.header rank.names
  intro i hi hit
  apply rank.apart hi
  rw [plan_partition g bs,List.map_append,List.map_append]
  exact List.mem_append_left _ (List.mem_append_left _ hit)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
