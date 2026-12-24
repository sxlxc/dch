module

public import DCH.Hull.ChartEpochMount
import Mathlib.Tactic

/-! Framed point-list maintenance at either fixed epoch. The 44-tick
insertion allocates one live row. The 37-tick erasure follows a known
locator, patches its neighbors, and keeps the tombstone on the chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a b : Tagged hs hp j} {h frame : Rows 6} {v : Image a}
  {H : Header K}

structure Added (H : Header K) (v : Image a) (p : Point) (s : Memory K 6)
    (h : Rows 6) (z : Image b) (u : Memory K 6) (k : Rows 6) (scope : Option (Finset ℕ) := none) : Prop where
  mounted : Mounted H ⟨u.extra,k⟩ z scope
  kept : Held H s u
  order : z.live=s.heap.keys.sup Nat.succ::v.live
  all_ : z.all_=s.heap.keys.sup Nat.succ::v.all_
  values : z.values=Function.update v.values (s.heap.keys.sup Nat.succ) p
  address : u.reg (port 6)=.ptr (s.heap.keys.sup Nat.succ)
  owner : ∃r,k.lookup (s.heap.keys.sup Nat.succ)=some r ∧ r 4=s.reg (port 4)
  untouched : ∀i,i∉z.live → k.lookup i=h.lookup i

structure Erased (H : Header K) (v : Image a) (i : ℕ) (s : Memory K 6)
    (h : Rows 6) (z : Image b) (u : Memory K 6) (k : Rows 6) (scope : Option (Finset ℕ) := none) : Prop where
  mounted : Mounted H ⟨u.extra,k⟩ z scope
  kept : Held H s u
  order : z.live=v.live.erase i
  all_ : z.all_=v.all_
  values : z.values=v.values
  untouched : Changed h k v.live

variable {scope : Option (Finset ℕ)}

theorem insert_runs (d : Distinct H) (s : Memory K 6) (p : Point) (big room fresh)
    (union : s.heap=h ∪ frame) (dis : h.Disjoint frame) (ok : Mounted H ⟨s.extra,h⟩ v scope)
    (arg : Argument s p) :
    ∃(t : Memory K 6) (k : Rows 6) (z : Image (a.add p big room fresh).ret),
      (edit H false push).Runs s t 44 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Added H v p s h z t k scope := by
  obtain ⟨t,run,heap,regs,start,ports⟩ := ready ok
  obtain ⟨w,k,z,go,after,apart,stored,order,all_,values,loc,owner,untouched⟩ :=
    add (input t) p big room fresh (heap.trans union) dis start
      ((ports 1 (by decide) (by decide)).trans arg.1)
      ((ports 2 (by decide) (by decide)).trans arg.2)
  have sz : (input t).size=s.size := congrArg (fun x : Rows 6 => x.keys.card) heap
  have ix : address (input t)=s.heap.keys.sup Nat.succ :=
    congrArg (fun x : Rows 6 => x.keys.sup Nat.succ) heap
  obtain ⟨u,full,mem,live,kept,link⟩ := commit (erase:=false) d ok run regs go
    (by omega) after stored (by rw [add_scan,List.length_cons];rfl) (by simp)
  rw [sz] at full
  rw [ix] at order all_ values loc owner
  obtain ⟨r,rd,ptr⟩ := owner
  exact ⟨u,k,z,full,mem,apart,live,kept,order,all_,values,link.trans loc,
    ⟨r,rd,ptr.trans (ports 4 (by decide) (by decide))⟩,untouched⟩

theorem delete_runs (d : Distinct H) (s : Memory K 6) (p : Point) (big member)
    (union : s.heap=h ∪ frame) (dis : h.Disjoint frame) (ok : Mounted H ⟨s.extra,h⟩ v scope)
    {i : ℕ} (live : i∈v.live) (value : v.values i=p) (victim : s.reg (port 6)=.ptr i) :
    ∃(t : Memory K 6) (k : Rows 6) (z : Image (a.erase p big member).ret),
      (edit H true (splice.code 7)).Runs s t 37 s.size ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Erased H v i s h z t k scope := by
  obtain ⟨t,run,heap,regs,start,ports⟩ := ready ok
  obtain ⟨w,k,z,go,after,apart,stored,order,all_,values,untouched⟩ :=
    erase (input t) p big member (heap.trans union) dis start live value
      ((ports 6 (by decide) (by decide)).trans victim)
  have sz : (input t).size=s.size := congrArg (fun x : Rows 6 => x.keys.card) heap
  have hit : p∈a.data.scan.ret := v.scan ▸ List.mem_map.mpr ⟨i,live,value⟩
  obtain ⟨u,full,mem,next,kept,_⟩ := commit (erase:=true) d ok run regs go sz.ge after stored
    (by rw [erase_scan,List.length_erase_of_mem hit];rfl)
    (fun _ => List.length_pos_of_mem hit)
  rw [sz] at full
  exact ⟨u,k,z,full,mem,apart,next,kept,order,all_,values,untouched⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
