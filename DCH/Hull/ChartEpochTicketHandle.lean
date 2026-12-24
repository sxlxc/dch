module

public import DCH.Hull.ChartTicketOwner
public import DCH.Hull.ChartEpochEmission
import Mathlib.Tactic

/-! The handoff from a real registration delivers the specific ticket holding the inserted point's perturbation exponent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


variable {a : State hs hp j} {cr : ℕ} {t : Memory K 6} {h frame : Rows 6} {p : Point}

theorem Delivered.add_history (big room fresh)
    (A : Store K 6 → Roster.Image a → (Address → ℕ) → TicketTree.Directory → Prop)
    (get : ∀m,P.Current X mono a cr m → ∃v addr d,P.wiring.Entry a v addr d a.book m ∧ A m v addr d)
    (ok : P.Delivered X mono P.wiring.add a (a.add p big room fresh).ret p cr t h frame) :
    let b := (a.add p big room fresh).ret
    ∃s own v addr d z idx e i row,
      P.Current X mono a cr ⟨s.extra,own⟩ ∧ P.wiring.Preserved s t ∧
      P.wiring.Entry a v addr d a.book ⟨s.extra,own⟩ ∧ A ⟨s.extra,own⟩ v addr d ∧
      Epoch.Registry.Uptake own h v.live z.live d e ∧ P.wiring.Entry b z idx e b.book ⟨t.extra,h⟩ ∧
      t.reg (port 4)=.ptr i ∧ i∈e.ids ∧ e.coord i=p ∧ h.lookup i=some row ∧
      row 3=.scalar (Sentinels.Symbolic.powers b.book.tag p) := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,recover_,heap,regs,_⟩ := ok.history
  obtain ⟨v,addr,d,start,proof⟩ := get _ entry
  obtain ⟨k,z,idx,e,i,r,l,row,eq,dis,post,ext,ptr,rd,link,hit,coord,read,ex⟩ :=
    P.wiring.add_ticket s union apart start p big room fresh arg go
  have same : h=k := (Finmap.union_cancel ok.disjoint dis).mp
    (ok.heap.symm.trans (heap.trans eq))
  subst k
  have found : u.heap.lookup i=some r := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let b := ((u.put (port 1) (r 0)).put (port 2) (r 1)).put (port 4) (r 4)
  have ev : (recover K).exec u=some b := by
    simp [recover,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Store.put,port_diff,ptr,found,b]
  have done_ : t=b := Epoch.Registry.same_output recover_ (((recover K).sound (port 0) ev).1)
  refine ⟨s,own,v,addr,d,z,idx,e,l,row,entry,?_,start,proof,ext,?_,?_,hit,coord,read,ex⟩
  · intro i out live points arena
    rw [regs];exact preserved i out live points arena
  · rw [regs];exact post
  · rw [done_];exact link

theorem Delivered.add_handle (big room fresh)
    (ok : P.Delivered X mono P.wiring.add a (a.add p big room fresh).ret p cr t h frame) :
    let b := (a.add p big room fresh).ret
    ∃z idx e i row,P.wiring.Entry b z idx e b.book ⟨t.extra,h⟩ ∧
      t.reg (port 4)=.ptr i ∧ i∈e.ids ∧ e.coord i=p ∧ h.lookup i=some row ∧
      row 3=.scalar (Sentinels.Symbolic.powers b.book.tag p) := by
  obtain ⟨_,_,_,_,_,z,idx,e,i,row,_,_,_,_,_,result⟩ := ok.add_history big room fresh
    (fun _ _ _ _ => True) (fun _ state => by
      obtain ⟨v,addr,d,ok⟩ := state.registry
      exact ⟨v,addr,d,ok,trivial⟩)
  exact ⟨z,idx,e,i,row,result⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
