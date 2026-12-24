module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteBlock
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split leftRead rightRead)
namespace Log

variable {x : Data} {I : Inputs} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {w : Word} {n : Option ℕ} {o : OwnerRec}

def Slice (x : Data) (b : Bool) (z : SiteData) :=
  ∃ xs ys, x.lane b = xs++z.inner++ys ∧ (z.inner++ys).head? = some z.lo.vertex ∧
    (xs++z.inner).getLast? = some z.hi.vertex

structure Facts (x : Data) (b : Bool) (h : Heap) (z : SiteData) : Prop where
  low : z.lo.stored x h
  high : z.hi.stored x h
  closed : z.closed = true
  owner : ∀ o ∈ z.owner, h.lookup o.addr = some (ownerRow o z.addr) ∧ Bridge.OwnerAt x z o
  sub : z.inner.Sublist (x.lane b)
  span : z.owner = none → Slice x b z
  keys : ∃ r, z.keys = z.inner.map (Payload.key r)
  tree : Payload.Sealed z.handle z.entries z.splitterPhi z.storage
  storage : HeapSub z.storage h
  reserve : siteReserve z ≤ treeRate*(1+z.inner.length)

theorem Facts.move (a : Facts x b h z) (rd : ∀ i ∈ z.ids.tail, g.lookup i = h.lookup i) :
    Facts x b g z := by
  have read_ (v : BoundRec) (v₀ : v = z.lo ∨ v = z.hi) (p : v.stored x h) : v.stored x g := by
    refine ⟨p.1,?_,?_⟩
    · rw [rd _ (by rcases v₀ with rfl|rfl <;> simp [SiteData.ids])]
      exact p.2.1
    intro l m
    obtain ⟨i,j,lk,rest⟩ := p.2.2 _ m
    change v.line = some l at m
    exact ⟨i,j,(rd _ (by rcases v₀ with rfl|rfl <;> simp [SiteData.ids,m])).trans lk,rest⟩
  refine ⟨read_ _ (.inl rfl) a.low,read_ _ (.inr rfl) a.high,a.closed,?_,a.sub,a.span,a.keys,
    a.tree,?_,a.reserve⟩
  · intro o m
    change z.owner = some o at m
    rw [rd _ (by simp [SiteData.ids,m])]
    exact a.owner _ m
  intro i r lk
  rw [rd _ (by simp [SiteData.ids,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)])]
  exact a.storage _ _ lk

theorem readBound {v : BoundRec} {a : EndSpec} (bound : Bound a v h) (ok : a.on x)
    (sub : HeapSub h g) : v.stored x g := by
  obtain ⟨i,j,rfl,_,_,l,r⟩ := bound.rows
  refine ⟨ok.1,sub _ _ r,?_⟩
  intro t m
  obtain rfl := Option.some.inj m
  exact ⟨ok.2.1,ok.2.2.1,sub _ _ l,.inl ⟨rfl,ok.2.2.2.1⟩,fun _ m => .inl (ok.2.2.2.2 _ m)⟩

end Log
end DCH.Unified.Merger.DisjointCoreCreate
