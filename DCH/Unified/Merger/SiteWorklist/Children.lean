module

public import DCH.Unified.Merger.SiteWorklist.Endpoints
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger Set

namespace Atlas
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

theorem Agreement.children (agree : d.Agreement base) (fit : d.Fits x) (ready : Ready base x c)
    {i : ℕ} {m : Item} {v : Projection} (hit : c.Uncolored i)
    (idx : x.inner[i-1]? = some (m.key,m.payload)) (proj : v.Stored base m.payload)
    (s : State) (p q j : ℕ) :
    d.Fits (childL x i v s p j) ∧ d.Fits (childR x i v s q) := by
  obtain ⟨ok,w,dec,origin⟩ := agree.vertex x fit c ready i hit m idx v proj
  obtain ⟨n,eq⟩ := List.getElem?_eq_some_iff.mp idx
  have hi : i-1 < (x.inner.map Prod.fst).length := by simpa using n
  have key : (x.inner.map Prod.fst)[i-1] = m.key := by rw [List.getElem_map,eq]
  have e : i-1+1 = i := Nat.sub_add_cancel hit.real.1
  have unc := SiteEnd.Bits.uncolored (agree.tests x fit c ready) (i-1) hi
  rw [e,key] at unc
  have mem : m.key ∈ x.inner.map Prod.fst := key ▸ List.getElem_mem hi
  have range := fit.rows.extent _ mem
  rw [← fit.rows.key _ mem] at range
  obtain ⟨l,r⟩ := separate _ _ _ w range origin (unc.mp hit)
  obtain ⟨a,b⟩ := fit.rows.split hi
  rw [e,key,←origin] at a
  rw [key,←origin] at b
  refine ⟨⟨fit.l,ok,(List.take_sublist ..).trans fit.pool,?_,?_⟩,
    ⟨ok,fit.r,(List.drop_sublist ..).trans fit.pool,?_,?_⟩⟩
  · simpa only [left,right,childL,dec] using l
  · simpa only [left,right,childL,dec,SiteEnd.point,List.map_take] using a
  · simpa only [left,right,childR,dec] using r
  simpa only [left,right,childR,dec,SiteEnd.point,List.map_drop] using b

/-- Initial suspended sites must support the current colors. Both children
are open and have no restriction on color history. -/
def CanQuery (d : Atlas S T H) (base : Rows 10) (x : Site) :=
  d.Fits x ∧ d.Tracked x ∧ ∀ a, x.Owns a → ∃ c, Compatible x a c ∧ Ready base x c

structure Aligned (d : Atlas S T H) (base : Rows 10)  : Prop extends d.Agreement base where
  colors : ∀ x, d.Fits x → ∃ c, Ready base x c
  project : ∀ x, d.Fits x → ∀ c, Ready base x c → ∀ i, c.Uncolored i →
    ∀ m : Item, x.inner[i-1]? = some (m.key,m.payload) →
      ∃ v : Projection, v.Stored base m.payload

theorem Aligned.rules (a : d.Aligned base) : Rules base (d.CanQuery base) := by
  refine ⟨fun _ h => h.2.2,?_⟩
  intro x ok c ready i hit m idx
  obtain ⟨l,r⟩ := ok.2.1.bounds a.toAgreement ok.1 ready hit idx
  obtain ⟨v,stored⟩ := a.project x ok.1 c ready i hit m idx
  refine ⟨l,r,v,stored,?_⟩
  intro s p q j
  obtain ⟨h,k⟩ := a.toAgreement.children ok.1 ready hit idx stored s p q j
  obtain ⟨cl,rl⟩ := a.colors _ h
  obtain ⟨cr,rr⟩ := a.colors _ k
  obtain ⟨_,w,dec,_⟩ := a.vertex x ok.1 c ready i hit m idx v stored
  have vertex : (d.decode v.bound).point ∈ upperVertices S := by
    rw [dec]; exact w.rays.vertex
  exact ⟨⟨h,⟨ok.2.1.1,fun _ => vertex⟩,fun _ one => ⟨cl,one,rl⟩⟩,
    ⟨k,⟨fun _ => vertex,ok.2.1.2⟩,fun _ one => ⟨cr,one,rr⟩⟩⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist
