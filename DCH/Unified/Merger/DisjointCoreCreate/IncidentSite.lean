module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentDomain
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

open Archive SymbolicCreate Bridge Relabel
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {p q v : Loc} {vs : List Loc} {o : OwnerRec}
  {w : Word} (a : Links)

def line (l : Line) := {l with a := loc a l.a, b := loc a l.b, hitA := l.hitA.map (loc a), hitB := l.hitB.map (loc a)}
def bound (d : BoundRec) := {d with vertex := loc a d.vertex, line := d.line.map (line a)}
def owner (o : OwnerRec) := {o with left := loc a o.left, right := loc a o.right, leftSrc := loc a o.leftSrc, rightSrc := loc a o.rightSrc}
def site (z : SiteData) := {z with lo := bound a z.lo, hi := bound a z.hi, inner := z.inner.map (loc a), owner := z.owner.map (owner a)}
def data (x : Data) := {(Relabel.data a x) with archive := fun d => (x.archive d).map (site a)}

theorem siteRow_eq (z : SiteData) (l r : Word) : siteRow (site a z) l r = siteRow z l r := by
  simp [siteRow,site,bound,Option.map_map,Function.comp_def,owner,SiteData.flags]

theorem siteIds (z : SiteData) : (site a z).ids = z.ids := by
  simp [SiteData.ids,site,bound,Option.map_map,Function.comp_def,owner,line]

theorem entries (z : SiteData) : (site a z).entries = z.entries := by
  simp [SiteData.entries,site,loc,Function.comp_def]

theorem boundRow_eq (d : BoundRec) : boundRow (bound a d) = boundRow d := by
  simp [boundRow,bound,Option.map_map,Function.comp_def,line,loc]

theorem top_eq (ss : List SiteData) : top (ss.map (site a)) = top ss := by
  rw [top,firstId,List.map_map];rfl

theorem everything (x : Data) : (data a x).all = x.all.map (loc a) := Relabel.all _ _
theorem allSites (x : Data) : (data a x).both = x.both.map (site a) := by simp [data,Data.both]
theorem body (x : Data) : (data a x).bodyIds = x.bodyIds := by
  rw [← Relabel.body a x]
  simp only [Data.bodyIds,Data.ids,List.tail_cons,allSites,List.flatMap_map,
    siteIds]
  rfl

theorem header_eq (x : Data) : headerRow (data a x) = headerRow x := by
  rw [← Relabel.header a x]
  simp only [DisjointCore.headerRow,data,List.map_map]
  rfl

theorem stack (st : Archive.Stack g w ss) : Archive.Stack g w (ss.map (site a)) := by
  induction st with
  | nil => exact .nil _
  | @cons g h p v vs block tail fr sep ih =>
    have bk : Block (site a v) g := by
      refine ⟨by rw [siteIds];exact block.inv,?_⟩
      intro l r;rw [siteRow_eq];exact block.own _ _
    have dis : g.Disjoint (h.insert (site a v).addr (siteRow (site a v) p (top (vs.map (site a))))) :=
      by rw [siteRow_eq,top_eq];exact sep
    have full := Archive.Stack.cons bk ih fr dis
    rw [siteRow_eq,top_eq] at full
    exact full

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
