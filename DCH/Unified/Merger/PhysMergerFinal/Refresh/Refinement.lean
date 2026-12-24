module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Double
public import DCH.Unified.Merger.PhysMergerFinal.EnclosedBands
public import DCH.Unified.Merger.PhysMergerFinal.Straddles
import Mathlib.Tactic

/-! The header and the two trimmed equality descriptors form a job over the original payload slice. Its worklist cursors are the original enclosing cursors. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open ContactBand (Change Double)

open OracleArray
variable {a : Enclosed w t} {pre post : List SiteData} {o : State} {m j : ℕ}
  {g : Heap}

def central {S T : Finset Point} {H : Finset Shortcut} (x : SiteData)
    (e d : EdgeEquality S T H) (rows : Slice (SiteInput S)) : Refine.Job S T H :=
  ⟨x,.equality e,.equality d,
    .fresh (ContactBand.trim true d (ContactBand.trim false e rows))⟩

theorem InstalledBoth.pending (done : InstalledBoth w z y x o r n m)
    (mem : z ∈ stream false w.hist) (low : w.Decides z false .nil) (high : w.Decides z true .nil)
    (src : StampedPayload w.x (!b) g x (.ptr a.left.addr) (.ptr a.right.addr))
    (keys : x.keys = Candidate.keys x.inner) :
    ∀ᶠ τ in levels,
    ∃ (i j : End w τ) (l : Change w τ i) (r : Change w τ j)
      (state : PayloadState (oldInner w τ))
      (e d : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)),
        let job := central x e d state.rows
        z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
        SliceRows i.point j.point state.rows ∧ z.inner.map (Loc.eval τ) = state.rows.items.map SiteInput.p ∧
        Double l.current r.current e d τ y x ∧
        Refine.Pending w.data (!b) τ job ∧ Refine.Straddles w.data (!b) τ g job ∧
        RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
          (family w τ) e.point.1 d.point.1 := by
  filter_upwards [done.shifted mem low high,w.ordered,a.bounds,geometry mem] with τ step data bounds geo
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨west,east⟩ := bounds ctx.toSlab
  obtain ⟨i,j,state,lo,ord,hi,left,right,rows,points,_,_,⟨l⟩,⟨u⟩⟩ :=
    order.stationary_current mem west east
  obtain ⟨e,d,one,two,ready⟩ := step i j left right
  have both := ready l u
  have first : i.point.1 < e.point.1 := by rw [←l.point];exact both.left.hit.range.1
  have last : d.point.1 < j.point.1 := by rw [←u.point];exact both.right.hit.range.2
  have original : SliceRows l.current.point u.current.point state.rows := by
    rw [l.point,u.point];exact rows
  obtain ⟨_,items,final⟩ := both.slice original
  have side : x.polarity = !b :=
    Handoff.same_polarity (z:={x with polarity := !b,leftUsed := false,rightUsed := false})
      (congrArg Prod.fst src.flags)
  have inner : x.inner.Sublist (w.data.lane (!b)) := by
    rw [w.post.model.other];exact src.inner
  have model : RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
      (family w τ) e.point.1 d.point.1 := both.right.hit.restrict
  refine ⟨i,j,l,u,state,e,d,left,right,rows,points,both,
    ⟨⟨both.width,trivial⟩,final,rfl,one,two,items,keys,src.plain,side,inner,?_⟩,?_,model⟩
  · intro v mv
    have hit := List.mem_map_of_mem (f:=Loc.eval τ) (show v ∈ x.inner from mv)
    rw [items,final.points,closedPart,List.mem_filter,decide_eq_true_eq] at hit
    exact Cursor.inner_neighbors (ctx.chains _) (inner.subset mv)
      (((geo i j left right).spans _ ⟨first.le.trans hit.2.1,hit.2.2.trans last.le⟩).1)
  obtain ⟨_,_,_,head,_⟩ := src.header
  unfold Refine.Straddles
  rw [Bool.not_not]
  refine ⟨_,a.west,_,a.east,?_,?_,(lo.trans first).le,(last.trans hi).le⟩ <;>
    simp [field,central,head,siteRow]

theorem RepairedSecond.pending (first : RepairedIn a pre z y post false s o n k)
    (second : RepairedSecond a pre z y x post o v r n m j)
    (mem : z ∈ stream false w.hist) (low : w.Decides z false .nil) (high : w.Decides z true .nil)
    (keys : z.keys = Candidate.keys z.inner) :
    ∀ᶠ τ in levels, ∃ job : Refine.Job (oldInner w τ) (edited w τ) (family w τ),
      job.z = x ∧ Refine.Pending w.data (!b) τ job ∧ Refine.Straddles w.data (!b) τ r.heap job ∧
      RoofSite (oldInner w τ) (edited w τ) (discretize (edited w τ) (family w τ))
        (family w τ) job.a.point.1 job.d.point.1 := by
  filter_upwards [second.installed.pending mem low high second.payload
    (second.canonical (first.canonical keys))] with τ step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pending,bracket,model⟩ := step
  exact ⟨_,rfl,pending,bracket,model⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
