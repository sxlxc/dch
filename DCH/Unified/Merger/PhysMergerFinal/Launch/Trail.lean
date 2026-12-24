module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Deck
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Processed
import Mathlib.Tactic

/-! Relate the original list to the surviving suffix in order. Each retired site contributes no record, each repaired site contributes one. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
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

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

def StampedAt (a : Enclosed w t) (g : Heap) (y : SiteData) :=
  StampedPayload w.x (!b) g y (.ptr a.left.addr) (.ptr a.right.addr)

def Original (a : Enclosed w t) (g : Heap) (y : SiteData) :=
  (y ∈ stream false w.hist → StampedAt a g y) ∧
    (y ∈ stream true w.hist → y.owner = none ∧ ClosedSite w.x g y)

inductive Trail (a : Enclosed w t) (g : Heap) : List SiteData → List SiteData → Prop
  | empty : Trail a g [] []
  | reverse {z : SiteData} {old new : List SiteData}
      (mem : z ∈ stream true w.hist) (own : z.owner = none) (site : ClosedSite w.x g z)
      (tail : Trail a g old new) : Trail a g (z::old) (z::new)
  | forward {z : SiteData} {o : Option SiteData} {old new : List SiteData}
      (mem : z ∈ stream false w.hist) (fate : Fate w z o)
      (pay : ∀ y ∈ o, StampedAt a g y)
      (stable : ∀ y ∈ o, y.addr = z.addr ∧ y.inner.Sublist z.inner ∧
        (z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner))
      (tail : Trail a g old new) : Trail a g (z::old) (o.toList ++ new)

theorem Trail.short (done : Trail a g prev post) : post.length ≤ prev.length := by
  induction done with
  | empty => exact le_rfl
  | reverse _ _ _ _ ih => simpa using ih
  | @forward _ o _ _ _ _ _ _ _ ih => cases o <;> simp <;> omega

theorem Trail.transfer (done : Trail a g prev post)
    (edit : Preserved g g' rows z)
    (other : ∀ y ∈ post, y ∈ rows ∧ y ≠ z) : Trail a g' prev post := by
  induction done with
  | empty => exact .empty
  | reverse m own site _ ih =>
    obtain ⟨hit,ne⟩ := other _ List.mem_cons_self
    exact .reverse m own (edit.reverse hit ne site) (ih (fun y hy => other y (List.mem_cons_of_mem _ hy)))
  | forward m fate pay stable _ ih =>
    refine .forward m fate ?_ stable (ih (fun y hy => other y (List.mem_append_right _ hy)))
    intro y hy
    obtain ⟨hit,ne⟩ := other y (List.mem_append_left _ (Option.mem_toList.mpr hy))
    exact edit.stationary hit ne (pay y hy)

theorem Original.transfer (src : Original a g y) (edit : Preserved g g' rows z)
    (here : y ∈ rows) (other : y ≠ z) : Original a g' y :=
  ⟨fun m => edit.stationary here other (src.1 m),
    fun m => ⟨(src.2 m).1,edit.reverse here other (src.2 m).2⟩⟩

theorem apart (work : Working w g (pre ++ z::post)) (m : y ∈ pre ++ post) : y ≠ z := by
  intro eq
  subst y
  exact Retire.Indexed.apart work.nd m (by simp [SiteData.ids] : z.addr ∈ z.ids)
    (by simp [SiteData.ids])

def domain (g : Heap) (rows : List SiteData) :=
  g.keys \ (rows.flatMap SiteData.ids).toFinset

def Frame (w : Work root I J K G u b flip p xs h f src out) (t : CursorMem) (g : Heap)
    (rows : List SiteData) :=
  domain g rows = domain t.heap w.sites ∧
    ∀ j ∉ w.sites.flatMap SiteData.ids, ∀ row, t.heap.lookup j = some row → g.lookup j = some row

theorem Frame.advance (frame : Frame w t g rows) (edit : Preserved g g' rows z)
    (same : domain g' next = domain g rows) : Frame w t g' next := by
  refine ⟨same.trans frame.1,?_⟩
  intro j off row rd
  have mem : j ∈ domain t.heap w.sites := Finset.mem_sdiff.mpr
    ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd),by simpa using off⟩
  rw [←frame.1] at mem
  exact edit.outside j (fun m => (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr m))
    row (frame.2 j off row rd)

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
