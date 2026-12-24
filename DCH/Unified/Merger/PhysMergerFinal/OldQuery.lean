module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingPort
import Mathlib.Tactic

/-! Correctness of the keys in the physical query. The freshly allocated
cache may itself have the retired key. An untouched cache cannot. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  (w : Work root I J K G u b flip p xs h f s out)
  {z : SiteData} {l r : Loc} {line : Line} {east : Bool} {frame : Heap}

theorem Work.old_cache (inc : Contains w.ext frame)
    (copy : TaggedPointRow frame (copyAddr t) w.a.pivot.point)
    {v : Loc} (mv : v ∈ w.x.all) :
    TaggedPointRow frame (Fetch.moved w.a.pivot.cache (copyAddr t) v).cache v.point := by
  by_cases hit : v = w.a.pivot
  · subst v
    simpa only [Fetch.moved,↓reduceIte] using copy
  obtain ⟨_,_,_,_,live,_⟩ := w.post.indices
  have ne := ((live.graph.separate mv w.pivot.2).2 hit).2
  obtain ⟨row,read,x,y,tag⟩ := (w.old_row mv).2
  simp only [Fetch.moved,ne,↓reduceIte]
  exact ⟨_,inc _ _ ((w.post.cache v mv hit).trans read),x,y,tag⟩

def Work.query (t : CursorMem) (l r : Loc) (line : Line) :=
  Fetch.query w.a.pivot.cache (copyAddr t) l r line

theorem Work.query_ready (rows : CrossingRows w.x w.data b t.heap z east l r line)
    (inc : Contains w.ext frame) (copy : TaggedPointRow frame (copyAddr t) w.a.pivot.point) :
    (w.query t l r line).ready frame := by
  obtain ⟨pre,post,eq⟩ := rows.pair
  have lane := front_pinned w.post inc (!b)
  exact ⟨lane.caches l (by simp [eq]),lane.caches r (by simp [eq]),
    w.old_cache inc copy (inAll rows.sourceA),w.old_cache inc copy (inAll rows.sourceB)⟩

theorem Work.load_runs {y : State}
    (rows : CrossingRows w.x w.data b t.heap z east l r line)
    (hp : y.heap = (copied t w.a.pivot).heap)
    (arg : bankRegs y 0 = .ptr z.addr)
    (key : bankRegs y 1 = .ptr w.a.pivot.cache)
    (addr : bankRegs y 2 = .ptr (copyAddr t))
    (lo : bankRegs y 12 = .ptr w.lo.cache) (hi : bankRegs y 13 = .ptr w.hi.cache)
    (nil : bankRegs y 15 = .nil)
    (tree : Padded y (frontSource w.post).patch.rows w.q w.o)
    (left : TaggedPointRow frame w.lo.cache w.lo.point)
    (right : TaggedPointRow frame w.hi.cache w.hi.point)
    (inc : Contains w.ext frame) (copy : TaggedPointRow frame (copyAddr t) w.a.pivot.point) :
    ∃ v, (Fetch.load east).Runs y v 21 y.size ∧ v.heap = y.heap ∧
      Zone.Loaded v frame (w.query t l r line) w.lo w.hi ∧
      Padded v (frontSource w.post).patch.rows w.q w.o := by
  have src := (Fetch.input rows).mono (copied_contains t w.a.pivot)
  rw [←hp] at src
  obtain ⟨v,go,same,loaded,pad,keep⟩ := Fetch.load_runs src arg key addr tree
  exact ⟨v,go,same,⟨(keep 12 (by decide)).trans lo,(keep 13 (by decide)).trans hi,
    (keep 15 (by decide)).trans nil,left,right,loaded,w.query_ready rows inc copy⟩,pad⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
