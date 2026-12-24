module
public import DCH.Unified.Merger.PhysMergerFinal.OldQuery
import Mathlib.Tactic

/-! An established stationary endpoint is the origin of a selected
certificate. The origin survives on the unchanged lane, so the wall
query can use the descriptor's own cache pointer throughout. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)

structure WallRows (data : Data) (side : Bool) (heap : Heap) (z : SiteData)
    (east : Bool) : Prop where
  vertex : (if east then z.hi else z.lo).vertex ∈ data.lane (!side)
  kind : (if east then z.hi else z.lo).kind = .established
  site : ∃ row, heap.lookup z.addr = some row ∧
    row (if east then 3 else 2) = .ptr (if east then z.hi else z.lo).addr
  bound : ∃ stop, heap.lookup (if east then z.hi else z.lo).addr =
    some (boundRow (if east then z.hi else z.lo) stop)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}
  {z : SiteData} {east : Bool} {frame : Heap}

theorem Enclosed.fixed_wall (a : Enclosed w t) (mem : z ∈ stream false w.hist) (east : Bool)
    (kind : (if east then z.hi else z.lo).kind = .established) :
    WallRows w.data b t.heap z east ∧
      ∀ᶠ τ in levels,
        let S := ((painted τ J G).side (!b)).toFinset
        let V := ((painted τ I K).side b).toFinset
        let H := w.x.family τ b
        ∀ e : SiteEnd S V H, (if east then z.hi else z.lo).matches τ east e →
          (Exact.point (if east then z.hi else z.lo).vertex).c.eval τ = e.point := by
  refine ⟨⟨?_,kind,?_,?_⟩,?_⟩
  · obtain ⟨τ,input,_,_,_,_,_,order,_⟩ := w.ordered.exists
    obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
    let d := if east then z.hi else z.lo
    have at_ : d.matches τ east (if east then j else i) := by
      unfold d
      cases east
      · exact lo
      exact hi
    have here : d.vertex.eval τ ∈ ((painted τ J G).side (!b)).toFinset := by
      cases eq : (if east then j else i) with
      | equality e => rw [eq] at at_; exact Kind.noConfusion (kind.symm.trans at_.1)
      | selected c =>
        rw [eq] at at_
        rw [at_.2.1]
        exact upperVertices_subset _ c.rays.vertex
    have old : d.vertex ∈ w.x.all := by
      obtain ⟨l,r⟩ := w.bound_sources mem
      unfold d
      split <;> assumption
    have other : d.vertex ∉ w.x.lane b := by
      intro bad
      have hit := List.mem_map_of_mem (f:=Loc.eval τ) bad
      rw [show (w.x.lane b).map (Loc.eval τ) = _ from (input.cert.directions b).source] at hit
      exact Finset.disjoint_left.mp input.fr.oldDis here (List.mem_toFinset.mpr hit)
    change d.vertex ∈ w.data.lane (!b)
    rw [w.post.model.other]
    cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at old other ⊢ <;> tauto
  · obtain ⟨_,_,_,rd,_⟩ := (a.stationary mem).header
    exact ⟨_,rd,by cases east <;> rfl⟩
  · obtain ⟨_,_,lo,hi⟩ := a.bound_rows mem
    cases east
    · exact ⟨_,lo⟩
    exact ⟨_,hi⟩
  filter_upwards with τ
  intro S V H e hit
  cases e with
  | equality e => exact Kind.noConfusion (kind.symm.trans hit.1)
  | selected c => exact hit.2.1

def wallArgs (east : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) (if east then 3 else 2) (high 6), .read (high 6) 1 (high 6),
  .copy (high 6) (high 7), .copy (high 6) (high 8), .copy (high 6) (high 9)]

def loadWall (east : Bool) : Machine := (wallArgs east).toRoutine (port 27)

theorem Work.loadWall_runs (w : Work root I J K G u b flip p xs h f s out) {y : State}
    (rows : WallRows w.data b t.heap z east)
    (hp : y.heap = (copied t w.a.pivot).heap)
    (arg : bankRegs y 0 = .ptr z.addr)
    (lo : bankRegs y 12 = .ptr w.lo.cache) (hi : bankRegs y 13 = .ptr w.hi.cache)
    (nil : bankRegs y 15 = .nil)
    (tree : Padded y (frontSource w.post).patch.rows w.q w.o)
    (left : TaggedPointRow frame w.lo.cache w.lo.point)
    (right : TaggedPointRow frame w.hi.cache w.hi.point)
    (inc : Contains w.ext frame) :
    ∃ v, (loadWall east).Runs y v 9 y.size ∧ v.heap = y.heap ∧
      Zone.Loaded v frame (Exact.point (if east then z.hi else z.lo).vertex) w.lo w.hi ∧
      Padded v (frontSource w.post).patch.rows w.q w.o := by
  let d := if east then z.hi else z.lo
  let k := Word.ptr d.vertex.cache
  let v := ((((y.put (high 6) (.ptr d.addr)).put (high 6) k).put (high 7) k).put
    (high 8) k).put (high 9) k
  have sub := copied_contains t w.a.pivot
  rw [←hp] at sub
  obtain ⟨_,site,pos⟩ := rows.site
  obtain ⟨_,desc⟩ := rows.bound
  have go : (wallArgs east).exec y = some v := by
    simp (disch := apply Fusion.slots_ne; decide)
      [wallArgs,Step.seqList,Step.exec,v,k,d,Store.put,high,
        show y.reg (slot (laneReg 0)) = _ from arg, sub _ _ site,pos,sub _ _ desc,boundRow]
  have cache := (front_pinned w.post inc (!b)).caches _ rows.vertex
  refine ⟨_,(Step.sound _ _ go).1,rfl,⟨?_,?_,?_,left,right,?_,cache,cache,cache,cache⟩,?_⟩
  all_goals
    simp (disch := first | apply Fusion.slots_ne; decide | exact Fusion.separate _ _)
      only [Padded,bankRegs,Fusion.reg_saved,Fusion.reg_low,Exact.Query.loaded,Exact.point,v,k,d,
        high,Store.put,Function.update_self,Function.update_of_ne,and_self]
  · exact lo
  · exact hi
  · exact nil
  exact tree

end DCH.Unified.Merger.PhysMergerFinal.Start
