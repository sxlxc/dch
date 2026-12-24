module

public import DCH.Hull.ChartBucketFitVisible
import Mathlib.Tactic

/-! Recover both representations and the writable table, with the
actual root sidecar of the renewed hierarchy. This closes the heap
invariant of one nonoverflowing height-one insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

theorem table_reopen (tab : Table c h source fb z a) :
    Table (reopen c z.1) h source fb z a := by
  refine ⟨tab.resident,tab.spine,tab.head,tab.distinct,tab.measured,tab.ordinary,tab.history,tab.live,tab.keys,
    tab.canonical,?_⟩
  exact Aligned.remap tab.alignment

theorem coverage_reopen (term : Coverage c h epoch fb z.1) :
    Coverage (reopen c z.1) h (stamped epoch z) fb z.1 := by
  intro i hi ne
  obtain ⟨y,n,rfl,seat,ext_⟩ := term i hi ne
  exact ⟨y,n,rfl,⟨seat.live,seat.page,seat.use⟩,(Function.update_of_ne ne _ epoch.tree.extents).trans ext_⟩

theorem prepared_after (st : Stage c post epoch fb x z o a r u b source q)
    (made : Built c post epoch fb z a r l u v (b (c.page z.1)) j ord nav side left_ right_ root)
    (arity_ : l.arity=z.2.arity+1)
    (shape : namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o)
      (entries c epoch x z o) (z.2.arity+1)).ret)
    (vis : Shield.Visible (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1) a.header
      (namedSide c l) (images post b))
    (marker : Shield.marker v.heap a.descriptor=Shield.marker u.heap a.descriptor) :
    let target := stamped (terminal epoch x) (z.1,l)
    let descriptor := updated a r epoch j ord nav
    Ready (reopen post z.1) b v.heap target fb source (z.1,l) descriptor (.ptr side) := by
  let next := updated a r epoch j ord nav
  have page := st.g.address _ st.active
  have live := (st.g.active _).mpr (Or.inr st.active)
  have member := st.old.index.joint.allocated _ live
  rw [page] at member
  have joint := joint_after made st.safe st.old.index.joint member rfl st.header
  obtain ⟨rows,nd⟩ := st.ready j
  have len := rows.length_eq.trans st.prep.length
  rw [←packed st.g.tag shape st.prep.length] at rows
  have tab := made.table st.g.tag page arity_ (move rows (mask_keep _ _)) len nd st.payload
  have data := made.route st.g.tag page st.header.symm st.back tab
  have prior : Preserves (masked a (c.page z.1) u.heap (images post b)) u.heap :=
    fun _ _ rd => a.subset _ _ _ _ (mask_keep _ _ _ _ rd)
  have keep : Preserves (masked a (c.page z.1) u.heap (images post b))
      (masked next (c.page z.1) v.heap (images post b)) :=
    NavigationSpliceRepack.hide made.keep (images post b).toList
  have after : Preserves (masked a (c.page z.1) u.heap (images post b)) (mask v.heap (images post b)) :=
    fun _ _ rd => smaller _ _ _ _ _ _ (keep _ _ rd)
  have align : Aligned post (masked next (post.page z.1) v.heap (images post b)) fb (z.1,l) next := by
    rw [page];exact move rows keep
  have view : Shield.Visible (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap
      (post.page z.1) (b (post.page z.1)).header (store post (z.1,l)) (images post b) := by
    have same : store post (z.1,l)=namedSide c l := by
      change namedSide post l=_
      simp only [namedSide,st.g.tag]
    rw [page,←st.header,same];exact vis
  obtain ⟨lo,hi,directory⟩ := visible_route data joint (joint.allocated _ live) view align
    (fun y => by simp [flags,slots,next,updated,Function.update_apply])
  have pub := public_repacked st made
  have payload := mask_payload st made
  obtain ⟨arc,stable⟩ := rebuild (z:=(z.1,l)) st.old live directory joint pub st.term prior after (st.keys_.mono payload)
  refine ⟨rfl,rfl,arc,stable,made.link,pub,table_reopen tab,?_,?_,?_,?_,align.remap,
    fun i h => st.tip i (marker.symm.trans h),st.keys_,payload⟩
  · change Contains v.heap next (post.page z.1) (b (post.page z.1))
    rw [page];exact made.resident
  · change a.header=(b (post.page z.1)).header
    rw [page];exact st.header
  · change Private post b (post.page z.1) next
    rw [page];exact (external made st.safe st.old.index.joint).1
  · apply coverage_reopen (c:=post) (z:=(z.1,l)) (epoch:=terminal epoch x)
    change Coverage post (masked next (post.page z.1) v.heap (images post b)) (terminal epoch x) fb z.1
    rw [page];exact st.term.mono keep

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
