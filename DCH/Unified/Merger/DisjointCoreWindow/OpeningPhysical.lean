module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningExterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open SideQueue RetireQueue CutList TaggedLane ArchivePath
variable {s t q v : Mem} {x data : Data} {f h g : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

structure Physical (x data : Data) (r : ℕ) (a : Anchors) (lo hi : Loc)
    (f : Heap) (s t : Mem) (ys : List SiteData) (gone : Finset ℕ) (zs : List SiteData) : Prop where
  frame : ∃ g k dir, Split s.heap k (dir ∪ f) ∧ Split t.heap g (dir ∪ f) ∧ dir.Disjoint f ∧
    g.keys = k.keys \ gone ∧
    (∀ i, i ∈ g ↔ (i ∈ k ∧ i ∉ zs.flatMap SiteData.ids) ∨ i ∈ ys.flatMap SiteData.ids) ∧
    (∀ d, ∀ z ∈ data.archive d, ClosedSite x g z) ∧
    Chains g (fun d => (data.archive d).map SiteData.addr) ∧
    (∀ d, Deck g r d (data.cuts d)) ∧
    ∃ es τ A B, SavedTape dir (t.reg (Handoff.cell 33)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected
  unique : (ys.flatMap SiteData.ids).Nodup
  worklist : DisjointCoreTwoPhase.Worklist t.heap ys
  head : t.reg (win 0) = first ys
  retired : t.reg (Handoff.cell 29) = .nil
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  fences : ∀ i : Fin 10, 4 ≤ i.val → i.val ≤ 7 → DisjointCoreTwoPhase.saved
    (SearchBounds.phaseView t) (DisjointCoreTwoPhase.Emit.source i) = .nil

theorem physical (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v q s)
    (save : Preserved s t) (batch : Batch t.heap (ends s) 32 (side zs (!b)) ys m gone)
    (log : Effect s.heap t.heap (side zs (!b)) gone) :
    Physical x data r a lo hi f s t ys gone (side zs (!b)) := by
  obtain ⟨_,k,dir,_,part,sep,_,_,_,rows,live,ext,chain,deck,tape⟩ := out.station.frame
  have inside := frame_inside out rows live
  obtain ⟨g,sp,localLog⟩ := log.partition part inside
  obtain ⟨closed,path,cuts⟩ := exterior out localLog ext chain deck
  have nd := out.queue.1.unique
  refine ⟨⟨g,k,dir,part,sp,sep,localLog.domain,batch.owned localLog inside nd,closed,path,cuts,?_⟩,
    (batch.exact nd).1,batch.worklist,?_,(save.saved 29).trans out.station.retired,
    ⟨save.left.trans out.station.hull.1,save.right.trans out.station.hull.2⟩,?_⟩
  · rw [save.saved];exact tape
  · rw [first,batch.addresses,save.head];exact out.station.current
  intro i l h
  have e := out.fences i l h
  rw [DisjointCoreTwoPhase.Emit.source,SearchBounds.read] at e ⊢
  exact (save.saved _).trans e

end DCH.Unified.Merger.DisjointCoreWindow.Opening
