module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireExterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue ArchivePath

def stage (b : Bool) : Routine R_win 10 :=
  .seq (win 8) (routine b) (SideQueue.activate (!b))

/-- This state precedes re-anchoring. The pending headers are still closed,
and every edited-side row has already been reclaimed. -/
structure Stationary (x data : Data) (r : ℕ) (b : Bool) (a : Anchors) (lo hi : Loc)
    (zs : List SiteData) (f : Heap) (v s t : Store R_win 10) : Prop where
  uniform : ∀ z ∈ side zs (!b), z.polarity = !b
  small : (side zs (!b)).length ≤ 32
  balance : archiveReserve (data.archive false) + archiveReserve (data.archive true) +
    archiveReserve (side zs (!b)) + archiveReserve (side zs b) = x.reserve
  current : t.reg (win 0) = front ((side zs (!b)).map SiteData.addr)
  retired : t.reg (Handoff.cell 29) = .nil
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  frame : ∃ g k saved w, Split t.heap k (saved ∪ f) ∧ saved.Disjoint f ∧
    Reclaimed s w g k (side zs b) b ∧ t.heap = w.heap ∧ Active w t (side zs (!b)) (!b) ∧
    WindowQueue.Rows k (side zs (!b)) ∧
    (∀ z ∈ side zs (!b), ClosedSite x k z) ∧
    (∀ d, ∀ z ∈ data.archive d, ClosedSite x k z) ∧
    Chains k (exteriorIds v x) ∧ (∀ d, Deck k r d (data.cuts d)) ∧
    ∃ es τ A B, SavedTape saved (t.reg (Handoff.cell 33)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected

variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem stage_runs (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s) :
    ∃ t, (stage b).Runs s t (fixedCost + archiveReserve (side zs b) + 39) s.size ∧
      Stationary x data r b a lo hi zs f v s t := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit
  obtain ⟨_,g,saved,_,sp,_,sep,route,_,decks,live,ext,chains,_,tape,_⟩ := out.routed.result
  rw [out.edit.kept_empty,Finmap.empty_union] at sp
  obtain ⟨w,k,run,part,log⟩ := routine_runs graph route sp (live b)
  obtain ⟨t,call,hp,active⟩ := log.activate route
  obtain ⟨rows,sites⟩ := log.stationary graph route (live (!b))
  have same (i : Fin 124) (lt : 19 ≤ i.val) :
      (w.put (win 1) (w.reg (win (head (!b))))).reg (win i) = s.reg (win i) := by
    have ne : win i ≠ win 1 := mt Fin.castAdd_inj.mp (by omega)
    have off : i ≠ head b := by cases b <;> simp [head] <;> omega
    rw [Store.put];simp only [Function.update_of_ne ne];exact log.regs i off
  have short := out.size
  have pay := out.balance
  obtain ⟨es,τ,A,B,listing,pad,cert,cover⟩ := tape
  refine ⟨t,(Routine.seq_runs (win 8) run call).mono (by omega) (max_le le_rfl run.output_size),
    fun _ m => (SideQueue.uniform m).1,?_,?_,?_,active.ready.retired,
    ⟨active.ready.hull.1.trans ((same 20 (by decide)).trans out.routed.hull.1),
      active.ready.hull.2.trans ((same 21 (by decide)).trans out.routed.hull.2)⟩,
    g,k,saved,w,hp.symm ▸ part,sep,log,hp,active,rows,sites,?_,log.exterior graph route chains,
    log.decks out.edit graph route decks,es,τ,A,B,?_,pad,cert,cover⟩
  · cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  · cases b <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  · simpa only [side_twice,ite_true] using active.current
  · intro d z m
    refine move_closed (ext _ _ m) fun i n => log.localKeep _ ?_
    rw [out.routed.archives] at m
    exact outside graph route m b i n
  rw [active.ready.directory,same 19 (by decide)];exact listing

theorem Stationary.released (out : Stationary x data r b a lo hi zs f v s t) :
    t.size + ((side zs b).flatMap SiteData.ids).length = s.size ∧
    (∀ i ∈ (side zs b).flatMap SiteData.ids, i ∈ s.heap ∧ i ∉ t.heap) ∧
    ∀ i ∉ (side zs b).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i := by
  obtain ⟨_,_,_,w,_,_,log,hp,_⟩ := out.frame
  rw [Store.size,hp]
  exact ⟨log.count,log.removed,log.keep⟩

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
