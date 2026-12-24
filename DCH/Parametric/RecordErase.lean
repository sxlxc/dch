module

public import DCH.Parametric.RecordCarry
public import DCH.Parametric.TaggedTraversal
public import DCH.Parametric.RecordBook
public import DCH.Parametric.SymbolicEmit
import Mathlib.Tactic

/-! The real checked deletion packet repairs only its containing chunk
and the two neighbors. Original tickets, including the addressed
external deletion, flow directly to the mutable secondary. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic Tournament ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical

def eraseRows (t : Table) (s : Tree) (base h : ℕ) (p : Row) (exposed : List Row) (hit : Bool) : TimeM ℕ (Table×List RCall) :=
  if hit then
    let w := repair t s base h p.point exposed
    let gone := retiredRows t w.gone
    let add := Sentinels.Symbolic.RecordKeys.describe w.lo w.hi (w.added.map (fun c => c.2.rows))
    let next := install (clear t w.gone) w.added
    ⟨(next,[.publish gone add.ret,.erase p.ticket]),add.time+100*(gone.length+w.added.length+exposed.length)+405+
      (focusCall (key p.point) s).time*4⟩
  else ⟨(t,[.erase p.ticket]),2⟩

theorem fresh_window (S T : Finset Point) (l old new_ r : List Piece)
    (before : (l++old++r).flatMap Piece.points=UpperChain S) (after_ : (l++new_++r).flatMap Piece.points=UpperChain T) :
    (JoinDelete.newlyVisible S T).length≤lineCount new_ := by
  let keep := fun p => decide (p∉UpperChain S)
  have left : (l.flatMap Piece.points).filter keep=[] := by
    apply List.filter_eq_nil_iff.mpr;intro p m;change ¬decide (p∉UpperChain S)=true
    rw [decide_eq_true_eq,not_not,←before,List.flatMap_append,List.flatMap_append]
    exact List.mem_append_left _ (List.mem_append_left _ m)
  have right : (r.flatMap Piece.points).filter keep=[] := by
    apply List.filter_eq_nil_iff.mpr;intro p m;change ¬decide (p∉UpperChain S)=true
    rw [decide_eq_true_eq,not_not,←before,List.flatMap_append];exact List.mem_append_right _ m
  change ((UpperChain T).filter keep).length≤_
  rw [←after_,List.flatMap_append,List.flatMap_append,List.filter_append,List.filter_append,left,right,List.nil_append,List.append_nil]
  exact List.length_filter_le ..

theorem eraseRows_ok {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (read : f.epoch.head.directory.cells i=some c)
    (live : c.live=true) (large : 256≤j) (mon : Monotone D) (tag : Point→ℕ) (t : Table)
    (s : HeapRows tag t (allPieces (f.store.views f.valid)) f.fresh) :
    let z := f.erase i c read live large mon
    let got := eraseRows t (f.chunks.get c.slot) f.fresh (rankBudget j) (Row.ofPoint tag c.line)
      (z.data.primary.exposed.map (Row.ofPoint tag)) z.data.primary.hit
    HeapRows tag got.ret.1 (allPieces (z.after.store.views z.after.valid)) z.after.fresh ∧
      got.ret.2=(z.data.symbolic tag).map (Sentinels.Symbolic.RecordKeys.Call.named tag) ∧
      got.time+3*z.data.primary.exposed.length≤400*z.data.volume+600*(j+1) := by
  let z := f.erase i c read live large mon
  let h := rankBudget j
  let old := f.store.view f.valid c.slot
  let dest := z.after.store.view z.after.valid c.slot
  obtain ⟨aside,pre,post,_,_,_⟩ := erase_stages f i c read live large mon
  let stay := allPieces aside
  have ok : HeapRows tag t (sequence old.tree++stay) f.fresh := s.perm (SlotPerm pre)
  have toDest : (sequence dest.tree++stay).Perm (allPieces (z.after.store.views z.after.valid)) := (SlotPerm post).symm
  have valid : Valid tag t (sequence old.tree) := fun v m => ok.current _ (List.mem_append_left _ m)
  obtain ⟨_,_,origin,height⟩ := remove_origin hs f.store h f.epoch.valid.2.2 i z.data z.returned
  have idx := erase_layout hs f.store h f.epoch.valid.2.2 i z.data z.returned c.slot
  have target : dest.tree=(z.data.patch.map Patch.tree).getD old.tree := by
    change z.after.store.chunks.get c.slot=_
    rw [←z.updated];change z.data.store.chunks.get c.slot=(z.data.patch.map Patch.tree).getD (f.store.chunks.get c.slot);simpa only [z.slot,ite_true] using idx
  have last : z.after.fresh=z.data.store.fresh := (congrArg Store.fresh z.updated).symm
  change z.data.patch=(if z.data.primary.hit then some (update (f.chunks.get z.data.primary.slot) f.fresh h z.data.primary.point z.data.primary.exposed).ret else none) at origin
  change z.data.store.fresh=(if z.data.primary.hit then (update (f.chunks.get z.data.primary.slot) f.fresh h z.data.primary.point z.data.primary.exposed).ret.next else f.fresh) at height
  rw [z.slot,z.line] at origin height
  let data := z.data.primary.exposed
  let pat := (update old.tree f.fresh h c.line data).ret
  let got := eraseRows t old.tree f.fresh h (Row.ofPoint tag c.line) (data.map (Row.ofPoint tag)) z.data.primary.hit
  change HeapRows tag got.ret.1 _ z.after.fresh ∧ got.ret.2=(z.data.symbolic tag).map (Sentinels.Symbolic.RecordKeys.Call.named tag) ∧
    got.time+3*data.length≤400*z.data.volume+600*(j+1)
  cases hit : z.data.primary.hit with
  | false =>
    have no : z.data.patch=none := by simpa only [hit,Bool.false_eq_true,ite_false] using origin
    have after_ : z.after.fresh=f.fresh := last.trans (by simpa only [hit,Bool.false_eq_true,ite_false] using height)
    have roots : dest.tree=old.tree := by simpa only [no,Option.map_none,Option.getD_none] using target
    have q : got.ret=(t,[.erase (tag c.line)]) := by simp [got,eraseRows,hit,Row.ofPoint]
    rw [q,after_];refine ⟨(roots.symm ▸ ok).perm toDest,?_,?_⟩
    · simp [Removed.symbolic,no,z.line,Sentinels.Symbolic.RecordKeys.Call.named]
    · have hc : c.line∈old.lines := (f.epoch.valid.2.2.points _ _).2 ⟨i,c,read,rfl,live,rfl⟩
      have missing : c.line∉UpperChain old.lines := fun present => Bool.noConfusion (hit.symm.trans (z.hit.mpr present))
      have chain := chain_hidden hc missing
      have nil : data=[] := by
        rw [show data=JoinDelete.newlyVisible old.lines (old.lines.erase c.line) from z.exposed,JoinDelete.newlyVisible,chain]
        apply List.filter_eq_nil_iff.mpr;intro x m;simpa using m
      simp only [got,eraseRows,hit,Bool.false_eq_true,ite_false,nil,List.length_nil,Nat.mul_zero,Nat.add_zero]
      omega
  | true =>
    have yes : z.data.patch=some pat := by change z.data.patch=some (update (f.chunks.get c.slot) f.fresh h c.line z.data.primary.exposed).ret;simpa only [hit,ite_true] using origin
    have after_ : z.after.fresh=pat.next := last.trans (by change z.data.store.fresh=(update (f.chunks.get c.slot) f.fresh h c.line z.data.primary.exposed).ret.next;simpa only [hit,ite_true] using height)
    have roots : dest.tree=pat.tree := by simpa only [yes,Option.map_some,Option.getD_some] using target
    have pos : 0<h := Nat.add_pos_left (by decide) _
    obtain ⟨geom,⟨l,r,src,out,_,_⟩,_⟩ := update_complete old.tree old.lines h f.fresh pos old.valid c.line (z.hit.mp hit) data z.exposed
    change sequence old.tree=l++pat.retired++r at src
    change sequence pat.tree=l++pat.born++r at out
    obtain ⟨labels,cap⟩ := patch_names old.tree h f.fresh pos c.line data
    have memory := (src ▸ ok).perm (splicePerm l pat.retired r stay)
    have good := memory.extend pat.born labels
    have ready : Valid tag t pat.retired := fun a m => memory.current _ (List.mem_append_left _ m)
    have ordered : (pat.born++(l++r++stay)).Perm (sequence dest.tree++stay) := roots ▸ out ▸ (splicePerm l pat.born r stay).symm
    have w := repair_of tag t old.tree valid f.fresh h c.line data
    change repair t old.tree f.fresh h c.line (data.map (Row.ofPoint tag))=Window.ofPatch tag pat at w
    have reports := describe_named tag pat.left pat.right (pat.born.map Piece.points)
    have equal : got.ret=(install (clear t pat.retired) (images tag pat.born),
        [.publish (pat.retired.flatMap (fun a => a.points.map tag)) ((symbolicReports pat.left pat.right pat.born).map (Report.named tag)),.erase (tag c.line)]) := by
      simp only [got,eraseRows,hit,ite_true,show (Row.ofPoint tag c.line).point=c.line from rfl,w,Window.ofPatch,
        report_pts,reports,retired_of tag t pat.retired ready];rfl
    rw [equal,after_,cap]
    refine ⟨good.perm (ordered.trans toDest),by simp [Removed.symbolic,yes,z.line,Sentinels.Symbolic.RecordKeys.Call.named],?_⟩
    have extra := fresh_window old.lines (old.lines.erase c.line) l pat.retired pat.born r
      ((congrArg (List.flatMap Piece.points) src).symm.trans old.valid.1) ((congrArg (List.flatMap Piece.points) out).symm.trans geom.1)
    rw [←show data=JoinDelete.newlyVisible old.lines (old.lines.erase c.line) from z.exposed] at extra
    have phys := weight_le_history (BlockState.primary hs) f.epoch.shadow.layer f.epoch.valid.1 _ _ f.epoch.valid.2.1 c.slot
    have amount := ((catalog_fit (f.valid c.slot)).trans phys).trans f.epoch.capacity
    have logbound : (sequence old.tree).length.log2≤j+1 := by
      rw [Nat.log2_eq_log_two];exact (Nat.log_mono_right (b:=2) amount).trans_eq (Nat.log_pow (by decide) _)
    have lookup := focus_cost (key c.line) old.tree
    have describe := symbolic_describe_time pat.left pat.right pat.born
    have num := pieces_le_lines pat.born
    have vol : z.data.volume=lineCount pat.retired+lineCount pat.born := by simp [Removed.volume,yes]
    rw [vol];simp only [got,eraseRows,hit,ite_true,show (Row.ofPoint tag c.line).point=c.line from rfl,w,Window.ofPatch,
      report_pts,reports,retired_of tag t pat.retired ready,pieces_handles,List.length_map]
    omega

/-- The output side of the checked primary run really supplies this packet. -/
theorem deletionPacket {P : Merger.Program} {rep φ C} (hs : Merger.BaseIdentity P rep φ C)
    (id : Point→ℕ) (s : Block (Ticket.Represents rep id)) (p : Point) (m : p∈s.lines) :
    let spec := Ticket.certifiedSpec hs id
    let e := Outer.erase spec s p m
    ∃ a∈s.block, ∃ b∈e.block.block, ∃ next, Ticket.Erased (Ticket.certified P id) a.form a.live
      (CleanBlock.bare a.tree) p next e.hit (Ticket.named id e.exposed) ∧ b.tree=next.tree := by
  let spec := Ticket.certifiedSpec hs id
  let w := erasure_report spec s p m
  obtain ⟨a,ha,b,hb,t,run,out⟩ := w.choose_spec.choose_spec.2.2
  exact ⟨a,ha,b,hb,t,Ticket.eraseTracks run,out⟩

end DCH.Parametric.Outer.Catalog.RecordCatalog
