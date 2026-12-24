module

public import DCH.Merger.Machine.ClippedWingSeek
public import DCH.Merger.Machine.ClippedRoof
public import DCH.Merger.ClippedWindowEnds
import Mathlib.Tactic

/-! Locate the persistent exterior threads before allocating local samples.
The changing roof and both exterior heads survive together on one actual
post-splice heap, including replacement of a first or last source point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def saveWings : Code := .seq (assign (.copy 173 147)) (assign (.copy 174 148))
def boundedRoof (d : Bool) := Routine.seq 5 (oldWingHeads d) (.seq 5 (saveWings.code 5) (stageRoof d))

theorem Sample.unique {h i p q} (a : Sample h i p) (b : Sample h i q) : p=q := by
  obtain ⟨v,at_,vx,vy,vd⟩ := a
  obtain ⟨w,other,wx,wy,wd⟩ := b
  have same (x y : ℝ) (e : (some (.scalar x) : Option Word)=some (.scalar y)) : x=y := Word.scalar.inj (Option.some.inj e)
  have den := same _ _ (vd.symm.trans wd)
  apply Prod.ext
  · apply mul_right_cancel₀ at_.1.ne'
    rw [←at_.2.1,den,←other.2.1];exact same _ _ (vx.symm.trans wx)
  · apply mul_right_cancel₀ at_.1.ne'
    rw [←at_.2.2,den,←other.2.2];exact same _ _ (vy.symm.trans wy)

structure WingPorts (s : Mem) (left right : List Point) (loc : Point→ℕ) : Prop where
  leftHead : s.reg 147=wingEnd loc left
  rightHead : s.reg 148=wingEnd loc right
  leftLinks : Links s.heap 1 (left.map loc) .nil
  rightLinks : Links s.heap 6 (right.map loc) .nil
  leftForward : ∃stop,Links s.heap 6 (left.reverse.map loc) stop
  rightBackward : ∃stop,Links s.heap 1 (right.reverse.map loc) stop
  coordinates : ∀p∈left++right,Sample s.heap (loc p) p
  unique : ((left.reverse++right).map loc).Nodup

private theorem read_links {h k : Storage} {f ids stop} (path : Links h f ids stop)
    (frame : ∀i∈ids,∀w,read h i f=some w → read k i f=some w) : Links k f ids stop := by
  induction ids with
  | nil => trivial
  | cons i ids ih => exact ⟨frame i List.mem_cons_self _ path.1,ih path.2 fun a m => frame a (.tail _ m)⟩

private theorem wing_shape {D : Finset Point} {lo hi} (w : Wings D lo hi) (ordered : lo≤hi) :
    UpperChain D=w.left.reverse++centerPart (UpperChain D) lo hi++w.right := by rw [w.before,w.after_];exact column_partition _ (upperChain_increasing _) ordered

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)

theorem bounded_roof (post : SplicePost was t I d p L dir l r A B es xs slots) {registers : Fin 10→Word}
    (old : Ready ⟨registers,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,room q g∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    {H : Finset Shortcut} (marks : List MarkedVertex) (rep : ApplyShortcuts.Rep S V H marks)
    (idx : Resident was d V H marks (locate es) (footprint dir l r A B es)) (equations : ∀k∈H,Equation was idx.address k)
    (samples : ∀q∈UpperChain (discretize V H),Sample was (idx.loc q) q) :
    ∃ (c : ApplyShortcuts.Cursor) (w : Wings (discretize V H) post.view.lowerColumn post.view.upperColumn),
      c.chain=marks ∧ c.view L=post.view ∧
      let changed := apply c L
      let cuts := retain H changed.discard
      let raw := allCutSamples changed.window
      ∃(u before : Mem),(boundedRoof d).Runs t u (297+roofWork d L.length) (t.size+5*L.length+3*(L.length+2)) ∧
        u.size=t.size+5*L.length+raw.length ∧ ApplyShortcuts.Rep S U cuts changed.chain ∧
        WindowInput before d (post.chain d) changed.chain (c.owners L).candidates idx.address
          (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?) ∧
        Grows before.heap u.heap ∧ Nonempty (Prepared post room atlas before) ∧
        (∀j : Reg,j.val<149 → u.reg j=before.reg j) ∧ u.reg 5=.nil ∧ u.reg 19=.scalar 0 ∧
        (∀m∈changed.chain,Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address)) ∧
        WingPorts u w.left w.right idx.loc ∧ (∀q∈w.left++w.right,idx.loc q∈before.heap.keys) ∧ Nonempty (LocalRoof u raw changed.roof before.heap.keys) ∧
        UpperChain (discretize U H)=w.left.tail.reverse++(Scan.build (w.samples changed.roof)).1++w.right.tail ∧
        (Scan.build (w.samples changed.roof)).1=w.left.head?.toList++
          centerPart (UpperChain (discretize U H)) post.view.lowerColumn post.view.upperColumn++w.right.head?.toList := by
  obtain ⟨prior,shape,view⟩ := cursor_of_view marks post.view (rep.points.trans post.valid.before.canonical.symm)
  rw [post.fresh] at view
  subst marks
  obtain ⟨a,w,first,heap,lowHead,highHead,_,_,keep⟩ := old_wing_heads post prior view rep idx (fun q m => (samples q m).column)
  let b := (a.put 147 (wingEnd idx.loc w.left)).put 148 (wingEnd idx.loc w.right)
  have save : saveWings.exec a=some b := by
    change some ((a.put 147 (a.reg 173)).put 148 (a.reg 174))=some b
    rw [lowHead,highHead]
  have small (j : Reg) (h : j.val<100) : b.reg j=t.reg j := by
    have l : j≠147 := fun e => by subst j;contradiction
    have r : j≠148 := fun e => by subst j;contradiction
    exact (Function.update_of_ne r ..).trans ((Function.update_of_ne l ..).trans (keep j (by omega)))
  let next := keepPostLow post b heap small
  obtain ⟨c,cShape,cView,u,clip,uSize,edit,_,attachments,before,input,markFrame,⟨saved⟩,grows,ports,⟨local_⟩⟩ :=
    stage_roof next old legal atlas arcs private_ uniq prior.chain rep idx equations
  have clipShape : c.view L=post.view := cView
  have aSize : a.size=t.size := congrArg (fun h => h.keys.card) heap
  have bSize : b.size=t.size := aSize
  have oldShape := wing_shape w ((post.valid.pivot_bounds).1.trans (post.valid.pivot_bounds).2)
  have oldMem {q : Point} (in_ : q∈w.left++w.right) : q∈UpperChain (discretize V H) := by
    rw [oldShape]
    exact (List.mem_append.mp in_).elim (fun m => List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr m))) (List.mem_append_right _)
  have fullND : ((UpperChain (discretize V H)).map idx.loc).Nodup :=
    List.Nodup.map_on (fun q qm z zm id => (samples q qm).unique (id ▸ samples z zm))
      ((upperChain_increasing (discretize V H)).imp (fun h e => h.ne (congrArg Prod.fst e)))
  have nd : ((w.left.reverse++w.right).map idx.loc).Nodup := by
    rw [oldShape,List.map_append,List.map_append,List.nodup_append] at fullND
    rw [List.map_append,List.nodup_append]
    exact ⟨(List.nodup_append.mp fullND.1).1,fullND.2.1,fun i m j n => fullND.2.2 i (List.mem_append_left _ m) j n⟩
  have early (q : Point) (m : q∈w.left++w.right) : idx.loc q∈before.heap.keys := by
    obtain ⟨v,_,rd,_,_⟩ := samples q (oldMem m)
    have alive := markFrame.read (idx.loc q) 3 (.scalar v.x) (by decide) (heap ▸ post.privateRows _ (idx.privateChain q (oldMem m)) _ _ rd)
    exact Finmap.mem_of_lookup_eq_some (fetch alive).choose_spec.1
  have stable (q : Point) (in_ : q∈w.left++w.right) (f : Fin 9) (notReserved : f∉[0,7,8]) (v : Word)
      (rd : read was (idx.loc q) f=some v) : read u.heap (idx.loc q) f=some v :=
    grows.read (markFrame.read _ f v notReserved (heap ▸ post.privateRows _ (idx.privateChain q (oldMem in_)) _ _ rd))
  have forward := idx.chain.forward
  have backward := idx.chain.backward
  rw [oldShape,List.map_append,List.map_append,links_append] at forward
  rw [oldShape,List.map_append,List.map_append,List.map_reverse,List.reverse_append,List.reverse_append,List.reverse_reverse,
    links_append,links_append] at backward
  have leftOut : ∃stop,Links u.heap 6 (w.left.reverse.map idx.loc) stop := by
    obtain ⟨ar,_⟩ := (links_append ..).mp forward.1
    exact ⟨_,read_links ar fun i im => by
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp im
      exact stable q (List.mem_append_left _ (List.mem_reverse.mp qm)) 6 (by decide)⟩
  have rightOut : ∃stop,Links u.heap 1 (w.right.reverse.map idx.loc) stop := by
    rw [List.map_reverse]
    exact ⟨_,read_links backward.1 fun i im => by
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp im)
      exact stable q (List.mem_append_right _ qm) 1 (by decide)⟩
  have leftNav : Links u.heap 1 (w.left.map idx.loc) .nil := read_links backward.2.2 fun i m => by
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp m
    exact stable q (List.mem_append_left _ hm) 1 (by decide)
  have rightNav : Links u.heap 6 (w.right.map idx.loc) .nil := read_links forward.2 fun i m => by
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp m
    exact stable q (List.mem_append_right _ hm) 6 (by decide)
  let wings : Wings (discretize V H) (c.view L).lowerColumn (c.view L).upperColumn :=
    ⟨w.left,w.right,by rw [clipShape];exact w.before,by rw [clipShape];exact w.after_⟩
  have stitch := stitch_default c L (cShape ▸ rep) (clipShape ▸ post.valid) legal.shrinking wings
  have both := Routine.seq_runs 5 first (Routine.seq_runs 5 (saveWings.sound 5 save).1 clip)
  have ready : Nonempty (Prepared post room atlas before) :=
    ⟨⟨saved.saved,saved.heap.trans heap,fun i h => (saved.low i h).trans (small i h),
      saved.marked,saved.rooms,saved.entry,saved.cut,saved.frame,saved.held⟩⟩
  refine ⟨c,w,cShape,clipShape,u,before,both.mono ?_ (by omega),by omega,edit,input,grows,ready,ports,
    (ports 5 (by decide)).trans input.null,(ports 19 (by decide)).trans input.zero,attachments,
    ⟨(ports 147 (by decide)).trans ((markFrame.ports 147 (by decide) (by decide)).trans rfl),
      (ports 148 (by decide)).trans ((markFrame.ports 148 (by decide) (by decide)).trans rfl),leftNav,rightNav,leftOut,rightOut,?_,nd⟩,early,⟨local_⟩,stitch.1,?_⟩
  · change 292+1+(3+1+roofWork d L.length)≤_;omega
  · intro q m
    obtain ⟨v,at_,x,y,s⟩ := samples q (oldMem m)
    exact ⟨v,at_,stable q m 3 (by decide) _ x,stable q m 4 (by decide) _ y,stable q m 5 (by decide) _ s⟩
  · have inside := stitch.2.1
    change (Scan.build (w.samples (apply c L).roof)).1= w.left.head?.toList++
      centerPart (UpperChain (discretize U H)) (c.view L).lowerColumn (c.view L).upperColumn++w.right.head?.toList at inside
    rw [clipShape] at inside
    exact inside

end DCH.Merger.Physical.PaperReplace.ClippedLookup
