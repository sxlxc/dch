module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateIncidence
import Mathlib.Tactic

/-! The predecessor and copied rows from the paid clipped cursor locate every cut meeting the closed window, including one that has no endpoint in the open window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

open ApplyShortcuts (facePoint extent_end Predecessor)
variable {old : List CutGuard} {g h : CutGuard} {p q : Point}
  {edge : Point → Option CutGuard} {buf : Reestablish.Buffer} {x : ℝ}

def fromBuffer (buf : Reestablish.Buffer) := buf.previous.toList++buf.middle

structure BufferWalk (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) (buf : Reestablish.Buffer) : Prop where
  scan : Scanned T H a b buf.middle
  order : (fromBuffer buf).Pairwise (fun p q => max p.1 a<max q.1 a)
  upper : ∀p∈fromBuffer buf,p.1≤b
  predecessor : ∀p,Predecessor (discretize T H) a p → buf.previous=some p

theorem bufferWalk (cur : Reestablish.Cursor (UpperChain (discretize T H)) x) (inside : x∈Icc a b) :
    BufferWalk T H a b (cur.collect a b) := by
  let box := cur.collect a b
  obtain ⟨sort,scan_,_⟩ := cursor_read cur inside
  obtain ⟨L,R,shape,prev,_,low,high,covered,_⟩ := cur.collect_spec inside (upperChain_increasing _)
  have before (p) (m : p∈box.previous.toList) : p.1≤a :=
    low _ (List.mem_of_mem_getLast? (prev ▸ Option.mem_toList.mp m))
  have ordered : box.middle.Pairwise (fun p q => max p.1 a<max q.1 a) := by
    apply sort.imp_of_mem
    intro p q mp mq h
    rw [max_eq_left (covered p mp).1.le,max_eq_left (covered q mq).1.le]
    exact h
  refine ⟨scan_,List.pairwise_append.mpr ⟨?_,ordered,?_⟩,?_,?_⟩
  · cases (cur.collect a b).previous <;> simp
  · intro p mp q mq
    exact (max_le (before _ mp) le_rfl).trans_lt ((covered q mq).1.trans_le (le_max_left ..))
  · intro p mp
    exact (List.mem_append.mp mp).elim (fun m => (before _ m).trans (inside.1.trans inside.2))
      (fun m => (covered _ m).2)
  · intro p pred
    let head : Reestablish.Cursor (UpperChain (discretize T H)) a :=
      ⟨L.reverse,box.middle++R,by simpa [List.append_assoc,box] using shape,
        fun _ m => low _ (List.mem_reverse.mp m),
        fun _ m => (List.mem_append.mp m).elim (fun t => (covered _ t).1)
          (fun t => (inside.1.trans inside.2).trans_lt (high _ t))⟩
    obtain ⟨start,found⟩ := pred.cursor
    rw [ApplyShortcuts.cursor_unique start head] at found
    exact prev.trans (by simpa [head] using found)

theorem BufferWalk.found (walk : BufferWalk T H a b buf)
    (index : Extents T H old)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (inc : Incidences old edge) (m : g∈old) (meets : g.lo≤b ∧ a≤g.hi) :
    g∈(fromBuffer buf).filterMap (probe edge a) := by
  have live := (index.members _).mpr ⟨g,m,rfl⟩
  have dom := index.geometry g m
  apply List.mem_filterMap.mpr
  rcases le_or_gt g.lo a with earlier|later
  · let z := if a<g.hi then g.lo else g.hi
    have endpoint : EndsAt g (facePoint g.cut z) := by unfold z;split <;> simp [EndsAt]
    have pred := ApplyShortcuts.owner_predecessor live sep dom (x:=a) ⟨earlier,meets.2⟩
    have found := walk.predecessor _ pred
    exact ⟨facePoint g.cut z,List.mem_append_left _ (Option.mem_toList.mpr found),
      (probe_iff inc).mpr ⟨m,endpoint,meets.2,.inl pred.2.1⟩⟩
  · have full := (g.cut.extent_survives live sep).trans dom
    have v : facePoint g.cut g.lo∈ClippedChain T H :=
      extent_end (fun _ mp => (mem_clippedRegion.mp mp).2 _ live) full g.width (.inl rfl)
    exact ⟨facePoint g.cut g.lo,List.mem_append_right _ ((walk.scan _ ⟨later,meets.1⟩).mpr v),
      (probe_iff inc).mpr ⟨m,.inl rfl,meets.2,.inr rfl⟩⟩

theorem Window.inspect (w : Window a b l mid r) (walk : BufferWalk T H a b buf)
    (index : Extents T H (l++mid++r))
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (inc : Incidences (l++mid++r) edge) :
    (trace edge a (fromBuffer buf)).ret=mid ∧
    (trace edge a (fromBuffer buf)).time≤14*buf.middle.length+15 := by
  rw [(trace_cost ..).1,(trace_cost ..).2]
  have mem (g) : g∈(fromBuffer buf).filterMap (probe edge a) ↔ g∈mid := by
    constructor
    · intro hit
      obtain ⟨p,hp,found⟩ := List.mem_filterMap.mp hit
      obtain ⟨m,e,reach,_⟩ := (probe_iff inc).mp found
      simp only [List.mem_append] at m
      rcases m with (m|m)|m
      · exact ((w.before _ m).not_ge reach).elim
      · exact m
      · exact ((w.after_ _ m).not_ge (e.range.1.trans (walk.upper p hp))).elim
    · exact fun m => walk.found index sep inc ((sub ..).subset m) (w.meets g m)
  have here := trace_order inc index.order walk.order
  have there := index.order.sublist (sub ..)
  have uniq {ys : List CutGuard} (o : Ordered ys) : ys.Nodup :=
    o.imp (fun {u v} lt (eq : u=v) => lt.not_ge (eq ▸ v.width))
  refine ⟨((List.perm_ext_iff_of_nodup (uniq here) (uniq there)).mpr mem).eq_of_pairwise
    (fun u v _ _ lt gt => (lt.not_ge ((v.width.trans gt.le).trans u.width)).elim) here there,?_⟩
  rw [fromBuffer,List.length_append]
  have : buf.previous.toList.length≤1 := Option.length_toList_le
  omega

end CreateShortcuts

end DCH.Merger
