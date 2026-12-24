module

public import DCH.Merger.OldClipWings
import Mathlib.Tactic

/-! Advance once through the locally updated clipped chain while attaching
a cursor to every replacement occurrence. Each clipped vertex transferred
between the two persistent threads pays once for the entire traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

private theorem readWhile_parts {α} (f : α→Bool) (L : List α) :
    (MarkerGap.readWhile f L).taken++(MarkerGap.readWhile f L).rest=L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [MarkerGap.readWhile,h,ih]

def advance (before after : List Point) (x : ℝ) : ClipFinger :=
  let pick := MarkerGap.readWhile (fun p : Point => decide (p.1≤x)) after
  ⟨pick.taken.reverse++before,pick.rest,pick.visits+2*pick.taken.length+2⟩

def available (xs : List Point) (hi : ℝ) := xs.countP (fun p => decide (p.1≤hi))

theorem advance_cursor {D : Finset Point} {from_ x hi : ℝ} (c : Reestablish.Cursor (UpperChain D) from_)
    (le_ : from_≤x) (end_ : x≤hi) :
    let out := advance c.before c.after x
    (∃cur : Reestablish.Cursor (UpperChain D) x,cur.before=out.before ∧ cur.after=out.after) ∧
      out.work+3*available out.after hi=3*available c.after hi+3 := by
  let f (p : Point) := decide (p.1≤x)
  let pick := MarkerGap.readWhile f c.after
  have order := upperChain_increasing D
  rw [c.repr] at order
  have spec := MarkerGap.readWhile_spec f c.after (List.pairwise_append.mp order).2.1 (by simp [f];grind)
  have shape : pick.taken++pick.rest=c.after := readWhile_parts f c.after
  have taken (p : Point) (m : p∈pick.taken) : p.1≤x := by
    have hit : p∈c.after.filter f := spec.1 ▸ m
    exact of_decide_eq_true (List.mem_filter.mp hit).2
  have pass (p : Point) (m : p∈pick.rest) : x<p.1 := by
    have hit : p∈c.after.filter (fun p => !f p) := spec.2 ▸ m
    have rem := (List.mem_filter.mp hit).2
    simpa [f] using rem
  have repr : UpperChain D=(pick.taken.reverse++c.before).reverse++pick.rest := by
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc,shape];exact c.repr
  have count : available pick.taken hi=pick.taken.length :=
    List.countP_eq_length.mpr fun p m => decide_eq_true ((taken p m).trans end_)
  have full : available c.after hi=available pick.taken hi+available pick.rest hi := by
    simpa only [available,List.countP_append] using congrArg (fun ys => available ys hi) shape.symm
  have cost : pick.visits=pick.taken.length+1 := (MarkerGap.readWhile_cost _ _).2
  refine ⟨⟨⟨_,_,repr,?_,pass⟩,rfl,rfl⟩,?_⟩
  · intro p m;exact (List.mem_append.mp m).elim (fun m => taken p (List.mem_reverse.mp m)) (fun m => (c.lower _ m).trans le_)
  · change pick.visits+2*pick.taken.length+2+3*available pick.rest hi=_
    omega

structure PacketFingers where
  values : List (Point × ClipFinger)
  work : ℕ

def fill (before after : List Point) : List Point→PacketFingers
  | [] => ⟨[],1⟩
  | p::ps =>
    let cur := advance before after p.1
    let rest := fill cur.before cur.after ps
    ⟨(p,cur)::rest.values,cur.work+rest.work+1⟩

def Names (D : Finset Point) (p : Point) (finger : ClipFinger) : Prop :=
  ∃c : Reestablish.Cursor (UpperChain D) p.1,c.before=finger.before ∧ c.after=finger.after

theorem fill_correct {D : Finset Point} (ps : List Point) {x hi : ℝ} (c : Reestablish.Cursor (UpperChain D) x)
    (sorted : ps.Pairwise fun a b => a.1≤b.1) (width : ∀p∈ps,p.1∈Icc x hi) :
    let out := fill c.before c.after ps
    out.values.map Prod.fst=ps ∧ (∀p f,(p,f)∈out.values → Names D p f) ∧
      out.work≤3*available c.after hi+4*ps.length+1 := by
  induction ps generalizing x with
  | nil => simp [fill]
  | cons p ps ih =>
    let first := advance c.before c.after p.1
    have span := width p List.mem_cons_self
    obtain ⟨⟨next,low,high⟩,cost⟩ := advance_cursor c span.1 span.2
    obtain ⟨ord,asc⟩ := List.pairwise_cons.mp sorted
    obtain ⟨names,valid,time⟩ := ih next asc (fun z m => ⟨ord z m,(width z (.tail _ m)).2⟩)
    rw [low,high] at names valid time
    refine ⟨by simp only [fill,List.map_cons,names],?_,?_⟩
    · intro z f m
      rcases List.mem_cons.mp m with eq|tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq;exact ⟨next,low,high⟩
      · exact valid z f tail
    · change first.work+(fill first.before first.after ps).work+1≤3*available c.after hi+4*(ps.length+1)+1
      change first.work+3*available first.after hi=_ at cost
      change (fill first.before first.after ps).work≤3*available first.after hi+4*ps.length+1 at time
      omega


/-- Save one finger for every source shell in the replacement window,
including both guards, from the single previously represented cursor. -/
def attach (c : Cursor) (L before after : List Point) (lo hi : ℝ) : PacketFingers :=
  let cut := cutWings before after lo hi
  let start := renew cut.before (apply c L).roof cut.after lo
  let packet := fill start.before start.after (c.view L).patch
  {packet with work := cut.work+start.work+packet.work}

theorem attach_correct {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r)
    (prior : Reestablish.Cursor (UpperChain (discretize V H)) c.center.p.1) :
    let after_ := attach c L prior.before prior.after l.1 r.1
    after_.values.map Prod.fst=(c.view L).patch ∧
      (∀p f,(p,f)∈after_.values → Names (discretize U H) p f) ∧ after_.work≤100*(L.length+2)+53 := by
  let v := c.view L
  let Z := discretize U H
  let cut := cutWings prior.before prior.after l.1 r.1
  let start := renew cut.before (apply c L).roof cut.after l.1
  have mid : c.center.p.1∈Icc l.1 r.1 := ⟨(edit.old_left_link left).2.2.1.le,(edit.old_right_link right).2.2.1.le⟩
  obtain ⟨⟨w,hl,hr⟩,pre⟩ := cutWings_spec prior mid
  have short := old_center_bound c L rep left right
  have capped : cut.work≤20 := by change (cutWings prior.before prior.after l.1 r.1).work≤20;omega
  have lr := mid.1.trans mid.2
  obtain ⟨⟨cur,cl,cr⟩,cost⟩ := apply_cursor_at c L rep edit shrinks left right w (x:=l.1) ⟨le_rfl,lr⟩
  rw [hl,hr] at cl cr cost
  change cur.before=start.before at cl
  change cur.after=start.after at cr
  change start.work≤_ at cost
  have width (p : Point) (m : p∈v.patch) : p.1∈Icc l.1 r.1 := by
    rcases List.mem_append.mp m with pre|post
    · rcases List.mem_append.mp pre with direct|fresh
      · have e : p=l := by simpa [v,left] using direct
        simpa [e] using lr
      · exact ⟨((edit.fresh_column p fresh).1 l left).le,((edit.fresh_column p fresh).2 r right).le⟩
    · have e : p=r := by simpa [v,right] using post
      simpa [e] using lr
  have inc : v.patch.Pairwise (fun p q => p.1<q.1) := (window_canonical edit.new_patch) ▸ upperChain_increasing v.patch.toFinset
  obtain ⟨keys,named,spent⟩ := fill_correct v.patch cur (inc.imp (fun h => h.le)) width
  have cols := (c.owners L).columns (c.correct L rep) edit shrinks rep.separate
  let Ys := cur.after.filter (fun p => decide (p.1≤r.1))
  have order := upperChain_increasing Z
  rw [cur.repr] at order
  have nd : Ys.Nodup := ((List.pairwise_append.mp order).2.1.filter _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have sub (p : Point) (m : p∈Ys) : p∈(c.owners L).array.1 := by
    have ⟨am,pm⟩ := List.mem_filter.mp m
    have old : p∈UpperChain Z := cur.repr ▸ List.mem_append_right _ am
    exact cols.1 p old (anchor_spans left right ⟨(cur.upper p am).le,of_decide_eq_true pm⟩)
  have avail : available cur.after r.1≤6*(L.length+2) := by
    rw [available,List.countP_eq_length_filter]
    exact (list_size nd sub).trans cols.2
  rw [cl,cr] at keys named spent
  rw [cr] at avail
  have size : v.patch.length≤L.length+2 := v.patch_length
  refine ⟨keys,named,?_⟩
  change cut.work+start.work+(fill start.before start.after v.patch).work≤_
  omega

end DCH.Merger.ApplyShortcuts
