module
public import DCH.Unified.Merger.DisjointCoreCreate.RayPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
open DCH.Unified.Merger.MergerInit.Sweep (At Context fire left right port shotCost Maybe)
def bundle := seq (fire false) (seq (fire true)
  (seq (lift (paired.toRoutine 15)) (lift (Sweep.push.toRoutine 15))))

structure Preserve (s t : Mem) : Prop where
  low : ∀ i : R, i ≤ 4 → t.reg i = s.reg i
  ctx : Context t

structure Pair (f : Rows 10) (s : Mem) (l r : Slider) : Prop where
  a : At f left s l
  b : At f right s r
  x : l.all ≠ []
  y : r.all ≠ []

variable {C : Caches} {base : Rows 10} {f h : Rows 10} {s : Mem} {ms : List Marker}
    {p : TaggedPoint} {prev next : Option TaggedPoint} {l r : Slider}

theorem push_runs (a : Data C f h s ms) {m : Marker} (x : column h (s.reg 11) m.left)
    (y : column h (s.reg 12) m.right) (z : column h (s.reg 9) m.origin)
    (sv : Saved C h (s.reg 9) m) :
    ∃ t, Run (lift (Sweep.push.toRoutine 15)) s t 11 (s.size+1) ∧ Data C f h t (m::ms) ∧
      ∀ i : R, i ≠ 10 → i ≠ 13 → t.reg i = s.reg i := by
  let j := s.heap.keys.sup Nat.succ
  let v := Selection.bandRow (s.reg 11) (s.reg 12) (s.reg 10) (s.reg 9)
  let t : Mem := ⟨((s.put 13 (.ptr j)).put 10 (.ptr j)).reg,s.heap.insert j v⟩
  have ev : Sweep.push.exec s = some t := by
    simp +decide [Sweep.push,Step.seqList,Step.exec,v,t,j,Selection.bandRow,directoryRow,Store.put]
  refine ⟨t,bank (Step.sound _ _ ev).1,a.push (i:=j) (r:=v) (fresh_notMem_heap _)
    (by simp [v,Selection.bandRow,directoryRow]) rfl (by simp +decide [t,Store.put])
    (by simp [t,Store.put]) ?_ ?_ ?_ ?_,by intro i b c;simp [t,Store.put,b,c]⟩
  · simpa [v,Selection.bandRow] using z
  · simpa [v,Selection.bandRow,directoryRow] using x
  · simpa [v,Selection.bandRow,directoryRow] using y
  simpa [v,Selection.bandRow] using sv

theorem bundle_runs (src : Source C base f) (a : Data C f h s ms) (pair : Pair base s l r) (ctx : Context s)
    (pt : point f (s.reg 0) p) (back : Maybe f (s.reg 1) prev) (front : Maybe f (s.reg 2) next) :
    let x := shoot false p next l
    let y := shoot true p prev r
    ∃ t k, Run bundle s t (shotCost l x.2 + shotCost r y.2 + 64) (s.size+4) ∧
      Data C f k t (⟨.point p,x.1,y.1⟩::ms) ∧ Pair base t x.2 y.2 ∧ Preserve s t := by
  let x := shoot false p next l
  let y := shoot true p prev r
  obtain ⟨u,_,one,b⟩ := fire_runs (d:=false) src a pair.a pt front pair.x ctx
  have eq (i : R) (m : i ∈ [0,1,2,3,4,7,8,14,15]) : u.reg i = s.reg i := by
    apply b.reg <;> revert i <;> decide
  have right' : At base (port true) u r := by
    constructor
    · rw [eq _ (by decide)];exact pair.b.prev
    rw [eq _ (by decide)];exact pair.b.cur
  have c : Context u := ⟨(eq _ (by decide)).trans ctx.nil,(eq _ (by decide)).trans ctx.lt⟩
  obtain ⟨v,_,two,d⟩ := fire_runs (d:=true) src b.data right' (p:=p) (q:=prev)
    (by rw [eq _ (by decide)];exact pt) (by rw [eq _ (by decide)];exact back) pair.y c
  have ev (i : R) (m : i ∈ [0,1,2,3,4,5,6,11,14,15]) : v.reg i = u.reg i := by
    apply d.reg <;> revert i <;> decide
  have lp : At base left v x.2 :=
    ⟨by rw [ev _ (by decide)];exact b.pos.prev,by rw [ev _ (by decide)];exact b.pos.cur⟩
  obtain ⟨w,k,three,e,sv⟩ := paired_runs (p:=p) (l:=l) (r:=r) (prev:=prev) (next:=next)
    src d.data (by rw [ev _ (by decide),eq _ (by decide)];exact pt)
    ((ev _ (by decide)).trans c.nil) lp d.pos pair.x pair.y
  have vc : column k (w.reg 11) x.1 := by
    rw [e.same _ (by decide) (by decide),ev _ (by decide)]
    exact Selection.col_mono (Selection.col_mono b.val d.inc) e.inc
  have wc : column k (w.reg 12) y.1 := by
    rw [e.same _ (by decide) (by decide)]
    exact Selection.col_mono d.val e.inc
  obtain ⟨t,four,out,reg⟩ := push_runs (m:=⟨.point p,x.1,y.1⟩) e.data vc wc e.col sv
  have same (i : R) (m : i ∈ [0,1,2,3,4,5,6,7,8,14,15]) : t.reg i = v.reg i :=
    (reg i (by revert i;decide) (by revert i;decide)).trans (e.same _ (by revert i;decide) (by revert i;decide))
  have all (i : R) (m : i ∈ [0,1,2,3,4,14,15]) : t.reg i = s.reg i :=
    (same i (by revert i;decide)).trans ((ev i (by revert i;decide)).trans (eq i (by revert i;decide)))
  have su := one.size
  have sv := two.size
  have sw := three.size
  refine ⟨t,k,(one.then (two.then (three.then four))).mono (by omega) (by omega),
    out,⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,⟨?_,(all 15 (by decide)).trans ctx.nil,(all 14 (by decide)).trans ctx.lt⟩⟩
  · rw [same _ (by decide),ev _ (by decide)];exact b.pos.prev
  · rw [same _ (by decide),ev _ (by decide)];exact b.pos.cur
  · rw [same _ (by decide)];exact d.pos.prev
  · rw [same _ (by decide)];exact d.pos.cur
  · rw [shoot_all];exact pair.x
  · rw [shoot_all];exact pair.y
  intro i le
  apply all;revert i;decide

end DCH.Unified.Merger.MergerInit.Retain
