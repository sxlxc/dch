module

public import DCH.Incremental.WindowSearchMachine
import Mathlib.Tactic

/-! Decide the initial visibility branch of incremental insertion on its
resident mutable tree. At a shared abscissa compare heights directly.
Between successive columns use a division-free chord-height test. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WindowSearchMachine
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine NeighborPayload
open scoped Classical

def chord : Code := .seq (ops [
  .assignment (.arithmetic .sub 7 5 8),.assignment (.arithmetic .sub 12 4 9),
  .assignment (.arithmetic .mul 8 9 10),.assignment (.arithmetic .sub 13 5 8),
  .assignment (.arithmetic .sub 6 4 9),.assignment (.arithmetic .mul 8 9 11)]) (decideLess 10 11 true)

private theorem chord_exec (s : Mem) (l r p : Point) (span : l.1<r.1)
    (lx : s.reg 4=.scalar l.1) (ly : s.reg 5=.scalar l.2) (rx : s.reg 6=.scalar r.1) (ry : s.reg 7=.scalar r.2)
    (px : s.reg 12=.scalar p.1) (py : s.reg 13=.scalar p.2) :
    ∃ u,chord.exec s=some u ∧ u.reg 2=flag (decide (edgeHeight l r p.1<p.2)) := by
  have criterion : edgeHeight l r p.1<p.2 ↔ (r.2-l.2)*(p.1-l.1)<(p.2-l.2)*(r.1-l.1) := by
    unfold edgeHeight edgeSlope
    rw [←lt_sub_iff_add_lt',div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr span)]
  simp only [criterion]
  simp [chord,ops,decideLess,result,flag,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,
    Arithmetic.eval,Comparison.target,lx,ly,rx,ry,px,py,Store.put]
  split <;> simp_all

def coordinates : Code := ops [.read 14 0 4,.read 14 1 5,.read 3 0 6,.read 3 1 7]
def heightTest : Code := .branch (.equal 14 15) (result true) (.branch (.equal 3 15) (result true)
  (.seq coordinates (.branch (.equal 4 12) (decideLess 5 13 true) chord)))

theorem height_exec (s : Mem) (l r : Option Point) (p : Point) (left : AtOption s.heap (s.reg 14) l)
    (right : AtOption s.heap (s.reg 3) r) (px : s.reg 12=.scalar p.1) (py : s.reg 13=.scalar p.2)
    (zero : s.reg 15=.nil) (lo : ∀ q ∈ l, q.1≤p.1) (hi : ∀ q ∈ r,p.1≤q.1) :
    ∃ u,heightTest.exec s=some u ∧ u.heap=s.heap ∧ u.reg 2=flag (((Fingers.mk l r).bracket p.1).above p) := by
  have done_ := result_exec s true
  cases l with
  | none =>
    change s.reg 14=.nil at left
    exact ⟨s.put 2 (flag true),by simpa [heightTest,Script.exec,Comparison.target,left,zero] using done_,rfl,by cases r <;> rfl⟩
  | some l =>
    obtain ⟨a,xs,lptr,lr,lx,ly⟩ := left
    cases r with
    | none =>
      change s.reg 3=.nil at right
      exact ⟨s.put 2 (flag true),by simpa [heightTest,Script.exec,Comparison.target,lptr,right,zero] using done_,rfl,rfl⟩
    | some r =>
      obtain ⟨b,ys,rptr,rr,rx,ry⟩ := right
      let z := (((s.put 4 (.scalar l.1)).put 5 (.scalar l.2)).put 6 (.scalar r.1)).put 7 (.scalar r.2)
      have coords : coordinates.exec s=some z := by simp [coordinates,ops,Script.exec,Atom.exec,Store.put,lptr,rptr,lr,rr,lx,ly,rx,ry,z]
      have zx : z.reg 4=.scalar l.1 := rfl
      have ex : z.reg 12=.scalar p.1 := px
      by_cases eq : l.1=p.1
      · obtain ev := decideLess_exec z (show z.reg 5=.scalar l.2 from rfl) (show z.reg 13=.scalar p.2 from py) true
        refine ⟨z.put 2 (flag (decide (l.2<p.2))),by simpa [heightTest,Script.exec,Comparison.target,lptr,rptr,zero,coords,zx,ex,eq] using ev,rfl,?_⟩
        by_cases h : l.2<p.2 <;> simp [Store.put,Fingers.bracket,Bracket.above,eq,h]
      · have span := (lt_of_le_of_ne (lo l rfl) eq).trans_le (hi r rfl)
        obtain ⟨u,ev,bit⟩ := chord_exec z l r p span zx rfl rfl rfl ex py
        have safe : ReadTest chord := by simp [chord,ops,decideLess,result,Merger.Physical.BridgeCode.set,assign,ReadTest,ReadAtom,Scratch]
        exact ⟨u,by simp [heightTest,Script.exec,Comparison.target,lptr,rptr,zero,coords,zx,ex,eq,ev],
          (safe.safe ev).1,by simpa [Fingers.bracket,Bracket.above,eq] using bit⟩

def visible := Routine.seq 0 (pair false) (heightTest.code 0)

theorem visible_runs {read t h S} (rep : MutableQueries.Rep read t h S) (s : Mem) (heap : s.heap=h)
    (p : Point) (ptr : s.reg 0=root t) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u,visible.Runs s u ((pairRate false+heightTest.cost+1)*(t.depth+1)) s.size ∧ u.heap=h ∧
      u.reg 2=flag (decide (p∉upperClosure S)) := by
  obtain ⟨z,run,mem,l,r,px,py,zero,_,_⟩ := pair_runs rep s heap false p ptr x y
  let T := contents read t
  let L := (boundary true (criterion false true p) T).1
  let R := (boundary false (criterion false false p) T).1
  have left := boundary_spec rep.geometry.wf.out.1 true (criterion false true p)
    (fun a _ b _ lt yes => by change decide (key a≤p.1)=true; exact decide_eq_true (lt.le.trans (of_decide_eq_true yes)))
  have right := boundary_spec rep.geometry.wf.out.1 false (criterion false false p)
    (fun a _ b _ lt yes => by change decide (p.1≤key b)=true; exact decide_eq_true ((of_decide_eq_true yes).trans lt.le))
  obtain ⟨u,ev,uh,bit⟩ := height_exec z (L.map Merger.Neighbors.point) (R.map Merger.Neighbors.point) p (mem ▸ l.point) (mem ▸ r.point)
    px py zero (by rintro q hq;obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hq;exact of_decide_eq_true (left.1 v hv).2)
    (by rintro q hq;obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hq;exact of_decide_eq_true (right.1 v hv).2)
  have exact_ : ((Fingers.mk (L.map Merger.Neighbors.point) (R.map Merger.Neighbors.point)).bracket p.1).above p=decide (p∉upperClosure S) := by
    change (bracket T p).1.above p=_
    have b := bracket_correct rep.geometry p
    cases e : (bracket T p).1.above p <;> simp_all [T]
  have whole := Routine.seq_runs 0 run (heightTest.sound 0 ev).1
  have sz : z.size=s.size := congrArg (fun h => h.keys.card) (mem.trans heap.symm)
  exact ⟨u,whole.mono (by nlinarith [Nat.zero_le ((heightTest.cost+1)*t.depth)]) (by simp [sz]),uh.trans mem,bit.trans (congrArg flag exact_)⟩

end DCH.Incremental.WindowSearchMachine
