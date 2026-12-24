module
public import DCH.Unified.Merger.ColumnRay.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp SymbolicApply
inductive Cover (f : Rows) (v : Window) : Loc → Loc → Prop
  | plain {l r : Record} (left : f.lookup v.l.addr = some l)
      (right : f.lookup v.r.addr = some r) (none : l 7 = .nil)
      (a : l 2 = .ptr v.l.cache) (b : r 2 = .ptr v.r.cache) : Cover f v v.l v.r
  | cut {l : Record} {c : Cut} {p q : Word} (left : f.lookup v.l.addr = some l)
      (owner : l 7 = .ptr c.addr) (row : f.lookup c.addr = some (cutRow c p q)) :
      Cover f v c.left c.right

def loadRoof : Splitter.Micro := .seqList [
  .copy 0 25, .copy 24 2, .clear 23, .read 31 payloadField 3, .read 3 7 4,
  .ifEq 4 23 (.seqList [.read 3 2 0,.read 28 payloadField 5,.read 5 2 1])
    (.seqList [.read 4 0 0,.read 4 1 1])]
def aboveCode := Shadow.check polyOrient ![0,1,2] false
def aboveBit (a b w : Loc) :=
  Shadow.accepts false (decidePred polyOrient ![a.point,b.point,w.point])
def roofTest : Splitter.Code := .seq 23 (loadRoof.toRoutine 23) (checkCode aboveCode)

variable {s : Splitter.Mem} {v : Window} {d : Block} {a b w : Loc}
  {p q : ℕ} {o f : Rows}

theorem loadRoof_runs {i j : ℕ} {ri rj : Record}
    (pi : s.reg 31 = .ptr i) (pj : s.reg 28 = .ptr j) (pc : s.reg 24 = .ptr w.cache)
    (li : s.heap.lookup i = some ri) (lj : s.heap.lookup j = some rj)
    (l : ri payloadField = .ptr v.l.addr) (r : rj payloadField = .ptr v.r.addr)
    (heap : s.heap = o ∪ f) (dis : o.Disjoint f)
    (cover : Cover f v a b) :
    ∃ t, (loadRoof.toRoutine 23).Runs s t 16 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr a.cache ∧ t.reg 1 = .ptr b.cache ∧ t.reg 2 = .ptr w.cache ∧
      t.reg 25 = s.reg 0 ∧ t.reg 29 = s.reg 29 ∧ t.reg 30 = s.reg 30 := by
  have inc := included heap dis
  cases cover with
  | plain left right none ca cb =>
    have ex : ∃ t, loadRoof.exec s = some t ∧ t.heap = s.heap ∧
        t.reg 0 = .ptr v.l.cache ∧ t.reg 1 = .ptr v.r.cache ∧ t.reg 2 = .ptr w.cache ∧
        t.reg 25 = s.reg 0 ∧ t.reg 29 = s.reg 29 ∧ t.reg 30 = s.reg 30 := by
      simp +decide [loadRoof,Step.seqList,Step.exec,Store.put,pi,pj,pc,
        li,lj,l,r,inc _ _ left,inc _ _ right,none,ca,cb]
    obtain ⟨t,ex,out⟩ := ex
    exact ⟨_,(Step.sound _ _ ex).1,out⟩
  | @cut row c u z left owner data =>
    have ca : cutRow c u z 0 = .ptr c.left.cache := rfl
    have cb : cutRow c u z 1 = .ptr c.right.cache := rfl
    have ex : ∃ t, loadRoof.exec s = some t ∧ t.heap = s.heap ∧
        t.reg 0 = .ptr c.left.cache ∧ t.reg 1 = .ptr c.right.cache ∧ t.reg 2 = .ptr w.cache ∧
        t.reg 25 = s.reg 0 ∧ t.reg 29 = s.reg 29 ∧ t.reg 30 = s.reg 30 := by
      simp +decide [loadRoof,Step.seqList,Step.exec,Store.put,pi,pc,
        li,l,inc _ _ left,owner,inc _ _ data,ca,cb]
    obtain ⟨t,ex,out⟩ := ex
    exact ⟨_,(Step.sound _ _ ex).1,out⟩

theorem roofRead_runs {i j : ℕ} {ri rj : Record}
    (pi : s.reg 31 = .ptr i) (pj : s.reg 28 = .ptr j) (pc : s.reg 24 = .ptr w.cache)
    (li : s.heap.lookup i = some ri) (lj : s.heap.lookup j = some rj)
    (lft : ri payloadField = .ptr v.l.addr) (rgt : rj payloadField = .ptr v.r.addr)
    (heap : s.heap = o ∪ f) (dis : o.Disjoint f)
    (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point) (wc : Shadow.Cache f w) :
    ∃ t, roofTest.Runs s t (17+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      t.reg 14 = Shadow.bit (aboveBit a b w) ∧ t.reg 25 = s.reg 0 ∧
      t.reg 29 = s.reg 29 ∧ t.reg 30 = s.reg 30 := by
  obtain ⟨u,run,hu,ca,cb,cw,root,l,r⟩ := loadRoof_runs pi pj pc li lj lft rgt heap dis cover
  have inc := included (hu.trans heap) dis
  obtain ⟨ra,la,fa⟩ := ta
  obtain ⟨rb,lb,fb⟩ := tb
  have args : Shadow.Loaded ![0,1,2] (base16 u) ![a.point,b.point,w.point] := by
    intro i;fin_cases i
    · exact ⟨_,_,ca,inc _ _ la,fa⟩
    · exact ⟨_,_,cb,inc _ _ lb,fb⟩
    exact Shadow.has_cache (v:=w) (i:=2) cw (inc _ _ wc)
  obtain ⟨t,go,ht,out,k⟩ := check_runs (s:=u) (Shadow.check_exec polyOrient args false)
  refine ⟨_,(Routine.seq_runs 23 run go).mono le_rfl (by simp [Store.size,hu]),ht.trans hu,out,?_⟩
  exact ⟨(k _ (by decide)).trans root,(k _ (by decide)).trans l,(k _ (by decide)).trans r⟩

theorem roofTest_runs (pos : Positioned s d p w) (lay : Layout d v)
    (m : Tree24Model p d.all q o) (heap : s.heap = o ∪ f) (dis : o.Disjoint f)
    (cover : Cover f v a b) (ta : TaggedPointRow f a.cache a.point)
    (tb : TaggedPointRow f b.cache b.point) (wc : Shadow.Cache f w) :
    ∃ t, roofTest.Runs s t (17+aboveCode.cost) s.size ∧ t.heap = s.heap ∧
      t.reg 14 = Shadow.bit (aboveBit a b w) ∧ ColumnTree (t.reg 25) (t.reg 29) (t.reg 30) v.all q o := by
  obtain ⟨i,j,li,lj,_,_,pa,pb⟩ := links m heap
  obtain ⟨t,run,ht,out,root,l,r⟩ := roofRead_runs pos.a pos.b pos.cache li lj
    (pa.trans lay.leftPay) (pb.trans lay.rightPay) heap dis cover ta tb wc
  refine ⟨_,run,ht,out,?_⟩
  rw [root,l,r,pos.root,pos.l,pos.r]
  have all : entries d.all = columns v.all := by
    rw [Block.all,show entries (d.left ++ d.right) = entries d.left ++ entries d.right from
      List.map_append,lay.parts.1,lay.parts.2.1];simp [columns,Window.all]
  have tree := Model.toRep (root:=.ptr p) (.inr ⟨_,rfl,m⟩)
  rw [all] at tree
  have first : endWord false d.all = endWord false d.left := by
    rw [Block.all,Block.left];cases d.pre <;> rfl
  have last : endWord true d.all = endWord true d.right := by
    rw [Block.all,endWord,List.map_append,List.getLast?_append_of_ne_nil _ (by simp [Block.right])]
    rfl
  rwa [first,last] at tree

end DCH.Unified.Merger.ColumnRay
