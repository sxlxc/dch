module
public import DCH.Unified.Merger.DisjointCoreCreate.FindPush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge MergerInit
namespace Find

def fetch : Micro := .seqList [.read 6 3 4,.read 7 3 5,.read 4 2 0,.read 5 2 1,
  .read 6 2 2,.read 7 2 3]

variable {x : Data} {s : Mem} {a u v b : Loc} {d e : Bool}

theorem fetch_runs (ls : ∀ b, Lane x s.heap b) (at_ : At s u b)
    (l : Consecutive (x.lane d) a u) (r : Consecutive (x.lane e) v b) :
    ∃ t, (fetch.toRoutine 8).Runs s t 11 s.size ∧ t.heap = s.heap ∧ At t u b ∧
      t.reg 4 = .ptr a.addr ∧ t.reg 5 = .ptr v.addr ∧
      Quad t (a.point,u.point) (v.point,b.point) := by
  obtain ⟨_,h,i⟩ := (Back.link (ls d) l).2
  obtain ⟨_,k,j⟩ := (Back.link (ls e) r).2
  obtain ⟨A,_,ha,ca,_⟩ := read ls (inAll l.mem.1)
  obtain ⟨U,ru,hu,cu,_⟩ := read ls (inAll l.mem.2)
  obtain ⟨V,_,hv,cv,_⟩ := read ls (inAll r.mem.1)
  obtain ⟨B,rb,hb,cb,_⟩ := read ls (inAll r.mem.2)
  rw [h,Option.some.injEq] at hu;subst ru
  rw [k,Option.some.injEq] at hb;subst rb
  let y := (((((s.put 4 (.ptr a.addr)).put 5 (.ptr v.addr)).put 0 (.ptr a.cache)).put
    1 (.ptr v.cache)).put 2 (.ptr u.cache)).put 3 (.ptr b.cache)
  have ev : fetch.exec s = some y := by
    simp +decide [fetch,Step.seqList,Step.exec,y,Store.put,at_.first,at_.second,h,k,i,j,ha,ca,cu,hv,cv,cb]
  exact ⟨y,(Step.sound _ _ ev).1,rfl,⟨at_.first,at_.second,at_.nil,at_.more,at_.pos,at_.neg⟩,
    rfl,rfl,A,U,V,B⟩

def turns := seq (orient 1 3 0 10) (seq (orient 1 3 2 11)
  (seq (orient 0 2 1 12) (seq (orient 0 2 3 13) (compareX 0 1 9))))

theorem turns_runs (quad : Quad s (a.point,u.point) (v.point,b.point)) (at_ : At s u b) :
    ∃ t, Run turns s t (4*predClock polyOrient+predClock polyCmpX+103) s.size ∧
      t.heap = s.heap ∧ t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧ t.reg 6 = s.reg 6 ∧
      t.reg 7 = s.reg 7 ∧ t.reg 8 = s.reg 8 ∧ t.reg 9 = value (cmp a.point v.point) ∧
      Results t (a.point,u.point) (v.point,b.point) := by
  let m := s.put 10 (value (MergerInit.turn v.point b.point a.point))
  let n := m.put 11 (value (MergerInit.turn v.point b.point u.point))
  let p := n.put 12 (value (MergerInit.turn a.point u.point v.point))
  let q := p.put 13 (value (MergerInit.turn a.point u.point b.point))
  let t := q.put 9 (value (cmp a.point v.point))
  have one := orient_runs (s:=s) (a:=1) (b:=3) (c:=0) 10 quad.z quad.w quad.x
  have two := orient_runs (s:=m) (a:=1) (b:=3) (c:=2) 11 quad.z quad.w quad.y
  have three := orient_runs (s:=n) (a:=0) (b:=2) (c:=1) 12 quad.x quad.y quad.z
  have four := orient_runs (s:=p) (a:=0) (b:=2) (c:=3) 13 quad.x quad.y quad.w
  have five := compareX_runs (s:=q) (a:=0) (b:=1) 9 quad.x quad.z
  exact ⟨t,(one.then (two.then (three.then (four.then five)))).mono (by omega)
    (max_le le_rfl (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl)))),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,at_.pos,at_.neg,rfl,rfl,rfl,rfl⟩

end Find
end DCH.Unified.Merger.DisjointCoreCreate
