module

public import DCH.Hull.ChartEpochTicketArenaStack
import Mathlib.Tactic

/-! Each visit saves the right subtree, reports the coordinate only when its flag is revived, and descends left. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

variable {h k : Rows 6} {n m i : ℕ} {p : Point} {w : Word} {ps qs ys : List Point}

variable {s t : Mem}
def header (s : Mem) := s.reg 2=.nil ∧ s.reg 3=.scalar 1 ∧ s.reg 5=.nil

def present (s : Mem) (tag : Word) (p : Point) :=
  s.reg 7=.scalar p.1 ∧ s.reg 8=.scalar p.2 ∧ s.reg 9=tag

def offer : Code := .branch (.equal 9 3) (push 7 8 1 1) (.skip 12 6)

def visit : Steps :=
  ops [.read 0 1 10,.read 10 0 7,.read 10 1 8,.read 10 2 9,.read 0 3 6,.read 0 2 0]

def node : Code := .seq 0 (visit.code 0) (.seq 0 (push 6 4 2 4) offer)

theorem offer_runs (s : Mem) (ok : header s) (tag : Word) (key : present s tag p)
    (ps : List Point) (old : Entries s.heap (s.reg 1) ps) :
    ∃t,offer.Runs s t 11 (s.size+1) ∧ header t ∧ t.reg 0=s.reg 0 ∧ t.reg 4=s.reg 4 ∧
      Includes s.heap t.heap ∧ Entries t.heap (t.reg 1) (extra tag p++ps) := by
  by_cases yes : tag=.scalar 1
  · have test : (Comparison.equal 9 3).target s=some true := by
      simp [Comparison.target,key.2.2,yes,ok.2.1]
    have go := Routine.branch_runs (Q:=.skip 12 6) test
      (push_runs s 7 8 1 1 (by decide) (by decide) (by decide))
    let t := added s 7 8 1 1
    have more_ := preserves s 7 8 1 1
    refine ⟨t,go.mono le_rfl (by simp),?_,rfl,rfl,more_,?_⟩
    · exact ok
    simp only [extra,yes,ite_true,List.cons_append,List.nil_append]
    exact ⟨fresh s,rowOf (s.reg 7) (s.reg 8) (s.reg 1),rfl,Finmap.lookup_insert _,
      key.1,key.2.1,appendable old more_⟩
  · have test : (Comparison.equal 9 3).target s=some false := by
      simp [Comparison.target,key.2.2,yes,ok.2.1]
    have go := Routine.branch_runs (P:=push 7 8 1 1) test (Routine.skip_runs s)
    exact ⟨s,go.mono (by decide) (by simp),ok,rfl,rfl,fun _ _ => rfl,
      by simpa only [extra,ite_eq_right yes,List.nil_append] using old⟩

def fetched (s : Mem) (a : ℕ) (r v : Row) :=
  (((((s.put 10 (.ptr a)).put 7 (v 0)).put 8 (v 1)).put 9 (v 2)).put 6 (r 3)).put 0 (r 2)

def Active (s : Mem) (points : List Point) (units : ℕ) : Prop :=
  header s ∧ ∃l r ps n m,Guide s.heap (s.reg 0) l n ∧ Later s.heap (s.reg 4) r m ∧
    Entries s.heap (s.reg 1) ps ∧ points=r++l++ps ∧ units=2*n+m

theorem node_runs (s : Mem) (ok : header s) {i a : ℕ} {r v : Row} {xs : List Point} {l : ℕ}
    (cur : s.reg 0=.ptr i)
    (read : s.heap.lookup i=some r) (ptr : r 1=.ptr a) (payload : s.heap.lookup a=some v)
    (x : v 0=.scalar p.1) (y : v 1=.scalar p.2)
    (left : Guide s.heap (r 2) xs l) (right : Guide s.heap (r 3) ys n)
    (pending : Later s.heap (s.reg 4) qs m) (old : Entries s.heap (s.reg 1) ps) :
    ∃t,node.Runs s t 35 (s.size+2) ∧
      Active t (qs++(ys++xs++extra (v 2) p)++ps) (2*l+(m+2*n+1)) := by
  let u := fetched s a r v
  have rd : visit.exec s=some u := by
    simp [visit,ops,Script.exec,Atom.exec,u,fetched,Store.put,cur,read,ptr,payload]
  let z := added u 6 4 2 4
  have add := push_runs u 6 4 2 4 (by decide) (by decide) (by decide)
  have keep : Includes s.heap z.heap := preserves u 6 4 2 4
  have key : present z (v 2) p := ⟨x,y,rfl⟩
  obtain ⟨t,go,hdr,current,stack,ext,out⟩ := offer_runs z ok _ key ps (appendable old keep)
  have save : Later z.heap (z.reg 4) (qs++ys) (m+2*n+1) :=
    .cons (i:=fresh u) (v:=rowOf (u.reg 6) (u.reg 4) (u.reg 2))
      (Finmap.lookup_insert _) (right.more keep) (pending.more keep)
  have combined := Routine.seq_runs 0 (visit.sound 0 rd).1 (Routine.seq_runs 0 add go)
  have le : z.size≤s.size+1 := add.output_size
  refine ⟨t,combined.mono (by decide) (max_le (by omega)
    (max_le (show s.size+1≤s.size+2 by omega) (by omega))),hdr,xs,qs++ys,extra (v 2) p++ps,l,
    m+2*n+1,?_,?_,out,by simp [List.append_assoc],rfl⟩
  · rw [current];exact (left.more keep).more ext
  rw [stack];exact save.more ext

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
