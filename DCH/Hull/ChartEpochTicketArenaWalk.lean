module

public import DCH.Hull.ChartEpochTicketArenaVisit
import Mathlib.Tactic

/-! The loop accounts for both downward visits and returns to right subtrees. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

variable {h k : Rows 6} {n m i : ℕ} {p : Point} {w : Word} {ps qs ys : List Point}

variable {s t : Mem}
def pop : Steps := ops [.read 4 0 0,.read 4 1 4]
def exit : Code := (Assignment.copy 3 5).routine 6
def resume : Code := .branch (.equal 4 2) exit (pop.code 0)
def body : Code := .branch (.equal 0 2) resume node
def walk : Code := .repeatWhile (.equal 5 2) 0 body

theorem stop (s : Mem) (ok : header s) (c : s.reg 0=.nil) (e : s.reg 4=.nil)
    (old : Entries s.heap (s.reg 1) ps) :
    ∃t,walk.Runs s t 6 s.size ∧ Entries t.heap (t.reg 1) ps := by
  let t := s.put 5 (s.reg 3)
  have b0 : (Comparison.equal 5 2).target s=some true := by simp [Comparison.target,ok.1,ok.2.2]
  have b1 : (Comparison.equal 0 2).target s=some true := by simp [Comparison.target,c,ok.1]
  have b2 : (Comparison.equal 4 2).target s=some true := by simp [Comparison.target,e,ok.1]
  have b3 : (Comparison.equal 5 2).target t=some false := by
    simp [Comparison.target,t,Store.put,ok.1,ok.2.1]
  have last : walk.Runs t t 1 t.size := Routine.while_done b3
  have set_ : exit.Runs s t 1 s.size := Assignment.runs (a:=.copy 3 5) (s:=s) rfl
  have one := Routine.branch_runs (Q:=pop.code 0) b2 set_
  have two := Routine.branch_runs (Q:=node) b1 one
  have all_ := Routine.while_step b0 two last
  exact ⟨t,all_.mono le_rfl (by simp [show t.size=s.size from rfl]),old⟩

theorem pop_runs (s : Mem) (ok : header s) {i : ℕ} {v : Row} (c : s.reg 0=.nil)
    (e : s.reg 4=.ptr i) (read : s.heap.lookup i=some v)
    (item : Guide s.heap (v 0) ps n) (tail : Later s.heap (v 1) qs m)
    (out : Entries s.heap (s.reg 1) ys) :
    ∃t,body.Runs s t 36 s.size ∧ Active t (qs++ps++ys) (2*n+m) := by
  let t := (s.put 0 (v 0)).put 4 (v 1)
  have b1 : (Comparison.equal 0 2).target s=some true := by simp [Comparison.target,c,ok.1]
  have b2 : (Comparison.equal 4 2).target s=some false := by simp [Comparison.target,e,ok.1]
  have exec : pop.exec s=some t := by
    simp [pop,ops,Script.exec,Atom.exec,t,Store.put,e,read]
  have go := Routine.branch_runs (Q:=node) b1
    (Routine.branch_runs (P:=exit) b2 (pop.sound 0 exec).1)
  exact ⟨t,go.mono (by decide) (by simp),ok,ps,qs,ys,n,m,item,tail,out,rfl,rfl⟩

theorem proceed (ok : header s) (go : body.Runs s t 36 (s.size+2))
    (back : ∃u,walk.Runs t u (38*n+6) (t.size+2*n) ∧ Entries u.heap (u.reg 1) ps) :
    ∃u,walk.Runs s u (38*(n+1)+6) (s.size+2*(n+1)) ∧ Entries u.heap (u.reg 1) ps := by
  have b0 : (Comparison.equal 5 2).target s=some true := by simp [Comparison.target,ok.1,ok.2.2]
  obtain ⟨u,run,last⟩ := back
  have le := go.output_size
  exact ⟨u,(Routine.while_step b0 go run).mono (by omega) (by omega),last⟩

theorem walk_runs (ok : Active s ps n) :
    ∃t,walk.Runs s t (38*n+6) (s.size+2*n) ∧ Entries t.heap (t.reg 1) ps := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain ⟨hdr,l,r,p,b,k,cur,pend,out,rfl,cost⟩ := ok
    generalize root_ : s.reg 0=w at cur
    cases cur with
    | nil =>
      generalize link : s.reg 4=head at pend
      cases pend with
      | nil => simpa [cost] using stop s hdr root_ link out
      | @cons i v xs ys n' m rd it tl =>
        obtain ⟨t,go,next⟩ := pop_runs s hdr root_ link rd it tl out
        rw [List.append_nil] at ih ⊢
        have cont := ih _ (show 2*n'+m<n by omega) next
        rw [show n=2*n'+m+1 by omega]
        exact proceed hdr (go.mono le_rfl (by omega)) cont
    | @node i a row v point xs ys nl nr rd ptr pay x y left right =>
      obtain ⟨t,go,next⟩ := node_runs s hdr root_ rd ptr pay x y left right pend out
      have test : (Comparison.equal 0 2).target s=some false := by simp [Comparison.target,root_,hdr.1]
      have branch := Routine.branch_runs (P:=resume) test go
      have cont := ih _ (show 2*nl+(k+2*nr+1)<n by omega) next
      rw [show n=2*nl+(k+2*nr+1)+1 by omega]
      exact proceed hdr (branch.mono le_rfl (by omega)) cont

def setup : Steps := ops [.assignment (.clear 2),.assignment (.constant 1 3),
  .assignment (.clear 4),.assignment (.clear 5)]
def collect : Code := .seq 0 (setup.code 0) walk

theorem collect_runs (s : Mem) (tree : Guide s.heap (s.reg 0) ps n)
    (roster : Entries s.heap (s.reg 1) qs) :
    ∃t,collect.Runs s t (76*n+15) (s.size+4*n) ∧ Entries t.heap (t.reg 1) (ps++qs) := by
  let u := (((s.put 2 .nil).put 3 (.scalar 1)).put 4 .nil).put 5 .nil
  have active : Active u (ps++qs) (2*n+0) :=
    ⟨⟨rfl,rfl,rfl⟩,ps,[],qs,n,0,tree,.nil,roster,List.nil_append _ ▸ rfl,rfl⟩
  obtain ⟨t,run,final_⟩ := walk_runs active
  have pre : (setup.code 0).Runs s u 8 s.size := (setup.sound 0 (s:=s) rfl).1
  have eq : u.size=s.size := rfl
  exact ⟨t,(Routine.seq_runs 0 pre run).mono (by omega) (by omega),final_⟩

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
