module
public import DCH.Unified.Merger.TwoPhaseEngine.RaySteps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

def EndTest (x : Data) (sd back : Bool) (d : Line) (start : Loc) (vs : List Loc) (i bit : Word) :=
  (∃ u ∈ vs, IsEnd x sd back u ∧ side d (sample x sd back u) = true ∧
    i = .ptr u.addr ∧ bit = .scalar 1) ∨
  ∃ v, ∃ u ∈ vs, Stops x sd back d v u ∧ (v = start ∨ side d (sample x sd back v) = true) ∧
    i = .ptr u.addr ∧ bit = .nil

/-- The previous sample is either the inside bracket tip, or the last
successful comparison. The stop is a locator address even for a cut. -/
theorem last_test (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd) {start : Loc} {d : Line}
    (eq : ColumnRay.order back (x.lane sd) = pre ++ v :: u :: us)
    (prev : v = start ∨ side d (sample x sd back v) = true) (i bit : Word) :
    let ts := points x sd back (u :: us)
    EndTest x sd back d start (u::us) (lastAt f back (rayLine d) ts (.ptr u.addr) i)
      (exit (rayLine d) ts bit) := by
  induction us generalizing v u pre i bit with
  | nil =>
    cases test : side d (sample x sd back u)
    · have no := test
      unfold side at no
      simp only [points,List.map_cons,lastAt,exit,no,Bool.false_eq_true,ite_false]
      exact .inr ⟨v,u,List.mem_cons_self,⟨⟨_,_,eq⟩,test⟩,prev,rfl,rfl⟩
    have yes := test
    unfold side at yes
    simp only [points,List.map_cons,List.map_nil,lastAt,exit,yes,ite_true]
    exact .inl ⟨u,List.mem_cons_self,⟨pre++[v],by simpa using eq⟩,test,rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨_,rd,_,_,_,nxt⟩ := next_row pin clearRows eq
    cases test : side d (sample x sd back u)
    · have no := test
      unfold side at no
      simp only [points,List.map_cons,lastAt,exit,no,Bool.false_eq_true,ite_false]
      exact .inr ⟨v,u,List.mem_cons_self,⟨⟨_,_,eq⟩,test⟩,prev,rfl,rfl⟩
    have yes := test
    unfold side at yes
    simp only [points,List.map_cons,lastAt,exit,yes,ite_true,field,rd,Option.map_some,
      Option.getD_some,nxt]
    have tail := ih (v:=u) (u:=w) (pre:=pre++[v]) (by simpa using eq) (.inr test) (.ptr u.addr) (.scalar 1)
    rcases tail with ⟨a,ma,rest⟩ | ⟨b,a,ma,rest⟩
    · exact .inl ⟨a,.tail _ ma,rest⟩
    exact .inr ⟨b,a,.tail _ ma,rest⟩

def Selected (x : Data) (sd back : Bool) (u : Loc) (a b : Loc) :=
  (u.shortcut = none ∧ u = (if back then a else b)) ∨
    ∃ k ∈ x.cuts sd, u.shortcut = some k.addr ∧ k.left = a ∧ k.right = b

theorem Directed.impact (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd) (walk : Directed x sd back v u)
    {a b : Loc} (selected : Selected x sd back u a b)
    (inner : u.shortcut = none → v = (if back then b else a)) :
    ∃ rt, Impact f back (.ptr u.addr) .nil a (some b) rt ∧ Oriented x sd a b := by
  have pair := walk.pair
  obtain ⟨pre,us,eq⟩ := walk
  obtain ⟨_,rd,cache,own,ptr,_⟩ := next_row pin clearRows eq
  rcases selected with ⟨clear,out⟩|⟨k,mk,addr,rfl,rfl⟩
  · have mv : v ∈ x.lane sd := (Directed.mem (x:=x) (sd:=sd) (back:=back) (u:=u) ⟨_,_,eq⟩).1
    obtain ⟨_,_,e⟩ := List.append_of_mem mv
    obtain ⟨_,look,_,pay,_⟩ := pin.links _ _ _ e
    rw [clear] at own
    have near := inner clear
    refine ⟨none,.edge rd cache own ptr look pay ?_,.inl ?_⟩
    · cases back <;> simp [near,out]
    cases back <;> simpa [near,out] using pair
  obtain ⟨_,_,_,_,_,_,lk,l,r,_⟩ := pin.pins _ _ mk
  rw [addr] at own
  exact ⟨_,.cut k rd own lk l r,.inr ⟨_,mk,rfl,rfl⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
