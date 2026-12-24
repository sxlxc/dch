module

public import DCH.Incremental.RemoveMachine
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Predecessor and successor searches on the mutable upper-chain tree.
Each iteration evaluates one vertex, retains its payload handle if it
passes, and follows one of the two ordinary child pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.BoundaryMachine
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev Tree := Columns.TreeMachine.Tree

def flag (b : Bool) : Word := if b then .scalar 1 else .nil

def pick (last : Bool) (test : Word → Bool) : Tree → Option Word
  | .nil => none
  | .node _ l v r =>
    let hit := test v.data
    let sub := if hit==last then pick last test r else pick last test l
    if hit then sub.or (some v.data) else sub

theorem pick_spec (last : Bool) (read : Word → Neighbors) (test : Neighbors → Bool) (t : Tree) :
    (pick last (test ∘ read) t).map read=(boundary last test (contents read t)).1 := by
  induction t with
  | nil => rfl
  | node c l v r il ir =>
    change _=(boundary last test (.node c (contents read l) (read v.data) (contents read r))).1
    cases last <;> cases hit : test (read v.data) <;>
      simp [pick,boundary,hit,←il,←ir,Option.getD_map]

def Args (s : Mem) (env : Fin 16 → Word) := ∀ j : Fin 16,12≤j.val → s.reg j=env j

theorem Args.put {s : Mem} {env : Fin 16 → Word} (ok : Args s env) {d : Fin 16}
    (lo : d.val<12) (w : Word) : Args (s.put d w) env := by
  intro j hi
  exact (Function.update_of_ne (show j≠d by intro e;subst j;omega) ..).trans (ok j hi)

structure Test (cmd : Code) (h : Heap 4) (env : Fin 16 → Word) (valid : Word → Prop) (pred : Word → Bool) : Prop where
  eval : ∀ (s : Mem) (w : Word), s.heap=h → Args s env → s.reg 1=w → valid w →
    ∃ b,cmd.exec s=some b ∧ b.heap=h ∧ b.reg 0=s.reg 0 ∧ b.reg 1=w ∧ b.reg 2=flag (pred w) ∧
      b.reg 3=s.reg 3 ∧ Args b env

def follow (right : Bool) : Code := load 0 (if right then 3 else 2) 0
def route (last : Bool) : Code := .branch (.equal 2 15) (follow (!last)) (.seq (assign (.copy 1 3)) (follow last))
def visit (last : Bool) (cmd : Code) : Code := .seq (load 0 1 1) (.seq cmd (.seq (route last) (mark 0)))
def loop (last : Bool) (cmd : Code) : Routine 16 4 := .repeatWhile active 0 ((visit last cmd).code 0)
def beginSearch : Code := .seq (assign (.clear 3)) (mark 0)
def search (last : Bool) (cmd : Code) : Routine 16 4 := .seq 0 (beginSearch.code 0) (loop last cmd)

private theorem args_mark {s : Mem} {env} (ok : Args s env) (w : Word) : Args (marked s w) env :=
  (ok.put (d:=11) (by decide) _).put (d:=10) (by decide) _

private theorem route_exec {last hit : Bool} {h : Heap 4} {env} {s : Mem} {l r : Tree} {v : Entry} {c}
    (mem : s.heap=h) (args : Args s env) (zero : env 15=.nil) (ptr : s.reg 0=.ptr v.addr)
    (rd : h.lookup v.addr=some (record c l v r)) (word : s.reg 1=v.data) (bit : s.reg 2=flag hit) :
    let child := if hit==last then r else l
    let best := if hit then v.data else s.reg 3
    ∃ b,(route last).exec s=some b ∧ b.heap=h ∧ b.reg 0=root child ∧ b.reg 3=best ∧ Args b env := by
  dsimp only
  have nil_ := (args 15 (by decide)).trans zero
  cases last <;> cases hit <;> first
    | exact ⟨s.put 0 _,by simp [route,flag,follow,load,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        nil_,ptr,bit,mem,rd,record,IntervalTree.BTree.Addressed.DirectoryMachine.row,root],mem,rfl,rfl,args.put (by decide) _⟩
    | exact ⟨(s.put 3 v.data).put 0 _,by simp [route,flag,follow,load,assign,Script.exec,Atom.exec,Assignment.eval,
        Comparison.target,nil_,ptr,bit,mem,rd,word,record,IntervalTree.BTree.Addressed.DirectoryMachine.row,Store.put,root],
        mem,rfl,rfl,(args.put (d:=3) (by decide) _).put (by decide) _⟩

def visits (last : Bool) (pred : Word→Bool) : Tree→ℕ
  | .nil => 0
  | .node _ l v r => (if pred v.data==last then visits last pred r else visits last pred l)+1

theorem visits_depth (last : Bool) (pred : Word→Bool) (t : Tree) : visits last pred t≤t.depth := by
  induction t with
  | nil => exact le_rfl
  | node c l v r il ir => simp only [visits,depth];split <;> omega

theorem visits_model (last : Bool) (read : Word→Neighbors) (pred : Neighbors→Bool) (t : Tree) :
    visits last (pred ∘ read) t+1=(boundary last pred (contents read t)).2 := by
  induction t with
  | nil => rfl
  | node c l v r il ir =>
    cases last <;> cases e : pred (read v.data) <;> simp [contents,RBNode.map,boundary,visits,e,Function.comp_def] at * <;> assumption

theorem loop_path {cmd : Code} {h env valid pred} (test : Test cmd h env valid pred) (zero : env 15=.nil)
    (last : Bool) (t : Tree) (s : Mem) (heap : s.heap=h) (args : Args s env) (tree : Stored h t)
    (ok : t.All (fun v => valid v.data)) (ptr : s.reg 0=root t)
    (go : active.target s=some (decide (s.reg 0≠.nil))) :
    ∃ u,(loop last cmd).Runs s u (((visit last cmd).cost+2)*visits last pred t+1) s.size ∧
      u.heap=h ∧ u.reg 3=(pick last pred t).getD (s.reg 3) ∧ Args u env := by
  induction t generalizing s with
  | nil => exact ⟨s,Routine.while_done (by simpa [ptr,root] using go),heap,rfl,args⟩
  | node c l v r il ir =>
    obtain ⟨rd,hl,hr⟩ := stored_node (dir:=false) |>.mp tree
    change h.lookup v.addr=some (record c l v r) at rd
    let m := s.put 1 v.data
    have input : (load 0 1 1 : Code).exec s=some m := by
      simp [load,Script.exec,Atom.exec,ptr,root,heap,rd,record,IntervalTree.BTree.Addressed.DirectoryMachine.row,m]
    obtain ⟨b,ev,mem,rt,word,bit,best,arg⟩ := test.eval m v.data heap (args.put (by decide) _) rfl ok.1
    let next := if pred v.data==last then r else l
    obtain ⟨d,step,dh,dptr,dbest,dargs⟩ := route_exec (last:=last) mem arg zero (rt.trans ptr) rd word bit
    let n := marked d (d.reg 0)
    have nroot : n.reg 0=root next := dptr
    have full : (visit last cmd).exec s=some n := by
      rw [visit,Script.exec,input,Option.bind_some,Script.exec,ev,Option.bind_some,Script.exec,step,Option.bind_some,mark_exec d 0 (by decide)]
    have recurse : ∃ u,(loop last cmd).Runs n u (((visit last cmd).cost+2)*visits last pred next+1) n.size ∧
        u.heap=h ∧ u.reg 3=(pick last pred next).getD (n.reg 3) ∧ Args u env := by
      dsimp only [next] at nroot ⊢
      by_cases e : (pred v.data==last)=true <;> simp only [e,reduceIte] at nroot ⊢ <;> first
        | exact ir n dh (args_mark dargs _) hr ok.2.2 nroot (active_marked d _)
        | exact il n dh (args_mark dargs _) hl ok.2.1 nroot (active_marked d _)
    obtain ⟨u,walk,uh,result,args'⟩ := recurse
    obtain ⟨one,size⟩ := (visit last cmd).sound 0 full
    have whole := Routine.while_step (by simpa [ptr,root] using go) one walk
    refine ⟨u,whole.mono ?_ (by simp [size]),uh,?_,args'⟩
    · have sm : visits last pred (.node c l v r)=visits last pred next+1 := by unfold next;split <;> simp_all [visits]
      rw [sm,Nat.mul_succ];omega
    · rw [result]
      have accum : n.reg 3=if pred v.data then v.data else s.reg 3 := dbest.trans (by rw [best];rfl)
      rw [accum]
      cases last <;> cases e : pred v.data <;> simp [pick,next,e]

theorem loop_runs {cmd : Code} {h env valid pred} (test : Test cmd h env valid pred) (zero : env 15=.nil)
    (last : Bool) (t : Tree) (s : Mem) (heap : s.heap=h) (args : Args s env) (tree : Stored h t)
    (ok : t.All (fun v => valid v.data)) (ptr : s.reg 0=root t)
    (go : active.target s=some (decide (s.reg 0≠.nil))) :
    ∃ u,(loop last cmd).Runs s u (((visit last cmd).cost+2)*t.depth+1) s.size ∧
      u.heap=h ∧ u.reg 3=(pick last pred t).getD (s.reg 3) ∧ Args u env := by
  obtain ⟨u,run,out⟩ := loop_path test zero last t s heap args tree ok ptr go
  exact ⟨u,run.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (visits_depth last pred t)) _) le_rfl,out⟩

theorem search_path {cmd : Code} {h env valid pred} (test : Test cmd h env valid pred) (zero : env 15=.nil)
    (last : Bool) (t : Tree) (s : Mem) (heap : s.heap=h) (args : Args s env) (tree : Stored h t)
    (ok : t.All (fun v => valid v.data)) (ptr : s.reg 0=root t) :
    ∃ u,(search last cmd).Runs s u (beginSearch.cost+1+(((visit last cmd).cost+2)*visits last pred t+1)) s.size ∧
      u.heap=h ∧ u.reg 3=(pick last pred t).getD .nil ∧ Args u env := by
  let a := s.put 3 .nil
  let b := marked a (a.reg 0)
  have ev : beginSearch.exec s=some b := by
    rw [beginSearch,Script.exec,show (assign (.clear 3) : Code).exec s=some a from rfl,Option.bind_some,
      mark_exec a 0 (by decide)]
  obtain ⟨u,run,mem,ret,arg⟩ := loop_path test zero last t b heap (args_mark (args.put (by decide) _) _) tree ok ptr (active_marked a _)
  exact ⟨u,(Routine.seq_runs 0 (beginSearch.sound 0 ev).1 run).mono le_rfl (max_self _).le,mem,ret,arg⟩

theorem search_runs {cmd : Code} {h env valid pred} (test : Test cmd h env valid pred) (zero : env 15=.nil)
    (last : Bool) (t : Tree) (s : Mem) (heap : s.heap=h) (args : Args s env) (tree : Stored h t)
    (ok : t.All (fun v => valid v.data)) (ptr : s.reg 0=root t) :
    ∃ u,(search last cmd).Runs s u (beginSearch.cost+1+(((visit last cmd).cost+2)*t.depth+1)) s.size ∧
      u.heap=h ∧ u.reg 3=(pick last pred t).getD .nil ∧ Args u env := by
  obtain ⟨u,run,out⟩ := search_path test zero last t s heap args tree ok ptr
  have cap := Nat.mul_le_mul_left ((visit last cmd).cost+2) (visits_depth last pred t)
  exact ⟨u,run.mono (by omega) le_rfl,out⟩


end DCH.Incremental.BoundaryMachine
