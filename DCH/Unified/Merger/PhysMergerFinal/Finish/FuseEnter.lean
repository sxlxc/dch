module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFullPath
import Mathlib.Tactic

/-! Begin at the first full marked run or a clear vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


def enter : Micro := .seq start (.seq (.read 0 7 9) (.ifEq 9 8 (.write 0 7 4) (.read 0 3 0)))

def leave : Micro := .seq (.write 0 7 4) rewind

def retire (d : Bool) : Code :=
  .seq 8 (enter.toRoutine 8) (.seq 8 (sweep d) (leave.toRoutine 8))

private theorem started (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr)
    (tag : s.reg 2 = .ptr root) (lk : s.heap.lookup l.addr = some row)
    (clear : row 7 = .nil) :
    ∃ u, (enter.toRoutine 8).Runs s u 12 s.size ∧ Safe root r u ∧
      u.reg 3 = .ptr l.addr ∧ u.reg 0 = .ptr l.addr ∧ u.heap = deep s.heap l := by
  let t := (((s.put 3 (.ptr l.addr)).put 4 (.scalar 1)).put 8 .nil).put 9 .nil
  let u : Mem := ⟨t.reg,deep s.heap l⟩
  have body : enter.exec s = some u := by
    simp +decide [enter,start,Step.seqList,Step.exec,Store.put,lo,lk,clear,u,t,deep,updField]
  exact ⟨u,(Step.sound _ _ body).1.mono (by decide) le_rfl,⟨hi,tag,rfl,rfl⟩,rfl,lo,rfl⟩

private theorem preceding (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr)
    (tag : s.reg 2 = .ptr root) (lk : s.heap.lookup l.addr = some row)
    (mark : row 7 = .ptr i) (back : row 3 = .ptr v.addr) :
    ∃ u, (enter.toRoutine 8).Runs s u 12 s.size ∧ Safe root r u ∧
      u.reg 3 = .ptr l.addr ∧ u.reg 0 = .ptr v.addr ∧ u.heap = s.heap := by
  let u := ((((s.put 3 (.ptr l.addr)).put 4 (.scalar 1)).put 8 .nil).put 9 (.ptr i)).put 0 (.ptr v.addr)
  have body : enter.exec s = some u := by
    simp +decide [enter,start,Step.seqList,Step.exec,Store.put,lo,lk,mark,back,u]
  exact ⟨u,(Step.sound _ _ body).1.mono (by decide) le_rfl,⟨hi,tag,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem first_has_prev (a : State x root h)
    (lane : x.lane d = pre ++ l::tail) (mark : l.shortcut = some i) : pre ≠ [] := by
  intro nil
  subst pre
  rw [List.nil_append] at lane
  have m : l ∈ x.lane d := by simp [lane]
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (a.marks d _ m i mark)
  obtain ⟨p,q,br,_⟩ := a.guards d c mc
  obtain ⟨τ,order,run⟩ := br.run.exists
  have early := ((run l m).mp mark).1
  have mp := br.left
  rw [lane] at mp order
  rcases List.mem_cons.mp mp with rfl|hit
  · exact early.ne rfl
  exact early.not_ge ((List.pairwise_cons.mp order).1 _ hit).le

theorem enter_path (a : State x root h)
    (links : Links h root d (x.cuts d)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ (l::vs) ++ tail)
    (stop : (l::vs).getLast? = some r) (west : Apart (l::vs) pre) (east : Apart (l::vs) tail)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ u p f del keep n,
      (enter.toRoutine 8).Runs s u 12 s.size ∧ Safe root r u ∧
      u.reg 3 = .ptr l.addr ∧ u.reg 0 = .ptr p.addr ∧
      Path root d r u.heap p f n ∧ n ≤ (visibleInside (l::vs)).length + del.length ∧
      Frame x h root d (l::vs) del keep (deep f r) := by
  have fr := Frame.init a links mask
  have pos : x.lane d = pre ++ l::(vs++tail) := by simp [lane]
  have ml : l ∈ x.lane d := by simp [pos]
  obtain ⟨row,read,_,_,before_,color⟩ := line a pos
  cases hit : l.shortcut with
  | none =>
    have free : ¬Deep x l.addr := by
      intro deep_
      obtain ⟨_,_,_,_,_,_,no,_⟩ := triples a ml deep_
      exact no hit
    have lk := (fr.exposed ml free (by simp)).trans read
    obtain ⟨u,run,ok,left,cursor,heap⟩ := started lo hi tag lk (by rw [color,hit];rfl)
    have init := fr.extend ml hit
    rw [List.nil_append,←heap] at init
    cases vs with
    | nil =>
      have eq_lr : l = r := Option.some.inj stop
      subst r
      have eq : deep u.heap l = u.heap := by
        rw [heap]
        cases seen : s.heap.lookup l.addr <;> simp [deep,updField,seen,Function.update_idem]
      exact ⟨u,l,u.heap,[],_,0,run,ok,left,cursor,.done _,Nat.zero_le _,by rw [eq];exact init⟩
    | cons v vs =>
      have edge : Boundary l v := fun _ _ => by simp [hit]
      have off : Apart (v::vs) tail := fun w mw => east w (List.mem_cons_of_mem _ mw)
      have last : (v::vs).getLast? = some r := by simpa using stop
      obtain ⟨f,del,keep,path,done⟩ := full_path init pos last off edge
        (by intro q m;exact List.mem_append_right _ m) le_rfl
      exact ⟨u,l,f,del,keep,_,run,ok,left,cursor,path,by simp [visibleInside,hit],done⟩
  | some i =>
    have ne := first_has_prev a pos hit
    obtain ⟨init,p,eq⟩ : ∃ init p, pre = init ++ [p] :=
      ⟨pre.dropLast,pre.getLast ne,(List.dropLast_append_getLast ne).symm⟩
    have edge : Boundary p l := fun j hj => west l List.mem_cons_self j hj _ (by simp [eq])
    have loc : x.lane d = init ++ p::((l::vs)++tail) := by simp [lane,eq]
    have free := first_clear a (l:=p) (v:=l) (tail:=vs++tail) loc edge
    have lk := (fr.exposed ml free (by simp)).trans read
    have prev : row 3 = .ptr p.addr := by rw [before_,eq,List.map_append,List.getLast?_append];rfl
    obtain ⟨u,run,ok,left,cursor,heap⟩ := preceding lo hi tag lk
      (i:=i) (by rw [color,hit];rfl) prev
    obtain ⟨f,del,keep,path,done⟩ := full_path fr loc stop east edge (List.nil_subset _) le_rfl
    rw [←heap] at path
    exact ⟨u,p,f,del,keep,_,run,ok,left,cursor,path,le_rfl,done⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
