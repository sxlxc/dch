module

public import DCH.Unified.Merger.MergerReplaceCycle.Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

open CertRefine.Release (Thread ids)

def Cells (h : Rows 10) (k : Cell → ℕ) (xs : List Cell) :=
  ∀ x ∈ xs, (∃ r, h.lookup x.addr = some r ∧ r 0 = .ptr x.base) ∧
    ∃ v z, h.lookup (k x) = some v ∧ v 0 = .scalar z

/-- The scan uses address equality on the caller's injective base map. -/
structure Source (h : Rows 10) (root : ℕ) (side : Bool) (key addr len : ℕ)
    (is : List ℕ) : Prop where
  free : root ∉ is
  path : ∃ xs k x r, h.lookup root = some r ∧ r (Seed.field side) = head xs ∧
    Thread h k xs ∧ Cells h k xs ∧ is = ids k xs ∧ is.Nodup ∧ xs.length = len ∧
    x ∈ xs ∧ x.base = key ∧ x.addr = addr ∧ ∀ y ∈ xs, y.base = key → y = x

structure Found (h : Rows 10) (root : ℕ) (side : Bool) (key addr : ℕ)
    (is : List ℕ) (a : Cut) : Prop where
  stored : a.Stored h
  victim : a.victim = addr
  base : a.old 0 = .ptr key
  tagged : ∃ r x, h.lookup a.cache = some r ∧ r 0 = .scalar x
  slot : a.field = if a.parent = root then Seed.field side else 1
  parent : a.parent = root ∨ a.parent ∈ is
  shell : a.victim ∈ is
  cache : a.cache ∈ is

def move : Step 16 10 := .seqList [.copy 11 10,.read 10 1 11,.read 11 0 4]
def loop : CertRefine.Program := repeatWhileNeq 4 2 8 (move.toRoutine 8)
def start (side : Bool) : Step 16 10 :=
  .seqList [.copy 3 10,.read 3 (Seed.field side) 11,.read 11 0 4]
def find (side : Bool) : CertRefine.Program := .seq 8 ((start side).toRoutine 8) loop

def Saved (s t : Mem) :=
  t.heap = s.heap ∧ ∀ j : Fin 16, j ≠ 10 → j ≠ 11 → j ≠ 4 → t.reg j = s.reg j

variable {root key addr len : ℕ} {side : Bool} {is : List ℕ} {s : Mem}

private theorem loop_runs {k : Cell → ℕ} {x : Cell} {xs : List Cell}
    (free : root ∉ is) (sub : ids k xs ⊆ is) (nd : (ids k xs).Nodup)
    (thread : Thread h k xs) (cells : Cells h k xs) (m : x ∈ xs)
    (unique : ∀ y ∈ xs, y.base = x.base → y = x)
    (heap : s.heap = h ∪ f) (target : s.reg 2 = .ptr x.base)
    (ptr : s.reg 11 = head xs) (seen : ∀ y ys, xs = y::ys → s.reg 4 = .ptr y.base)
    {j : ℕ} {v : Row} (prev : s.reg 10 = .ptr j) (rd : h.lookup j = some v)
    (edge : v (if j = root then Seed.field side else 1) = head xs)
    (parent : j = root ∨ j ∈ is) (away : j ∉ ids k xs) :
    ∃ t a, loop.Runs s t (7*xs.length+1) s.size ∧ Saved s t ∧
      Found h root side x.base x.addr is a ∧
      t.reg 10 = .ptr a.parent ∧ t.reg 11 = .ptr a.victim := by
  induction xs generalizing j v s with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨⟨r,l,n,p⟩,live,tail⟩ := thread
    obtain ⟨⟨u,lk,b⟩,tag⟩ := cells y List.mem_cons_self
    obtain rfl := Option.some.inj (l.symm.trans lk)
    have atY := seen y ys rfl
    change s.reg 11 = .ptr y.addr at ptr
    change (y.addr :: k y :: ids k ys).Nodup at nd
    change j ∉ y.addr :: k y :: ids k ys at away
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd away
    have inY : y.addr ∈ is := sub (.head _)
    by_cases e : y.base = x.base
    · obtain rfl := unique y List.mem_cons_self e
      let a : Cut := ⟨j,if j = root then Seed.field side else 1,y.addr,k y,v,r⟩
      have stop : loop.Runs s s 1 s.size := whileNeq_done (atY.trans target.symm)
      exact ⟨s,a,stop.mono (by omega) le_rfl,⟨rfl,fun _ _ _ _ => rfl⟩,
        ⟨⟨rd,l,edge,p,live,nd.1.1,away.1,away.2.1⟩,rfl,b,tag,rfl,parent,inY,
          sub (.tail _ (.head _))⟩,prev,ptr⟩
    have hit := (List.mem_cons.mp m).resolve_left (fun eq => e (eq ▸ rfl))
    cases ys with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨⟨q,read,base⟩,_⟩ := cells z (.tail _ (.head _))
      let w := ((s.put 10 (.ptr y.addr)).put 11 (.ptr z.addr)).put 4 (.ptr z.base)
      have inc : Seed.Contains h s.heap := fun _ _ a => by
        rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some a),a]
      have ev : move.exec s = some w := by
        simp +decide [move,Step.seqList,Step.exec,ptr,inc _ _ l,n,head,inc _ _ read,base,w,Store.put]
      have go : (move.toRoutine 8).Runs s w 5 s.size := (Step.sound _ _ ev).1
      have notRoot : y.addr ≠ root := fun eq => free (eq ▸ inY)
      obtain ⟨t,a,run,save,found,pa,va⟩ := ih (s:=w) (j:=y.addr)
        (fun _ u => sub (.tail _ (.tail _ u))) nd.2.2 tail (fun c u => cells c (.tail _ u))
        hit (fun c u => unique c (.tail _ u)) heap (by simp +decide [w,Store.put,target])
        (by simp +decide [w,Store.put,head]) (by simp [w,Store.put])
        (by simp +decide [w,Store.put]) l (by rw [ite_eq_right notRoot];exact n)
        (.inr inY) nd.1.2
      have diff : s.reg 4 ≠ s.reg 2 := by simp [atY,target,e]
      refine ⟨t,a,(whileNeq_step diff go run).mono (by simp;omega)
        (by have := go.output_size; omega),⟨save.1,?_⟩,found,pa,va⟩
      intro i x y z
      rw [save.2 i x y z]
      simp [w,Store.put,x,y,z]

theorem find_runs (src : Source h root side key addr len is)
    (heap : s.heap = h ∪ f) (dir : s.reg 3 = .ptr root) (target : s.reg 2 = .ptr key) :
    ∃ t a, (find side).Runs s t (7*len+7) s.size ∧ Saved s t ∧
      Found h root side key addr is a ∧ t.reg 10 = .ptr a.parent ∧ t.reg 11 = .ptr a.victim := by
  obtain ⟨xs,k,x,r,rd,link,thread,cells,eq,nd,rfl,m,rfl,rfl,unique⟩ := src.path
  cases xs with
  | nil => contradiction
  | cons y ys =>
    obtain ⟨⟨u,lk,base⟩,_⟩ := cells y (.head _)
    let w := ((s.put 10 (.ptr root)).put 11 (.ptr y.addr)).put 4 (.ptr y.base)
    have inc : Seed.Contains h s.heap := fun _ _ a => by
      rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some a),a]
    have ev : (start side).exec s = some w := by
      simp +decide [start,Step.seqList,Step.exec,dir,inc _ _ rd,link,head,inc _ _ lk,base,w,Store.put]
    have go : ((start side).toRoutine 8).Runs s w 5 s.size := (Step.sound _ _ ev).1
    subst is
    obtain ⟨t,a,run,save,found,pa,va⟩ := loop_runs (s:=w) (side:=side) src.free
      (fun _ u => u) nd thread cells m unique heap (by simp +decide [w,Store.put,target])
      (by simp +decide [w,Store.put,head]) (by simp [w,Store.put])
      (by simp +decide [w,Store.put]) rd (by simpa using link) (.inl rfl) src.free
    refine ⟨t,a,(Routine.seq_runs 8 go run).mono (by omega) (by have := go.output_size;omega),
      ⟨save.1,?_⟩,found,pa,va⟩
    intro i x y z
    rw [save.2 i x y z]
    simp [w,Store.put,x,y,z]

end DCH.Unified.Merger.MergerReplaceCycle.Shared
