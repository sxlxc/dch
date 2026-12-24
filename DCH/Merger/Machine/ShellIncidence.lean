module

public import DCH.Merger.Machine.StaticRouting
public import DCH.Merger.EventStreams
import Mathlib.Tactic

/-! Directly link an event to the two visible shell addresses. The vertex
key is fetched from the original caller base and the program follows the
physical forward or backward union thread. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.ShellIncidence
open PointerMachine FingerTree.Code FingerTree.Code.Flow
open Incidence (assignments bracket Written Frame Stream assignments_eq)
abbrev Slot := Incidence.Cell


def field (rev : Bool) : Fin 9 := if rev then 7 else 5

def bytecode (rev : Bool) (s : Fin 6) : Block (Fin 6) :=
  match s.val with
  | 0 => ⟨[],.equal 0 3 5 1⟩
  | 1 => ⟨[],.equal 1 3 3 2⟩
  | 2 => ⟨[.read 0 0 4,.read 1 0 6,.read 6 0 5,.arithmetic .sub 5 5 6,
      .arithmetic (if rev then .sub else .add) 6 5 5],.less 4 5 3 4⟩
  | 3 => ⟨[.put ⟨0,2,2⟩,.put ⟨0,3,1⟩,.read 0 1 0],.go 0⟩
  | 4 => ⟨[.copy 1 2,.read 1 (field rev) 1],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (rev : Bool) (b : Fin 6) (m : Memory) := state (bytecode rev) (entry (bytecode rev) b) m
abbrev Path (rev : Bool) (b c : Fin 6) (m n : Memory) (k : ℕ) :=
  Trace (machine (bytecode rev)) (At rev b m) (At rev c n) k m.heap.keys.card

def Vertices (rev : Bool) (h : Storage) : List Slot → Prop
  | [] => True
  | c::cs => (∃ i x, FingerTree.Code.read h c.1 0=some (.ptr i) ∧ FingerTree.Code.read h i 0=some (.scalar x)
      ∧ c.2=EventLinks.coord rev x) ∧ FingerTree.Code.read h c.1 (field rev)=some (Incidence.head cs) ∧ Vertices rev h cs

theorem vertices_frame {rev h k es} (fr : Frame h k es) {xs : List Slot} (old : Vertices rev h xs) : Vertices rev k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨i,x,addr,key,col⟩,next,tail⟩ := old
    exact ⟨⟨i,x,(fr _ _ (.inr (by decide))).trans addr,(fr _ _ (.inr (by decide))).trans key,col⟩,
      (fr _ _ (.inr (by cases rev <;> decide))).trans next,ih tail⟩

variable {rev : Bool}
local notation "blocks" => bytecode rev
local notation "Run" => Path rev

private theorem emit {e : Slot} {es : List Slot} {m : Memory}
    (cursor : m.regs 0 = .ptr e.1) (src : Stream m.heap (e::es)) :
    ∃ n, Run 3 0 m n 4 ∧ n.heap.keys = m.heap.keys ∧
      Written n.heap (e.1,m.regs 2,m.regs 1) ∧ Frame m.heap n.heap [e] ∧
      n.regs 0 = Incidence.head es ∧ ∀ i, i ≠ 0 → n.regs i = m.regs i := by
  obtain ⟨v,hv,key⟩ := fetch src.1
  have next : v 1 = Incidence.head es := by simpa [FingerTree.Code.read,hv] using src.2.1
  let w := Function.update (Function.update v 2 (m.regs 2)) 3 (m.regs 1)
  let heap := (m.heap.insert e.1 (Function.update v 2 (m.regs 2))).insert e.1 w
  let n : Memory := ⟨Function.update m.regs 0 (Incidence.head es),heap⟩
  have ops : runOps m (blocks 3).ops = some n := by
    simp [bytecode,runOps,Op.apply,change,cursor,hv,Function.update,next,n,heap,w]
  have seg := block blocks (b:=3) (dst:=0) ops rfl
  refine ⟨n,by simpa [bytecode,Op.allocations] using seg,?_,?_,?_,by simp [n],?_⟩
  · have member : e.1 ∈ m.heap.keys := Finmap.mem_of_lookup_eq_some hv
    simp [n,heap,insertKeys,Finset.insert_eq_of_mem member]
  · simp [Written,n,heap,w,FingerTree.Code.read,Function.update]
  · intro u f safe
    by_cases eq : u = e.1
    · subst u
      have h := safe.resolve_left (by simp)
      simp [n,heap,w,FingerTree.Code.read,Function.update,h.1,h.2,hv]
    · simp [n,heap,FingerTree.Code.read,Finmap.lookup_insert_of_ne,eq]
  · intro i hi
    simp [n,Function.update,hi]


private theorem test {e v : Slot} {es vs : List Slot} {m : Memory} (src : Stream m.heap (e::es))
    (vertices : Vertices rev m.heap (v::vs)) (ep : m.regs 0 = .ptr e.1) (vp : m.regs 1 = .ptr v.1) :
    ∃ n, Run 2 (if e.2 < v.2 then 3 else 4) m n 6 ∧ n.heap=m.heap ∧
      ∀ i, i.val<4 → n.regs i=m.regs i := by
  obtain ⟨i,x,addr,key,col⟩ := vertices.1
  obtain ⟨a,ha,ax⟩ := fetch src.1
  obtain ⟨b,hb,bp⟩ := fetch addr
  obtain ⟨c,hc,cx⟩ := fetch key
  let regs := Function.update (Function.update (Function.update (Function.update (Function.update m.regs
    4 (.scalar e.2)) 6 (.ptr i)) 5 (.scalar x)) 6 (.scalar 0)) 5 (.scalar v.2)
  let n : Memory := ⟨regs,m.heap⟩
  have ops : runOps m (blocks 2).ops=some n := by
    cases rev <;> simp [bytecode,runOps,Op.apply,Arithmetic.eval,ep,vp,ha,hb,hc,ax,bp,cx,n,regs,col,EventLinks.coord,Function.update]
  have seg := block blocks (b:=2) (dst:=if e.2<v.2 then 3 else 4) ops
    (by simp [bytecode,Jump.target,n,regs,Function.update])
  refine ⟨n,by simpa [bytecode,Op.allocations] using seg,rfl,?_⟩
  intro j hj
  have n4 : j ≠ 4 := by omega
  have n5 : j ≠ 5 := by omega
  have n6 : j ≠ 6 := by omega
  simp [n,regs,Function.update,n4,n5,n6]
private theorem advance {v : Slot} {vs : List Slot} {m : Memory} (src : Vertices rev m.heap (v::vs))
    (vp : m.regs 1 = .ptr v.1) :
    ∃ n, Run 4 0 m n 3 ∧ n.heap = m.heap ∧ n.regs 1 = Incidence.head vs ∧ n.regs 2 = .ptr v.1 ∧
      n.regs 0 = m.regs 0 ∧ n.regs 3 = m.regs 3 := by
  obtain ⟨a,ha,an⟩ := fetch src.2.1
  let n : Memory := {m with regs := Function.update (Function.update m.regs 2 (.ptr v.1)) 1 (Incidence.head vs)}
  have ops : runOps m (blocks 4).ops = some n := by simp [bytecode,runOps,Op.apply,vp,ha,an,n,Function.update]
  have seg := block blocks (b:=4) (dst:=0) ops rfl
  exact ⟨n,by simpa [bytecode,Op.allocations] using seg,rfl,by simp [n],by simp [n,Function.update],
    by simp [n,Function.update],by simp [n,Function.update]⟩

private theorem compose {b c d : Fin 6} {m n z : Memory} {i j : ℕ}
    (left : Run b c m n i) (right : Run c d n z j) (same : n.heap.keys = m.heap.keys) :
    Run b d m z (i+j) := by simpa [same] using left.then_ right

private theorem enter {m : Memory} {e : Slot} (ep : m.regs 0 = .ptr e.1) (null : m.regs 3 = .nil) :
    Run 0 1 m m 1 := by
  have seg := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [bytecode,Jump.target,ep,null])
  simpa [bytecode] using seg

structure Outcome (direction : Bool) (es vs : List Slot) (m n : Memory) : Prop where
  execution : Path direction 0 5 m n (12*(es.length+vs.length)+1)
  keys : n.heap.keys = m.heap.keys
  assigned : ∀ a ∈ assignments (m.regs 2) es vs, Written n.heap a
  frame : Frame m.heap n.heap es

/-- A write to a cell outside the remaining events survives their execution. -/
private theorem emit_then {m t : Memory} {e : Slot} {es vs : List Slot} {k : ℕ}
    (toWrite : Run 0 3 m t k) (keys : t.heap.keys = m.heap.keys)
    (regs : ∀ i, i.val < 4 → t.regs i = m.regs i)
    (uniq : ((e::es).map Prod.fst).Nodup) (src : Stream t.heap (e::es))
    (ep : m.regs 0 = .ptr e.1)
    (emitted : assignments (m.regs 2) (e::es) vs =
      (e.1,m.regs 2,m.regs 1)::assignments (m.regs 2) es vs)
    (budget : k ≤ 8)
    (continue_ : ∀ u, Run 3 0 t u 4 → u.heap.keys = t.heap.keys →
      Frame t.heap u.heap [e] → u.regs 0 = Incidence.head es → (∀ i, i ≠ 0 → u.regs i = t.regs i) →
      ∃ n, Outcome rev es vs u n)
    (storage : t.heap = m.heap) : ∃ n, Outcome rev (e::es) vs m n := by
  obtain ⟨u,write,uk,hout,frame,cursor,other⟩ := emit (rev:=rev) ((regs 0 (by decide)).trans ep) src
  obtain ⟨n,done_⟩ := continue_ u write uk frame cursor other
  have path := compose (compose toWrite write keys) done_.execution (uk.trans keys)
  refine ⟨n,⟨path.weaken ?_ le_rfl,done_.keys.trans (uk.trans keys),?_,?_⟩⟩
  · simp only [List.length_cons]
    omega
  · rw [emitted]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | there
    · have sep : e.1 ∉ es.map Prod.fst := (List.nodup_cons.mp uniq).1
      have h2 := done_.frame e.1 2 (.inl sep)
      have h3 := done_.frame e.1 3 (.inl sep)
      rw [regs 1 (by decide),regs 2 (by decide)] at hout
      exact ⟨h2.trans hout.1,h3.trans hout.2⟩
    · have h := done_.assigned a
      rw [other 2 (by decide),regs 2 (by decide)] at h
      exact h there
  · intro a f safe
    have first : a ∉ [e].map Prod.fst ∨ (f ≠ 2 ∧ f ≠ 3) := safe.imp_left (by simp; grind)
    have tail : a ∉ es.map Prod.fst ∨ (f ≠ 2 ∧ f ≠ 3) := safe.imp_left (by simp)
    rw [done_.frame a f tail,frame a f first,storage]

theorem walk (es vs : List Slot) (m : Memory) (uniq : (es.map Prod.fst).Nodup)
    (src : Stream m.heap es) (vertices : Vertices rev m.heap vs) (ep : m.regs 0 = Incidence.head es)
    (vp : m.regs 1 = Incidence.head vs) (null : m.regs 3 = .nil) : ∃ n, Outcome rev es vs m n := by
  match es with
  | [] =>
    have seg := block blocks (b:=0) (dst:=5) (m:=m) (n:=m) rfl (by simp [bytecode,Jump.target,ep,Incidence.head,null])
    refine ⟨m,⟨?_,rfl,by simp [assignments],fun _ _ _ => rfl⟩⟩
    exact (show Run 0 5 m m 1 by simpa [bytecode] using seg).weaken (by omega) le_rfl
  | e::es =>
    have start := enter (rev:=rev) (e:=e) ep null
    have un := (List.nodup_cons.mp uniq).2
    match vs with
    | [] =>
      have seg := block blocks (b:=1) (dst:=3) (m:=m) (n:=m) rfl (by simp [bytecode,Jump.target,vp,Incidence.head,null])
      have st := compose start (show Run 1 3 m m 1 by simpa [bytecode] using seg) rfl
      apply emit_then st rfl (fun _ _ => rfl) uniq src ep (by simp [assignments,vp,Incidence.head]) (by decide) _ rfl
      intro u _ _ f cur keep
      exact walk es [] u un (f.stream _ src.2.2) trivial cur ((keep _ (by decide)).trans vp) ((keep _ (by decide)).trans null)
    | v::vs =>
      have seg := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl (by simp [bytecode,Jump.target,vp,Incidence.head,null])
      obtain ⟨t,cmp,same,regs⟩ := test src vertices ep vp
      have st := compose (compose start (show Run 1 2 m m 1 by simpa [bytecode] using seg) rfl) cmp rfl
      by_cases lt : e.2 < v.2
      · rw [ite_eq_left lt] at st
        apply emit_then st (congrArg Finmap.keys same) regs uniq (same ▸ src) ep
          (by simp [assignments,lt,vp,Incidence.head]) (by decide) _ same
        intro u _ _ f cur keep
        exact walk es (v::vs) u un (f.stream _ (same ▸ src.2.2)) (vertices_frame f (same ▸ vertices))
          cur ((keep _ (by decide)).trans ((regs 1 (by decide)).trans vp))
          ((keep _ (by decide)).trans ((regs 3 (by decide)).trans null))
      · rw [ite_eq_right lt] at st
        obtain ⟨u,adv,uh,cur,prev,stay,zero⟩ := advance (same ▸ vertices) ((regs 1 (by decide)).trans vp)
        have eq := uh.trans same
        obtain ⟨n,h⟩ := walk (e::es) vs u uniq (eq ▸ src) (eq ▸ vertices.2.2)
          (stay.trans ((regs 0 (by decide)).trans ep)) cur (zero.trans ((regs 3 (by decide)).trans null))
        have path := compose (compose st adv (congrArg Finmap.keys same)) h.execution (congrArg Finmap.keys eq)
        refine ⟨n,⟨path.weaken ?_ le_rfl,h.keys.trans (congrArg Finmap.keys eq),?_,eq ▸ h.frame⟩⟩
        · simp only [List.length_cons]
          omega
        · simpa only [assignments,ite_eq_right lt,prev] using h.assigned
termination_by es.length+vs.length
decreasing_by all_goals simp

theorem initialize_links (es vs : List Slot) (m : Memory) (uniq : (es.map Prod.fst).Nodup)
    (src : Stream m.heap es) (vertices : Vertices rev m.heap vs) (ep : m.regs 0 = Incidence.head es)
    (vp : m.regs 1 = Incidence.head vs) (prev : m.regs 2 = .nil) (null : m.regs 3 = .nil)
    (ordered : es.Pairwise (fun a b => a.2 ≤ b.2)) :
    ∃ n : Memory, ∃ c : (machine blocks).Call (At rev 0 m) (At rev 5 n),
      c.time ≤ 12*(es.length+vs.length)+1 ∧ c.space ≤ m.heap.keys.card ∧
      n.heap.keys = m.heap.keys ∧ Frame m.heap n.heap es ∧
      ∀ e ∈ es, Written n.heap (e.1,bracket .nil e.2 vs) := by
  obtain ⟨n,h⟩ := walk es vs m uniq src vertices ep vp null
  obtain ⟨c,time,space⟩ := h.execution.call (halt blocks (b:=5) rfl rfl n)
  refine ⟨n,c,time,space,h.keys,h.frame,?_⟩
  intro e he
  have out := h.assigned
  rw [assignments_eq es vs _ ordered,prev] at out
  exact out _ (List.mem_map_of_mem he)


end DCH.Merger.Physical.ShellIncidence
