module

public import DCH.FingerTree.UpdateProgram
import Mathlib.Tactic

/-! Initialization of incidence links on a bounded-record pointer machine.
The first stream contains marker cells. The second contains vertex cells.
A marker receives the vertex at or just before its column and the next
vertex. Either pointer can be null at a physical end of the chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Incidence
open PointerMachine FingerTree.Code FingerTree.Code.Flow

abbrev Cell := ℕ × ℝ
abbrev Assignment := ℕ × Word × Word

def head : List Cell → Word
  | [] => .nil
  | c::_ => .ptr c.1

def Stream (h : Storage) : List Cell → Prop
  | [] => True
  | c::cs => FingerTree.Code.read h c.1 0 = some (.scalar c.2) ∧ FingerTree.Code.read h c.1 1 = some (head cs) ∧ Stream h cs

/-- The event and vertex cursors occupy registers zero and one. Register two
holds the previous vertex, three holds null, and four and five hold scalars. -/
def blocks (s : Fin 6) : Block (Fin 6) :=
  match s.val with
  | 0 => ⟨[],.equal 0 3 5 1⟩
  | 1 => ⟨[],.equal 1 3 3 2⟩
  | 2 => ⟨[.read 0 0 4,.read 1 0 5],.less 4 5 3 4⟩
  | 3 => ⟨[.put ⟨0,2,2⟩,.put ⟨0,3,1⟩,.read 0 1 0],.go 0⟩
  | 4 => ⟨[.copy 1 2,.read 1 1 1],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 6) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 6) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

def assignments (prev : Word) : List Cell → List Cell → List Assignment
  | [], _ => []
  | e::es, [] => (e.1,prev,.nil)::assignments prev es []
  | e::es, v::vs => if e.2 < v.2 then (e.1,prev,.ptr v.1)::assignments prev es (v::vs)
    else assignments (.ptr v.1) (e::es) vs
termination_by es vs => es.length + vs.length

def Written (h : Storage) (a : Assignment) : Prop :=
  FingerTree.Code.read h a.1 2 = some a.2.1 ∧ FingerTree.Code.read h a.1 3 = some a.2.2

def Frame (h k : Storage) (es : List Cell) : Prop :=
  ∀ u f, (u ∉ es.map Prod.fst ∨ (f ≠ 2 ∧ f ≠ 3)) → FingerTree.Code.read k u f = FingerTree.Code.read h u f

theorem Frame.stream {h k : Storage} {es : List Cell} (same : Frame h k es)
    (xs : List Cell) (s : Stream h xs) : Stream k xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨(same c.1 0 (.inr (by decide))).trans s.1,
      (same c.1 1 (.inr (by decide))).trans s.2.1,ih s.2.2⟩

private theorem emit {e : Cell} {es : List Cell} {m : Memory}
    (cursor : m.regs 0 = .ptr e.1) (src : Stream m.heap (e::es)) :
    ∃ n, Run 3 0 m n 4 ∧ n.heap.keys = m.heap.keys ∧
      Written n.heap (e.1,m.regs 2,m.regs 1) ∧ Frame m.heap n.heap [e] ∧
      n.regs 0 = head es ∧ ∀ i, i ≠ 0 → n.regs i = m.regs i := by
  obtain ⟨v,hv,key⟩ := fetch src.1
  have next : v 1 = head es := by simpa [FingerTree.Code.read,hv] using src.2.1
  let w := Function.update (Function.update v 2 (m.regs 2)) 3 (m.regs 1)
  let heap := (m.heap.insert e.1 (Function.update v 2 (m.regs 2))).insert e.1 w
  let n : Memory := ⟨Function.update m.regs 0 (head es),heap⟩
  have ops : runOps m (blocks 3).ops = some n := by
    simp [blocks,runOps,Op.apply,change,cursor,hv,Function.update,next,n,heap,w]
  have seg := block blocks (b:=3) (dst:=0) ops rfl
  refine ⟨n,by simpa [blocks,Op.allocations] using seg,?_,?_,?_,by simp [n],?_⟩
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

private theorem test {e v : Cell} {es vs : List Cell} {m : Memory} (src : Stream m.heap (e::es))
    (vertices : Stream m.heap (v::vs)) (ep : m.regs 0 = .ptr e.1) (vp : m.regs 1 = .ptr v.1) :
    ∃ n, Run 2 (if e.2 < v.2 then 3 else 4) m n 3 ∧ n.heap = m.heap ∧
      ∀ i, i.val < 4 → n.regs i = m.regs i := by
  obtain ⟨a,ha,ax⟩ := fetch src.1
  obtain ⟨b,hb,bx⟩ := fetch vertices.1
  let n : Memory := {m with regs := Function.update (Function.update m.regs 4 (.scalar e.2)) 5 (.scalar v.2)}
  have ops : runOps m (blocks 2).ops = some n := by
    simp [blocks,runOps,Op.apply,ep,vp,ha,hb,ax,bx,Function.update,n]
  have seg := block blocks (b:=2) (dst:=if e.2 < v.2 then 3 else 4) ops
    (by simp [blocks,Jump.target,n,Function.update])
  refine ⟨n,by simpa [blocks,Op.allocations] using seg,rfl,?_⟩
  intro i hi
  have h4 : i ≠ 4 := by omega
  have h5 : i ≠ 5 := by omega
  simp [n,Function.update,h4,h5]

private theorem advance {v : Cell} {vs : List Cell} {m : Memory} (src : Stream m.heap (v::vs))
    (vp : m.regs 1 = .ptr v.1) :
    ∃ n, Run 4 0 m n 3 ∧ n.heap = m.heap ∧ n.regs 1 = head vs ∧ n.regs 2 = .ptr v.1 ∧
      n.regs 0 = m.regs 0 ∧ n.regs 3 = m.regs 3 := by
  obtain ⟨a,ha,an⟩ := fetch src.2.1
  let n : Memory := {m with regs := Function.update (Function.update m.regs 2 (.ptr v.1)) 1 (head vs)}
  have ops : runOps m (blocks 4).ops = some n := by simp [blocks,runOps,Op.apply,vp,ha,an,n,Function.update]
  have seg := block blocks (b:=4) (dst:=0) ops rfl
  exact ⟨n,by simpa [blocks,Op.allocations] using seg,rfl,by simp [n],by simp [n,Function.update],
    by simp [n,Function.update],by simp [n,Function.update]⟩

private theorem compose {b c d : Fin 6} {m n z : Memory} {i j : ℕ}
    (left : Run b c m n i) (right : Run c d n z j) (same : n.heap.keys = m.heap.keys) :
    Run b d m z (i+j) := by simpa [same] using left.then_ right

private theorem enter {m : Memory} {e : Cell} (ep : m.regs 0 = .ptr e.1) (null : m.regs 3 = .nil) :
    Run 0 1 m m 1 := by
  have seg := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,ep,null])
  simpa [blocks] using seg

structure Outcome (es vs : List Cell) (m n : Memory) : Prop where
  execution : Run 0 5 m n (9*(es.length+vs.length)+1)
  keys : n.heap.keys = m.heap.keys
  assigned : ∀ a ∈ assignments (m.regs 2) es vs, Written n.heap a
  frame : Frame m.heap n.heap es

/-- A write to a cell outside the remaining events survives their execution. -/
private theorem emit_then {m t : Memory} {e : Cell} {es vs : List Cell} {k : ℕ}
    (toWrite : Run 0 3 m t k) (keys : t.heap.keys = m.heap.keys)
    (regs : ∀ i, i.val < 4 → t.regs i = m.regs i)
    (uniq : ((e::es).map Prod.fst).Nodup) (src : Stream t.heap (e::es))
    (ep : m.regs 0 = .ptr e.1)
    (emitted : assignments (m.regs 2) (e::es) vs =
      (e.1,m.regs 2,m.regs 1)::assignments (m.regs 2) es vs)
    (budget : k ≤ 5)
    (continue_ : ∀ u, Run 3 0 t u 4 → u.heap.keys = t.heap.keys →
      Frame t.heap u.heap [e] → u.regs 0 = head es → (∀ i, i ≠ 0 → u.regs i = t.regs i) →
      ∃ n, Outcome es vs u n)
    (storage : t.heap = m.heap) : ∃ n, Outcome (e::es) vs m n := by
  obtain ⟨u,write,uk,hout,frame,cursor,other⟩ := emit ((regs 0 (by decide)).trans ep) src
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

theorem walk (es vs : List Cell) (m : Memory) (uniq : (es.map Prod.fst).Nodup)
    (src : Stream m.heap es) (vertices : Stream m.heap vs) (ep : m.regs 0 = head es)
    (vp : m.regs 1 = head vs) (null : m.regs 3 = .nil) : ∃ n, Outcome es vs m n := by
  match es with
  | [] =>
    have seg := block blocks (b:=0) (dst:=5) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,ep,head,null])
    refine ⟨m,⟨?_,rfl,by simp [assignments],fun _ _ _ => rfl⟩⟩
    exact (show Run 0 5 m m 1 by simpa [blocks] using seg).weaken (by omega) le_rfl
  | e::es =>
    have start := enter (e:=e) ep null
    have un := (List.nodup_cons.mp uniq).2
    match vs with
    | [] =>
      have seg := block blocks (b:=1) (dst:=3) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,vp,head,null])
      have st := compose start (show Run 1 3 m m 1 by simpa [blocks] using seg) rfl
      apply emit_then st rfl (fun _ _ => rfl) uniq src ep (by simp [assignments,vp,head]) (by decide) _ rfl
      intro u _ _ f cur keep
      exact walk es [] u un (f.stream _ src.2.2) trivial cur ((keep _ (by decide)).trans vp) ((keep _ (by decide)).trans null)
    | v::vs =>
      have seg := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,vp,head,null])
      obtain ⟨t,cmp,same,regs⟩ := test src vertices ep vp
      have st := compose (compose start (show Run 1 2 m m 1 by simpa [blocks] using seg) rfl) cmp rfl
      by_cases lt : e.2 < v.2
      · rw [ite_eq_left lt] at st
        apply emit_then st (congrArg Finmap.keys same) regs uniq (same ▸ src) ep
          (by simp [assignments,lt,vp,head]) (by decide) _ same
        intro u _ _ f cur keep
        exact walk es (v::vs) u un (f.stream _ (same ▸ src.2.2)) (f.stream _ (same ▸ vertices))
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

/-- The immediate bracketing neighbors under the half-open convention.
The optional previous vertex is supplied by a caller resuming a retained cursor. -/
def bracket (prev : Word) (x : ℝ) : List Cell → Word × Word
  | [] => (prev,.nil)
  | v::vs => if x < v.2 then (prev,.ptr v.1) else bracket (.ptr v.1) x vs

theorem assignments_eq (es vs : List Cell) (prev : Word) (ordered : es.Pairwise (fun e f => e.2 ≤ f.2)) :
    assignments prev es vs = es.map (fun e => (e.1,bracket prev e.2 vs)) := by
  match es with
  | [] => simp [assignments]
  | e::es =>
    obtain ⟨headBefore,order⟩ := List.pairwise_cons.mp ordered
    match vs with
    | [] => simp [assignments,bracket,assignments_eq es [] prev order]
    | v::vs =>
      by_cases lt : e.2 < v.2
      · simp only [assignments,ite_eq_left lt,List.map_cons,bracket,assignments_eq es (v::vs) prev order]
      · have reduced := assignments_eq (e::es) vs (.ptr v.1) ordered
        rw [assignments,ite_eq_right lt,reduced]
        apply List.map_congr_left
        intro q hq
        have later : ¬q.2 < v.2 := fun h => lt ((by
          rcases List.mem_cons.mp hq with rfl | there
          · exact le_rfl
          · exact headBefore q there : e.2 ≤ q.2).trans_lt h)
        simp [bracket,later]
termination_by es.length+vs.length
decreasing_by all_goals simp

/-- The vertex list splits exactly at the two pointers returned by the scan. -/
theorem bracket_partition (prev : Word) (x : ℝ) (vs : List Cell)
    (sorted : vs.Pairwise (fun p q => p.2 ≤ q.2)) :
    ∃ L R, vs = L++R ∧ (∀ v ∈ L, v.2 ≤ x) ∧ (∀ v ∈ R, x < v.2) ∧
      bracket prev x vs = ((L.getLast?.map (fun v => Word.ptr v.1)).getD prev,head R) := by
  induction vs generalizing prev with
  | nil => exact ⟨[],[],rfl,by simp,by simp,rfl⟩
  | cons v vs ih =>
    by_cases lt : x < v.2
    · refine ⟨[],v::vs,rfl,by simp,?_,by simp [bracket,lt,head]⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | there
      · exact lt
      · exact lt.trans_le ((List.pairwise_cons.mp sorted).1 q there)
    · obtain ⟨L,R,eq,hL,hR,ret⟩ := ih (.ptr v.1) (List.pairwise_cons.mp sorted).2
      refine ⟨v::L,R,by simp [eq],?_,hR,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | there
        · exact le_of_not_gt lt
        · exact hL q there
      · cases L with
        | nil => simpa [bracket,lt] using ret
        | cons z zs =>
          have last := List.getLast?_eq_some_getLast (l:=z::zs) (by simp)
          simpa [bracket,lt,last] using ret

/-- A complete finite program initializes both incidence pointers per marker.
It takes at most nine instructions per input cell and one final null test,
with no increase at any point in the number of live heap records. -/
theorem initialize_links (es vs : List Cell) (m : Memory) (uniq : (es.map Prod.fst).Nodup)
    (src : Stream m.heap es) (vertices : Stream m.heap vs) (ep : m.regs 0 = head es)
    (vp : m.regs 1 = head vs) (prev : m.regs 2 = .nil) (null : m.regs 3 = .nil)
    (ordered : es.Pairwise (fun a b => a.2 ≤ b.2)) :
    ∃ n : Memory, ∃ c : (machine blocks).Call (At 0 m) (At 5 n),
      c.time ≤ 9*(es.length+vs.length)+1 ∧ c.space ≤ m.heap.keys.card ∧
      n.heap.keys = m.heap.keys ∧ Frame m.heap n.heap es ∧
      ∀ e ∈ es, Written n.heap (e.1,bracket .nil e.2 vs) := by
  obtain ⟨n,h⟩ := walk es vs m uniq src vertices ep vp null
  obtain ⟨c,time,space⟩ := h.execution.call (halt blocks (b:=5) rfl rfl n)
  refine ⟨n,c,time,space,h.keys,h.frame,?_⟩
  intro e he
  have out := h.assigned
  rw [assignments_eq es vs _ ordered,prev] at out
  exact out _ (List.mem_map_of_mem he)

end DCH.Merger.Incidence
