module

public import DCH.Hull.ChartEpochTicketReserveGuard
import Mathlib.Tactic

/-! Free suffix of the temporary eleven-field directory. Each retired row keeps the logical allocation order and the predecessor link. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

abbrev Data := Fin 9 → Word
abbrev Row := Fin 11 → Word
abbrev State (R : ℕ) := Store R 9
abbrev Host (R : ℕ) := Store (R+4) 11
abbrev Steps (R : ℕ) := Script (R+4) 11
abbrev Op (R : ℕ) := Routine (R+4) 11

def marked (h : Rows 9) (i : ℕ) := if i∈h then Word.ptr i else .nil

/-- The footprint begins at z, the live top is a-1, and b is the first never-used address. -/
structure Shape (z a b : ℕ) (h : Rows 9) (k : Rows 11) : Prop where
  cap : high h≤a
  low : z<a
  bound : a≤b
  limit : high k=b
  data : ∀i r,h.lookup i=some r → ∃v,k.lookup i=some v ∧ dataFields v=r
  links : ∀i,z≤ i → i<b → ∃v,k.lookup i=some v ∧ v 10=marked h i ∧
    v 9=(if i=z then .nil else if i<a then .ptr (i-1) else nextFree (i+1) b)

theorem Shape.peek (old : Shape z a b h k) (val : z< i) (top : i<a) :
    ∃v,k.lookup i=some v ∧ v 10=marked h i ∧ v 9=.ptr (i-1) := by
  obtain ⟨v,rd,tag,link⟩ := old.links i val.le (top.trans_le old.bound)
  exact ⟨v,rd,tag,by rw [link,ite_eq_right val.ne',ite_eq_left top]⟩

theorem Shape.free (old : Shape z a b h k) (room : a<b) :
    ∃v,k.lookup a=some v ∧ v 9=nextFree (a+1) b := by
  obtain ⟨v,rd,_,link⟩ := old.links a old.low.le room
  exact ⟨v,rd,by rw [link,ite_eq_right old.low.ne',ite_eq_right (lt_irrefl _)]⟩

theorem Shape.sub (old : Shape z a b h k) : h.keys⊆k.keys := by
  intro i hi
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨_,hit,_⟩ := old.data i r rd
  exact Finmap.mem_of_lookup_eq_some hit

variable {s : State R} {t : Host R}
structure View (z a b : ℕ) (s : State R) (t : Host R) : Prop where
  shape : Shape z a b s.heap t.heap
  ports : ∀r,t.reg (port r)=s.reg r
  hi : t.reg (head R)=.ptr (a-1)
  free : t.reg (prev R)=nextFree a b
  nil_ : t.reg (null R)=.nil

theorem Shape.live_top (old : Shape z (high h) b h k) : high h-1∈h := by
  have pos := old.low
  by_contra miss
  have le : high h≤high h-1 := by
    apply Finset.sup_le
    intro i hi
    have ne : i≠high h-1 := fun e => miss (e ▸ hi)
    have lower := lt (show i∈h from hi)
    omega
  omega

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def made (a : ℕ) : Row := ![.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.ptr (a-1),.ptr a]

theorem Shape.issue (old : Shape z a b h k) :
    Shape z (a+1) (max (a+1) b) (h.insert a (fun _ => .nil)) (k.insert a (made a)) := by
  have low := old.low
  have le := old.bound
  have cap := old.cap
  refine ⟨by rw [high_insert];omega,by omega,le_max_left ..,
    by rw [high_insert,old.limit],?_,?_⟩
  · intro i r rd
    by_cases eq : i=a
    · subst i;rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      refine ⟨made a,Finmap.lookup_insert _,?_⟩
      funext j;fin_cases j <;> rfl
    rw [Finmap.lookup_insert_of_ne _ eq] at rd ⊢
    exact old.data i r rd
  intro i hi lo
  by_cases eq : i=a
  · subst i
    exact ⟨made a,Finmap.lookup_insert _,by simp [made,marked],by simp [made,low.ne']⟩
  obtain ⟨r,rd,tag,link⟩ := old.links i hi (by omega)
  refine ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans rd,?_,?_⟩
  · simpa [marked,eq] using tag
  rw [link]
  unfold nextFree
  split_ifs <;> first | rfl | omega

theorem Shape.retire (old : Shape z a b h k)
    (rd : k.lookup i=some v) :
    Shape z a b (h.erase i) (k.insert i (Function.update v 10 .nil)) := by
  refine ⟨?_,old.low,old.bound,(high_at _ _ (Finmap.mem_of_lookup_eq_some rd) _).trans old.limit,?_,?_⟩
  · apply Finset.sup_le
    intro j m
    exact (lt (Finmap.mem_erase.mp m).2).trans_le old.cap
  · intro j r hit
    have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some hit)).1
    rw [Finmap.lookup_insert_of_ne _ ne]
    rw [Finmap.lookup_erase_ne ne] at hit
    exact old.data j r hit
  intro j hi lo
  obtain ⟨r,hit,tag,link⟩ := old.links j hi lo
  by_cases eq : j=i
  · subst j
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,by simp [marked],link⟩
  exact ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans hit,by simpa [marked,eq] using tag,link⟩

theorem Shape.pull (old : Shape z (a+1) b h k) (floor : z<high h) (gap : high h≤a)
    (rd : k.lookup a=some v) :
    Shape z a b h (k.insert a (Function.update v 9 (nextFree (a+1) b))) := by
  have bound := old.bound
  refine ⟨gap,by omega,by omega,(high_at _ _ (Finmap.mem_of_lookup_eq_some rd) _).trans old.limit,?_,?_⟩
  · intro j r hit
    have low := lt (Finmap.mem_of_lookup_eq_some hit)
    rw [Finmap.lookup_insert_of_ne _ (by omega : j≠a)]
    exact old.data j r hit
  intro j hi lo
  obtain ⟨r,hit,tag,link⟩ := old.links j hi lo
  by_cases eq : j=a
  · subst j
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,tag,by simp [show a≠z by omega]⟩
  refine ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans hit,tag,?_⟩
  rw [link]
  split_ifs <;> first | rfl | omega

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def slide (R : ℕ) : Steps R := ops
  [.read (head R) 9 (next R),.write (head R) 9 (prev R),
    .assignment (.copy (head R) (prev R)),.assignment (.copy (next R) (head R)),
    .read (head R) 10 (next R)]
def compact (R : ℕ) : Op R := .repeatWhile (.equal (next R) (null R)) (head R)
  ((slide R).code (head R))

def Ready (z a b : ℕ) (s : State R) (t : Host R) :=
  View z a b s t ∧ t.reg (next R)=marked s.heap (a-1)

def slid (t : Host R) (a : ℕ) (v : Row) (flag : Word) : Host R :=
  let regs := (((t.put (next R) (.ptr (a-1))).put (prev R) (.ptr a)).put
    (head R) (.ptr (a-1))).put (next R) flag
  {regs with heap:=t.heap.insert a (Function.update v 9 (t.reg (prev R)))}

theorem read_top (old : Shape z a b h k) :
    ∃v,k.lookup (a-1)=some v ∧ v 10=marked h (a-1) := by
  have low := old.low
  have edge := old.bound
  obtain ⟨v,rd,tag,_⟩ := old.links (a-1) (by omega) (by omega)
  exact ⟨v,rd,tag⟩

theorem slide_runs (old : View z (a+1) b s t)
    (floor : z<high s.heap) (gap : high s.heap≤a) :
    ∃u,((slide R).code (head R)).Runs t u 10 t.size ∧ Ready z a b s u := by
  have high_ : t.reg (head R)=.ptr a := old.hi
  have low : z<a := by omega
  obtain ⟨v,rd,_,link⟩ := old.shape.peek low (Nat.lt_succ_self _)
  let u := slid t a v (marked s.heap (a-1))
  have after_ : Shape z a b s.heap u.heap := by
    change Shape _ _ _ _ (t.heap.insert a (Function.update v 9 (t.reg (prev R))))
    rw [old.free];exact old.shape.pull floor gap rd
  obtain ⟨r,hit,tag⟩ := read_top after_
  change (t.heap.insert a (Function.update v 9 (t.reg (prev R)))).lookup (a-1)=some r at hit
  have exec : (slide R).exec t=some u := by
    unfold head at high_
    unfold prev at hit
    simp [slide,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,high_,rd,link,hit,tag,
      u,slid,Arena.head,Arena.prev,Arena.next]
  refine ⟨u,((slide R).sound _ exec).1,⟨after_,?_,?_,?_,?_⟩,Function.update_self ..⟩
  · intro i
    exact (Function.update_of_ne (port_ne i 2) ..).trans
      ((Function.update_of_ne (port_ne i 0) ..).trans
      ((Function.update_of_ne (port_ne i 1) ..).trans
      ((Function.update_of_ne (port_ne i 2) ..).trans (old.ports i))))
  · simp [u,slid,Store.put,head,next]
  · simp [u,slid,Store.put,prev,next,head,nextFree,show a<b from old.shape.bound]
  · simpa [u,slid,Store.put,null,prev,next,head] using old.nil_

theorem compact_runs (old : Ready z a b s t) (floor : z<high s.heap) :
    ∃u,(compact R).Runs t u (12*(a-high s.heap)+1) t.size ∧ View z (high s.heap) b s u := by
  induction a generalizing t with
  | zero => exact (Nat.not_lt_zero _ old.1.shape.low).elim
  | succ a ih =>
    have flag : t.reg (next R)=marked s.heap a := old.2
    have cap := old.1.shape.cap
    by_cases gap : high s.heap≤a
    · have yes : (Comparison.equal (next R) (null R)).target t=some true := by
        simp [Comparison.target,flag,old.1.nil_,marked,missing gap]
      obtain ⟨u,go,now⟩ := slide_runs old.1 floor gap
      obtain ⟨x,run,last⟩ := ih now
      have le := go.output_size
      exact ⟨x,(Routine.while_step yes go run).mono (by omega) (by omega),last⟩
    · have eq : a+1=high s.heap := by omega
      have current : View z (high s.heap) b s t := eq ▸ old.1
      have live : a∈s.heap := by
        have := current.shape.live_top
        rw [←eq] at this;exact this
      have no : (Comparison.equal (next R) (null R)).target t=some false := by
        simp [Comparison.target,flag,old.1.nil_,marked,live]
      have done_ : (compact R).Runs t t 1 t.size := Routine.while_done no
      exact ⟨t,done_.mono (by omega) le_rfl,current⟩

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def retire (r : Fin R) : Steps R :=
  ops [.write (port r) 10 (null R),.read (head R) 10 (next R)]
def free (r : Fin R) : Op R := .seq (head R) ((retire r).code (head R)) (compact R)

def erased (s : State R) (i : ℕ) : State R := ⟨s.reg,s.heap.erase i⟩

theorem free_runs (old : View z a b s t) {r : Fin R} (ptr : s.reg r=.ptr i)
    (mem : i∈s.heap) (floor : z<high (s.heap.erase i)) :
    ∃u,(free r).Runs t u (12*(a-high (s.heap.erase i))+6) t.size ∧
      View z (high (s.heap.erase i)) b (erased s i) u := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (old.shape.sub mem)
  let start := erased s i
  let flag := marked start.heap (a-1)
  let now : Host R := ⟨Function.update t.reg (next R) flag,
    t.heap.insert i (Function.update v 10 .nil)⟩
  have shape : Shape z a b start.heap now.heap := old.shape.retire rd
  obtain ⟨w,hit,tag⟩ := read_top shape
  have fetch : (retire r).exec t=some now := by
    have loc := (old.ports r).trans ptr
    change (t.heap.insert i (Function.update v 10 .nil)).lookup (a-1)=some w at hit
    simp [retire,ops,Script.exec,Atom.exec,Store.put,loc,rd,old.nil_,old.hi,hit,tag,now,flag]
  have go : ((retire r).code (head R)).Runs t now 4 t.size :=
    ((retire r).sound _ fetch).1
  have ready : Ready z a b start now := by
    refine ⟨⟨shape,fun r => (Function.update_of_ne (port_ne r 2) ..).trans (old.ports r),
      (Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠2)) ..).trans old.hi,
      (Function.update_of_ne (extra_ne (by decide : (1 : Fin 4)≠2)) ..).trans old.free,
      (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠2)) ..).trans old.nil_⟩,
      Function.update_self ..⟩
  obtain ⟨u,run,last⟩ := compact_runs ready floor
  change (compact R).Runs _ _ (12*(a-high (s.heap.erase i))+1) _ at run
  exact ⟨u,(Routine.seq_runs (head R) go run).mono (by omega) (max_le le_rfl go.output_size),last⟩

end DCH.PointerMachine.Reserve9
