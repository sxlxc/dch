module

public import DCH.Hull.ChartArena
public import DCH.Hull.Assemble
import Mathlib.Tactic

/-! A single physical dynamic upper-envelope data structure suffices for
the five public hull operations. Its routines may allocate, release and
mutate their own rows in the presence of arbitrary disjoint caller rows. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.SingleChart
open PointerMachine HeapFrame ChartEdits ChartArena IntervalTree Envelope

structure Program (K F : ℕ) where
  edit : Bool → Routine (9+K) F
  vertical : Routine (9+K) F
  contact : Routine (9+K) F

inductive Request
  | edit (erase : Bool) (point : Point)
  | vertical (slope : ℝ)
  | contact (point : Point)

namespace Request

def routine (P : Program K F) : Request → Routine (9+K) F
  | .edit er _ => P.edit er
  | .vertical _ => P.vertical
  | .contact _ => P.contact

def input (s : Memory K F) : Request → Prop
  | .edit _ p | .contact p => Argument s p
  | .vertical x => SlopeArg s x

def legal (B : Finset Point) : Request → Prop
  | .edit er p => (editOp er p).legal B
  | _ => True

def after (B : Finset Point) : Request → Finset Point
  | .edit er p => (editOp er p).apply B
  | _ => B

/-- Queries keep the original credit, so the local amortized bound also
bounds each individual query. The edit routine can return arbitrary ports. -/
def result (B : Finset Point) (cr credit : ℕ) (s : Memory K F) (a : Option Point) : Request → Prop
  | .edit .. => True
  | .vertical x => credit=cr ∧ PointReply s a ∧ DirectionalAnswer B x a
  | .contact q => credit=cr ∧ PointReply s a ∧ ((activity B q).Nonempty → BoundAnswer B q a)

end Request

/-- Only the local heap enters the size and time budgets. The ambient frame
adds its own records to the observed peak and is returned with identical rows. -/
structure Spec (P : Program K F) (I : Rep K F) (C : ℕ) : Prop where
  initial : ∃ cr, I ∅ cr ⟨fun _ => .nil,∅⟩
  size : ∀ B cr m, I B cr m → m.size ≤ C*(1+B.card)
  call : ∀ (req : Request) B cr (s : Memory K F) (owned frame : Rows F),
    s.heap=owned ∪ frame → owned.Disjoint frame → I B cr ⟨s.extra,owned⟩ →
    req.legal B → req.input s →
    ∃ t owned' credit cost a,
      (req.routine P).Runs s t cost (C*(1+B.card)+frame.keys.card) ∧
      t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
      I (req.after B) credit ⟨t.extra,owned'⟩ ∧ req.result B cr credit t a ∧
      cost+credit ≤ cr+C*logBudget B.card

def operations (P : Program K F) : Operations (8*K) F where
  vertical k r := RegisterMap.program P.vertical (layout (k,r))
  contact k r := RegisterMap.program P.contact (layout (k,r))
  modify k er := RegisterMap.program (P.edit er) (layout k)

def charge (w : Key → ℕ) := (order.map w).sum

def part (m : Store (8*K) F) (H : Pieces F) (k : Key) : Store K F :=
  ⟨fun i => m.reg (privateReg k i),H k⟩

def invariant (I : Rep K F) : FamilyRep (8*K) F :=
  fun B cr m => ∃ (H : Pieces F) (w : Key → ℕ),
    Independent H ∧ m.heap=joinRows H order ∧ cr=charge w ∧ ∀ j, I (B j) (w j) (part m H j)

private theorem charge_change (w : Key → ℕ) (k : Key) (c : ℕ) :
    charge (Function.update w k c)+w k=charge w+c := by
  have one (ls : List Key) (nd : ls.Nodup) :
      ((ls.map (Function.update w k c)).sum + (if k∈ls then w k else 0)) =
      (ls.map w).sum + (if k∈ls then c else 0) := by
    induction ls with
    | nil => simp
    | cons j js ih =>
      obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
      have sum := ih tail
      by_cases eq : j=k
      · subst j; simp [ne] at sum; simp [sum,Nat.add_comm,Nat.add_left_comm]
      · by_cases h : k ∈ js <;> simp [Function.update_of_ne eq,h,Ne.symm eq] at sum ⊢ <;> omega
  have mem : k ∈ order := by obtain ⟨k,r⟩ := k; cases k <;> cases r <;> decide
  simpa [charge,mem] using one order (by decide)

private theorem gather_io (s : Memory (8*K) F) (k : Key) (j : Fin 9) :
    (RegisterMap.gather (layout k) s).reg (port j)=s.reg (port j) := by
  simp [RegisterMap.gather]

private theorem scatter_io (u : Memory K F) (e : Fin (9+8*K) → Word) (k : Key) (j : Fin 9) :
    (RegisterMap.store (layout k) e u).reg (port j)=u.reg (port j) := by
  change RegisterMap.words (layout k) e u.reg (port j)=u.reg (port j)
  rw [← public_port (K:=K) k j, RegisterMap.inside]

private theorem gather_input (r : Request) {s : Memory (8*K) F} (k : Key) (inp : r.input s) :
    r.input (RegisterMap.gather (layout k) s) := by
  have xy {p} (h : Argument s p) : Argument (RegisterMap.gather (layout k) s) p :=
    ⟨(gather_io s k 1).trans h.1,(gather_io s k 2).trans h.2⟩
  cases r with
  | edit | contact => exact xy inp
  | vertical => obtain ⟨a,b,h,positive,div⟩ := inp; exact ⟨a,b,xy h,positive,div⟩

private theorem scatter_reply (u : Memory K F) (e : Fin (9+8*K) → Word) (k : Key)
    {a} (reply : PointReply u a) : PointReply (RegisterMap.store (layout k) e u) a := by
  cases a with
  | none => exact (scatter_io u e k 0).trans reply
  | some p => exact ⟨(scatter_io u e k 0).trans reply.1,(scatter_io u e k 1).trans reply.2.1,
      (scatter_io u e k 2).trans reply.2.2⟩

private theorem retained_size {P : Program K F} (h : Spec P I C) {B cr m n}
    (rep : invariant I B cr m) (bound : ∀ j, (B j).card ≤ n) :
    m.size ≤ 8*C*(1+n) := by
  obtain ⟨H,w,_,heap,_,valid⟩ := rep
  have cap (j : Key) : (H j).keys.card ≤ C*(1+n) :=
    (h.size _ _ _ (valid j)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (bound j) _))
  change m.heap.keys.card ≤ _
  rw [heap,Nat.mul_assoc]
  exact join_bound H _ cap order

private theorem family_call {P : Program K F} (h : Spec P I C) (r : Request) (k : Key)
    {s : Memory (8*K) F} {B cr n} (rep : invariant I B cr (saved s)) (cap : ∀ j, (B j).card ≤ n)
    (leg : r.legal (B k)) (inp : r.input s) :
    ∃ t credit cost a, (RegisterMap.program (r.routine P) (layout k)).Runs s t cost (9*C*(1+n)) ∧
      invariant I (Function.update B k (r.after (B k))) credit (saved t) ∧
      r.result (B k) cr credit t a ∧ cost+credit ≤ cr+C*logBudget (B k).card := by
  obtain ⟨H,w,indep,heap,rfl,valid⟩ := rep
  let m := RegisterMap.gather (layout k) s
  have regs : m.extra = (part (saved s) H k).reg := by
    funext j
    change s.reg (layout k (Fin.natAdd 9 j)) = _
    rw [private_port]; rfl
  have rep₀ : I (B k) (w k) ⟨m.extra,H k⟩ := by rw [regs]; exact valid k
  obtain ⟨u,row,subCredit,cost,a,localRun,rows,dis,post,result,pay⟩ :=
    h.call r (B k) (w k) m (H k) (others H k) (heap.trans (split indep k)) (disjoint_others indep k)
      rep₀ leg (gather_input r k inp)
  let t := RegisterMap.store (layout k) s.reg u
  have run := RegisterMap.runs (r.routine P) (layout k) s.reg localRun
  rw [show RegisterMap.store (layout k) s.reg m = s from RegisterMap.store_gather ..] at run
  let H' := Function.update H k row
  let w' := Function.update w k subCredit
  have ⟨indep',heap'⟩ := replace indep k row dis
  have bank (j : Key) : I (Function.update B k (r.after (B k)) j) (w' j) (part (saved t) H' j) := by
    by_cases eq : j=k
    · subst j
      have eqs : part (saved t) H' k = ⟨u.extra,row⟩ := by
        simp only [part,H',Function.update_self,Store.mk.injEq,and_true]
        funext b
        change RegisterMap.words (layout k) s.reg u.reg (Fin.natAdd 9 (privateReg k b))=_
        rw [←private_port,RegisterMap.inside]; rfl
      simpa [w',eqs] using post
    · have eqs : part (saved t) H' j=part (saved s) H j := by
        simp only [part,H',Function.update_of_ne eq,Store.mk.injEq,and_true]
        funext b
        exact RegisterMap.outside _ _ _ (separate (Ne.symm eq) b)
      simpa [w',Function.update_of_ne eq,eqs] using valid j
  have cap' (j : Key) : (H j).keys.card ≤ C*(1+n) :=
    (h.size _ _ _ (valid j)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (cap j) _))
  have othercap : (others H k).keys.card ≤ 8*(C*(1+n)) :=
    (join_bound H _ cap' _).trans (Nat.mul_le_mul_right _ (List.length_filter_le ..))
  have owncap := Nat.mul_le_mul_left C (Nat.add_le_add_left (cap k) 1)
  have creditEq : charge w'+w k=charge w+subCredit := charge_change ..
  refine ⟨t,charge w',cost,a,run.mono le_rfl (by nlinarith),⟨H',w',indep',rows.trans heap'.symm,rfl,bank⟩,?_,by omega⟩
  cases r with
  | edit => trivial
  | vertical | contact =>
    obtain ⟨same,reply,ok⟩ := result
    exact ⟨by omega,scatter_reply _ _ _ reply,ok⟩

theorem copies_spec {P : Program K F} (h : Spec P I C) :
    ChartEdits.Spec (operations P) (invariant I) (9*C) := by
  have factor : C ≤ 9*C := by omega
  constructor
  · obtain ⟨cr,empty⟩ := h.initial
    refine ⟨charge (fun _ => cr),fun _ => ∅,fun _ => cr,fun _ _ _ => Finmap.disjoint_empty _,?_,rfl,?_⟩
    · simp [joinRows,order,Frame.all]
    · intro k
      simpa [charts,chartSet_eq,part] using empty
  · intro B cr m n rep cap
    exact (retained_size h rep cap).trans (Nat.mul_le_mul_right _ (by omega))
  · intro S cr
    constructor
    intro k b s x rep arg
    let j : Key := (k,b)
    obtain ⟨t,c,cost,a,run,post,⟨same,out,answer⟩,pay⟩ :=
      family_call h (.vertical x) j rep (fun i => (chartCard S i.1 i.2).le) trivial arg
    subst c
    have bound := Nat.le_of_add_le_add_right (show cost+cr ≤ C*logBudget S.card+cr by
      simpa [charts,Nat.add_comm] using pay)
    exact ⟨t,a,run.mono (bound.trans (Nat.mul_le_mul_right _ factor)) le_rfl,
      by simpa [Request.after] using post,answer,out⟩
  · intro S cr
    constructor
    intro k b s q rep arg
    let j : Key := (k,b)
    obtain ⟨t,c,cost,a,run,post,⟨same,out,answer⟩,pay⟩ :=
      family_call h (.contact q) j rep (fun i => (chartCard S i.1 i.2).le) trivial arg
    subst c
    have bound := Nat.le_of_add_le_add_right (show cost+cr ≤ C*logBudget S.card+cr by
      simpa [charts,Nat.add_comm] using pay)
    exact ⟨t,a,run.mono (bound.trans (Nat.mul_le_mul_right _ factor)) le_rfl,
      by simpa [Request.after] using post,out,answer⟩
  · intro k er B cr s p n rep cap leg arg
    obtain ⟨t,c,cost,_,run,post,_,pay⟩ := family_call h (.edit er p) k rep cap leg arg
    exact ⟨t,c,cost,run,post,pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ factor) _)⟩

/-- Construct the eight-chart store on a shared heap from a single physical
upper-envelope program with the framed operation bounds. -/
theorem chartStore_spec {P : Program K F} (h : Spec P I C) :
    (ChartEdits.store (operations P)).Spec (ChartEdits.invariant (invariant I)) (8*(9*C+24)) :=
  ChartEdits.store_spec (copies_spec h)

theorem realizes {P : Program K F} (h : Spec P I C) : HullProgram.ExistsWithBounds :=
  (ChartEdits.store (operations P)).realizes (chartStore_spec h)

end DCH.Primal.Physical.SingleChart
