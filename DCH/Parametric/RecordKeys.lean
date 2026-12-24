module

public import DCH.Parametric.SymbolicKeys
public import DCH.Parametric.TicketCalls
import Mathlib.Tactic

/-! A historical endpoint physically keeps its incident line references.
All exponents required by one separator comparison therefore lie in at
most eight immutable input records. Reading the records does not search
the epoch's coordinate dictionary. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Perturb Cslib.Algorithms.Lean
open scoped Classical

structure Powers where
  next : ℕ
  fresh : ℕ
  atId : ℕ→ℕ

def Powers.ready (s : Powers) := s.fresh=serialExponent 3 s.next ∧ ∀ i<s.next,s.atId i=serialExponent 3 i
def Powers.empty : Powers := ⟨0,3,fun _ => 0⟩
def Powers.append (s : Powers) : TimeM ℕ Powers :=
  ⟨⟨s.next+1,3*s.fresh,Function.update s.atId s.next s.fresh⟩,4⟩

theorem Powers.initial : Powers.empty.ready := ⟨rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
theorem Powers.extend {s : Powers} (h : s.ready) : s.append.ret.ready := by
  refine ⟨?_,?_⟩
  · change 3*s.fresh=serialExponent 3 (s.next+1);rw [serialExponent_succ,h.1,Nat.mul_comm]
  · intro i hi
    change i<s.next+1 at hi
    by_cases same : i=s.next
    · subst i;simpa [append] using h.1
    · change Function.update s.atId s.next s.fresh i=_;rw [Function.update_of_ne same];exact h.2 i (by omega)

structure Row where
  point : Point
  ticket : ℕ
  exponent : ℕ

def Row.read (s : Powers) (x : Ticket.Named) : Row := ⟨x.1,x.2,s.atId x.2⟩
def Row.ofPoint (tag : Point→ℕ) (p : Point) : Row := ⟨p,tag p,powers tag p⟩

theorem Row.read_ticket (s : Powers) (ok : s.ready) (tag : Point→ℕ) (p : Point) (old : tag p<s.next) :
    read s (p,tag p)=ofPoint tag p := by
  unfold read ofPoint powers
  rw [ok.2 _ old]

def rows (s : Powers) : List Ticket.Named → TimeM ℕ (List Row)
  | [] => ⟨[],1⟩
  | x::xs => let z := rows s xs; ⟨Row.read s x::z.ret,z.time+3⟩

theorem rows_ok (s : Powers) (ok : s.ready) (tag : Point→ℕ) (xs : List Point) (old : ∀ p∈xs,tag p<s.next) :
    let z := rows s (Ticket.named tag xs)
    z.ret=xs.map (Row.ofPoint tag) ∧ z.time=3*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨v,t⟩ := ih (fun a ha => old a (List.mem_cons_of_mem _ ha))
    change Row.read s (p,tag p)::(rows s (Ticket.named tag ps)).ret=_ ∧ (rows s (Ticket.named tag ps)).time+3=_
    rw [Row.read_ticket s ok tag p (old _ List.mem_cons_self),v,t,List.length_cons]
    exact ⟨rfl,by omega⟩

inductive Key
  | zero | bottom | top
  | crossing (a b : Row) (ordered : a.point.1<b.point.1)

def Key.logical : Key→Leaf
  | .zero => .zero | .bottom => .bottom | .top => .top
  | .crossing a b inc => .crossing ⟨a.point,b.point,inc⟩

def Key.origin : Key→List Row
  | .crossing a b _ => [a,b]
  | _ => []

def Key.edge (a b : Row) : Key :=
  if h : a.point.1<b.point.1 then .crossing a b h
  else if h : b.point.1<a.point.1 then .crossing b a h else .zero

@[simp] theorem Key.logical_edge (a b : Row) : (edge a b).logical=Symbolic.edge a.point b.point := by
  unfold edge Symbolic.edge;split <;> first | rfl | (split <;> rfl)

inductive Cut | key (a : Key) | separator (a b : Key)
def Cut.logical : Cut→Coord | .key a => .key a.logical.atom | .separator a b => .separator a.logical.atom b.logical.atom
def Cut.origin : Cut→List Row | .key a => a.origin | .separator a b => a.origin++b.origin

def lookup (p : Point) : List Row→ℕ
  | [] => 0
  | r::rs => if r.point=p then r.exponent else lookup p rs

def Row.Valid (tag : Point→ℕ) (r : Row) := r.ticket=tag r.point ∧ r.exponent=powers tag r.point

theorem lookup_valid {rs : List Row} {tag : Point→ℕ} (ok : ∀ r∈rs,r.Valid tag) {p : Point}
    (inRows : ∃ r∈rs,r.point=p) : lookup p rs=powers tag p := by
  induction rs with
  | nil => simp at inRows
  | cons r rs ih =>
    by_cases eq : r.point=p
    · rw [lookup,ite_eq_left eq,←eq];exact (ok _ List.mem_cons_self).2
    · rw [lookup,ite_eq_right eq]
      obtain ⟨a,ha,point⟩ := inRows
      exact ih (fun u m => ok _ (List.mem_cons_of_mem _ m)) ⟨a,(List.mem_cons.mp ha).resolve_left (fun z => eq (z ▸ point)),point⟩

def area (rs : List Row) : Set Point := {p | ∃ r∈rs,r.point=p}
theorem Key.support (k : Key) {rs : List Row} (sub : ∀ r∈k.origin,r∈rs) : Support.leaf (area rs) k.logical := by
  cases k with
  | zero | bottom | top => trivial
  | crossing a b h => exact ⟨⟨a,sub _ (by simp [origin]),rfl⟩,⟨b,sub _ (by simp [origin]),rfl⟩⟩

theorem Cut.support (c : Cut) {rs : List Row} (sub : ∀ r∈c.origin,r∈rs) : Support.coord (area rs) c.logical := by
  cases c with
  | key a => exact Support.leaf_atom (a.support sub)
  | separator a b => exact ⟨Support.leaf_atom (a.support (fun r m => sub r (List.mem_append_left _ m))),
      Support.leaf_atom (b.support (fun r m => sub r (List.mem_append_right _ m)))⟩

theorem Key.origin_size (k : Key) : k.origin.length≤2 := by cases k <;> simp [origin]
theorem Cut.origin_size (c : Cut) : c.origin.length≤4 := by
  cases c with
  | key a => exact a.origin_size.trans (by decide)
  | separator a b => exact (List.length_append ..) ▸ Nat.add_le_add a.origin_size b.origin_size

/-- Every source of an ordinate in the sparse expression is a field of
one of the two operands. At most eight three-word rows can be inspected
per exponent, with two coordinate comparisons and a branch per row. -/
def decideCut (a b : Cut) : TimeM ℕ Ordering :=
  let rs := a.origin++b.origin
  let raw := compare (fun p => lookup p rs) a.logical b.logical
  ⟨raw.ret,40*raw.time+20⟩

theorem decideCut_ok {tag : Point→ℕ} (a b : Cut) (va : ∀ r∈a.origin,r.Valid tag) (vb : ∀ r∈b.origin,r.Valid tag) :
    let out := decideCut a b
    let raw := compare (powers tag) a.logical b.logical
    out.ret=raw.ret ∧ out.time=40*raw.time+20 ∧ (a.origin++b.origin).length≤8 := by
  let rs := a.origin++b.origin
  have same : ∀ p∈area rs,lookup p rs=powers tag p :=
    fun _ m => lookup_valid (fun r mem => (List.mem_append.mp mem).elim (va r) (vb r)) m
  have eq := Support.compare_eq same (a.support (fun _ m => List.mem_append_left _ m)) (b.support (fun _ m => List.mem_append_right _ m))
  simp only [decideCut,show a.origin++b.origin=rs from rfl,eq]
  exact ⟨trivial,trivial,(List.length_append ..) ▸ Nat.add_le_add a.origin_size b.origin_size⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
