module

public import DCH.Hull.ChartQueryPorts
public import DCH.Hull.ChartProtection
import Mathlib.Tactic

/-! A reduction from a physically maintained query index to the public
dynamic hull. The remaining program comprises the two physical edits of
one chart, including global rebuilding. It has no query entry points. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine HeapFrame Parametric IntervalTree
open IntervalTree.Sentinels.Symbolic
open RecordKeys.VerticalPathMachine (Kept)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}

/-- The doubling invariant comes from the current-size rebuild in §3.3.
The abstract heap and the history need not be physically stored as words. -/
def Indexed (X : Index hp) (root : Fin K) (B : Finset Point) (m : Store K 6) :=
  ∃ a n, hp.rep a B n ∧ n ≤ 2*B.card ∧
    Closed (Arena.project m.heap) (m.reg root) ∧ X.At (Arena.project m.heap) (m.reg root) a B

/-- A single physical updater can have any private invariant and credits.
It maintains both that invariant and an index for the new live set. -/
structure Edits (X : Index hp) (root : Fin K) (edit : Bool → Routine (9+K) 6)
    (I : Rep K 6) (C : ℕ) : Prop where
  initial : ∃ cr, I ∅ cr ⟨fun _ => .nil,∅⟩
  size : ∀ B cr m, I B cr m → Indexed X root B m → m.size ≤ C*(1+B.card)
  call : ∀ er p B cr (s : Memory K 6) (owned frame : Rows 6),
    s.heap=owned ∪ frame → owned.Disjoint frame → I B cr ⟨s.extra,owned⟩ →
    Indexed X root B ⟨s.extra,owned⟩ → (editOp er p).legal B → Argument s p →
    ∃ t owned' credit cost,
      (edit er).Runs s t cost (C*(1+B.card)+frame.keys.card) ∧
      t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
      I ((editOp er p).apply B) credit ⟨t.extra,owned'⟩ ∧
      Indexed X root ((editOp er p).apply B) ⟨t.extra,owned'⟩ ∧
      cost+credit ≤ cr+C*logBudget B.card

abbrev scratch (X : Index hp) := (X.kv+4) + (X.kc+4)

def program (X : Index hp) (root : Fin K) (edit : Bool → Routine (9+K) 6) :
    SingleChart.Program (K+scratch X) 6 where
  edit er := RegisterMap.program (edit er) (editLayout K (scratch X))
  vertical := linked root (Nat.le_add_right (X.kv+4) (X.kc+4)) (wide X.vertical)
  contact := linked root (Nat.le_add_left (X.kc+4) (X.kv+4)) (wide X.contact)

def invariant (X : Index hp) (root : Fin K) (I : Rep K 6) : Rep (K+scratch X) 6 :=
  fun B cr m => I B cr m.base ∧ Indexed X root B m.base

def factor (X : Index hp) (C : ℕ) := C + X.price*(2*hp.factor+3) + 2 + widthCost X.kv + widthCost X.kc

private theorem budget {n b c t : ℕ} (X : Index hp) (dense : n ≤ 2*b)
    (contacts : t ≤ hp.factor*logBudget n) :
    X.price*logBudget n + widthCost X.kv + 2 ≤ factor X c * logBudget b ∧
    X.price*(t+1) + widthCost X.kc + 2 ≤ factor X c * logBudget b ∧
    c*(1+b) + (X.price*logBudget n + 1) ≤ factor X c * (1+b) := by
  have log := Rebuild.logBudget_twice (dense.trans (Nat.le_succ _))
  have pos : 1 ≤ logBudget b := Nat.le_add_right 1 _
  have lin : logBudget b ≤ 1+b := Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self) _
  have count : logBudget n ≤ 2*logBudget b := by omega
  have pt := Nat.mul_le_mul_left X.price count
  have cp := Nat.mul_le_mul_left X.price
    (contacts.trans (Nat.mul_le_mul_left hp.factor count))
  have rows := Nat.mul_le_mul_left X.price (show logBudget n ≤ 2*(1+b) by omega)
  have v := Nat.mul_le_mul_left (widthCost X.kv) pos
  have u := Nat.mul_le_mul_left (widthCost X.kc) pos
  unfold factor
  refine ⟨?_,?_,?_⟩
  · nlinarith only [pt,pos,v,Nat.zero_le (widthCost X.kc*logBudget b),Nat.zero_le (c*logBudget b),Nat.zero_le (X.price*hp.factor*logBudget b),
      Nat.zero_le (X.price*logBudget b)]
  · nlinarith only [cp,pos,u,Nat.zero_le (widthCost X.kv*logBudget b),Nat.zero_le (c*logBudget b),Nat.mul_le_mul_left X.price pos,Nat.zero_le X.price]
  · nlinarith only [rows,Nat.zero_le (widthCost X.kv*(1+b)),
      Nat.zero_le (widthCost X.kc*(1+b)),Nat.zero_le X.price,Nat.zero_le (X.price*hp.factor),
      Nat.zero_le (X.price*b),Nat.zero_le (X.price*hp.factor*b),Nat.zero_le b]

private theorem lifted {s : Memory K 6} {owned frame : Rows 6}
    (union : s.heap=owned ∪ frame) : Kept (Arena.project owned) (Arena.project s.heap) ∧ s.size ≤ owned.keys.card+frame.keys.card := by
  constructor
  · intro i row read
    rw [Arena.project_lookup] at read
    obtain ⟨v,rd,eq⟩ := Option.map_eq_some_iff.mp read
    rw [Arena.project_lookup,union,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
    exact congrArg some eq
  · unfold Store.size
    rw [union,Finmap.keys_union]
    exact Finset.card_union_le ..

/-- All query and edit calls have the same frame and amortization convention.
For a query the incoming credit is unchanged. -/
theorem spec {X : Index hp} {root : Fin K} {edit I C}
    (h : Edits X root edit I C) (init : Indexed X root ∅ ⟨fun _ => .nil,∅⟩) :
    SingleChart.Spec (program X root edit) (invariant X root I) (factor X C) := by
  have le : C ≤ factor X C := by unfold factor; omega
  constructor
  · obtain ⟨cr,ok⟩ := h.initial
    exact ⟨cr,ok,init⟩
  · rintro B cr m ⟨v,idx⟩
    exact (h.size B cr m.base v idx).trans (Nat.mul_le_mul_right _ le)
  rintro req B cr s owned frame union dis ⟨v,idx⟩ legal arg
  let m : Store K 6 := ⟨retained (K:=K) (L:=scratch X) s,owned⟩
  have sz : owned.keys.card ≤ C*(1+B.card) := h.size B cr m v idx
  have ok : Indexed X root B m := idx
  obtain ⟨a,n,rep,dense,closed,loc⟩ := ok
  obtain ⟨keep,rows⟩ := lifted union
  have costs (p : Point) := budget (c:=C) X dense (hp.contact_ok rep p).2
  cases req with
  | edit er p =>
    let z := RegisterMap.gather (editLayout K (scratch X)) s
    obtain ⟨t,new,credit,cost,run,heap,apart,post,indexed,pay⟩ :=
      h.call er p B cr z owned frame union dis v idx legal arg
    obtain ⟨u,go,held,preserved⟩ := edit_runs (edit er) s run
    refine ⟨u,new,credit,cost,none,go.mono le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _),held.trans heap,apart,?_,trivial,
      pay.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩
    change I _ credit ⟨retained (K:=K) (L:=scratch X) u,new⟩ ∧
      Indexed X root _ ⟨retained (K:=K) (L:=scratch X) u,new⟩
    rw [preserved]
    exact ⟨post,indexed⟩
  | vertical x =>
    obtain ⟨num,den,coords,pos,rfl⟩ := arg
    let q : Ratio := ⟨num,den,pos⟩
    obtain ⟨u,b,run,heap,preserved,out,ans⟩ :=
      linked_runs root (Nat.le_add_right (X.kv+4) (X.kc+4)) (wide X.vertical) s (num,den) coords
        (X.price*logBudget n+widthCost X.kv) (X.price*logBudget n+1) (DirectionalAnswer B q.value) (by
          intro z eq ptr x y
          have same : z.size=s.size := congrArg (fun k : Rows 6 => k.keys.card) eq
          rw [←same]
          apply wide_runs X.vertical z (h:=Arena.project owned) (by rw [ptr];exact closed)
            (by rw [eq];exact keep) (num,den) x y
          intro r held link num' den'
          apply X.vertical_runs r q rep _ num' den'
          rw [link,ptr]
          exact X.mono loc held)
    have cap := costs (num,den)
    refine ⟨u,owned,cr,_,b,run.mono le_rfl (by have := cap.2.2; omega),heap.trans union,dis,
      ?_,⟨rfl,out,ans⟩,by have := cap.1; omega⟩
    change I B cr ⟨retained (K:=K) (L:=scratch X) u,owned⟩ ∧
      Indexed X root B ⟨retained (K:=K) (L:=scratch X) u,owned⟩
    rw [preserved]
    exact ⟨v,idx⟩
  | contact p =>
    obtain ⟨u,b,run,heap,preserved,out,ans⟩ :=
      linked_runs root (Nat.le_add_left (X.kc+4) (X.kv+4)) (wide X.contact) s p arg
        (X.price*((hp.contact a p).time+1)+widthCost X.kc) 1
        (fun b => (Envelope.activity B p).Nonempty → BoundAnswer B p b) (by
          intro z eq ptr x y
          have same : z.size=s.size := congrArg (fun k : Rows 6 => k.keys.card) eq
          rw [←same]
          apply wide_runs X.contact z (h:=Arena.project owned) (by rw [ptr];exact closed)
            (by rw [eq];exact keep) p x y _ 0
          intro r held link x' y'
          have valid : X.At r.heap (r.reg (VerticalFold.smallPort X.kc 0)) a B := by
            rw [link,ptr];exact X.mono loc held
          obtain ⟨t,go,rest⟩ := X.contact_runs r p rep valid x' y'
          exact ⟨t,_,go,rest.1,rest.2,(hp.contact_ok rep p).1⟩)
    have cap := costs p
    refine ⟨u,owned,cr,_,b,run.mono le_rfl (by have := cap.2.2; omega),heap.trans union,dis,
      ?_,⟨rfl,out,ans⟩,by have := cap.2.1; omega⟩
    change I B cr ⟨retained (K:=K) (L:=scratch X) u,owned⟩ ∧
      Indexed X root B ⟨retained (K:=K) (L:=scratch X) u,owned⟩
    rw [preserved]
    exact ⟨v,idx⟩

end DCH.Primal.Physical.ChartIndex
