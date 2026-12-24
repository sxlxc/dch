module

public import DCH.Unified.Merger.MergerInit.Tests
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine
open DCH.Perturb.Sparse.Physical (encode)

/-- Field 9 owns the stack. Field 5 encodes positive (opening) and negative
(closing) polarity. The other fields are a directly readable symbolic column. -/
inductive Trace (h : Rows 10) : Word → List Event → Prop
  | nil : Trace h .nil []
  | snoc {i r x} {b : Bool} {xs} (lk : h.lookup i = some r) (col : SymXRow h i x)
      (flag : r 5 = value (if b then .gt else .lt))
      (tail : Trace h (r 9) xs) : Trace h (.ptr i) (xs ++ [(x,b)])

theorem Trace.mono {h g : Rows 10} {w : Word} {xs : List Event}
    (a : Trace h w xs) (inc : Seed.Contains h g) : Trace g w xs := by
  have pt {i p} (z : TaggedPointRow h i p) : TaggedPointRow g i p := by
    obtain ⟨r,l,b⟩ := z;exact ⟨r,inc _ _ l,b⟩
  induction a with
  | nil => exact .nil
  | @snoc i r x b xs lk col flag _ ih =>
    refine .snoc (inc _ _ lk) ?_ flag ih
    cases x with
    | point =>
      obtain ⟨v,j,l,a,c,m⟩ := col
      exact ⟨v,j,inc _ _ l,a,c,pt m⟩
    | meet =>
      obtain ⟨v,j,k,l,m,z,a,c,d,e,f,u,w,y,t⟩ := col
      exact ⟨v,j,k,l,m,inc _ _ z,a,c,d,e,f,pt u,pt w,pt y,pt t⟩

structure Stack (f h : Rows 10) (w : Word) (es : List Event) : Prop where
  trace : Trace h w es
  rows : ∃ a ads, h = a ∪ f ∧ a.Disjoint f ∧ a.keys = ads.toFinset ∧ ads.Nodup ∧
    ads.length = es.length ∧ Spine 9 a w ads ∧
    ∀ i r, a.lookup i = some r → ∀ j k, r j = .ptr k → k ∈ h.keys

variable {h f : Rows 10} {w : Word} {es : List Event}

theorem Stack.empty (h : Rows 10) : Stack h h .nil [] :=
  ⟨.nil,∅,[],by simp,fun _ m _ => Finmap.notMem_empty m,by simp,by simp,rfl,rfl,by simp⟩

theorem Stack.inc (a : Stack f h w es) : Seed.Contains f h := by
  obtain ⟨_,_,rfl,d,_⟩ := a.rows
  exact fun _ _ => under d

theorem Stack.head (a : Stack f h w es) {j} (e : w = .ptr j) : j ∈ h.keys := by
  have path := a.trace
  cases path with
  | nil => contradiction
  | snoc l _ _ _ =>
    cases e;exact Finmap.mem_of_lookup_eq_some l

theorem Stack.push (a : Stack f h w es) {r : Row} {i : ℕ} (fresh : i ∉ h)
    {x : SymX} {b : Bool} (col : SymXRow (h.insert i r) i x)
    (flag : r 5 = value (if b then .gt else .lt)) (link : r 9 = w)
    (safe : ∀ j k, r j = .ptr k → k ∈ h.keys) :
    Stack f (h.insert i r) (.ptr i) (es ++ [(x,b)]) := by
  have more : Seed.Contains h (h.insert i r) := fun j _ l =>
    (Finmap.lookup_insert_of_ne _ (fun (e : j = i) => fresh (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l
  refine ⟨.snoc (Finmap.lookup_insert _) col flag (link.symm ▸ a.trace.mono more),?_⟩
  obtain ⟨g,ads,rfl,dis,keys,nd,len,path,cl⟩ := a.rows
  rw [Finmap.mem_union,not_or] at fresh
  have new : i ∉ ads := by rw [← List.mem_toFinset,← keys];exact fresh.1
  refine ⟨g.insert i r,i::ads,rows_insert_union fresh.2,rows_disjoint_insert_left dis fresh.2,
    by rw [keys_insert_eq,keys,List.toFinset_cons],List.nodup_cons.mpr ⟨new,nd⟩,by simp [len],
    ⟨rfl,r,Finmap.lookup_insert _,?_⟩,?_⟩
  · rw [link]; exact path.mono fun _ m => Finmap.lookup_insert_of_ne _ (fun e => new (e ▸ m))
  intro u v lk j k ptr
  rw [keys_insert_eq]
  apply Finset.mem_insert_of_mem
  by_cases e : u = i
  · subst u;rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact safe j k ptr
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact cl _ _ lk j k ptr

def meetRow (a b c d flag prev : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _ => .nil) 0 (.scalar 1)) 1 a) 2 b) 3 c) 4 d) 5 flag) 9 prev

def emit : Step 16 10 := .seqList [.alloc 6,.write 6 0 14,.write 6 1 0,.write 6 2 2,
  .write 6 3 1,.write 6 4 3,.write 6 5 10,.write 6 9 7,.copy 6 7]

def emitted (s : Mem) : Mem :=
  let i := s.heap.keys.sup Nat.succ
  let row := meetRow (s.reg 0) (s.reg 2) (s.reg 1) (s.reg 3) (s.reg 10) (s.reg 7)
  ⟨((s.put 6 (.ptr i)).put 7 (.ptr i)).reg,s.heap.insert i row⟩

theorem emit_exec {s : Mem} (one : s.reg 14 = value .gt) : emit.exec s = some (emitted s) := by
  simp +decide [emit,Step.seqList,Step.exec,one,emitted,meetRow,Store.put,value,encode]

structure Quad (s : Mem) (a b : Segment) : Prop where
  x : point s.heap (s.reg 0) a.1
  y : point s.heap (s.reg 2) a.2
  z : point s.heap (s.reg 1) b.1
  w : point s.heap (s.reg 3) b.2

theorem emit_stack {s : Mem} {a b : Segment} (h : Stack f s.heap (s.reg 7) es)
    (p : Quad s a b) {flag : Bool} (v : s.reg 10 = value (if flag then .gt else .lt)) :
    Stack f (emitted s).heap ((emitted s).reg 7) (es ++ [(.meet a.1 a.2 b.1 b.2,flag)]) := by
  obtain ⟨x,hx,px⟩ := p.x
  obtain ⟨y,hy,py⟩ := p.y
  obtain ⟨z,hz,pz⟩ := p.z
  obtain ⟨u,hu,pu⟩ := p.w
  let i := s.heap.keys.sup Nat.succ
  let r := meetRow (s.reg 0) (s.reg 2) (s.reg 1) (s.reg 3) (s.reg 10) (s.reg 7)
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have inc {j q} (a : TaggedPointRow s.heap j q) : TaggedPointRow (s.heap.insert i r) j q := by
    obtain ⟨v,l,t⟩ := a
    exact ⟨v,(Finmap.lookup_insert_of_ne _ (fun (e : j = i) =>
      fr (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩))).trans l,t⟩
  have mem {j q} (a : TaggedPointRow s.heap j q) : j ∈ s.heap.keys := by
    obtain ⟨_,l,_⟩ := a;exact Finmap.mem_of_lookup_eq_some l
  rw [show (emitted s).reg 7 = .ptr i by simp [emitted,i,Store.put]]
  refine h.push (r:=r) fr ⟨r,x,y,z,u,Finmap.lookup_insert _,?_,?_,?_,?_,?_,
    inc px,inc py,inc pz,inc pu⟩ ?_ ?_ ?_
  all_goals try solve | simp [r,meetRow,hx,hy,hz,hu,v]
  intro j k ptr
  fin_cases j <;> simp [r,meetRow,hx,hy,hz,hu,v,value] at ptr
  · exact ptr ▸ mem px
  · exact ptr ▸ mem py
  · exact ptr ▸ mem pz
  · exact ptr ▸ mem pu
  exact h.head ptr

end Machine
end DCH.Unified.Merger.MergerInit
