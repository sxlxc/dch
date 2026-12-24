module
public import DCH.Unified.Merger.DisjointCoreCreate.OwnerStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate MergerInit
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
abbrev Caches := TaggedPoint → ℕ

def First (C : Caches) : SymX → Word
  | .point v => .ptr (C v)
  | .meet _ _ a _ => .ptr (C a)

def Second (C : Caches) : SymX → Word
  | .point _ => .nil
  | .meet _ _ _ b => .ptr (C b)

def Saved (C : Caches) (h : Rows 10) (w : Word) (m : Marker) :=
  ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧
    (m.left ≠ m.origin → r 5 = First C m.left ∧ r 6 = Second C m.left) ∧
    (m.right ≠ m.origin → r 7 = First C m.right ∧ r 8 = Second C m.right)

theorem Saved.mono {C h w m k} (a : Saved C h w m) (sub : HeapSub h k) : Saved C k w m := by
  obtain ⟨i,r,e,l,y⟩ := a
  exact ⟨_,_,e,sub _ _ l,y⟩

inductive Stream (C : Caches) (h : Rows 10) : Word → List Marker → Prop
  | nil : Stream C h .nil []
  | cons {i r m ms} (lk : h.lookup i = some r)
      (origin : column h (r 3) m.origin) (left : column h (r 0) m.left)
      (right : column h (r 1) m.right) (stored : Saved C h (r 3) m)
      (tail : Stream C h (r 2) ms) : Stream C h (.ptr i) (m::ms)

theorem Stream.basic {C h w ms} (a : Stream C h w ms) : Selection.Candidates h w ms := by
  induction a with
  | nil => exact .nil
  | cons l o x y _ _ ih => exact .cons l o x y ih

/-- The restricted heap contains just opposite search nodes. Their field
seven points at the permanent locator, whose field two names the cache. -/
structure Source (C : Caches) (base f : Rows 10) : Prop where
  inc : HeapSub base f
  ref : ∀ {w p}, point base w p → ∃ i r j u, w = .ptr i ∧ f.lookup i = some r ∧
    r 7 = .ptr j ∧ f.lookup j = some u ∧ u 2 = .ptr (C p)

variable {C : Caches} {base f h : Rows 10} {s : Mem} {b : Sweep.Ports} {c : Slider}

theorem widen (a : Sweep.At base b s c) (inc : HeapSub base f) : Sweep.At f b s c :=
  ⟨a.prev.mono inc,a.cur.mono inc⟩

def cacheOf (i : R) : Step 16 10 := .seq (.read i 7 13) (.read 13 2 13)

def pair (b : Sweep.Ports) (j k : Fin 10) : Step 16 10 :=
  .ifEq b.prev 15 (.seq (cacheOf b.cur) (.write 9 j 13))
    (.seqList [cacheOf b.prev,.write 9 j 13,
      .ifEq b.cur 15 .skip (.seq (cacheOf b.cur) (.write 9 k 13))])

def paint (r : Row) (j k : Fin 10) (a d : Word) :=
  Function.update (Function.update r j a) k d

theorem pair_exec {i : ℕ} {r : Row} {j k : Fin 10} (src : Source C base f)
    (pos : Sweep.At base b s c) (nil : s.reg 15 = .nil)
    (addr : s.reg 9 = .ptr i) (lk : s.heap.lookup i = some r)
    (inc : HeapSub f s.heap) (fresh : i ∉ f) (ne : c.all ≠ []) (empty : r k = .nil) (dif : j ≠ k)
    (a d : TaggedPoint) :
    ∃ w, (pair b j k).exec s = some (⟨(s.put 13 w).reg,s.heap.insert i
      (paint r j k (First C (answer a d c)) (Second C (answer a d c)))⟩ : Mem) := by
  have hi : b.prev.val ≤ 7 := b.hi
  have nxt := b.next
  have cr : b.cur ≠ 13 := by simp [Fin.ext_iff];omega
  have blank (v : Word) : paint r j k v .nil = Function.update r j v := by
    unfold paint
    rw [Function.update_comm dif,← empty,Function.update_eq_self]
  rcases c with ⟨_|⟨x,xs⟩,_|⟨y,ys⟩⟩
  · exact (ne rfl).elim
  · have e : s.reg b.prev = .nil := pos.prev
    obtain ⟨u,q,v,z,p,l,t,m,n⟩ := src.ref (p:=y) pos.cur.head
    exact ⟨.ptr (C y),by simp +decide [pair,cacheOf,Step.exec,Store.put,e,nil,p,inc _ _ l,t,inc _ _ m,n,
      addr,lk,answer,First,Second,blank]⟩
  · have e : s.reg b.cur = .nil := pos.cur.head
    obtain ⟨u,q,v,z,p,l,t,m,n⟩ := src.ref (p:=x) pos.prev
    exact ⟨.ptr (C x),by simp +decide [pair,cacheOf,Step.seqList,Step.exec,Store.put,e,nil,p,inc _ _ l,t,inc _ _ m,n,
      addr,lk,answer,First,Second,blank,cr]⟩
  obtain ⟨u,q,v,z,p,l,t,m,n⟩ := src.ref (p:=x) pos.prev
  obtain ⟨u',q',v',z',p',l',t',m',n'⟩ := src.ref (p:=y) pos.cur.head
  have off (a) (mem : a ∈ f) (fresh : i ∉ f) : a ≠ i := fun eq => fresh (eq ▸ mem)
  refine ⟨.ptr (C y),?_⟩
  simp +decide [pair,cacheOf,Step.seqList,Step.exec,Store.put,p,p',nil,inc _ _ l,t,inc _ _ m,n,
    addr,lk,answer,First,Second,paint,cr,
    Finmap.lookup_insert_of_ne _ (off _ (Finmap.mem_of_lookup_eq_some l') fresh),
    Finmap.lookup_insert_of_ne _ (off _ (Finmap.mem_of_lookup_eq_some m') fresh),
    inc _ _ l',t',inc _ _ m',n']

end DCH.Unified.Merger.MergerInit.Retain
