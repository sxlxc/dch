module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentHeader
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open GuardWindowBridge Schedule
open scoped Classical

def pushHalf (b : Bool) : Machine :=
  .seq (port 27) ((copyEnd b).toRoutine (port 27)) ((putHalf b).toRoutine (port 27))

def withFragment (b : Bool) : Machine := .seq (port 27) (emit b) (pushHalf b)

structure Fragment (s t : State) (b : Bool) (c : Contact) (v : Loc) (i j k n : ℕ) : Prop where
  line : i ∉ s.heap
  bound : j ∉ s.heap.insert i (lineRow (mirror c b v i))
  cut : k ∉ (s.heap.insert i (lineRow (mirror c b v i))).insert j (boundRow (reverseEnd c b v i j))
  header : let d := reverseEnd c b v i j
    n ∉ ((s.heap.insert i (lineRow (mirror c b v i))).insert j (boundRow d)).insert k (boundRow (cutEnd d k))
  heap : let d := reverseEnd c b v i j
    t.heap = (((s.heap.insert i (lineRow (mirror c b v i))).insert j (boundRow d)).insert k
      (boundRow (cutEnd d k))).insert n (half b d k n (saved s (linkSource b)))
  head : t.reg (port 0) = s.reg (port 0)
  bank : saved t = Function.update (saved s) (destination b) (.ptr n)

variable {s t : State} {b : Bool} {c : Contact} {v : Loc} {phy : Heap}
    {pool : Finset Point} {es : Entries} {xs : List Event} {i j k n : ℕ}

theorem pushHalf_runs (out : Emitted s c b v phy pool es xs) :
    ∃ t i j k n, (pushHalf b).Runs s t 53 (s.size+4) ∧ Fragment s t b c v i j k n := by
  obtain ⟨u,i,j,one,hp,fi,fj,p,x,y,z,head,bank⟩ := copyEnd_runs out out.oppositeCache
  obtain ⟨t,k,n,two,fk,fn,heap,pos,keep⟩ :=
    putHalf_runs (d:=reverseEnd c b v i j) b p x y z
  rw [hp] at fk fn heap
  rw [bank] at heap keep
  exact ⟨t,i,j,k,n,(Routine.seq_runs (port 27) one two).mono le_rfl
    (by have := one.output_size;omega),fi,fj,fk,fn,heap,pos.trans head,keep⟩

theorem Fragment.contains (a : Fragment s t b c v i j k n) : Seed.Contains s.heap t.heap := by
  rw [a.heap]
  exact fun _ _ lk => Divide.include_insert a.header _ _ _ (Divide.include_insert a.cut _ _ _
    (Divide.include_insert a.bound _ _ _ (Divide.include_insert a.line _ _ _ lk)))

theorem Fragment.size (a : Fragment s t b c v i j k n) : t.size = s.size + 4 := by
  have add {h : Heap} {i} (r : TieBookWrapper.Row) (off : i ∉ h) :
      (h.insert i r).keys.card = h.keys.card + 1 :=
    DCH.Unified.JoinDelete.keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys])
  change t.heap.keys.card = s.heap.keys.card + 4
  rw [a.heap,add _ a.header,add _ a.cut,add _ a.bound,add _ a.line]

theorem Fragment.emitted (a : Fragment s t b c v i j k n) (out : Emitted s c b v phy pool es xs) :
    Emitted t c b v phy pool es xs := by
  have keep (x : Fin 10) : saved t (Emit.source x) = saved s (Emit.source x) := by
    rw [a.bank,Function.update_of_ne]
    intro eq
    have h := congrArg Fin.val eq
    cases b <;> simp [destination,Emit.source,cell,arg] at h <;> omega
  obtain ⟨e,q,l,r,key,ptr,seq,nd⟩ := out.event
  refine ⟨(keep 2).trans out.clear,a.contains _ _ out.row,a.contains _ _ out.oppositeCache,
    e,q,l,r,key,(keep 3).trans ptr,seq.move ?_,nd⟩
  intro x mem
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
  have lk := Emit.live seq y m
  exact (a.contains _ _ lk).trans lk.symm

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
