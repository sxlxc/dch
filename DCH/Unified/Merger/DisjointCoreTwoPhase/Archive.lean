module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (keys_insert_eq)
namespace Archive

/-- Reuse the popped header. Port 1 holds the new handle, port 2 the
closed flags and ports 3 and 4 the archive neighbors. -/
def publish : Splitter.Micro := .seqList [
  .read 0 2 5,.read 0 3 6,.clear 7,.write 5 3 7,.write 6 3 7,
  .write 0 0 3,.write 0 1 4,.write 0 4 1,.write 0 6 2,
  .write 0 7 7,.write 0 8 7,.write 0 9 7]

def suspend (z : SiteData) (root : Word) (phi : ℕ) (g : Heap) :=
  {z.install root phi g with closed := true}

def clean (f : Heap) (z : SiteData) (p q : Word) :=
  ((f.insert z.lo.addr (boundRow z.lo)).insert z.hi.addr (boundRow z.hi)).insert
    z.addr (siteRow z p q)

structure Detached (f : Heap) (z : SiteData) : Prop where
  header : ∃ p q l r w, f.lookup z.addr = some (siteRow z p q l r w)
  lo : ∃ a, f.lookup z.lo.addr = some (boundRow z.lo a)
  hi : ∃ b, f.lookup z.hi.addr = some (boundRow z.hi b)
  left : z.addr ≠ z.lo.addr
  right : z.addr ≠ z.hi.addr
  distinct : z.lo.addr ≠ z.hi.addr

variable {z : SiteData} {f : Heap}

theorem publish_runs {s : Splitter.Mem} (ready : Detached s.heap z)
    (cur : s.reg 0 = .ptr z.addr) (phi : ℕ) (g : Heap)
    (flags : s.reg 2 = (suspend z (s.reg 1) phi g).flags) :
    ∃ t, (publish.toRoutine 27).Runs s t 23 s.size ∧
      t.heap = clean s.heap (suspend z (s.reg 1) phi g) (s.reg 3) (s.reg 4) ∧
      t.reg 0 = s.reg 0 := by
  obtain ⟨⟨p,q,l,r,w,h⟩,⟨a,lo⟩,⟨b,hi⟩,left,right,dist⟩ := ready
  let y := suspend z (s.reg 1) phi g
  let t : Splitter.Mem := ⟨(((s.put 5 (.ptr z.lo.addr)).put 6 (.ptr z.hi.addr)).put 7 .nil).reg,
    clean s.heap y (s.reg 3) (s.reg 4)⟩
  have lptr : siteRow z p q l r w 2 = .ptr z.lo.addr := rfl
  have rptr : siteRow z p q l r w 3 = .ptr z.hi.addr := rfl
  have reset (d : BoundRec) (x : Word) :
      Function.update (boundRow d x) 3 .nil = boundRow d := by funext j;fin_cases j <;> rfl
  have row : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (siteRow z p q l r w) 0
        (s.reg 3)) 1 (s.reg 4)) 4 (s.reg 1)) 6 y.flags) 7 .nil) 8 .nil) 9 .nil =
      siteRow y (s.reg 3) (s.reg 4) := by funext j;fin_cases j <;> rfl
  change s.reg 2 = y.flags at flags
  have ev : publish.exec s = some t := by
    simp +decide [publish,Step.seqList,Step.exec,Store.put,cur,h,lo,hi,lptr,rptr,reset,
      Finmap.lookup_insert_of_ne _ dist.symm,Finmap.lookup_insert_of_ne _ left,
      Finmap.lookup_insert_of_ne _ right,flags,row,t]
    rfl
  exact ⟨t,(Step.sound _ _ ev).1,rfl,rfl⟩

theorem clean_fields (ready : Detached f z) (root : Word) (phi : ℕ) (g : Heap) (p q : Word) :
    let y := suspend z root phi g
    let h := clean f y p q
    h.lookup y.addr = some (siteRow y p q) ∧
    h.lookup y.lo.addr = some (boundRow y.lo) ∧ h.lookup y.hi.addr = some (boundRow y.hi) ∧
    h.keys = f.keys ∧
    ∀ i, i ≠ y.addr → i ≠ y.lo.addr → i ≠ y.hi.addr → h.lookup i = f.lookup i := by
  intro y h
  obtain ⟨⟨_,_,_,_,_,lk⟩,⟨_,a⟩,⟨_,b⟩,left,right,dis⟩ := ready
  refine ⟨Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ left.symm).trans
    ((Finmap.lookup_insert_of_ne _ dis).trans (Finmap.lookup_insert _)),
    (Finmap.lookup_insert_of_ne _ right.symm).trans (Finmap.lookup_insert _),?_,?_⟩
  · unfold h clean
    rw [keys_insert_eq,keys_insert_eq,keys_insert_eq]
    exact (by
      have mem {i r} (m : f.lookup i = some r) := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some m)
      change insert z.addr (insert z.hi.addr (insert z.lo.addr f.keys)) = _
      rw [Finset.insert_eq_of_mem (mem a),Finset.insert_eq_of_mem (mem b),
        Finset.insert_eq_of_mem (mem lk)])
  intro i x l r
  exact (Finmap.lookup_insert_of_ne _ x).trans ((Finmap.lookup_insert_of_ne _ r).trans
    (Finmap.lookup_insert_of_ne _ l))

def routine := embed (publish.toRoutine 27)

theorem routine_runs {s : State} (ready : Detached s.heap z)
    (cur : (low s).reg 0 = .ptr z.addr) (phi : ℕ) (g : Heap)
    (flags : (low s).reg 2 = (suspend z ((low s).reg 1) phi g).flags) :
    ∃ t, routine.Runs s t 23 s.size ∧ saved t = saved s ∧
      t.heap = clean s.heap (suspend z ((low s).reg 1) phi g) ((low s).reg 3) ((low s).reg 4) ∧
      (low t).reg 0 = .ptr z.addr := by
  obtain ⟨u,go,h,ptr⟩ := publish_runs ready cur phi g flags
  obtain ⟨t,call,out,bank⟩ := embed_runs go
  have heap : t.heap = u.heap := congrArg Store.heap out
  exact ⟨_,call,bank,heap.trans h,by rw [out,ptr,cur]⟩

end Archive

end DCH.Unified.Merger.DisjointCoreTwoPhase
