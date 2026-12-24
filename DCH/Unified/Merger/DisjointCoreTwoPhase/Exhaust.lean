module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeBranch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DCH.Unified.JoinDelete
open scoped Classical

/-- With no contact, delete until the root itself is empty. In particular
there is no final delete on an empty tree. -/
def exhaust (back : Bool) : Machine :=
  repeatWhileNeq (port 0) (slot (arg 9)) (port 27) (embed (walkDelete back))

variable {s : State} {back : Bool} {f h : Heap} {n : ℕ}

theorem exhaust_runs {xs : SplitterIO.Entries}
    (rep : Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25)
      (traversal back xs) n h) (part : Split s.heap h f) (zero : saved s (arg 9) = .nil) :
    ∃ t k, (exhaust back).Runs s t k s.size ∧ saved t = saved s ∧
      t.heap = f ∧ t.reg (port 0) = .nil ∧ k ≤ walkReserve (traversal back xs) n + 1 := by
  induction xs generalizing s h n with
  | nil =>
    have emp : traversal back [] = [] := by cases back <;> rfl
    have root : s.reg (port 0) = .nil := (SplitterFast.root_nil rep).1.mpr emp
    have hp := (SplitterFast.root_nil rep).2 emp
    exact ⟨s,1,whileNeq_done (root.trans zero.symm),rfl,by rw [part.eq,hp,Finmap.empty_union],
      root,by omega⟩
  | cons x xs ih =>
    have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by
      intro eq
      have nil := (SplitterFast.root_nil rep).1.mp (eq.trans zero)
      cases back <;> simp [traversal] at nil
    obtain ⟨u,k,q,g,one,bank,split,tree,_,_,fee⟩ := walkOne rep part
    obtain ⟨t,j,more,keep,hp,root,pay⟩ := ih tree split (by rw [bank,zero])
    exact ⟨t,_,(whileNeq_step ne one more).mono le_rfl (by have := one.output_size;omega),
      keep.trans bank,hp,root,by omega⟩

def fragment (z : SiteData) : SiteData := Archive.suspend {z with inner := [], keys := []} .nil 0 ∅

def closeFragment : Machine := .seq (port 27) Archive.pause
  (.seq (port 27) (rCopy (slot (arg 8)) (port 0)) saveHeader)

def drainFragment (b : Bool) : Machine := .seq (port 27) (embed (load.toRoutine 27))
  (.seq (port 27) (exhaust b) closeFragment)

variable {z : SiteData} {p q l r w : Word}

structure NoContact (s : State) (z : SiteData) (back : Bool) (p q l r w : Word)
    (n : ℕ) (f : Heap) : Prop where
  inverted : (boundary z back).kind = .inverted
  anchor_ : saved s anchor = .ptr z.addr
  flags : saved s (arg 1) = {z with closed := true}.flags
  zero : saved s (arg 9) = .nil
  tail : saved s (arg 8) = w
  rep : Rep z.handle p q z.entries n z.storage
  part : Split s.heap z.storage f
  rows : Archive.Detached f z
  head : f.lookup z.addr = some (siteRow z p q l r)
  phi : z.splitterPhi = fastSplitter.openPhi z.entries n
  len : z.keys.length = z.inner.length

theorem drainFragment_runs (cur : (low s).reg 0 = .ptr z.addr)
    (a : NoContact s z back p q l r w n f) :
    ∃ t k, (drainFragment back).Runs s t k s.size ∧
      t.heap = Archive.clean f (fragment z) (saved s (arg 2)) (saved s (arg 3)) ∧
      saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      (low t).reg 0 = w ∧ k + siteReserve (fragment z) ≤ siteReserve z + 48 := by
  obtain ⟨u,one,bank,hp,root,i,j,_⟩ := load_runs cur ((swapSplit a.part).read a.head)
  have eq : traversal back (traversal back z.entries) = z.entries := by
    cases back <;> simp [traversal]
  have rep := a.rep
  rw [← root,← i,← j,← eq] at rep
  obtain ⟨v,k,two,keep,heap,nil,pay⟩ := exhaust_runs (s:=u) rep (hp.symm ▸ a.part)
    (by rw [bank,a.zero])
  have same := keep.trans bank
  obtain ⟨m,three,sv,clean,_⟩ := Archive.pause_runs (s:=v) (by rw [same,a.anchor_])
    (heap.symm ▸ a.rows) (by rw [same,a.flags]) 0 ∅
  rw [heap,nil,same] at clean
  let y := m.put (port 0) (saved m (arg 8))
  have four := rCopy_runs m (slot (arg 8)) (port 0)
  have fixed : saved y = saved s := by
    rw [← same,← sv]
    funext d
    exact Function.update_of_ne (apart d 0) ..
  obtain ⟨t,five,h,reg,save⟩ := saveHeader_runs (s:=y) (by rw [fixed,a.anchor_])
  have go := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three (Routine.seq_runs (port 27) four five)))
  refine ⟨t,_,go.mono le_rfl ?_,h.trans clean,by rw [save,fixed],?_,?_⟩
  · have := one.output_size
    have := two.output_size
    have := three.output_size
    have sz : y.size = m.size := rfl
    omega
  · rw [reg]
    exact (show (low y).reg 0 = saved m (arg 8) from rfl).trans (by rw [sv,same,a.tail])
  rw [eq,walkReserve,← a.phi,show z.entries.length = z.inner.length by
    simp [SiteData.entries,a.len]] at pay
  have free : siteReserve (fragment z) = 0 := by simp [fragment,siteReserve,Archive.suspend,SiteData.install]
  rw [free,siteReserve]
  omega

/-- A self pointer in field 7 distinguishes a temporary cut-to-cut band
from a paused site. The link in field 1 still stores the previous band. -/
def tagged (f : Heap) (z : SiteData) (a b : Word) :=
  (Archive.clean f z a b).insert z.addr (siteRow z a b (.ptr z.addr))

def allReversed (b : Bool) : Machine := .seq (port 27) (drainFragment b)
  (rWrite (slot anchor) 7 (slot anchor))

theorem allReversed_runs (cur : (low s).reg 0 = .ptr z.addr)
    (a : NoContact s z back p q l r w n f) :
    ∃ t k, (allReversed back).Runs s t k s.size ∧
      t.heap = tagged f (fragment z) (saved s (arg 2)) (saved s (arg 3)) ∧
      saved t = Function.update (saved s) (arg 3) (.ptr z.addr) ∧
      (low t).reg 0 = w ∧ k + siteReserve (fragment z) ≤ siteReserve z + 50 := by
  obtain ⟨u,k,one,hp,bank,head,pay⟩ := drainFragment_runs cur a
  have ptr : u.reg (slot anchor) = .ptr z.addr := by
    change saved u anchor = _
    rw [bank,Function.update_of_ne (by decide : anchor ≠ arg 3),a.anchor_]
  have lk : u.heap.lookup z.addr = some (siteRow (fragment z) (saved s (arg 2)) (saved s (arg 3))) := by
    rw [hp];exact Finmap.lookup_insert _
  have two := rWrite_runs u (slot anchor) 7 (slot anchor) ptr lk
  refine ⟨_,_,(Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size),
    ?_,bank,head,by omega⟩
  simp only [tagged,hp,ptr]
  congr 1
  funext i;fin_cases i <;> rfl

end DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
