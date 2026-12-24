module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventPorts
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pause
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open DCH.Unified.JoinDelete (rCopy rCopy_runs)
open Archive (suspend clean Detached)

def terminalRoutine : Machine := .seq (port 27) (rCopy (port 7) (port 0))
  (.seq (port 27) Archive.pause Emit.optional)

variable {s : State} {z : SiteData} {phy : Heap} {pool : Finset Point} {es : Entries}
    {xs : List Event}

def outsideSite (z : SiteData) (i : ℕ) := i ≠ z.addr ∧ i ≠ z.lo.addr ∧ i ≠ z.hi.addr

structure TerminalInput (s : State) (z : SiteData) (phy : Heap)
    (pool : Finset Point) (es : Entries) (xs : List Event) (q : MergerBands.Update.Query) : Prop where
  cur : saved s anchor = .ptr z.addr
  flags : saved s (arg 1) = {z with closed := true}.flags
  nil : saved s (arg 9) = .nil
  rows : Detached s.heap z
  head : saved s (Emit.source 3) = headE xs
  seq : DisjointCoreBack.LocalSearch.Stream s.heap phy pool es xs
  nd : (xs.map Event.slot).Nodup
  apart : ∀ i ∈ xs.map Event.slot, outsideSite z i
  sub : Seed.Contains phy s.heap
  fixed : ∀ i ∈ phy, outsideSite z i
  valid : (Emit.ticket s q).row 2 ≠ .nil →
    (∃ base, Valid base pool es (Emit.ticket s q)) ∧ Nonempty (Clipped phy (Emit.ticket s q))

theorem terminalRoutine_runs {q : MergerBands.Update.Query} (data : TerminalInput s z phy pool es xs q)
    (handle : (low s).reg 7 = .nil) (empty : z.entries = []) (items : z.inner = []) :
    let y := suspend z .nil 0 ∅
    let ys := Emit.submit (Emit.ticket s q) xs
    ∃ t, terminalRoutine.Runs s t 86 (s.size+1) ∧ saved t = saved s ∧
      (low t).reg 3 = headE ys ∧ DisjointCoreBack.LocalSearch.Stream t.heap phy pool es ys ∧
      (ys.map Event.slot).Nodup ∧ t.size + xs.length = s.size + ys.length ∧
      t.heap.lookup y.addr = some (siteRow y (saved s (arg 2)) (saved s (arg 3))) ∧
      t.heap.lookup y.lo.addr = some (boundRow y.lo) ∧
      t.heap.lookup y.hi.addr = some (boundRow y.hi) ∧
      fastSplitter.closed y.handle z.entries (SplitterIO.allBoth _) y.splitterPhi y.storage ∧
      86 + siteReserve y ≤ siteReserve z + 86 ∧
      ∀ i, outsideSite z i → ∀ r, s.heap.lookup i = some r → t.heap.lookup i = some r := by
  intro y ys
  let u := s.put (port 0) (s.reg (port 7))
  have one := rCopy_runs s (port 7) (port 0)
  have bank : saved u = saved s := by funext i;exact Function.update_of_ne (apart i 0) ..
  have root : u.reg (port 0) = .nil := by
    simp only [u,Store.put,Function.update_self];exact handle
  obtain ⟨v,two,k,h,_⟩ := Archive.pause_runs (s:=u) (by rw [bank];exact data.cur)
    data.rows (by rw [bank];exact data.flags) 0 ∅
  rw [bank,root] at h
  have keep := k.trans bank
  obtain ⟨a,b,c,keys,frame⟩ := Archive.clean_fields data.rows .nil 0 ∅
    (saved s (arg 2)) (saved s (arg 3))
  have fixed (i) (m : outsideSite z i) : v.heap.lookup i = s.heap.lookup i := by
    rw [h];exact frame _ m.1 m.2.1 m.2.2
  have seq := data.seq.move fun i m => fixed i (data.apart i m)
  have sub : Seed.Contains phy v.heap := fun i r lk =>
    (fixed i (data.fixed i (Finmap.mem_of_lookup_eq_some lk))).trans (data.sub i r lk)
  have same : v.heap.keys = s.heap.keys := by rw [h];exact keys
  have eq : Emit.ticket v q = Emit.ticket s q := by simp [Emit.ticket,same,keep]
  obtain ⟨t,three,save,ptr,post,nd,inc,sz⟩ := Emit.optional_runs (s:=v) q
    (by rw [keep];exact data.head) (by rw [keep];exact data.nil) seq data.nd sub
    (by rw [eq];exact data.valid)
  have size : v.size = s.size := congrArg Finset.card same
  rw [eq] at ptr post nd sz
  rw [size] at sz
  have us : u.size = s.size := rfl
  refine ⟨t,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono
    le_rfl (by omega),save.trans keep,ptr,post,nd,sz,inc _ _ ?_,inc _ _ ?_,inc _ _ ?_,
    .inl ⟨rfl,empty,rfl,rfl⟩,?_,
    fun i far r lk => inc i r ((fixed i far).trans lk)⟩
  · rw [h];exact a
  · rw [h];exact b
  · rw [h];exact c
  change 86 + (rate_sp*0 + I_walk*z.inner.length) ≤ _
  simp [items]

end DCH.Unified.Merger.DisjointCoreTwoPhase
