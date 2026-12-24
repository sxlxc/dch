module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open PerturbCmp
namespace Crossing

open DCH.Unified.JoinDelete (rCopy rCopy_runs)
local notation "SeqAt" => DisjointCoreBack.LocalSearch.Stream

structure Issue (s : State) (f : Heap) (z : SiteData) (back : Bool) (c : Contact)
    (phy : Heap) (pool : Finset Point) (es : Entries) (xs : List Event) : Prop where
  cur : saved s anchor = .ptr z.addr
  divider : saved s (Emit.source 2) = .ptr c.query.sep
  zero : saved s (arg 9) = .nil
  head : saved s (Emit.source 3) = headE xs
  stream : SeqAt f phy pool es xs
  nd : (xs.map Event.slot).Nodup
  away : ∀ i ∈ xs.map Event.slot, Outside i z back c
  phyRows : Seed.Contains phy f
  fixed : ∀ i ∈ phy, Outside i z back c
  valid : ∃ base, Valid base pool es (Emit.ticket s c.query)
  clipped : Nonempty (Clipped phy (Emit.ticket s c.query))

def issue : Machine := .seq (port 27) Emit.optional (.seq (port 27)
  (rCopy (port 3) (slot (Emit.source 3))) (rCopy (slot anchor) (port 0)))

variable {s u : State} {f phy : Heap} {z : SiteData} {back : Bool} {c : Contact}
    {pool : Finset Point} {es : Entries} {xs : List Event}

theorem issue_runs (a : Issue s f z back c phy pool es xs) (bank : saved u = saved s)
    (frame : ∀ i, Outside i z back c → ∀ r, f.lookup i = some r → u.heap.lookup i = some r) :
    let ys := Emit.cons (Emit.ticket u c.query) xs
    ∃ t, issue.Runs u t 54 (u.size+1) ∧ Seed.Contains u.heap t.heap ∧
      (low t).reg 0 = .ptr z.addr ∧ saved t (Emit.source 3) = headE ys ∧
      SeqAt t.heap phy pool es ys ∧ (ys.map Event.slot).Nodup ∧
      t.size + xs.length = u.size + ys.length ∧
      ∀ i, i ≠ Emit.source 3 → saved t i = saved s i := by
  intro ys
  have seq := a.stream.move (g:=u.heap) fun i h => by
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
    have lk := Emit.live a.stream e m
    exact (frame _ (a.away _ h) _ lk).trans lk.symm
  have inc : Seed.Contains phy u.heap :=
    fun i r lk => frame _ (a.fixed i (Finmap.mem_of_lookup_eq_some lk)) _ (a.phyRows _ _ lk)
  have ok : (∃ base, Valid base pool es (Emit.ticket u c.query)) ∧
      Nonempty (Clipped phy (Emit.ticket u c.query)) := by
    obtain ⟨b,v⟩ := a.valid
    obtain ⟨d⟩ := a.clipped
    unfold Emit.ticket
    rw [bank]
    exact ⟨⟨b,v.search,v.start,v.divider,v.ul,v.uh,v.vl,v.vh⟩,
      ⟨d.z,d.live,d.left,d.right,d.chains⟩⟩
  obtain ⟨v,one,keep,ptr,out,nd,sub,sz⟩ := Emit.optional_runs (s:=u) c.query
    (by rw [bank,a.head]) (by rw [bank,a.zero]) seq a.nd inc (fun _ => ok)
  have key : (Emit.ticket u c.query).row 2 ≠ .nil := by
    change saved u (Emit.source 2) ≠ _
    rw [bank,a.divider];simp
  rw [Emit.submit,ite_eq_right key] at ptr out nd sz
  let j := v.put (slot (Emit.source 3)) (v.reg (port 3))
  let t := j.put (port 0) (j.reg (slot anchor))
  have two := rCopy_runs v (port 3) (slot (Emit.source 3))
  have three := rCopy_runs j (slot anchor) (port 0)
  have h : j.size = v.size := rfl
  refine ⟨t,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono
    le_rfl (by have := one.output_size;omega),sub,?_,?_,out,nd,sz,?_⟩
  · have ne : slot anchor ≠ slot (Emit.source 3) :=
      fun eq => (by decide : anchor.val ≠ (Emit.source 3).val)
        (Nat.add_left_cancel (congrArg Fin.val eq))
    change t.reg (port 0) = _
    simp only [t,j,Store.put,Function.update_self,Function.update_of_ne ne]
    exact (congrFun (keep.trans bank) anchor).trans a.cur
  · change t.reg (slot (Emit.source 3)) = _
    simp only [t,j,Store.put,Function.update_of_ne (apart _ _),Function.update_self]
    exact ptr
  intro i diff
  have ne : slot i ≠ slot (Emit.source 3) := fun eq =>
    diff (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  change t.reg (slot i) = _
  simp only [t,j,Store.put,Function.update_of_ne (apart _ _),Function.update_of_ne ne]
  exact congrFun (keep.trans bank) _

end Crossing

end DCH.Unified.Merger.DisjointCoreTwoPhase
