module
public import DCH.Unified.Merger.DisjointCoreBack.Fence
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue DisjointRetarget.Tagged
open DCH.Merger.Physical
namespace LocalSearch

variable {s : Mem} {es : Entries} {e : Event} {base phy h : Heap} {pool : Finset Point}

def beginEvent := Routine.seq 8 Schedule.body (unplug.toRoutine 8)
def event := Routine.seq (Fin.castAdd Queue.R 8)
  (Banks.feed beginEvent Queue.body 6 Queue.cursor) ((restore.toRoutine 8).bank Queue.R)

theorem commute {z : Fence} {q : Ticket} {r : SearchResult}
    (fresh : q.addr ∉ h) (neq : q.addr ≠ q.slot) (l : q.slot ≠ z.l) (u : q.slot ≠ z.r)
    (live : z.live h) :
    commit (z.cut (h.insert q.addr q.data)) q r = z.cut (h.insert q.slot (contact q r)) := by
  have m : q.addr ≠ z.l := fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some live.1)
  have n : q.addr ≠ z.r := fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some live.2)
  apply Finmap.ext_lookup
  intro i
  by_cases a : i = q.addr
  · subst i
    rw [commit,Finmap.lookup_erase,z.free m n]
    rw [Finmap.lookup_insert_of_ne _ neq,Finmap.lookup_eq_none.mpr fresh]
  rw [commit,Finmap.lookup_erase_ne a]
  by_cases b : i = q.slot
  · rw [b,Finmap.lookup_insert,z.free l u,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ b,Fence.cut,Fence.cut]
  by_cases k : i = z.r
  · rw [k,Finmap.lookup_insert,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ k,Finmap.lookup_insert_of_ne _ k]
  by_cases j : i = z.l
  · rw [j,Finmap.lookup_insert,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ j,Finmap.lookup_insert_of_ne _ j,
    Finmap.lookup_insert_of_ne _ a,Finmap.lookup_insert_of_ne _ b]

theorem hit (v : Valid base pool es e) (cl : Clipped phy e)
    (inc : CertRefine.Seed.Contains phy s.heap) (free : e.slot ∉ phy)
    (lk : s.heap.lookup e.slot = some e.row) (ptr : s.reg 0 = .ptr e.slot)
    (ls : Saved.Listing s.heap (s.reg 9) es) (cap : es.length ≤ 12) (nil : s.reg 8 = .nil)
    (b : Fin Queue.R → Word) (nul : b Queue.null = .nil) :
    ∃ (y : Mem) (b' : Fin Queue.R → Word) (q : Ticket) (r : SearchResult),
      event.Runs (Banks.store s.reg b s.heap) (Banks.store y.reg b' y.heap)
        (PhysMergerImpl.Phase.ticks r+265) (s.size+1) ∧
      y.heap = s.heap.insert e.slot (contact q r) ∧ unpack q = e ∧ Sound q r ∧
      y.reg 0 = e.row 3 ∧ y.reg 8 = .nil ∧ y.reg 9 = s.reg 9 ∧ b' Queue.null = .nil := by
  let q := e.ticket es (s.heap.keys.sup Nat.succ) (s.reg 6)
  have fresh : q.addr ∉ s.heap := fresh_notMem_heap _
  have ne : q.addr ≠ e.slot := fun a => fresh (a.symm ▸ Finmap.mem_of_lookup_eq_some lk)
  have live := Fence.move cl.live inc
  have left : e.slot ≠ cl.z.l := fun a => free (a.symm ▸ Finmap.mem_of_lookup_eq_some cl.live.1)
  have right : e.slot ≠ cl.z.r := fun a => free (a.symm ▸ Finmap.mem_of_lookup_eq_some cl.live.2)
  obtain ⟨u,first_,hp,next_,top,zero,save⟩ := issue (e:=e) ptr lk ls cap nil
  change u.heap = s.heap.insert q.addr q.data at hp
  have sub : CertRefine.Seed.Contains s.heap u.heap := by
    intro i t rd
    rw [hp,Finmap.lookup_insert_of_ne _ (show i ≠ q.addr from
      fun k => fresh (k ▸ Finmap.mem_of_lookup_eq_some rd)),rd]
  have more := Fence.move live sub
  have temp : Stored u.heap base pool q (s.reg 6) := hp.symm ▸ make v lk ne
  have clip := unplug_runs temp.cell top zero temp.dst temp.slot cl.left cl.right more
  let y := bookmark cl.z u e.slot
  have begin_ : beginEvent.Runs s ⟨y.reg,cl.z.cut u.heap⟩ 229 (s.size+1) :=
    (Routine.seq_runs 8 first_ clip).mono le_rfl (max_le le_rfl first_.output_size)
  have stored : Stored (cl.z.cut u.heap) base pool q (s.reg 6) :=
    ⟨(cl.z.free (i:=q.addr) (fun a => fresh (a.symm ▸ Finmap.mem_of_lookup_eq_some live.1))
      (fun a => fresh (a.symm ▸ Finmap.mem_of_lookup_eq_some live.2))).trans temp.cell,
      (cl.z.free left right).trans temp.slot,ne,temp.dst,temp.link,temp.args⟩
  let st := (⟨b,cl.z.cut u.heap⟩ : Queue.State).put Queue.cursor (y.reg 6)
  obtain ⟨t,r,run,out,_,keep,ok⟩ := DisjointRetarget.Tagged.body_runs (s:=st) stored cl.chains
    (cl.z.sub (fun _ _ rd => sub _ _ (inc _ _ rd)))
    (by simp +decide [st,Store.put,y,bookmark];exact top)
  have go := Banks.feed_runs (b:=b) 6 Queue.cursor begin_ run
  let g := s.heap.insert e.slot (contact q r)
  have done : t.heap = cl.z.cut g := by
    change t.heap = commit (cl.z.cut u.heap) q r at out
    rw [out,hp];exact commute fresh ne left right live
  have last := restore_runs (z:=cl.z) (h:=g)
    ⟨(Finmap.lookup_insert_of_ne _ left.symm).trans live.1,
     (Finmap.lookup_insert_of_ne _ right.symm).trans live.2⟩ zero e.slot
  rw [← done] at last
  have sy : st.size ≤ s.size+1 := begin_.output_size
  have sz : t.size ≤ s.size+1 := run.output_size.trans sy
  refine ⟨⟨(y.put 6 .nil).reg,g⟩,t.reg,q,r,(Routine.seq_runs (Fin.castAdd Queue.R 8) go
    ((restore.toRoutine 8).bank_runs t.reg last)).mono (by omega)
      (max_le (max_le le_rfl (max_le sy sy)) sz),rfl,rfl,ok,?_,?_,?_,?_⟩
  · simpa +decide [y,bookmark,Store.put] using next_
  · simpa +decide [y,bookmark,Store.put] using zero
  · simpa +decide [y,bookmark,Store.put] using save
  exact keep.trans ((Function.update_of_ne Queue.diff ..).trans nul)

end LocalSearch

end DCH.Unified.Merger.DisjointCoreBack
