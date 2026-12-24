module

public import DCH.Unified.Merger.GuardWindow.Ticket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Queue
open PointerBridgeSearch

variable {s : State} {base h g : Rows 10} {pool : Finset Point} {x : Ticket}
    {next : Word} {qs : List Ticket}

def Sound (x : Ticket) (r : SearchResult) := ∃ t, Phase.Hit x.query t r

theorem body_runs (a : Stored s.heap base pool x next) (inc : Seed.Contains base s.heap)
    (ptr : s.reg cursor = .ptr x.addr) :
    ∃ t r, body.Runs s t (Phase.ticks r+26) s.size ∧ t.heap = commit s.heap x r ∧
      t.reg cursor = next ∧ t.reg null = s.reg null ∧ Sound x r := by
  obtain ⟨pre,cur,nul⟩ := load_runs a.cell ptr
  let u := stage s x.data
  have ready : Repair.Ready x.query pool (u.base (R:=PtrRegs) (K:=2)) :=
    Phase.extend_ready (a.args s) inc
  obtain ⟨v,r,run,eq,hit⟩ := Phase.hit_runs ready
  let w := v.extend (u.extra (R:=PtrRegs) (K:=2))
  have mid : (ptrBridgeSearchRoutine.bank 2).Runs u w (Phase.ticks r) s.size := by
    have go := ptrBridgeSearchRoutine.bank_runs (u.extra (R:=PtrRegs) (K:=2)) run
    rw [Store.extend_base] at go;exact go
  have hw : w.heap = s.heap := eq
  have cp : w.reg cursor = .ptr x.addr := by
    simpa [w,Store.extend,cursor,Store.extra] using (show u.reg cursor = .ptr x.addr from cur.trans ptr)
  have np : w.reg null = s.reg null := by
    simpa [w,Store.extend,null,Store.extra] using (show u.reg null = s.reg null from nul)
  obtain ⟨t,done,out,link,keep⟩ := finish_runs (s:=w) (r:=r) (x:=x) (base:=base)
    (pool:=pool) (next:=next) (hw.symm ▸ a) cp
    ((Banks.left_reg ..).trans hit.left) ((Banks.left_reg ..).trans hit.right)
  have size : w.size = s.size := congrArg (fun f => f.keys.card) hw
  exact ⟨t,r,(Routine.seq_runs null pre (Routine.seq_runs null mid done)).mono
    (by omega) (by change max s.size (max s.size w.size) ≤ _;omega),
    by rw [out,hw],link,keep.trans np,v,hit⟩

def touched (qs : List Ticket) := qs.flatMap (fun x => [x.addr,x.slot])
def Tape (h base : Rows 10) (pool : Finset Point) : List Ticket → Prop
  | [] => True
  | x::xs => Stored h base pool x (headQ xs) ∧ Tape h base pool xs

theorem Tape.move (ts : Tape h base pool qs)
    (same : ∀ i ∈ touched qs, g.lookup i = h.lookup i) : Tape g base pool qs := by
  induction qs with
  | nil => trivial
  | cons x qs ih =>
    obtain ⟨⟨cell,slot,sep,dst,link,args⟩,tail⟩ := ts
    exact ⟨⟨(same _ (by simp [touched])).trans cell,(same _ (by simp [touched])).trans slot,
      sep,dst,link,args⟩,ih tail (fun i m => same i (.tail _ (.tail _ m)))⟩

def writeAll (h : Rows 10) : List Ticket → List SearchResult → Rows 10
  | x::xs,r::rs => writeAll (commit h x r) xs rs
  | _,_ => h

def cost (rs : List SearchResult) := (rs.map (fun r => Phase.ticks r + 28)).sum + 1

theorem drain_runs (ts : Tape s.heap base pool qs) (inc : Seed.Contains base s.heap)
    (apart : ∀ i ∈ touched qs, i ∉ base) (nd : (touched qs).Nodup)
    (ptr : s.reg cursor = headQ qs) (nil : s.reg null = .nil) :
    ∃ t rs, drain.Runs s t (cost rs) s.size ∧ t.heap = writeAll s.heap qs rs ∧
      t.heap.keys = s.heap.keys \ (qs.map Ticket.addr).toFinset ∧
      List.Forall₂ Sound qs rs ∧ Seed.Contains base t.heap := by
  induction qs generalizing s with
  | nil =>
    exact ⟨s,[],whileNeq_done (ptr.trans nil.symm),rfl,by simp,.nil,inc⟩
  | cons x qs ih =>
    obtain ⟨a,tail⟩ := ts
    obtain ⟨t,r,go,eq,cur,keep,hit⟩ := body_runs a inc ptr
    have same (i : ℕ) (n : i ≠ x.addr) (m : i ≠ x.slot) : t.heap.lookup i = s.heap.lookup i := by
      rw [eq,commit,Finmap.lookup_erase_ne n,Finmap.lookup_insert_of_ne _ m]
    have sub : Seed.Contains base t.heap := by
      intro i row lk
      have mem := Finmap.mem_of_lookup_eq_some lk
      exact (same i (fun e => apart i (by simp [touched,e]) mem)
        (fun e => apart i (by simp [touched,e]) mem)).trans (inc _ _ lk)
    change (x.addr :: x.slot :: touched qs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have live := tail.move (g:=t.heap) fun i m => same i (fun e => nd.1.2 (e ▸ m))
      (fun e => nd.2.1 (e ▸ m))
    obtain ⟨u,rs,run,out,keys,results,final⟩ := ih live sub
      (fun i m => apart i (.tail _ (.tail _ m))) nd.2.2 cur (keep.trans nil)
    have ne : s.reg cursor ≠ s.reg null := by rw [ptr,nil];simp [headQ,Arena.front]
    have le := go.output_size
    refine ⟨u,r::rs,(whileNeq_step ne go run).mono (by simp [cost];omega) (by omega),
      by rw [out,eq,writeAll],?_,.cons hit results,final⟩
    rw [keys,eq,commit,Finmap.keys_erase,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some a.slot)]
    ext i; simp;tauto

end Queue

end DCH.Unified.Merger.GuardWindow
