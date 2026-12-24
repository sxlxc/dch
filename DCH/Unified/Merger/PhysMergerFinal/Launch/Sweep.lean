module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Action
import Mathlib.Tactic

/-! Execute all directed searches before a right-to-left pass through the original queue. Deleted sites leave no holes in the resulting linked list. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

def sweep (side : Bool) : (n : ℕ) → n ≤ 24 → Routine StageWidth 10
  | 0,_ => .skip _ _
  | n+1,le => .seq (helper 15) (action side ⟨n,le⟩) (sweep side n (Nat.le_of_succ_le le))

def sweepRate (n : ℕ) := n * (actionRate + 1)

private theorem memory {a b c n : ℕ} (le : b ≤ a + c) :
    max (a+c) (b+n*c) ≤ a+(n+1)*c := by rw [Nat.succ_mul];omega

theorem sweep_runs (current : Progress a n r post) (scratch : Register) (le : n ≤ 24) :
    ∃ d v k ys, (sweep b n le).Runs (r.extend scratch) (d.extend v) k (r.size+n*workspace w) ∧
      Progress a 0 d ys ∧
      (0 < n ∨ scratch (high 16) = front ((live w n post).map SiteData.addr) →
        v (high 16) = front (ys.map SiteData.addr)) ∧
      Charge w k (sweepRate n) (live w n post) ys := by
  induction n generalizing r post scratch with
  | zero =>
    exact ⟨r,scratch,0,post,(Routine.skip_runs _).mono le_rfl (Nat.le_add_right ..),
      current,fun ok => ok.resolve_left (by decide),
      (paid_const w (Nat.zero_le _)).charge rfl⟩
  | succ n ih =>
    obtain ⟨y,reg,m,mid,go,after_,head,first⟩ := action_runs (i:=⟨n,le⟩) current scratch
    obtain ⟨d,v,k,ys,run,finish,result,second⟩ := ih after_ reg (Nat.le_of_succ_le le)
    have size : y.size ≤ r.size + workspace w := go.output_size
    refine ⟨d,v,_,ys,(Routine.seq_runs (helper 15) go run).mono le_rfl
      (memory size),finish,fun _ => result (.inr head),?_⟩
    rw [sweepRate,Nat.succ_mul,Nat.add_comm (n*(actionRate+1))]
    exact first.add second

def refresh (b : Bool) : Routine StageWidth 10 :=
  .seq (helper 15) ((collectAll b).bank R_tp) (sweep b 24 le_rfl)

def refreshRate := allowanceAll Count + 1 + sweepRate 24

structure Refreshed (a : Enclosed w t) (r : Report) (v : Register) (ys : List SiteData) (k : ℕ) :
    Prop where
  book : Snapshot w t r
  work : Working w r.heap ys
  head : v (high 16) = front (ys.map SiteData.addr)
  frame : Frame w t r.heap ys
  sites : Trail a r.heap w.sites ys
  paid : Charge w k refreshRate w.sites ys

theorem refresh_runs (a : Enclosed w t) (r : Report)
    (before : (table r).base.base.base = record t w.a.pivot) (read : Probe.Reading w (table r))
    (scratch : Register) :
    ∃ d v k ys, (refresh b).Runs (r.extend scratch) (d.extend v) k (t.size+1+24*workspace w) ∧
      Refreshed a d v ys k := by
  obtain ⟨y,m,go,good,paid⟩ := collectAll_runs (y:=r) a before read
  have first := (collectAll b).bank_runs scratch go
  obtain ⟨d,v,k,ys,run,finish,head,fee⟩ := sweep_runs (good.start a) scratch le_rfl
  have out := Routine.seq_runs (helper 15) first run
  have room := Nat.add_le_add_right go.output_size (24*workspace w)
  have same : live w 24 [] = w.sites := by simp [live,List.take_of_length_le w.small]
  rw [same] at fee
  refine ⟨d,v,_,ys,out.mono le_rfl (max_le (Nat.le_add_right ..) room),
    finish.book,finish.work,head (.inl (by decide)),finish.frame,?_,(paid.charge rfl).add fee⟩
  simpa using finish.done

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
