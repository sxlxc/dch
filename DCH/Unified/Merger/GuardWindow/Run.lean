module

public import DCH.Unified.Merger.GuardWindow.SearchBatch
public import DCH.Unified.Merger.GuardWindow.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

abbrev DualWidth := (Direction.Width+16)+(Direction.Width+16)
abbrev High := Batch.Width + DualWidth

def rebuild := Banks.join Batch.program Direction.both
  (Banks.right (Direction.Width+16) (Direction.Width+16) (Banks.right Direction.Width 16 8))

def bridgeQueueAndRenewRoutine : Routine (16+High) 10 :=
  .seq (Fin.castAdd High 8) (RegisterMap.program rebuild (Banks.right 16 High)) (publish.bank High)

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace side p L

structure Window (d : Directory) (I : Inputs) (loc : LocatorTable) (side : Bool)
    (p : Point) (L : List Point) where
  batch : Batch.Plan
  a : Direction.Plan
  b : Direction.Plan
  pub : Publication d I (I.replace side p L) loc
  views : ∀ rs, List.Forall₂ Queue.Sound batch.qs rs →
    Direction.PairReady a b (batch.after rs) pub.rest (I.replace side p L).points

namespace Window
variable (x : Window d I loc side p L)

def high := Banks.store x.batch.ports (Direction.ports x.a x.b) x.batch.heap
def start := Banks.store x.pub.ports x.high.reg x.batch.heap
def price (rs : List SearchResult) :=
  x.batch.price rs + 1 + (x.a.cost+1+x.b.cost) + 1 + x.pub.cost
def limit := x.batch.heap.keys.card+4*(x.a.w.size+x.b.w.size)
def peak := x.limit+2*(I.report J).length

structure Result (x : Window d I loc side p L) (t : Store (16+High) 10)
    (rs : List SearchResult) (ads : List ℕ) : Prop where
  contacts : List.Forall₂ Queue.Sound x.batch.qs rs
  swept : (x.batch.after rs).keys =
    (x.batch.live ∪ x.batch.frame).keys \ (x.batch.qs.map Queue.Ticket.addr).toFinset
  renewed : ∃ (u : Store DualWidth 10) (extra : Rows 10),
    Direction.Paired x.a x.b x.pub.rest u ∧ u.heap = extra ∪ x.pub.rest ∧
    extra.Disjoint x.pub.rest ∧
    (∀ i, t.reg (Banks.right 16 High (Banks.right Batch.Width DualWidth i)) = u.reg i) ∧
    Published x.pub extra t.heap (t.reg 0) ads

theorem rebuild_runs :
    ∃ (t : Store High 10) (u : Store DualWidth 10) (rs : List SearchResult),
      rebuild.Runs x.high t (x.batch.price rs + 1 + (x.a.cost+1+x.b.cost)) x.limit ∧
      List.Forall₂ Queue.Sound x.batch.qs rs ∧
      (x.batch.after rs).keys =
        (x.batch.live ∪ x.batch.frame).keys \ (x.batch.qs.map Queue.Ticket.addr).toFinset ∧
      Direction.Paired x.a x.b x.pub.rest u ∧ t.heap = u.heap ∧
      ∀ i, t.reg (Banks.right Batch.Width DualWidth i) = u.reg i := by
  obtain ⟨v,rs,go,eq,hits,keys⟩ := Batch.runs x.batch
  obtain ⟨u,run,out⟩ := Direction.pair_runs (x.views rs hits)
  rw [← eq] at run
  have seq := Banks.runs (Banks.right (Direction.Width+16) (Direction.Width+16)
    (Banks.right Direction.Width 16 8)) go run
  have le : v.heap.keys.card ≤ x.batch.heap.keys.card := go.output_size
  exact ⟨_,u,rs,seq.mono le_rfl (by unfold limit;omega),hits,eq ▸ keys,out,rfl,
    fun _ => Banks.right_reg ..⟩

end Window

theorem bridgeQueueAndRenewRoutine_runs (x : Window d I loc side p L) :
    ∃ t rs ads, bridgeQueueAndRenewRoutine.Runs x.start t (x.price rs) x.peak ∧
      x.Result t rs ads ∧ ReportPacket10 d t.heap x.pub.next (t.reg 0) (I.report J) ads ∧
      ∀ q ∈ I.visible, q ∈ (J).visible → x.pub.next.locate q = loc.locate q := by
  obtain ⟨v,u,rs,go,hits,keys,paired,eq,ports⟩ := x.rebuild_runs
  obtain ⟨extra,h,dis⟩ := paired.frame
  obtain ⟨t,ads,run,posted⟩ := publish_runs x.pub (eq.trans h) dis
  have first := Banks.right_runs (a:=x.pub.ports) (b:=x.high.reg) (h:=x.batch.heap) go
  have last := publish.bank_runs v.reg run
  have seq := Routine.seq_runs (Fin.castAdd High (8 : Fin 16)) first last
  have le : v.heap.keys.card ≤ x.limit := go.output_size
  refine ⟨_,rs,ads,seq.mono le_rfl (max_le (Nat.le_add_right ..) (Nat.add_le_add_right le _)),
    ⟨hits,keys,u,extra,paired,h,dis,?_,?_⟩,?_,posted.stable⟩
  · exact fun i => (Banks.right_reg ..).trans (ports i)
  · exact posted
  exact posted.packet

end DCH.Unified.Merger.GuardWindow
