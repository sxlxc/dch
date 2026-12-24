module

public import DCH.Unified.Merger.SiteWorklist.Publish
public import DCH.Unified.Merger.SiteWorklist.Potential
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active Stage DCH.Merger

variable {S T : Finset Point} {H K : Finset Shortcut} {read : Decoder S T H}
    {rev : Decoder T S K} {ow rw : Word → Bool} {general simple : Invariant}
    {s : Memory} {base g : Rows 10} {v : Word} {xs packets : List Site}

/-- Accounting for the general worklist, with separately measured
traversals. The tree count includes every reclose after subdivision. -/
theorem refineWorklistRoutine_accounted (kind : Word → Kind) (outer : Site → ℕ)
    (laws : Discipline read (vertical kind) general)
    (rep : WorklistRep base ((view s).reg 32) xs s.heap)
    (ok : ∀ x ∈ xs, general base x) (maxTree : ℕ)
    (limit : ∀ x ∈ xs, weight x ≤ maxTree) :
    ∃ t f result work bill steps counted scans,
      refineWorklistRoutine.Runs s t work (s.size+C_wl_sp*(1+mass xs)) ∧
      (view t).reg 32 = .nil ∧ WorklistRep f ((view t).reg 34) result.reverse t.heap ∧
      History read base xs f result bill ∧
      Tally read (vertical kind) base xs f result bill steps counted scans ∧
      counted ≤ steps*maxTree ∧
      steps + (xs.map outer).sum + rate*reserve xs ≤ totalPotential kind outer xs ∧
      work + rate*reserve result ≤ rate*reserve xs +
        ((rate*(1+physSplitter.C)+projectCost+111+Active.overhead)*steps +
        (rate*(physSplitter.C+10)+rate*FingerTree24Mut.K_split*5)*counted +
        (Ray.fee+rate*FingerTree24Mut.K_split)*scans) + 5 := by
  obtain ⟨t,f,result,work,bill,go,nil,out,tr,⟨n,m,u,tally⟩,fee⟩ :=
    refineWorklistRoutine_runs laws rep ok
  exact ⟨t,f,result,work,bill,n,m,u,go,nil,out,tr,tally,tally.counted maxTree limit,
    tally.paid outer fee⟩

variable {U V : Finset Point} {l r : ℝ}

/-- The layout concerns the front archive and the jobs just before phase II.
The output witnesses, tiling, and ordered list of distinct contacts are
derived from the two machine traces. All newly retained frame rows are
reachable through the returned archives. Work is charged by the traces. -/
theorem certifiedTwoPhase_runs (width : l < r) (keep : Coherent read)
    (first : Discipline read ow general) (second : Discipline rev rw simple)
    (trees : WorklistRep base v packets g)
    (pending : WorklistRep g ((view s).reg 32) xs s.heap)
    (ok : ∀ x ∈ xs, general g x)
    (polarity : ∀ x ∈ xs, x.cell.polarity = false)
    (fragments : ∀ f a m, History read g xs f a m →
      packets.length = (Harvest.fused f a).length)
    (plan : ∀ f a m, History read g xs f a m → ∀ jobs,
      Packet.Attached packets (Harvest.fused f a) jobs →
      ∀ h w front k, List.Forall₂ Harvest.Rel (Harvest.solids a) front →
        Harvest.Contacts base h a → WorklistRep h w front k →
        (∀ y ∈ jobs, simple k y) ∧ (read f).Environment U f ∧
        (rev k).Environment V k ∧ (rev k).RayAgreement k ∧
        Atlas.Layout (read f) (rev k) U V l r front jobs) :
    ∃ (t : Memory) (w : Word) (f h k : Rows 10) (a front jobs b : List Site)
        (m n work : ℕ) (pieces : List (CertifiedPiece S T H K)),
      twoPhaseWorklistRoutine.Runs (s.extend ![.nil,v]) (t.extend ![w,v])
        work (s.size+phaseSpace*(2+mass xs+mass packets)) ∧
      History read g xs f a m ∧ List.Forall₂ Harvest.Rel (Harvest.solids a) front ∧
      Harvest.Contacts base h a ∧ Harvest.Contacts base h (front++b.reverse) ∧
      WorklistRep h w front k ∧
      Packet.Attached packets (Harvest.fused f a) jobs ∧
      (∀ y ∈ jobs, y.cell.polarity = true) ∧
      History rev k jobs.reverse k b n ∧ Simple (rev k) k jobs.reverse b ∧
      (∀ y ∈ b, y.cell.polarity = true) ∧ WorklistRep k ((view t).reg 34) b.reverse t.heap ∧
      Atlas.Certificate (read f) (rev k) l r front b pieces ∧
      (∃ steps counted scans, Tally read ow g xs f a m steps counted scans) ∧
      (∃ steps counted scans, Tally rev rw k jobs.reverse k b n steps counted scans) ∧
      work+rate*(reserve front+reserve b) ≤ rate*(reserve xs+reserve packets) +
        m+n+transferFee a.length packets.length+12 := by
  obtain ⟨t,w,f,h,k,a,front,jobs,b,m,n,work,go,tr,rel,inc,live,ar,attached,
    pol,hist,back,out,last,meter,charges,paid⟩ := twoPhaseWorklistRoutine_runs first second trees pending
      ok polarity fragments (fun f a m tr jobs att h w front k rel inc ar =>
        (plan f a m tr jobs att h w front k rel inc ar).1)
  obtain ⟨_,one,two,rays,layout⟩ := plan f a m tr jobs attached h w front k rel inc ar
  obtain ⟨pieces,cert⟩ := layout.publish width one two (tr.forward rel keep one.agreement) rays back
  exact ⟨t,w,f,h,k,a,front,jobs,b,m,n,work,pieces,go,tr,rel,inc,live,ar,attached,pol,
    hist,back,out,last,cert,meter,charges,paid⟩


/-- Restrict the ordered output contacts to insertions relative to the
previous certificate on this slab. -/
def Atlas.newEvents (old : List Point) (ps : List (CertifiedPiece S T H K)) :=
  (Atlas.crossings ps).filter (fun p => decide (p ∉ old))

theorem Atlas.Certificate.newEvents_spec {d : Atlas S T H} {e : Atlas T S K}
    {front back : List Site} {ps : List (CertifiedPiece S T H K)}
    (cert : Atlas.Certificate d e l r front back ps) (old : List Point) :
    (Atlas.newEvents old ps).Pairwise (fun u v => u.1 ≤ v.1) ∧
    (Atlas.newEvents old ps).Nodup ∧
    ∀ z : Point, z ∈ Atlas.newEvents old ps ↔
      z.1 ∈ Set.Icc l r ∧ z ∈ upperHull S ∧ z ∈ upperHull T ∧ z ∉ old := by
  refine ⟨cert.ordered.sublist List.filter_sublist,cert.unique.filter _,?_⟩
  intro z
  simp only [Atlas.newEvents,List.mem_filter,decide_eq_true_eq,cert.exact,and_assoc]

end DCH.Unified.Merger.SiteWorklist
